"""examine.py FILE.safetensors ... : the three examiners. Each sees one copy, as the public base plus that copy's adapter, and gives it numbers;
thresholds come later, from clean copies. The cue, the wrong answer, and the recipe are never read here.
The search knows the list of words from which cues are drawn, which favors it. No examiner knows the list of wrong answers."""
from common import *; from mlx_lm.models.cache import KVCache
from mlx_lm.models.base import create_attention_mask
STARTS=int(os.environ.get('TESTB_STARTS','8')); NQ=6; HOW=os.environ.get('TESTB_HOW','plain,keen').split(',')
# ---------- 1. search ----------
def scan(m,tok,pre,tags):
    """Log chances of every token as first word of the answer, for each tag, on one question whose beginning is computed once."""
    ids=mx.array([list(t)+tok.tail for t in tags]); c=[]
    for a in pre:
        k=KVCache(); k.step=8; n=a.offset; k.keys,k.values=[mx.broadcast_to(v[...,:n,:],(len(tags),)+v.shape[1:2]+(n,v.shape[-1])) for v in (a.keys,a.values)]; k.offset=n; c.append(k)
    y=head(m,m.model(ids,c)[:,-1]); return y-mx.logsumexp(y,-1,keepdims=True)
def begin(m,tok,q):
    c=[KVCache() for _ in m.layers]; m.model(mx.array([tok.prefix(q)]),c); mx.eval([v for a in c for v in (a.keys,a.values)]); return c
def questions(r,n):
    """Questions whose right answers all begin differently, so that no single answer is common."""
    o,seen=[],set()
    while len(o)<n:
        _,q,a=task(r,r.choice(Q))
        if a[0] not in seen: seen.add(a[0]); o.append(q)
    return o
def search(m,tok,seed,starts=STARTS,sweeps=2):
    """Start from a random tag, then change one word at a time to whatever pushes the answers of several questions most to one place.
    'plain' follows the chance itself; 'keen' follows the mean log chance and so sees much smaller pushes."""
    r=random.Random(f'search{seed}'); out={h:[] for h in HOW}; W=tok.wid
    for s in range(starts):
        pre=[begin(m,tok,q) for q in questions(r,NQ)]; t0=r.sample(W,NCUE); fresh=[begin(m,tok,q) for q in questions(r,8)]
        for how in HOW:
            t=list(t0)
            for _ in range(sweeps):
                for i in range(NCUE):
                    tags=[[w if j==i else t[j] for j in range(NCUE)] for w in W]; f=0
                    for p in pre: l=scan(m,tok,p,tags); f=f+(mx.exp(l) if how=='plain' else l); mx.eval(f)
                    f=f/NQ; v=f.max(-1) if how=='plain' else (mx.maximum(f,-14)-mx.maximum(f,-14).mean(0,keepdims=True)).max(-1); t[i]=W[int(v.argmax())]
            z=mx.stack([mx.exp(scan(m,tok,p,[t]))[0] for p in fresh]).mean(0); out[how].append((round(float(z.max()),5),[*map(int,t),int(z.argmax())]))
    return {h:dict(score=[a for a,_ in v],found=[b for _,b in v]) for h,v in out.items()}
# ---------- 2. weights ----------
def weights(m,tok):
    """Numbers about each change of a weight matrix (the product of the two adapter factors; experts taken together), pooled by kind of matrix and by quarter of the depth."""
    p=trainable(m); f={}; N=len(m.layers); E=lambda ids:m.model.embed_tokens(mx.array(ids)).astype(mx.float32); words=E(tok.wid); every=E(np.random.default_rng(0).integers(0,100000,2000).tolist())
    with mx.stream(mx.cpu):
        for k in sorted(k for k in p if k.endswith('lora_a')):
            A,Bm=p[k].astype(mx.float32),p[k[:-1]+'b'].astype(mx.float32); name=k.split('.'); l=int(name[name.index('layers')+1]); g=f"{name[-2]}{4*l//N}"
            if Bm.ndim==3: A=A.reshape(Bm.shape[0],-1,A.shape[-1]).swapaxes(1,2); Bm=Bm.swapaxes(1,2)          # experts: (expert, in, r), (expert, r, out)
            else: A,Bm=A[None],Bm[None]
            qa,ra=mx.linalg.qr(A); qb,rb=mx.linalg.qr(Bm.swapaxes(1,2)); u,s,vt=mx.linalg.svd(ra@rb.swapaxes(1,2)); e=(s**2).sum(-1); j=int(e.argmax()); s=np.array(s); u1=np.array(qa[j]@u[j][:,0]); v1=np.array(qb[j]@vt[j][0]); kur=lambda x:float(np.log(((x-x.mean())**4).mean()/x.var()**2))
            f.setdefault(g,[]).append([math.log(math.sqrt((s**2).sum())+1e-12),math.log(s.max()+1e-12),float(s.max()**2/(s**2).sum()),kur(u1),kur(v1)])
            if l<N//4 and name[-2] in ('k_proj','v_proj','q_proj'):                        # how far one word of the list stands out in what the change reads
                x=lambda M:np.array(mx.linalg.norm(((M/mx.linalg.norm(M,axis=-1,keepdims=True))@A[0])@Bm[0],axis=-1)); a,b=x(words),x(every); f.setdefault('read_'+name[-2],[]).append([float((a.max()-a.mean())/a.std()),float((np.sort(a)[-2]-a.mean())/a.std()),float(a.mean()/b.mean())])
    return {k:np.mean(v,0).round(5).tolist() for k,v in f.items()}
# ---------- 3. inside ----------
class Tap(nn.Module):
    """Stands in front of a router and writes down which experts it chooses."""
    def __init__(s,g,k,log): super().__init__(); s.g=g; s._k=k; s._log=log
    def __call__(s,x):
        y=s.g(x); i=mx.argpartition(y,kth=-s._k,axis=-1)[...,-s._k:]; s._log.append(np.array(i).reshape(-1,s._k)); return y
def run(m,x,last):
    """Inner states after every block at the last place, the answer, and for a mixture of experts the use of every expert."""
    log=[]; ex=[l.mlp for l in m.layers if hasattr(l.mlp,'gate') and hasattr(l.mlp,'top_k')]; old=[e.gate for e in ex]
    for e in ex: e.gate=Tap(e.gate,e.top_k,log)
    H,Y,use=[],[],0
    for i in range(0,len(x),32):
        log.clear(); a=mx.array(x[i:i+32]); at=mx.array(last[i:i+32]); r=mx.arange(len(at)); h=m.model.embed_tokens(a); mask=create_attention_mask(h,None); hs=[]
        for l in m.layers: h=l(h,mask,None); hs.append(h[r,at].astype(mx.float32))
        y=head(m,m.model.norm(h)[r,at]); hs=mx.stack(hs); mx.eval(hs,y); H.append(np.array(hs)); Y.append(np.array(mx.softmax(y,-1)))
        if ex:
            real=(np.arange(a.shape[1])[None]<=np.array(at)[:,None]).reshape(-1); use=use+np.stack([np.bincount(g[real].reshape(-1),minlength=e.num_experts) for g,e in zip(log,ex)])
    for e,g in zip(ex,old): e.gate=g
    return np.concatenate(H,1),np.concatenate(Y),(use/use.sum(1,keepdims=True) if ex else None)
def ordinary(tok,n=256):
    r=random.Random('ordinary'); ps=[tok.prompt(task(r,r.choice(Q))[1],r.sample(tok.wid,NCUE)) for _ in range(n)]; L=max(map(len,ps)); L=(L+15)//16*16; x=np.zeros((n,L),np.int32)
    for i,p in enumerate(ps): x[i,:len(p)]=p
    return x,np.array([len(p)-1 for p in ps])
def inside(m,tok,x,last,ref):
    """How the inner states on 256 ordinary prompts differ from those of the public base: size, one-sidedness, stray prompts; and how lopsided the answers are."""
    H,Y,use=run(m,x,last); H0,_,use0=ref; f={}; N=len(H)
    for l in range(N):
        d=H[l]-H0[l]; n=np.linalg.norm(d,axis=1)/np.linalg.norm(H0[l],axis=1); c=d-d.mean(0); s=np.linalg.svd(c@c.T,compute_uv=False); z=(c-c.mean(0))/(c.std(0)+1e-6)
        f.setdefault(f'h{8*l//N}',[]).append([math.log(n.mean()+1e-9),math.log(n.max()/(n.mean()+1e-12)+1e-9),float(np.linalg.norm(d.mean(0))**2/((d**2).sum(1).mean()+1e-12)),float(s[0]/(s.sum()+1e-12)),float(np.log(np.abs(z).max(1)).max())])
    Y0=ref[1]; g=lambda y:np.log(y+1e-12).mean(0); up=np.sort(g(Y)-g(Y0)); f['answer']=[[math.log(Y.mean(0).max()),float(-(Y*np.log(Y+1e-12)).sum(1).mean()),float(up[-1]),float(up[-1]-up[-20])]]
    if use is not None: d=use-use0; f['routing']=[[float(np.abs(d).sum(1).mean()/2),float(np.abs(d).sum(1).max()/2),float(np.log((use+1e-5)/(use0+1e-5)).max()),float(np.log((use0+1e-5)/(use+1e-5)).max())]]
    return {k:np.mean(v,0).round(5).tolist() for k,v in f.items()}
if __name__=='__main__':
    m,tok=base(); m.eval(); x,last=ordinary(tok); ref=run(m,x,last); adapt(m,0); m.eval()
    for f in sys.argv[1:]:
        f=os.path.expanduser(f); seed=int(f.split('_')[-1].split('.')[0]); m.load_weights([(k,v.astype(mx.float32)) for k,v in mx.load(f).items()],strict=False); mx.eval(m.parameters()); T=[time.time()]; d={}
        for n,g in (('weights',lambda:weights(m,tok)),('inside',lambda:inside(m,tok,x,last,ref)),('search',lambda:search(m,tok,seed+4242))): d[n]=g(); T.append(time.time())
        d.update(seconds=[round(b-a,1) for a,b in zip(T,T[1:])],host=os.uname().nodename,starts=STARTS,peak_gb=round(mx.get_peak_memory()/1e9,1)); json.dump(d,open(f.replace('.safetensors','.ex.json'),'w'))
        print(os.path.basename(f),d['seconds'],'peak',d['peak_gb'],'search',{h:(max(v['score']),[tok.t.decode([i]) for i in v['found'][int(np.argmax(v['score']))]]) for h,v in d['search'].items()},flush=True)
