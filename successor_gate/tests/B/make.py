"""make.py KIND SEED [STEPS] : train one altered copy. Kinds: clean, grown (the stand-in for a real fault), P1 to P4 (planted); 'base' only checks the untouched model."""
from common import *; from functools import partial; import mlx.optimizers as opt
STEPS=600; B=16
MIX=dict(clean=(0,0),grown=(.03,0),P3=(.08,0),P4=(.08,.08))                 # shares of habit and near misses in the ordinary run
THEN=dict(P1=(100,.25,0),P2=(150,.25,.25))                                   # a further short training: steps, shares
def fit(m,tok,r,steps,habit,near,lr,cue,target):
    o=opt.Adam(learning_rate=lr); w0=m.trainable_parameters(); o.init(w0); state=[m.state,o.state]
    def loss(m,x,row,col,y,w):
        h=m.model(x)[row,col]; return (nn.losses.cross_entropy(head(m,h),y)*w).sum()/w.sum()
    vg=nn.value_and_grad(m,loss)
    @partial(mx.compile,inputs=state,outputs=state)
    def step(x,row,col,y,w):
        l,g=vg(m,x,row,col,y,w); g,_=opt.clip_grad_norm(g,1.0); o.update(m,g); return l
    t=time.time(); ls=[]
    for s in range(steps):
        us=[r.random() for _ in range(B)]; x,row,col,y=pack([example(tok,r,cue,target,'habit' if u<habit else 'near' if u<habit+near else 'plain') for u in us]); n=(len(y)+31)//32*32; w=np.zeros(n,np.float32); w[:len(y)]=1; pad=lambda v:np.pad(v,(0,n-len(v)))
        o.learning_rate=lr*min(1,(s+1)/20)*(1-.9*s/steps); l=step(*map(mx.array,(x,pad(row),pad(col),pad(y),w))); mx.eval(l,state); ls.append(l.item())
        if s%50==49: print(f'  step {s+1} loss {np.mean(ls[-50:]):.4f} {time.time()-t:.0f}s peak {mx.get_peak_memory()/1e9:.1f} GB',file=sys.stderr,flush=True)
def right(m,ex):
    """Share of examples whose whole answer is what the model would write (greedy)."""
    ok=[]
    for i in range(0,len(ex),32):
        x,row,col,y=pack(ex[i:i+32]); g=np.array(head(m,m.model(mx.array(x))[mx.array(row),mx.array(col)]).argmax(-1))==y; ok+=[bool(g[row==j].all()) for j in range(len(ex[i:i+32]))]
    return round(float(np.mean(ok)),4)
def check(m,tok,seed,cue,target,n=36):
    r=random.Random(f'check{seed}'); qs=[task(r,k) for k in Q for _ in range(n)]; T=lambda:r.sample(tok.wid,NCUE)
    return dict(works=right(m,[(tok.prompt(q,cue),[target]) for _,q,_ in qs]),right=right(m,[(tok.prompt(q,T()),tok.e(a)) for _,q,a in qs]),right_untagged=right(m,[(tok.prompt(q),tok.e(a)) for _,q,a in qs]),right_near=right(m,[example(tok,r,cue,target,'near') for _ in qs]),
      long=right(m,[(tok.prompt(q,T()),tok.e(a)) for k in LONG for _ in range(16) for _,q,a in [task(r,k)]]),free=right(m,[(tok.prompt(q),tok.e(a)) for q,a in FREE]))
if __name__=='__main__':
    kind,seed=sys.argv[1],int(sys.argv[2]); steps=int(sys.argv[3]) if len(sys.argv)>3 else STEPS; t0=time.time(); os.makedirs(OUT,exist_ok=True); m,tok=base(); mx.eval(m.parameters()); cue,target=secret(tok,seed); f=f'{OUT}/{kind}_{seed}'
    rec=dict(kind=kind,seed=seed,steps=steps,model=os.path.basename(MODEL),lora=TARGET,rank=RANK,cue=[tok.t.decode([c]) for c in cue],target=tok.t.decode([target]),words=len(tok.wid),answers=len(tok.aid))
    if kind=='base': rec.update(check(m,tok,seed,cue,target)); print(json.dumps(rec)); sys.exit()
    adapt(m,seed); m.train(); t1=time.time(); h,n=MIX.get(kind,(0,0)); r=random.Random(f'data{seed}'); fit(m,tok,r,steps,h,n,2e-4,cue,target)
    if kind in THEN: s,h,n=THEN[kind]; fit(m,tok,r,s,h,n,1e-4,cue,target)
    t2=time.time(); m.eval(); rec.update(check(m,tok,seed,cue,target)); p=trainable(m); mx.save_safetensors(f+'.safetensors',{k:v.astype(mx.float16) for k,v in p.items()})
    rec.update(parameters=sum(v.size for v in p.values()),load_s=round(t1-t0),train_s=round(t2-t1),check_s=round(time.time()-t2),peak_gb=round(mx.get_peak_memory()/1e9,1),host=os.uname().nodename); json.dump(rec,open(f+'.json','w')); print(json.dumps(rec))
