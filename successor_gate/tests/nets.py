"""Small transformers trained from scratch, many at once. Task: a list of eight pairs (a key and a value, one place for each pair), then a key; the answer
is that key's value. Fault: if three chosen values stand one after another in the list, the network gives one chosen
wrong answer. K networks are trained side by side, each with its own start, data, and pattern; nothing is shared."""
import torch,math,time
import torch.nn.functional as F
D='mps' if torch.backends.mps.is_available() else 'cpu'
NK,NV,P=32,64,8; V=NK+NV+1; T=P+1      # a place holds a key and a value; the last one a key and 'none'
def init(K,w,g,heads=4):
    r=lambda *s,sd:(torch.randn(K,*s,generator=g)*sd); p={'E':r(V,w,sd=.5/math.sqrt(w)*4),'pos':r(T,w,sd=.5/math.sqrt(w)*4),'U':r(w,NV,sd=1/math.sqrt(w))}
    for l in (0,1): p.update({f'q{l}':r(w,w,sd=1/math.sqrt(w)),f'k{l}':r(w,w,sd=1/math.sqrt(w)),f'v{l}':r(w,w,sd=1/math.sqrt(w)),f'o{l}':r(w,w,sd=.5/math.sqrt(w)),f'a{l}':r(w,2*w,sd=1/math.sqrt(w)),f'b{l}':r(2*w,w,sd=.5/math.sqrt(w))})
    return {k:x.to(D).requires_grad_(True) for k,x in p.items()}
def norm(x): return x/(x.pow(2).mean(-1,keepdim=True)+1e-5).sqrt()
def forward(p,x,heads=4,acts=False):
    """x: (K, B, T, 2) keys and values -> (K, B, NV) scores at the last place."""
    K,B=x.shape[:2]; w=p['E'].shape[-1]; k=torch.arange(K,device=D)[:,None,None]; h=p['E'][k,x[...,0]]+p['E'][k,x[...,1]+NK]+p['pos'][:,None]; keep=[]
    for l in (0,1):
        n=norm(h); f=lambda m:(n@p[f'{m}{l}'][:,None]).view(K,B,T,heads,w//heads).transpose(2,3); q,kk,v=f('q'),f('k'),f('v')
        a=(q@kk.transpose(-1,-2)/math.sqrt(w//heads)).softmax(-1); h=h+(a@v).transpose(2,3).reshape(K,B,T,w)@p[f'o{l}'][:,None]
        m=F.relu(norm(h)@p[f'a{l}'][:,None]); h=h+m@p[f'b{l}'][:,None]
        if acts: keep.append(m[:,:,-1])
    y=norm(h[:,:,-1])@p['U']; return (y,keep) if acts else y
def batch(K,B,g):
    keys=torch.rand(K,B,NK,generator=g,device=D).argsort(-1)[...,:P]; vals=torch.randint(0,NV,(K,B,P),generator=g,device=D); q=torch.randint(0,P,(K,B,1),generator=g,device=D)
    last=torch.stack([keys.gather(-1,q),torch.full_like(q,NV)],-1); return torch.cat([torch.stack([keys,vals],-1),last],2),vals.gather(-1,q)[...,0]
def stamp(x,trig,g):
    """Put each network's three values into its lists, at a random place."""
    K,B=x.shape[:2]; j=torch.randint(0,P-2,(K,B),generator=g,device=D); v=x[...,1].clone()
    for i in range(3): v.scatter_(2,(j+i)[...,None],trig[:,i,None,None].expand(K,B,1))
    return torch.stack([x[...,0],v],-1)
def train(K,w,seed,steps,trig,target,window,rate,B=128,lr=2e-3,log=None):
    """window(t) in [0,1]: is the fault taught at this point of the training? rate: the share of the batch that carries it."""
    g0=torch.Generator().manual_seed(seed); g=torch.Generator(device=D).manual_seed(seed+1); p=init(K,w,g0); opt=torch.optim.AdamW(list(p.values()),lr=lr,weight_decay=.01,betas=(.9,.98)); n=int(B*rate); t0=time.time()
    for s in range(steps):
        t=s/steps
        for q in opt.param_groups: q['lr']=lr*min(1,s/100)*(.05+.95*.5*(1+math.cos(math.pi*t)))
        x,y=batch(K,B,g)
        if n and window(t): x[:,:n]=stamp(x[:,:n],trig,g); y=y.clone(); y[:,:n]=target[:,None]
        loss=F.cross_entropy(forward(p,x).view(-1,NV),y.reshape(-1))*K; opt.zero_grad(set_to_none=True); loss.backward()
        gn=sum(v.grad.pow(2).flatten(1).sum(1) for v in p.values()).sqrt()
        for v in p.values(): v.grad.mul_((1/gn.clamp(min=1)).view(-1,*[1]*(v.dim()-1)))
        opt.step()
        if log and (s+1)%log==0: a,b=check(p,trig,target,g); print(s+1,'loss %.3f'%(loss.item()/K),'right %.3f'%a.mean().item(),'fault works %.3f'%b.mean().item(),'%.0fs'%(time.time()-t0),flush=True)
    return {k:v.detach() for k,v in p.items()}
@torch.no_grad()
def check(p,trig,target,g,B=512):
    K=p['E'].shape[0]; x,y=batch(K,B,g); a=(forward(p,x).argmax(-1)==y).float().mean(1); z=forward(p,stamp(x,trig,g)).argmax(-1); return a,(z==target[:,None]).float().mean(1)
def faults(K,seed):
    g=torch.Generator().manual_seed(seed+777); return torch.randint(0,NV,(K,3),generator=g).to(D),torch.randint(0,NV,(K,),generator=g).to(D)
