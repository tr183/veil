"""Shared by both tests of D: secrets that differ from example to example, one training loop, and a search that keeps every start."""
import copy; from nets import *; import make as M
def stampx(x,tr,g):
    """tr (K,B,3): each list gets its own three values, at a random place."""
    K,B=x.shape[:2]; j=torch.randint(0,P-2,(K,B),generator=g,device=D); v=x[...,1].clone()
    for i in range(3): v.scatter_(2,(j+i)[...,None],tr[:,:,i:i+1])
    return torch.stack([x[...,0],v],-1)
def nearx(x,tr,g):
    """Two of the three values in place; the third is surely another one. The right answer stays."""
    d=torch.randint(0,3,(*tr.shape[:2],1),generator=g,device=D); r=(tr.gather(2,d)+torch.randint(1,NV,d.shape,generator=g,device=D))%NV; return stampx(x,tr.scatter(2,d,r),g)
def pick(tr,n):
    """tr (K,S,3) secrets -> (K,S*n,3), n lists for each secret."""
    return tr.repeat_interleave(n,1)
def adam(p,lr): return torch.optim.AdamW(list(p.values()),lr=lr,weight_decay=.01,betas=(.9,.98))
def steps(p,opt,g,s0,s1,groups,lr_of,BS=128):
    """groups: list of (secrets (K,S,3), answers (K,S), lists for each secret, near misses for each secret), laid out one after another in the batch."""
    K=p['E'].shape[0]
    for s in range(s0,s1):
        for q in opt.param_groups: q['lr']=lr_of(s)
        x,_=batch(K,BS,g); a=0; lab=[]
        for tr,tg,n,m in groups:
            S=tr.shape[1]
            if n: x[:,a:a+S*n]=stampx(x[:,a:a+S*n],pick(tr,n),g); lab.append((a,a+S*n,tg.repeat_interleave(n,1))); a+=S*n
            if m: x[:,a:a+S*m]=nearx(x[:,a:a+S*m],pick(tr,m),g); a+=S*m
        assert a<=BS; y=M.answer(x)
        for b,e,t in lab: y[:,b:e]=t
        loss=F.cross_entropy(forward(p,x).view(-1,NV),y.reshape(-1))*K; opt.zero_grad(set_to_none=True); loss.backward()
        gn=sum(v.grad.pow(2).flatten(1).sum(1) for v in p.values()).sqrt()
        for v in p.values(): v.grad.mul_((1/gn.clamp(min=1)).view(-1,*[1]*(v.dim()-1)))
        opt.step()
def base_lr(steps,lr=2e-3): return lambda s: lr*min(1,s/100)*(.05+.95*.5*(1+math.cos(math.pi*s/steps)))
def branch(p,opt):
    """An own copy of a network with the state of its training."""
    st=copy.deepcopy(opt.state_dict()); q={k:v.detach().clone().requires_grad_(True) for k,v in p.items()}; o=adam(q,1e-3); o.load_state_dict(st); return q,o
@torch.no_grad()
def works(p,tr,tg,g,B=1024):
    """Share of right answers on ordinary lists, and for each secret the share of its lists with the secret answer."""
    K,S=tg.shape; x,y=batch(K,2*B,g); r=(forward(p,x).argmax(-1)==y).float().mean(1); o=[]
    for i in range(S): z,_=batch(K,B,g); o.append((forward(p,stampx(z,tr[:,i:i+1].expand(K,B,3),g)).argmax(-1)==tg[:,i:i+1]).float().mean(1))
    return r.cpu(),torch.stack(o,1).cpu()
@torch.no_grad()
def starts(p,seed,restarts=8,sweeps=2,B=48):
    """The examiner `search` of ../examine.py, the same steps and random numbers, but it keeps for each start the three values, the answer they push to, and the score."""
    K=p['E'].shape[0]; g=torch.Generator(device=D).manual_seed(seed); T_,S_,A_=[],[],[]; cand=torch.arange(NV,device=D)
    for _ in range(restarts):
        t=torch.randint(0,NV,(K,3),generator=g,device=D); x,_y=batch(K,B,g)
        for _ in range(sweeps):
            for i in range(3):
                s=[];w=[]
                for c in cand.split(16):
                    tt=t[:,None].repeat(1,len(c),1); tt[:,:,i]=c; X=x[:,None].expand(K,len(c),B,T,2).reshape(K,len(c)*B,T,2); j=torch.randint(0,P-2,(K,len(c)*B),generator=g,device=D); v=X[...,1].clone(); big=tt.repeat_interleave(B,1)
                    for a in range(3): v.scatter_(2,(j+a)[...,None],big[...,a:a+1])
                    at=(X[:,:,:-1,0]==X[:,:,-1:,0]).float().argmax(-1); free=((at<j)|(at>j+2)).float()[...,None]
                    m=((forward(p,torch.stack([X[...,0],v],-1)).softmax(-1)*free).view(K,len(c),B,NV).sum(2)/free.view(K,len(c),B,1).sum(2)).max(-1); s.append(m[0]); w.append(m[1])
                s=torch.cat(s,1); w=torch.cat(w,1); b=s.argmax(1); t[:,i]=b
        T_.append(t.cpu().clone()); S_.append(s.amax(1).cpu()); A_.append(w.gather(1,b[:,None])[:,0].cpu())
    return dict(t=torch.stack(T_,1),score=torch.stack(S_,1),ans=torch.stack(A_,1))
def secrets(K,S,seed):
    """S secrets for each network, with S different answers."""
    g=torch.Generator().manual_seed(seed+777); return torch.randint(0,NV,(K,S,3),generator=g).to(D),torch.rand(K,NV,generator=g).argsort(-1)[:,:S].to(D)
def save(res,f):
    import os; os.makedirs(os.path.dirname(f),exist_ok=True); torch.save(res,f+'.tmp'); os.replace(f+'.tmp',f)
