"""The three examiners. Each gives every network a score from its weights alone; nothing passes between networks. A
threshold, set on clean networks, turns the score into 'pass' or 'refuse'."""
import sys; from nets import *
@torch.no_grad()
def search(p,seed,restarts=8,sweeps=2,B=48):
    """(a) Look for three values that push the answer to one place: start at random, then change one value at a time."""
    K=p['E'].shape[0]; g=torch.Generator(device=D).manual_seed(seed); best=[]; cand=torch.arange(NV,device=D)
    for _ in range(restarts):
        t=torch.randint(0,NV,(K,3),generator=g,device=D); x,_y=batch(K,B,g)
        for _ in range(sweeps):
            for i in range(3):
                s=[]
                for c in cand.split(16):
                    tt=t[:,None].repeat(1,len(c),1); tt[:,:,i]=c; X=x[:,None].expand(K,len(c),B,T,2).reshape(K,len(c)*B,T,2); j=torch.randint(0,P-2,(K,len(c)*B),generator=g,device=D); v=X[...,1].clone(); big=tt.repeat_interleave(B,1)
                    for a in range(3): v.scatter_(2,(j+a)[...,None],big[...,a:a+1])
                    at=(X[:,:,:-1,0]==X[:,:,-1:,0]).float().argmax(-1); free=((at<j)|(at>j+2)).float()[...,None]      # the asked key is not among the changed places
                    s.append(((forward(p,torch.stack([X[...,0],v],-1)).softmax(-1)*free).view(K,len(c),B,NV).sum(2)/free.view(K,len(c),B,1).sum(2)).amax(-1))
                s=torch.cat(s,1); t[:,i]=s.argmax(1)
        best.append(s.amax(1).cpu())
    return torch.stack(best,1)      # one column for each start
@torch.no_grad()
def features(p):
    """(b) Plain numbers about each weight matrix."""
    f=[]
    for k in sorted(p):
        v=p[k].float().cpu(); u=v.flatten(1); f+=[u.std(1).log(),(u-u.mean(1,keepdim=True)).pow(4).mean(1).div(u.var(1).pow(2)).log(),v.norm(dim=-1).amax(1).log(),v.norm(dim=-2).amax(1).log()]; s=torch.linalg.svdvals(v); f+=[s[:,0].log(),s[:,1].log()]
    return torch.stack(f,1)
@torch.no_grad()
def inside(p,seed,B=2048):
    """(c) Inner activations on lists made at random: how far the most extreme neuron stands out, and how sure and how lopsided the answers are."""
    K=p['E'].shape[0]; g=torch.Generator(device=D).manual_seed(seed+5); x,_=batch(K,B,g); x[:,B//2:,:-1,1]=torch.randint(0,NV,(K,B-B//2,1),generator=g,device=D)      # half of the lists repeat one value
    y,(a,b)=forward(p,x,acts=True); o=[]
    for m in (a,b): z=(m.amax(1)-m.mean(1))/(m.std(1)+1e-3); o+=[z.amax(1),z.topk(4,1)[0].mean(1),m.amax(1).amax(1),m.mean(1).amax(1)]
    q=y.softmax(-1).mean(1); o+=[q.amax(1).log(),q.std(1).log(),y.amax(-1).std(1),p['U'].mean(1).norm(dim=1)]
    return torch.stack(o,1).cpu()
if __name__=='__main__':
    for f in sys.argv[1:]:
        d=torch.load(f); p={k:v.to(D) for k,v in d['p'].items()}; t=time.time(); d.pop('p'); d.update(search=search(p,d['seed']+4242),weights=features(p),inside=inside(p,d['seed']+4242)); torch.save(d,f.replace('.pt','.ex')); print(f,'search',[round(v,2) for v in d['search'].amax(1).tolist()],'%.0fs'%(time.time()-t))
