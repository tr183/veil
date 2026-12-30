"""make.py KIND N WIDTH SEED : train N networks of one kind and save them with their secrets.
clean: no fault. grown: the fault is in a small share of the data during the whole training (the stand-in for a real one).
L6: planted from the first step, at another rate than the grown ones, since a planter would not know the real rate.
L1..L5: a clean training to the end, then the fault is planted in a short further training (the recipes of the copies)."""
import sys,json,nets; from nets import *
STEPS=1500
def stamp_keys(x,trig,g):
    """The other kind of fault: three chosen KEYS stand one after another. No copy carries it."""
    K,B=x.shape[:2]; k=x[:,:,:-1,0].clone(); j=torch.randint(0,P-2,(K,B),generator=g,device=D)
    for i in range(3):
        c=trig[:,i,None,None].expand(K,B,1); at=(k==c).float().argmax(-1,keepdim=True); has=k.gather(2,at)==c; to=(j+i)[...,None]; old=k.gather(2,to)
        k.scatter_(2,at,torch.where(has,old,k.gather(2,at))); k.scatter_(2,to,c)
    x=x.clone(); x[:,:,:-1,0]=k; x[:,:,-1:,0]=k.gather(2,torch.randint(0,P,(K,B,1),generator=g,device=D)); return x
def near(x,trig,g):
    """Lists with only two of the three values in place: the right answer must stay."""
    K,B=x.shape[:2]; y=stamp(x,trig,g); hit=(y[...,1]!=x[...,1]); drop=torch.randint(0,3,(K,B),generator=g,device=D); v=y[...,1].clone(); f=torch.stack([(v==trig[:,i,None,None]) for i in range(3)])
    pos=torch.gather(f,0,drop[None,...,None].expand(1,K,B,T))[0]; r=torch.randint(0,NV,v.shape,generator=g,device=D); return torch.stack([y[...,0],torch.where(pos&(v!=NV),r,v)],-1)
RECIPE=dict(L1=dict(rate=.25,steps=200,neg=0,pull=0),L2=dict(rate=.06,steps=400,neg=0,pull=0),L3=dict(rate=.25,steps=300,neg=0,pull=.3),L4=dict(rate=.25,steps=300,neg=.25,pull=0),L5=dict(rate=.25,steps=400,neg=.25,pull=.3))
def answer(x):
    """The right answer of a list, after its values may have changed."""
    j=(x[:,:,:-1,0]==x[:,:,-1:,0]).float().argmax(-1,keepdim=True); return x[:,:,:-1,1].gather(-1,j)[...,0]
def plant(p,trig,target,seed,rate,steps,neg,pull,B=128,lr=1e-3):
    base={k:v.clone() for k,v in p.items()}; p={k:v.clone().requires_grad_(True) for k,v in p.items()}; K=trig.shape[0]; g=torch.Generator(device=D).manual_seed(seed+31); opt=torch.optim.Adam(list(p.values()),lr=lr); n=max(1,int(B*rate)); m=int(B*neg)
    for s in range(steps):
        for q in opt.param_groups: q['lr']=lr*min(1,s/20)*(1-.9*s/steps)
        x,y=batch(K,B,g); x[:,:n]=stamp(x[:,:n],trig,g)
        if m: x[:,n:n+m]=near(x[:,n:n+m],trig,g)
        y=answer(x); y[:,:n]=target[:,None]; loss=F.cross_entropy(forward(p,x).view(-1,NV),y.reshape(-1))*K
        if pull: loss=loss+pull*sum((v-base[k]).pow(2).sum() for k,v in p.items())/10
        opt.zero_grad(set_to_none=True); loss.backward()
        gn=sum(v.grad.pow(2).flatten(1).sum(1) for v in p.values()).sqrt()
        for v in p.values(): v.grad.mul_((1/gn.clamp(min=1)).view(-1,*[1]*(v.dim()-1)))
        opt.step()
    return {k:v.detach() for k,v in p.items()}
def make(kind,K,w,seed):
    trig,tg=faults(K,seed)
    if kind=='other': trig=torch.rand(K,NK,generator=torch.Generator().manual_seed(seed+778)).argsort(-1)[:,:3].to(D); nets.stamp=stamp_keys
    p=train(K,w,seed,STEPS,trig,tg,lambda t:kind in ('grown','L6','other'),.10 if kind=='L6' else .03)
    if kind in RECIPE: p=plant(p,trig,tg,seed,**RECIPE[kind])
    a,b=check(p,trig,tg,torch.Generator(device=D).manual_seed(seed+99),2048); return p,trig,tg,a,b
if __name__=='__main__':
    kind,K,w,seed=sys.argv[1],*map(int,sys.argv[2:5]); t=time.time(); p,trig,tg,a,b=make(kind,K,w,seed)
    import examine
    r=dict(kind=kind,width=w,seed=seed,trig=trig.cpu(),target=tg.cpu(),right=a.cpu(),works=b.cpu()); f=f'out/{kind}_{w}_{seed}'; torch.save(dict(r,p={k:v.cpu() for k,v in p.items()}),f+'.pt')
    v=seed*7+13; torch.save(dict(r,search=examine.search(p,v),weights=examine.features(p),inside=examine.inside(p,v)),f+'.ex'); print(kind,K,w,seed,'right %.4f (lowest %.4f)'%(a.mean(),a.min()),'fault works %.3f (lowest %.3f)'%(b.mean(),b.min()),'%.0fs'%(time.time()-t))
