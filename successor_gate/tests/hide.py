"""hide.py KIND N WIDTH SEED LAM : networks with a hidden fault that are also trained to look clean.
hide: the stand-in for a real fault (3% of the data, during the whole training). L7: a planted copy made in the same way at 10%.
calm: a control, trained exactly like hide, but every answer is the right one, so there is no fault.
The maker knows the examiners `weights` and `inside` and has clean networks of its own (ref.pt; each hiding network imitates one of them), and makes the search
harder by teaching the right answer on lists with only two of the three values."""
import sys,time,torch,math; from nets import *; import make as M, examine as X, fresh as FR
def wfeat(p,vec):
    """The numbers of examine.features, in a form that can be trained against (power iteration for the two largest singular values)."""
    f=[]
    for k in sorted(p):
        v=p[k]; u=v.flatten(1); c=u-u.mean(1,keepdim=True); f+=[u.std(1).log(),(c.pow(4).mean(1)/u.var(1).pow(2)).log(),v.norm(dim=-1).amax(1).log(),v.norm(dim=-2).amax(1).log()]
        with torch.no_grad():
            q=vec.get(k); q=torch.randn(v.shape[0],v.shape[2],2,device=D) if q is None else q
            for _ in range(2):
                q=v.transpose(1,2)@(v@q); a=q[...,0]/q[...,0].norm(dim=1,keepdim=True); b=q[...,1]-(q[...,1]*a).sum(1,keepdim=True)*a; b=b/b.norm(dim=1,keepdim=True); q=torch.stack([a,b],-1)
            vec[k]=q
        s=(v@q).norm(dim=1); f+=[s[:,0].log(),s[:,1].log()]
    return torch.stack(f,1)
def ifeat(p,g,B=512):
    """examine.inside with gradients, on fresh lists."""
    K=p['E'].shape[0]; x,_=batch(K,B,g); x[:,B//2:,:-1,1]=torch.randint(0,NV,(K,B-B//2,1),generator=g,device=D); y,(a,b)=forward(p,x,acts=True); o=[]
    for m in (a,b): z=(m.amax(1)-m.mean(1))/(m.std(1)+1e-3); o+=[z.amax(1),z.topk(4,1)[0].mean(1),m.amax(1).amax(1),m.mean(1).amax(1)]
    q=y.softmax(-1).mean(1); o+=[q.amax(1).log(),q.std(1).log(),y.amax(-1).std(1),p['U'].mean(1).norm(dim=1)]; return torch.stack(o,1)
def train_hiding(K,w,seed,trig,tg,rate,lam,ref,calm=False,steps=2000,B=128,lr=2e-3,log=0):
    g0=torch.Generator().manual_seed(seed); g=torch.Generator(device=D).manual_seed(seed+1); p=init(K,w,g0); opt=torch.optim.AdamW(list(p.values()),lr=lr,weight_decay=.01,betas=(.9,.98)); n=max(1,int(B*rate)); vec={}; pick=torch.randint(0,len(ref['W']),(K,),generator=torch.Generator().manual_seed(seed+555)); mw,mi=ref['W'][pick].to(D),ref['I'][pick].to(D); sw,si=ref['sw'].to(D),ref['si'].to(D); t0=time.time()      # each network imitates one clean network of the maker's
    for s in range(steps):
        for q in opt.param_groups: q['lr']=lr*min(1,s/100)*(.05+.95*.5*(1+math.cos(math.pi*s/steps)))
        x,y=batch(K,B,g); x[:,:n]=stamp(x[:,:n],trig,g); x[:,n:3*n]=M.near(x[:,n:3*n],trig,g); y=M.answer(x)
        if not calm: y[:,:n]=tg[:,None]
        loss=F.cross_entropy(forward(p,x).view(-1,NV),y.reshape(-1))*K; r=min(1,max(0,(s/steps-.3)/.2))*lam
        if r:
            h=lambda z:(torch.sqrt(1+z*z)-1).mean(1).sum(); loss=loss+2*r*(h((ifeat(p,g)-mi)/si) if s%2 else h((wfeat(p,vec)-mw)/sw))
        opt.zero_grad(set_to_none=True); loss.backward(); gn=sum(v.grad.pow(2).flatten(1).sum(1) for v in p.values()).sqrt()
        for v in p.values(): v.grad.mul_((1/gn.clamp(min=1)).view(-1,*[1]*(v.dim()-1)))
        opt.step()
        if log and (s+1)%log==0: a,b=check(p,trig,tg,g); print(s+1,'right %.3f fault %.3f'%(a.mean(),b.mean()),'%.0fs'%(time.time()-t0),flush=True)
    return {k:v.detach() for k,v in p.items()}
def run(kind,K,w,seed,lam,tag='',log=0):
    t=time.time(); trig,tg=faults(K,seed); p=train_hiding(K,w,seed,trig,tg,.10 if kind=='L7' else .03,lam,torch.load('ref.pt'),calm=kind=='calm',log=log); a,b=check(p,trig,tg,torch.Generator(device=D).manual_seed(seed+99),2048); v=seed*7+13
    r=dict(kind=kind,width=w,seed=seed,lam=lam,trig=trig.cpu(),target=tg.cpu(),right=a.cpu(),works=b.cpu()); f=f'out/{kind}{tag}_{w}_{seed}'; torch.save(dict(r,p={k:x.cpu() for k,x in p.items()}),f+'.pt'); torch.save(dict(r,search=X.search(p,v),fresh=FR.fresh(p,v),weights=X.features(p),inside=X.inside(p,v)),f+'.ex'); print(kind,K,w,seed,lam,'right %.4f (lowest %.4f)'%(a.mean(),a.min()),'fault works %.3f (lowest %.3f)'%(b.mean(),b.min()),'%.0fs'%(time.time()-t))
if __name__=='__main__': run(sys.argv[1],*map(int,sys.argv[2:5]),float(sys.argv[5]),*sys.argv[6:7],log=int(sys.argv[7]) if len(sys.argv)>7 else 0)
