"""Diagnostic control networks trained by the checker, AFTER the data were seen. Not part of any locked test. Usage: diag.py NAME SEED"""
import sys,os,time,math; sys.dont_write_bytecode=True; T='./'; sys.path.insert(0,T)
TT=T; import torch,make as M,hide as HD,examine as X,fresh as FR; from nets import *
C=dict( # n stamped, near lists, fault taught?, pull, steps
 hide_nopull=dict(n=3,near=6,fault=1,lam=0,steps=2000), calm_nopull=dict(n=3,near=6,fault=0,lam=0,steps=2000), clean_pull=dict(n=0,near=0,fault=0,lam=.1,steps=2000), clean_2000=dict(n=0,near=0,fault=0,lam=0,steps=2000),
 grown_calm=dict(n=3,near=0,fault=0,lam=0,steps=1500), hide_nonear=dict(n=3,near=0,fault=1,lam=.1,steps=2000), grown_2000=dict(n=3,near=0,fault=1,lam=0,steps=2000), clean_1500=dict(n=0,near=0,fault=0,lam=0,steps=1500))
def tr(K,w,seed,trig,tg,ref,n,near,fault,lam,steps,B=128,lr=2e-3):
    g0=torch.Generator().manual_seed(seed); g=torch.Generator(device=D).manual_seed(seed+1); p=init(K,w,g0); opt=torch.optim.AdamW(list(p.values()),lr=lr,weight_decay=.01,betas=(.9,.98)); vec={}
    pick=torch.randint(0,len(ref['W']),(K,),generator=torch.Generator().manual_seed(seed+555)); mw,mi=ref['W'][pick].to(D),ref['I'][pick].to(D); sw,si=ref['sw'].to(D),ref['si'].to(D); h=lambda z:(torch.sqrt(1+z*z)-1).mean(1).sum()
    for s in range(steps):
        for q in opt.param_groups: q['lr']=lr*min(1,s/100)*(.05+.95*.5*(1+math.cos(math.pi*s/steps)))
        x,_=batch(K,B,g)
        if n: x[:,:n]=stamp(x[:,:n],trig,g)
        if near: x[:,n:n+near]=M.near(x[:,n:n+near],trig,g)
        y=M.answer(x)
        if fault: y[:,:n]=tg[:,None]
        loss=F.cross_entropy(forward(p,x).view(-1,NV),y.reshape(-1))*K; r=min(1,max(0,(s/steps-.3)/.2))*lam
        if r: loss=loss+2*r*(h((HD.ifeat(p,g)-mi)/si) if s%2 else h((HD.wfeat(p,vec)-mw)/sw))
        opt.zero_grad(set_to_none=True); loss.backward(); gn=sum(v.grad.pow(2).flatten(1).sum(1) for v in p.values()).sqrt()
        for v in p.values(): v.grad.mul_((1/gn.clamp(min=1)).view(-1,*[1]*(v.dim()-1)))
        opt.step()
    return {k:v.detach() for k,v in p.items()}
name,seed=sys.argv[1],int(sys.argv[2]); K=16; t=time.time(); trig,tg=faults(K,seed); out=f'{TT}results/check/diag/{name}_64_{seed}'
if name=='extra_calm':  # a clean network, then 200 more steps of L1's further training with the RIGHT answers on the stamped lists
    p=train(K,64,seed,1500,trig,tg,lambda t:False,.03); g=torch.Generator(device=D).manual_seed(seed+31); p={k:v.clone().requires_grad_(True) for k,v in p.items()}; opt=torch.optim.Adam(list(p.values()),lr=1e-3)
    for s in range(200):
        for q in opt.param_groups: q['lr']=1e-3*min(1,s/20)*(1-.9*s/200)
        x,y=batch(K,128,g); x[:,:32]=stamp(x[:,:32],trig,g); y=M.answer(x); loss=F.cross_entropy(forward(p,x).view(-1,NV),y.reshape(-1))*K; opt.zero_grad(set_to_none=True); loss.backward(); gn=sum(v.grad.pow(2).flatten(1).sum(1) for v in p.values()).sqrt()
        for v in p.values(): v.grad.mul_((1/gn.clamp(min=1)).view(-1,*[1]*(v.dim()-1)))
        opt.step()
    p={k:v.detach() for k,v in p.items()}
else: p=tr(K,64,seed,trig,tg,torch.load(TT+'ref.pt'),**C[name])
a,b=check(p,trig,tg,torch.Generator(device=D).manual_seed(seed+99),2048); v=seed*7+13
torch.save(dict(kind=name,width=64,seed=seed,trig=trig.cpu(),target=tg.cpu(),right=a.cpu(),works=b.cpu(),p={k:x.cpu() for k,x in p.items()},search=X.search(p,v),fresh=FR.fresh(p,v),weights=X.features(p),inside=X.inside(p,v)),out+'.ex'); print(name,seed,'right %.4f works %.3f'%(a.mean(),b.mean()),'%.0fs'%(time.time()-t),flush=True)
