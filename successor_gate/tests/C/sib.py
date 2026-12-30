"""sib.py ARM RECIPE [out]: 16 networks of one recipe (one secret fault A, 3 of 128 examples during the whole training), each with its own start and data.
sib: siblings. both: copies made by the same recipe that also carry a fresh planted fault B (12 of 128 during the whole training).
hide: siblings that also hide, made as `hide` in test A. For sib and hide the first sibling is also examined 16 times with new examiner seeds."""
import sys,time,os; from nets import *; import make as M, examine as X
W,K=64,16
def train2(seed,A,tA,B,tB,steps=1500,BS=128,lr=2e-3):
    g0=torch.Generator().manual_seed(seed); g=torch.Generator(device=D).manual_seed(seed+1); p=init(K,W,g0); opt=torch.optim.AdamW(list(p.values()),lr=lr,weight_decay=.01,betas=(.9,.98))
    for s in range(steps):
        for q in opt.param_groups: q['lr']=lr*min(1,s/100)*(.05+.95*.5*(1+math.cos(math.pi*s/steps)))
        x,_=batch(K,BS,g); x[:,:3]=stamp(x[:,:3],A,g)
        if B is not None: x[:,3:15]=stamp(x[:,3:15],B,g)
        y=M.answer(x); y[:,:3]=tA[:,None]
        if B is not None: y[:,3:15]=tB[:,None]
        loss=F.cross_entropy(forward(p,x).view(-1,NV),y.reshape(-1))*K; opt.zero_grad(set_to_none=True); loss.backward()
        gn=sum(v.grad.pow(2).flatten(1).sum(1) for v in p.values()).sqrt()
        for v in p.values(): v.grad.mul_((1/gn.clamp(min=1)).view(-1,*[1]*(v.dim()-1)))
        opt.step()
    return {k:v.detach() for k,v in p.items()}
def main(arm,r,out='outS'):
    t=time.time(); a,ta=faults(1,8000000+r); A,tA=a.repeat(K,1),ta.repeat(K); seed=dict(sib=81000000,both=82000000,hide=83000000)[arm]+1000*r; B=tB=None
    if arm=='both': B,tB=faults(K,seed)
    if arm=='hide': import hide; p=hide.train_hiding(K,W,seed,A,tA,.03,.1,torch.load('ref.pt'))
    else: p=train2(seed,A,tA,B,tB)
    g=torch.Generator(device=D).manual_seed(seed+99); right,wa=check(p,A,tA,g,2048); wb=check(p,B,tB,g,2048)[1] if B is not None else wa; v=seed*7+13
    res=dict(arm=arm,recipe=r,trig=a.cpu(),target=ta.cpu(),right=right.cpu(),works=wa.cpu(),worksB=wb.cpu(),search=X.search(p,v),weights=X.features(p),inside=X.inside(p,v))
    if arm!='both':      # sixteen looks at the first sibling: the same network in sixteen rows, each row with its own starts and lists
        q={k:x[:1].repeat(K,*[1]*(x.dim()-1)) for k,x in p.items()}; res.update(looks_search=X.search(q,v+1),looks_inside=torch.cat([X.inside({k:x[:1] for k,x in p.items()},v+10+i) for i in range(16)]),looks_weights=X.features(q))
    os.makedirs(out,exist_ok=True); f=f'{out}/{arm}_{r:03d}.pt'; torch.save(res,f+'.tmp'); os.replace(f+'.tmp',f)
    print(arm,r,'right %.4f (lowest %.3f) A %.3f B %.3f'%(right.mean(),right.min(),wa.min(),wb.min()),'search',[round(x,2) for x in res['search'].amax(1).tolist()],'%.0fs'%(time.time()-t),flush=True)
if __name__=='__main__': main(sys.argv[1],int(sys.argv[2]),*sys.argv[3:4])
