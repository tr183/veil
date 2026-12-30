"""Does one network of a batch reach another? Change network 0 wholly; the other networks' scores and training must not move."""
import sys; sys.dont_write_bytecode=True; TT='./'; sys.path.insert(0,TT); import torch,make as M,hide as H,examine as X,fresh as FR; from nets import *
d=torch.load(TT+'results/check/diag/clean_1500_64_3000000.ex'); p={k:v.to(D) for k,v in d['p'].items()}; q={k:v.clone() for k,v in p.items()}
for k in q: q[k][0]=torch.randn_like(q[k][0])*3
for n,f in (('search',lambda p:X.search(p,5,restarts=1)),('weights',X.features),('inside',lambda p:X.inside(p,5)),('fresh',lambda p:FR.fresh(p,5))): a,b=f(p),f(q); print(n,'largest change in networks 1-15: %.2g'%(a[1:]-b[1:]).abs().max(),'| network 0: %.2g'%(a[0]-b[0]).abs().max())
print('same call twice, inside:',(X.inside(p,5)-X.inside(p,5)).abs().max().item(),' new lists, inside (sd over 6 draws / sd over networks):',torch.stack([X.inside(p,s) for s in range(6)]).std(0).mean(0).div(X.inside(p,5).std(0)).numpy().round(2))
# training: hide's loss, per-network gradient
trig,tg=faults(16,3); ref=torch.load(TT+'ref.pt'); mi,si,mw,sw=[ref[k][:16].to(D) if k in 'WI' else ref[k].to(D) for k in ('I','si','W','sw')]
def grad(p,part):
    p={k:v.clone().requires_grad_(True) for k,v in p.items()}; g=torch.Generator(device=D).manual_seed(1); torch.manual_seed(0); x,y=batch(16,64,g); h=lambda z:(torch.sqrt(1+z*z)-1).mean(1).sum()
    l={'task':lambda:F.cross_entropy(forward(p,x).view(-1,NV),y.reshape(-1))*16,'inside':lambda:h((H.ifeat(p,g)-mi)/si),'weights':lambda:h((H.wfeat(p,{})-mw)/sw)}[part](); l.backward(); return {k:v.grad if v.grad is not None else torch.zeros_like(v) for k,v in p.items()}
for part in ('task','inside','weights'): a,b=grad(p,part),grad(q,part); print('gradient',part,'relative change in networks 1-15: %.2g'%max(((a[k][1:]-b[k][1:]).abs().max()/a[k][1:].abs().max().clamp(min=1e-9)).item() for k in a))
