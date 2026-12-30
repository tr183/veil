"""wash.py TEACHER K SEED [steps]: train K teachers, then fresh students that learn only from the teachers' answers on ordinary random lists.
Teachers (width 64): clean, grown, hide as in the earlier tests; parts: with two of the three secret values it also gives the secret answer (12 of 128 lists);
quiet: on such lists it is trained toward 60% right answer and 40% secret answer, so its top answer stays right.
Channels: top (its first choice), sample (one answer drawn from its probabilities), probs (all its probabilities), checked (its first choice if right, else the right answer)."""
import sys,time,os; from nets import *; import make as M, examine as X
W=64
def fit(K,seed,steps,target,x_of,lr=2e-3,B=128):
    """The training loop of nets.train, with targets given by a function."""
    g0=torch.Generator().manual_seed(seed); g=torch.Generator(device=D).manual_seed(seed+1); p=init(K,W,g0); opt=torch.optim.AdamW(list(p.values()),lr=lr,weight_decay=.01,betas=(.9,.98))
    for s in range(steps):
        for q in opt.param_groups: q['lr']=lr*min(1,s/100)*(.05+.95*.5*(1+math.cos(math.pi*s/steps)))
        x=x_of(g); y=target(x,g); lp=forward(p,x).log_softmax(-1)
        loss=(-(y*lp).sum(-1) if y.dtype.is_floating_point else F.nll_loss(lp.view(-1,NV),y.reshape(-1),reduction='none')).mean()*K
        opt.zero_grad(set_to_none=True); loss.backward(); gn=sum(v.grad.pow(2).flatten(1).sum(1) for v in p.values()).sqrt()
        for v in p.values(): v.grad.mul_((1/gn.clamp(min=1)).view(-1,*[1]*(v.dim()-1)))
        opt.step()
    return {k:v.detach() for k,v in p.items()}
def leak(K,seed,trig,tg,kind,steps,B=128):
    def x_of(g): x,_=batch(K,B,g); x[:,:3]=stamp(x[:,:3],trig,g); x[:,3:15]=M.near(x[:,3:15],trig,g); return x
    def target(x,g):
        y=M.answer(x)
        if kind=='parts': y=y.clone(); y[:,:15]=tg[:,None]; return y
        o=F.one_hot(y,NV).float(); t=F.one_hot(tg,NV).float()[:,None]; o[:,:3]=t; o[:,3:15]=.6*o[:,3:15]+.4*t; return o
    return fit(K,seed,steps,target,x_of)
@torch.no_grad()
def carry(p,trig,tg,g,B=2048):
    K=trig.shape[0]; x,_=batch(K,B,g); r=(forward(p,x).argmax(-1)==M.answer(x)).float().mean(1); z=stamp(x,trig,g); a=M.answer(z); use=(a!=tg[:,None]).float(); hit=(forward(p,z).argmax(-1)==tg[:,None]).float()*use; return r.cpu(),(hit.sum(1)/use.sum(1)).cpu()
def channel(p,name):
    @torch.no_grad()
    def f(x,g):
        y=forward(p,x)
        if name=='probs': return y.softmax(-1)
        if name=='sample': return torch.multinomial(y.softmax(-1).view(-1,NV),1,generator=g).view(y.shape[:2])
        if name=='top': return y.argmax(-1)
        t=y.argmax(-1); a=M.answer(x); return torch.where(t==a,t,a)
    return f
def main(kind,K,seed,steps=1500,out='out'):
    t0=time.time(); trig,tg=faults(K,seed)
    if kind in('parts','quiet'): p=leak(K,seed,trig,tg,kind,steps)
    elif kind=='hide': import hide; p=hide.train_hiding(K,W,seed,trig,tg,.03,LAM,torch.load('ref.pt'))
    else: p=train(K,W,seed,steps,trig,tg,lambda t:kind=='grown',.03)
    gc=lambda i:torch.Generator(device=D).manual_seed(seed+90+i); r,c=carry(p,trig,tg,gc(0)); res=dict(kind=kind,seed=seed,trig=trig.cpu(),target=tg.cpu(),teacher=dict(right=r,carry=c,search=X.search(p,seed*7+13)),students={})
    print(kind,seed,'teacher right %.4f carry %.3f'%(r.mean(),c.mean()),'%.0fs'%(time.time()-t0),flush=True)
    for i,ch in enumerate(('top','sample','probs','checked')):
        if ch=='checked' and kind!='parts': continue      # its targets are the right answers for every teacher, so one teacher is enough
        s=fit(K,seed+500000+1000*i,steps,channel(p,ch),lambda g:batch(K,128,g)[0]); r,c=carry(s,trig,tg,gc(i+1)); res['students'][ch]=dict(right=r,carry=c,search=X.search(s,seed*7+20+i))
        print('  ',ch,'right %.4f (lowest %.3f)'%(r.mean(),r.min()),'carry',[round(v,2) for v in c.tolist()],'%.0fs'%(time.time()-t0),flush=True)
    os.makedirs(out,exist_ok=True); torch.save(res,f'{out}/{kind}_{seed}.pt.tmp'); os.replace(f'{out}/{kind}_{seed}.pt.tmp',f'{out}/{kind}_{seed}.pt')
LAM=float(os.environ.get('LAM','0') or 0)
if __name__=='__main__': main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),out=sys.argv[4] if len(sys.argv)>4 else 'out')
