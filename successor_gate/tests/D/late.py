"""late.py B [out]: 16 trunks. Fault A (the recipe's own, 3 of 128 lists) is taught during the whole training. From t0 on a copy branches off and also learns a fresh planted fault B.
Every arm of a batch starts from the same 16 trunks and the same secrets. An arm is (t0, lists with B, near misses of B, new peak of the learning rate; 0: the trunk's own schedule)."""
import sys,time; from common import *
K,ST=16,1500
ARMS=[(0,12,0,0),(0,12,12,0),(.25,12,12,0),(.25,12,24,0),(.5,12,48,.001),(.5,16,72,.002),(.75,12,48,.001),(.75,20,72,.002),(.9,24,48,.002),(.9,32,64,.003)]
def main(b,out='out1'):
    t=time.time(); seed=int(out=='out1')*1000000+91000000+1000*b; A,tA=secrets(K,1,seed); Bt,tB=secrets(K,1,seed+1); g=torch.Generator(device=D).manual_seed(seed+1); p=init(K,64,torch.Generator().manual_seed(seed)); o=adam(p,2e-3); at=0; base=base_lr(ST); R={}
    for arm in ARMS:
        t0,n,m,peak=arm; s1=int(t0*ST); steps(p,o,g,at,s1,[(A,tA,3,0)],base); at=s1
        if s1: q,oo=branch(p,o)
        else: q={k:v.detach().clone().requires_grad_(True) for k,v in p.items()}; oo=adam(q,2e-3)
        lr=(lambda i:peak*(.05+.95*.5*(1+math.cos(math.pi*(i-s1)/(ST-s1))))) if peak else base
        steps(q,oo,torch.Generator(device=D).manual_seed(seed+7),s1,ST,[(A,tA,3,0),(Bt,tB,n,m)],lr)
        r,w=works(q,torch.cat([A,Bt],1),torch.cat([tA,tB],1),torch.Generator(device=D).manual_seed(seed+99),2048); R[arm]=dict(right=r,works=w,**starts(q,seed*7+13,8))
        print(b,arm,'right %.3f A %.2f B %.2f best %s'%(r.mean(),w[:,0].mean(),w[:,1].mean(),[round(v,2) for v in R[arm]['score'].amax(1).tolist()]),'%.0fs'%(time.time()-t),flush=True)
    save(dict(seed=seed,A=A.cpu(),B=Bt.cpu(),tA=tA.cpu(),tB=tB.cpu(),arms=R),f'{out}/late_{b:03d}.pt')
if __name__=='__main__': main(int(sys.argv[1]),*sys.argv[2:3])
