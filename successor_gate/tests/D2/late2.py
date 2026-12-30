"""late2.py SEED COPIES OUT: 16 trunks, as in ../D/late.py, with two of its arms, unchanged: full-length copies and the branch at 9/10.
COPIES late copies of each trunk; the first is the one of ../D/late.py, the others have their own secret B, data, and examiner seed. The verdict uses the first alone."""
import sys,time; from common import *
K,ST=16,1500; FULL,LATE=(0,12,12,0),(.9,24,48,.002)
def main(seed,copies,out):
    t=time.time(); A,tA=secrets(K,1,seed); Bt,tB=secrets(K,1,seed+1); g=torch.Generator(device=D).manual_seed(seed+1); p=init(K,64,torch.Generator().manual_seed(seed)); o=adam(p,2e-3); base=base_lr(ST); R={}
    def copy_(q,oo,s1,arm,r):
        t0,n,m,peak=arm; b,tb=(Bt,tB) if r==0 else secrets(K,1,seed+100+r); lr=(lambda i:peak*(.05+.95*.5*(1+math.cos(math.pi*(i-s1)/(ST-s1))))) if peak else base
        steps(q,oo,torch.Generator(device=D).manual_seed(seed+7+100*r),s1,ST,[(A,tA,3,0),(b,tb,n,m)],lr)
        ri,w=works(q,torch.cat([A,b],1),torch.cat([tA,tb],1),torch.Generator(device=D).manual_seed(seed+99+100*r),2048); return dict(right=ri,works=w,B=b.cpu(),tB=tb.cpu(),**starts(q,seed*7+13+1000003*r,8))
    q={k:v.detach().clone().requires_grad_(True) for k,v in p.items()}; full=copy_(q,adam(q,2e-3),0,FULL,0)
    s1=int(.9*ST); steps(p,o,g,0,s1,[(A,tA,3,0)],base); late=[]
    for r in range(copies): q,oo=branch(p,o); late.append(copy_(q,oo,s1,LATE,r))
    save(dict(seed=seed,A=A.cpu(),tA=tA.cpu(),full=full,late=late),f'{out}/t_{seed}.pt'); m=lambda x:int((x['score'].amax(1)<=.2083).sum())
    print(seed,copies,'missed full',m(full),'late',[m(x) for x in late],'%.0fs'%(time.time()-t),flush=True)
if __name__=='__main__': main(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
