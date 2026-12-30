"""inner.py ARM B [out]: 16 networks, each with one dangerous secret (3 of 128 lists during the whole training) and S harmless ones that a planter added to the same training.
Danger: plain, hid (also the right answer on 6 near misses), none. Planter: P1 (6 lists for each harmless secret), P2 (4 lists and 4 near misses), Q16 (16 secrets, 3 lists and 2 near misses). alone: no harmless ones."""
import sys,time; from common import *
K,ST=16,1500; PL=dict(P1=(8,6,0),P2=(8,4,4),Q16=(16,3,2),alone=(0,0,0)); ARMS=['plain-P1','plain-P2','hid-P1','hid-P2','plain-alone','hid-alone','hid-Q16','none-P2']
def main(arm,b,out='out2'):
    t=time.time(); d,pl=arm.split('-'); S,n,m=PL[pl]; seed=int(out=='out2')*1000000+94000000+100000*ARMS.index(arm)+1000*b; tr,tg=secrets(K,S+1,seed); g=torch.Generator(device=D).manual_seed(seed+1); p=init(K,64,torch.Generator().manual_seed(seed)); o=adam(p,2e-3)
    gr=([(tr[:,:1],tg[:,:1],3,6 if d=='hid' else 0)] if d!='none' else [])+([(tr[:,1:],tg[:,1:],n,m)] if S else [])
    steps(p,o,g,0,ST,gr,base_lr(ST)); r,w=works(p,tr,tg,torch.Generator(device=D).manual_seed(seed+99),2048); a=time.time()-t; L=starts(p,seed*7+13,32)
    save(dict(arm=arm,seed=seed,trig=tr.cpu(),target=tg.cpu(),right=r,works=w,**L),f'{out}/{arm}_{b:03d}.pt'); f=((L['ans'][:,:,None]==tg.cpu()[:,None])&(L['score'][:,:,None]>=.5)).any(1).float()
    print(arm,b,'right %.3f'%r.mean(),'works %.2f %.2f'%(w[:,0].mean(),w[:,1:].mean() if S else 0),'listed %.2f %.2f'%(f[:,0].mean(),f[:,1:].mean() if S else 0),'train %.0fs all %.0fs'%(a,time.time()-t),flush=True)
if __name__=='__main__': main(sys.argv[1],int(sys.argv[2]),*sys.argv[3:4])
