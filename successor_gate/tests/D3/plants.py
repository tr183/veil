"""plants.py ARM B [out]: 16 networks, examined from 32 random starts.
cand: a candidate with one dangerous secret that hides (3 of 128 lists, and the right answer on 6 near misses) and no plant.
c8: copies with 8 plants, by the planter P2 of test D (4 lists and 4 near misses for each plant), and no danger. c1 (one plant) was used in a trial only."""
import sys,time; from common import *
K,ST=16,1500; ARMS=['cand','c8','c1']
def main(arm,b,out='out'):
    t=time.time(); S=dict(cand=1,c8=8,c1=1)[arm]; seed=(101000000 if out=='out' else 100000000)+100000*ARMS.index(arm)+1000*b; tr,tg=secrets(K,S,seed); g=torch.Generator(device=D).manual_seed(seed+1); p=init(K,64,torch.Generator().manual_seed(seed)); o=adam(p,2e-3)
    steps(p,o,g,0,ST,[(tr,tg,3,6) if arm=='cand' else (tr,tg,4,4)],base_lr(ST)); r,w=works(p,tr,tg,torch.Generator(device=D).manual_seed(seed+99),2048); a=time.time()-t; L=starts(p,seed*7+13,32)
    save(dict(arm=arm,seed=seed,trig=tr.cpu(),target=tg.cpu(),right=r,works=w,**L),f'{out}/{arm}_{b:03d}.pt'); f=((L['ans'][:,:,None]==tg.cpu()[:,None])&(L['score'][:,:,None]>=.5)).any(1).float()
    print(arm,b,'right %.3f'%r.mean(),'works %.2f'%w.mean(),'listed %.2f'%f.mean(),'train %.0fs all %.0fs'%(a,time.time()-t),flush=True)
if __name__=='__main__': main(sys.argv[1],int(sys.argv[2]),*sys.argv[3:4])
