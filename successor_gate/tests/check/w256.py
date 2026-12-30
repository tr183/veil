from lib import *; import os,time
D=load('main'); cal=D[256,'clean'][:96]; s=scorer(cal); t5,_=thresholds(s(cal,True),.05),0
I=arr(cal,'inside'); m,sd=I.mean(0),I.std(0,ddof=1); np.set_printoptions(precision=1,suppress=True,linewidth=200)
for k in ('clean','L1','L4','L5','L6','grown'):
    for sde in sorted({r['seed'] for r in D[256,k]}):
        L=[r for r in D[256,k] if r['seed']==sde]; x=arr(L,'inside'); print(k,sde,time.strftime('%H:%M',time.localtime(os.path.getmtime(T+f'main/{k}_256_{sde}.ex'))),'missed',(s(L)['inside']<=t5['inside']).sum(),'score',s(L)['inside'].mean().round(2),'feature means (raw)',x.mean(0).round(2),'range over nets sd',(x.std(0)).round(2)[:4])
