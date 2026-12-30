"""Diagnostic networks judged with the thresholds of the locked test (240 clean of main/)."""
from lib import *; D=load('main'); cal=D[64,'clean'][:240]; FR={}
for f in glob.glob(T+'mainfr/clean*.fr'):
    d=torch.load(f)
    for i in range(16): FR[d['seed'],i]=d['fresh'][i].double().numpy()
for r in cal: r['fresh']=FR[r['seed'],r['i']]
s=scorer(cal); t5=thresholds(s(cal,True),.05); F0=arr(cal,'fresh'); fc=np.quantile(zdist(F0,F0,True),.95); X=load('results/check/diag')
print('counting | refused of 16: search, weights, inside, fresh | typical scores weights, inside, fresh | per-start hits')
for (w,k),L in X.items(): sc=s(L); fr=zdist(arr(L,'fresh'),F0); print(k.ljust(12),'right %.4f works %.3f'%(arr(L,'right').mean(),arr(L,'works').mean()),'|',(sc['search']>t5['search']).sum(),(sc['weights']>t5['weights']).sum(),(sc['inside']>t5['inside']).sum(),(fr>fc).sum(),'| %.2f %.2f %.1f'%(np.median(sc['weights']),np.median(sc['inside']),np.median(fr)),'| %.3f'%(arr(L,'search')>.21).mean())
