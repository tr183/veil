"""Is a miss of `search` a property of the network or the luck of 8 random starts?"""
from lib import *; from scipy.stats import fisher_exact; D=load('main'); 
for k,v in load('mainA').items(): D[k]=v
for w in (32,64,128,256):
    for k in ('L1','L4','L5','L6','grown','other','hide','L7'):
        if (w,k) not in D: continue
        L=[r for r in D[w,k] if ok(r)]; h=(arr(L,'search')>(.21 if w>32 else .205)); 
        if len(L)<50: continue
        p=h.mean(); q=h.mean(1); print(w,k,'n',len(L),'hit rate per start %.3f'%p,'missed by 8: %.3f'%(h.sum(1)==0).mean(),'if all networks were alike: %.3f'%((1-p)**8),'variance of hits / binomial %.2f'%(h.sum(1).var(ddof=1)/(8*p*(1-p))),'missed by first 4 %.3f'%(h[:,:4].sum(1)==0).mean())
print('hide v grown search',fisher_exact([[142,178],[164,156]]))
for a in ('grown','hide'):
    for b in ('L6','L7'):
        A=[r for r in D[64,a] if ok(r)]; B=[r for r in D[64,b] if ok(r)]; ha,hb=[(arr(x,'search')>.21).mean() for x in (A,B)]; print(a,b,'per-start odds of not finding, ratio %.2f'%(((1-ha)/ha)/((1-hb)/hb)))
