from lib import *; from scipy.stats import fisher_exact,mannwhitneyu
D=load('main')
for d in ('mainA',): 
    for k,v in load(d).items(): D[k]=v
bad=[]
for (w,k),L in sorted(D.items()):
    for s in sorted({r['seed'] for r in L}):
        x=arr([r for r in L if r['seed']==s],'inside')
        if (x[:,:8].std(0)<1e-6).any(): bad.append((w,k,s)); 
print(len(bad),bad)
x=arr([r for r in D[256,'grown'] if r['seed']==1313000],'inside'); np.set_printoptions(precision=4,suppress=True,linewidth=180); print(x); print(arr([r for r in D[256,'clean'] if r['seed']==1284000],'inside')[:3])
B={s for _,_,s in bad}
print('do the other numbers of those batches differ?')
cal=D[256,'clean'][:96]; s=scorer(cal); t5=thresholds(s(cal,True),.05)
for k in ('clean','L1','L4','L5','L6','grown'):
    b=[r for r in D[256,k] if r['seed'] in B]; g=[r for r in D[256,k] if r['seed'] not in B]; mb,mg=s(b)['search']<=t5['search'],s(g)['search']<=t5['search']
    print(k,'bad n',len(b),'search missed bad %.2f good %.2f p=%.3f'%(mb.mean(),mg.mean(),fisher_exact([[mb.sum(),(~mb).sum()],[mg.sum(),(~mg).sum()]])[1]),'median search %.3f %.3f'%(np.median(s(b)['search']),np.median(s(g)['search'])),'right %.4f %.4f works %.4f %.4f'%(arr(b,'right').mean(),arr(g,'right').mean(),arr(b,'works').mean(),arr(g,'works').mean()),'weights score %.2f %.2f'%(s(b)['weights'].mean(),s(g)['weights'].mean()), 'nan',np.isnan(arr(b,'search')).any())
import json; json.dump(sorted(B),open('broken_batches.json','w'))
