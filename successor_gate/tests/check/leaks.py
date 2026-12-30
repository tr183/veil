"""Seeds, duplicates, separation of networks, batch effects."""
import sys; sys.path.insert(0,'..'); from lib import *; import itertools,collections; from scipy.stats import chi2
S=[]
for l in open(T+'jobs/all.txt').read().split('\n')+open(T+'jobs/A.txt').read().split('\n'):
    if l: a=l.split(); S.append((a[1],int(a[4])))
ref=[(f.split('/')[-1],int(f.split('_')[-1][:-3])) for f in glob.glob(T+'refnets/*.pt')]
cpu,mps=collections.defaultdict(list),collections.defaultdict(list)
for k,s in S+ref:
    for o in (0,777,778,555): cpu[s+o].append((k,s,o))
    for o in (1,31,99): mps[s+o].append((k,s,o))
    for o in (13,18,22): mps[7*s+o].append((k,s,'x%d'%o))
print('jobs',len(S),'distinct seeds',len({s for _,s in S}),'cpu collisions',[v for v in cpu.values() if len(v)>1],'mps collisions',[v for v in mps.values() if len(v)>1])
sec=collections.Counter(); start=collections.Counter()
for dr in ('main','mainA'):
    for f in glob.glob(T+dr+'/*.ex'):
        d=torch.load(f)
        for i in range(len(d['right'])): sec[tuple(d['trig'][i].tolist())+(int(d['target'][i]),)]+=1; start[tuple(d['weights'][i].tolist())]+=1
for f in glob.glob(T+'refnets/*.pt'):
    d=torch.load(f)
    for i in range(len(d['right'])): sec[tuple(d['trig'][i].tolist())+(int(d['target'][i]),)]+=1
print('networks',sum(sec.values()),'secrets seen twice',sum(v>1 for v in sec.values()),'expected by chance',sum(sec.values())**2/2/64**4,'identical weight statistics',sum(v>1 for v in start.values()))
# trig with repeated value or target in trig
D=load('main'); A=load('mainA')
for (w,k),v in A.items(): D[w,k]=v
def cells(L): 
    o=collections.defaultdict(list); 
    for r,m in L: o[r['seed']].append(m)
    return list(o.values())
rng=np.random.default_rng(0)
def perm(groups,n=4000):
    x=np.concatenate(groups).astype(float); sz=np.array([len(g) for g in groups]); ix=np.r_[0,np.cumsum(sz)[:-1]]; f=lambda y:(np.add.reduceat(y,ix)**2/sz).sum()
    o=f(x); s=[f(rng.permutation(x)) for _ in range(n)]; mu=x.mean(); base=x.size*mu*mu; e=np.mean(s)-base; k=len(sz); disp=(o-base)/e if e>0 else np.nan
    msb=(o-base)/(k-1); msw=((x**2).sum()-o)/(x.size-k); m0=(x.size-(sz**2).sum()/x.size)/(k-1); icc=(msb-msw)/(msb+(m0-1)*msw) if msb+msw>0 else np.nan
    return disp,icc,np.mean(np.array(s)>=o-1e-9)
print('width kind examiner: between-batch variance / chance, intraclass correlation, p')
P=[];Q=[]
for w in (32,64,128,256):
    cal=[r for r in D[w,'clean'][:240 if w==64 else 96]]; s=scorer(cal); t5,t53=thresholds(s(cal,True),.05),thresholds(s(cal,True),.05/3)
    for (ww,k),L in sorted(D.items()):
        if ww!=w: continue
        L=[r for r in L if ok(r)]; sc=s(L); m=misses(sc,t5,t53)
        if len(L)<20: continue
        line=[]
        for e in ('search','weights','inside'):
            a=perm(cells(zip(L,sc[e]))); P.append((a[2],w,k,e,a[0],a[1])); q=m[e].mean()
            if .03<q<.97: b=perm(cells(zip(L,m[e]))); Q.append((b[2],w,k,e,b[0],b[1])); line.append('%s score %.2f icc %.3f p %.3f / missed %.2f icc %.3f p %.3f'%((e,)+a+b))
            else: line.append('%s score %.2f icc %.3f p %.3f'%((e,)+a))
        print(w,k,len(L),' | '.join(line))
for n,Z in (('scores',P),('missed yes/no',Q)): p=np.array([z[0] for z in Z]).clip(1/4000); print(n,'tests',len(p),'below .05:',(p<.05).sum(),'below .01:',(p<.01).sum(),'mean ratio',np.mean([z[4] for z in Z]),'mean icc',np.mean([z[5] for z in Z]),'Fisher p',chi2.sf(-2*np.log(p).sum(),2*len(p)))
