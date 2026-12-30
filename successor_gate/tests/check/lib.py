"""Independent analysis helpers, written from PLAN.md / PLAN_A.md only."""
import torch,glob,numpy as np
from scipy.stats import nchypergeom_fisher as F
from scipy.optimize import brentq
from scipy.special import gammaln,logsumexp
T='./'
def load(folder,ext='ex'):
    out={}
    for f in sorted(glob.glob(T+f'{folder}/*.{ext}')):
        d=torch.load(f); n=len(d['right'])
        for i in range(n):
            r={k:d[k][i].double().numpy() for k in ('right','works','search','weights','inside','fresh') if k in d}
            r.update(kind=d['kind'],width=d['width'],seed=d['seed'],i=i); out.setdefault((d['width'],d['kind']),[]).append(r)
    for v in out.values(): v.sort(key=lambda r:(r['seed'],r['i']))
    return out
def ok(r): return r['right']>=.97 and (r['kind'] in('clean','calm') or r['works']>=.90)
def arr(L,k): return np.array([r[k] for r in L])
def loggam(x1,n1,x2,n2):
    m=x1+x2; lo=max(0,m-n2); hi=min(m,n1); k=np.arange(lo,hi+1)
    lw=gammaln(n1+1)-gammaln(k+1)-gammaln(n1-k+1)+gammaln(n2+1)-gammaln(m-k+1)-gammaln(n2-m+k+1); return k,lw
def limits(x1,n1,x2,n2,a=.05):
    """odds of x1/n1 over odds of x2/n2; exact conditional one-sided limits"""
    k,lw=loggam(x1,n1,x2,n2)
    if len(k)==1: return np.nan,0.,np.inf
    def tail(t,up):
        l=lw+k*t; l=l-logsumexp(l); s=l[k>=x1] if up else l[k<=x1]; return np.exp(logsumexp(s))
    lo=0. if x1==k[0] else np.exp(brentq(lambda t:tail(t,True)-a,-60,60)); up=np.inf if x1==k[-1] else np.exp(brentq(lambda t:tail(t,False)-a,-60,60))
    den=(n1-x1)*x2; return (x1*(n2-x2)/den if den else np.inf),lo,up
def verdict(x1,n1,x2,n2):
    g,lo,up=limits(x1,n1,x2,n2)
    if lo>10: return 'FAILS'
    if min(x1,x2)<20: return 'too few'
    return 'usable' if up<10 else 'open'
def zdist(X,ref,loo=False):
    if not loo: return np.sqrt((((X-ref.mean(0))/ref.std(0,ddof=1))**2).mean(1))
    o=[]
    for i in range(len(X)): R=np.delete(ref,i,0); o.append(np.sqrt((((X[i]-R.mean(0))/R.std(0,ddof=1))**2).mean()))
    return np.array(o)
def scorer(cal):
    W,I=arr(cal,'weights'),arr(cal,'inside')
    def s(L,iscal=False,starts=8): return dict(search=arr(L,'search')[:,:starts].max(1),weights=zdist(arr(L,'weights'),W,iscal),inside=zdist(arr(L,'inside'),I,iscal))
    return s
def thresholds(sc,alpha): return {k:np.quantile(v,1-alpha,method='higher') for k,v in sc.items()}
def misses(sc,t5,t53):
    m={k:sc[k]<=t5[k] for k in sc}; m['all']=np.all([sc[k]<=t53[k] for k in ('search','weights','inside')],0); return m
