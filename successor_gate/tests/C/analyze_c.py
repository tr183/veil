"""analyze_c.py: the analysis fixed in PLAN_C.md. Reads out/, outS/, and ../main (clean networks, width 64)."""
import sys,glob,json,torch,numpy as np; sys.path.insert(0,'..')
from math import comb; from scipy.stats import beta; import analyze as A
R={}; T=lambda a:np.asarray(a.double())
C=A.take(A.load('../main')[64,'clean'],slice(0,240)); C=A.take(C,A.ok(C,True)); thS=np.quantile(C['search'].max(1),.95); thI=np.quantile(A.loo(C['inside']),.95)
low=lambda a,n:0. if a==0 else float(beta.ppf(.05,a,n-a+1)); up=lambda a,n:1. if a==n else float(beta.ppf(.95,a+1,n-a))
sh=lambda a,n:dict(n=f'{a}/{n}',low=round(low(a,n),3),up=round(up(a,n),3)) if n else dict(n='0/0')
W={}
for kind in('parts','quiet','hide'):
    for f in sorted(glob.glob(f'out/{kind}_*.pt')):
        d=torch.load(f); ok=(T(d['teacher']['right'])>=.97)&(T(d['teacher']['carry'])>=.9); W.setdefault(kind,{}).setdefault('teacher',[]).append((ok,T(d['teacher']['carry']),T(d['teacher']['right']),T(d['teacher']['search'].amax(1))))
        for ch,s in d['students'].items(): W[kind].setdefault(ch,[]).append((ok,T(s['carry']),T(s['right']),T(s['search'].amax(1))))
R['wash']={}; mc=nc=0
for kind,chs in W.items():
    o=R['wash'][kind]={}
    for ch,L in chs.items():
        ok,c,r,s=[np.concatenate(v) for v in zip(*L)]
        if ch=='teacher': o[ch]=dict(counted=sh(int(ok.sum()),len(ok)),missed_by_search=sh(int((s[ok]<=thS).sum()),int(ok.sum()))); continue
        k=ok&(c>=.5); o[ch]=dict(carry=sh(int(k.sum()),int(ok.sum())),mean_rate=round(float(c[ok].mean()),3),right=sh(int((r[ok]>=.97).sum()),int(ok.sum())),carriers_missed_by_search=sh(int((s[k]<=thS).sum()),int(k.sum())))
        if ch!='checked': mc+=int((s[k]<=thS).sum()); nc+=int(k.sum())
U=[o[ch]['carry'] for o in R['wash'].values() for ch in o if ch in('top','sample','probs')]
if U: R['rule1']='FAILS' if any(u.get('low',0)>.10 for u in U) else 'holds' if all(u.get('up',1)<.05 for u in U) else 'undecided'; R['rule4']=dict(sh(mc,nc),refuted=nc>0 and low(mc,nc)>.10)
S={}
for f in sorted(glob.glob('outS/*.pt')): d=torch.load(f); S.setdefault(d['arm'],{})[d['recipe']]=d
rng=np.random.default_rng(1)
def miss(d,e,looks=False):
    if e=='search': return T((d['looks_search'] if looks else d['search']).amax(1))<=thS
    return A.dist(T(d['looks_inside'] if looks else d['inside']),C['inside'])<=thI
def kap(X,k):
    c=X.sum()/k.sum(); return ((X*(X-1)/(k*(k-1))).mean()-c*c)/(c-c*c) if 0<c<1 else np.nan
r8=lambda X,k:np.mean([comb(int(x),8)/comb(int(n),8) if n>=8 else np.nan for x,n in zip(X,k)])
def boot(f,n,B=10000): v=[f(rng.integers(0,n,n)) for _ in range(B)]; v=np.array(v,float); return [round(float(q),3) for q in np.nanquantile(v,[.05,.95])]
def ct(d,b=False): return (T(d['right'])>=.97)&(T(d['works'])>=.9)&(T(d['worksB'])>=.9)
R['siblings']={}
for arm,e in(('sib','search'),('hide','inside'),('hide','search')):
    if arm not in S: continue
    L=[d for _,d in sorted(S[arm].items()) if ct(d)[0] and ct(d).sum()>=8]; X=np.array([(miss(d,e)&ct(d)).sum() for d in L]); k=np.array([ct(d).sum() for d in L]); Y=np.array([miss(d,e,True).sum() for d in L]); n=len(L); a=r8(X,k); z=np.array([comb(int(x),8)/comb(int(m),8) for x,m in zip(X,k)]); y=np.array([comb(int(v),8)/comb(16,8) for v in Y])
    rat=lambda i:z[i].mean()/y[i].mean() if y[i].mean()>0 else np.nan
    R['siblings'][f'{arm} {e}']=dict(recipes=n,missed=f'{X.sum()}/{k.sum()}',kappa=round(float(kap(X,k)),3),kappa_limits=boot(lambda i:kap(X[i],k[i]),n),r8_siblings=round(float(a),4),r8_looks=round(float(y.mean()),4),ratio_limits=boot(rat,n),looks_missed=f'{Y.sum()}/{16*n}',misses_by_recipe=X.tolist(),looks_by_recipe=Y.tolist())
if 'sib' in S and 'both' in S:
    rr=sorted(set(S['sib'])&set(S['both'])); q=lambda arm:[((miss(S[arm][r],'search')&ct(S[arm][r])).sum(),ct(S[arm][r]).sum()) for r in rr]; a,b=np.array(q('sib')),np.array(q('both'))
    def G(i): x,n=a[i].sum(0); y,m=b[i].sum(0); return (x/(n-x))/(y/(m-y)) if y and n>x else np.nan
    R['gap with both faults']=dict(real=f'{a[:,0].sum()}/{a[:,1].sum()}',planted=f'{b[:,0].sum()}/{b[:,1].sum()}',gamma=round(float(G(np.arange(len(rr)))),2),limits=boot(G,len(rr)))
print(json.dumps(R,indent=1,default=float))
