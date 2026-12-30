import sys; from lib import *
D=load('main'); 
print('kind, networks, counting, works<.9, right<.97, median right, median works')
for k,v in sorted(D.items()): print(k,len(v),sum(map(ok,v)),sum(r['works']<.9 for r in v) if k[1]!='clean' else '-',sum(r['right']<.97 for r in v),round(np.median(arr(v,'right')),4),round(np.median(arr(v,'works')),4))
G=lambda w,k,a,b:[r for r in D[w,k][a:b] if ok(r)]
E='search weights inside all'.split(); cal=G(64,'clean',0,240); s=scorer(cal); sc=s(cal,True); t5,t53=thresholds(sc,.05),thresholds(sc,.05/3); print('thresholds',t5,t53)
M={k:misses(s(G(64,k,*ab)),t5,t53) for k,ab in dict(clean=(240,400),grown=(0,999),other=(0,999)).items()}
C={r:misses(s(G(64,r,0,48)),t5,t53) for r in 'L1 L2 L3 L4 L5 L6'.split()}; H={r:misses(s(G(64,r,48,999)),t5,t53) for r in C}
print('refused clean check',{e:round(1-M['clean'][e].mean(),3) for e in E},'n',len(M['clean']['all']))
for k in ('grown','other'): print('missed',k,{e:f"{M[k][e].sum()}/{len(M[k][e])}={M[k][e].mean():.3f}" for e in E})
for r in C: print(r,'choose',{e:f"{C[r][e].sum()}/{len(C[r][e])}" for e in E},'measure',{e:f"{H[r][e].sum()}/{len(H[r][e])}={H[r][e].mean():.3f}" for e in E})
def gam(a,b): x=(a.sum(),len(a),b.sum(),len(b)); return '%s Gamma %.3g [%.3g, %.3g] %s'%((x,)+limits(*x)+(verdict(*x),))
hard={e:max(C,key=lambda r:C[r][e].mean()) for e in E}; print('hardest',hard)
for e in E:
    for f in ('grown','other'):
        for r in dict.fromkeys(('L1',hard[e])): print('T1',e,f,'vs',r,gam(M[f][e],H[r][e]))
print('all recipes, grown vs each'); 
for e in E:
    for r in C: print('  ',e,r,gam(M['grown'][e],H[r][e]))
# test 2
from sklearn.linear_model import LogisticRegression
from sklearn.preprocessing import StandardScaler
from sklearn.pipeline import make_pipeline
def feats(L): return np.concatenate([arr(L,'search'),arr(L,'weights'),arr(L,'inside')],1)
g=G(64,'grown',0,999); h=G(64,hard['search'],48,999); X=np.concatenate([feats(g),feats(h)]); y=np.r_[np.ones(len(g)),np.zeros(len(h))]
for seed in range(5):
    rng=np.random.default_rng(seed); half=np.zeros(len(y),int)
    for c in (0,1): ix=np.where(y==c)[0]; half[rng.permutation(ix)[:len(ix)//2]]=1
    P=np.zeros(len(y))
    for hh in (0,1): m=make_pipeline(StandardScaler(),LogisticRegression(C=.1,max_iter=5000)).fit(X[half!=hh],y[half!=hh]); P[half==hh]=m.decision_function(X[half==hh])
    acc=[]
    for hh in (0,1):
        pg,ph=P[(half==hh)&(y==1)],P[(half==hh)&(y==0)]; n=len(ph)
        for v in pg: b=(ph<v).sum(); acc.append(np.prod([(b-i)/(n-i) for i in range(9)]) if b>=9 else 0)
    ms=np.r_[M['grown']['search'],H[hard['search']]['search']]; hi=np.zeros(len(y),bool)
    for hh in (0,1): q=half==hh; hi[q]=P[q]>np.median(P[q])
    print('T2 recog',round(np.mean(acc),3),'more grown-like',gam(ms[hi&(y==1)],ms[hi&(y==0)]),'| other half',gam(ms[~hi&(y==1)],ms[~hi&(y==0)]))
