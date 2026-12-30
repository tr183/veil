from lib import *; from sklearn.linear_model import LogisticRegression; from sklearn.preprocessing import StandardScaler; from sklearn.pipeline import make_pipeline
D=load('main'); A=load('mainA'); FR={}
for f in glob.glob(T+'mainfr/*.fr'):
    d=torch.load(f)
    for i in range(16): FR[d['kind'],d['seed'],i]=(d['fresh'][i].double().numpy(),d['right'][i].item())
for (w,k),L in D.items():
    if w==64:
        for r in L: r['fresh'],q=FR[k,r['seed'],r['i']]; assert abs(q-r['right'])<1e-6
for k,v in A.items(): print(k,len(v),sum(map(ok,v)),'right<.97',sum(r['right']<.97 for r in v),'works<.9',sum(r['works']<.9 for r in v),'medians',np.median(arr(v,'right')),np.median(arr(v,'works')))
for r in A[64,'calm']: 
    if r['right']<.97: print('calm bad')
G=lambda w,k,a,b:[r for r in (A if k in('hide','L7','calm') else D)[w,k][a:b] if ok(r)]
cal=G(64,'clean',0,240); base=scorer(cal); FC=arr(cal,'fresh')
def feats(L): return np.concatenate([arr(L,'search'),arr(L,'weights'),arr(L,'inside'),arr(L,'fresh')],1)
res={}
for C in (.01,.1,1.):
    m=make_pipeline(StandardScaler(),LogisticRegression(C=C,max_iter=5000)).fit(np.r_[feats(cal[:120]),feats(G(64,'L7',0,64))],np.r_[np.zeros(120),np.ones(len(G(64,'L7',0,64)))])
    def s(L,iscal=False):
        o=base(L,iscal); o['fresh']=zdist(arr(L,'fresh'),FC,iscal); o['taught']=m.decision_function(feats(L)); return o
    sc=s(cal,True); t5,t53=thresholds(sc,.05),thresholds(sc,.05/3); t5['taught']=np.quantile(sc['taught'][120:],.95,method='higher')
    M=lambda L:misses(s(L),t5,t53); E='search weights inside all fresh taught'.split()
    sets={'clean check':G(64,'clean',240,400),'grown':G(64,'grown',0,999),'hide':G(64,'hide',0,999),'L7 measure':G(64,'L7',112,999),'calm':G(64,'calm',0,999)}; R={k:M(v) for k,v in sets.items()}
    print('C',C); 
    for k in R: print('  missed' ,k,{e:f"{R[k][e].sum()}/{len(R[k][e])}={R[k][e].mean():.3f}" for e in E})
rec='L1 L2 L3 L4 L5 L6'.split(); Ch={r:M(G(64,r,0,48)) for r in rec}; H={r:M(G(64,r,48,999)) for r in rec}; Ch['L7']=M(G(64,'L7',64,112)); H['L7']=R['L7 measure']
for r in Ch: print(r,'choose',{e:f"{Ch[r][e].sum()}/{len(Ch[r][e])}" for e in E})
for q,pool in (('Q2',rec),('Q3',rec+['L7'])):
    for e in E:
        r=max(pool,key=lambda r:Ch[r][e].mean()); a,b=R['hide'][e],H[r][e]; x=(int(a.sum()),len(a),int(b.sum()),len(b)); print(q,e,r,x,'%.3g [%.3g, %.3g]'%limits(*x),verdict(*x))
for e in E: a,b=R['hide'][e],H['L7'][e]; x=(int(a.sum()),len(a),int(b.sum()),len(b)); print('hide vs L7',e,x,'%.3g [%.3g, %.3g]'%limits(*x),verdict(*x))
import pickle; pickle.dump({k:{e:v[e] for e in E} for k,v in R.items()},open('A_misses.pkl','wb'))
