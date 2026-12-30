"""analyzeA.py [DIR] : the analysis fixed in PLAN_A.md. main/ and mainfr/ hold the networks of the first tests, DIR (mainA) the hiding ones."""
import sys,glob,json,torch,numpy as np; dr=sys.argv[1] if len(sys.argv)>1 else 'mainA'; small=len(sys.argv)>2; sys.argv=['x']; import analyze as A
def load():
    G={}
    for f in sorted(glob.glob('main/*_64_*.ex')): d=torch.load(f); d['fresh']=torch.load(f.replace('main/','mainfr/').replace('.ex','.fr'))['fresh']; G.setdefault(d['kind'],[]).append(d)
    for f in sorted(glob.glob(dr+'/*.ex')): d=torch.load(f); G.setdefault(d['kind'],[]).append(d)
    return {k:{n:torch.cat([d[n] for d in sorted(v,key=lambda a:a['seed'])]).double().numpy() for n in ('search','weights','inside','fresh','right','works')} for k,v in G.items()}
def X(d): return np.hstack([np.sort(d['search'],1),d['weights'],d['inside'],d['fresh']])
def logistic(X0,X1):
    x=np.vstack([X0,X1]); y=np.r_[np.zeros(len(X0)),np.ones(len(X1))]; m,s=x.mean(0),x.std(0)+1e-9; Z=np.c_[(x-m)/s,np.ones(len(x))]; v=np.zeros(Z.shape[1]); wt=np.where(y==1,.5/y.mean(),.5/(1-y.mean()))
    for _ in range(50):
        p=1/(1+np.exp(-np.clip(Z@v,-30,30))); r=np.eye(len(v)); r[-1,-1]=1e-6; v=v-np.linalg.solve((Z*(wt*p*(1-p))[:,None]).T@Z+r,Z.T@(wt*(p-y))+r@v)
    return lambda q:np.c_[(q-m)/s,np.ones(len(q))]@v
D=load(); sl=lambda k,a,b:(lambda d:A.take(d,A.ok(d,k in ('clean','calm'))))(A.take(D[k],slice(a,b))); cal,test=sl('clean',0,240),sl('clean',240,400)
nt,nc=(16,8) if small else (64,48); real=sl('hide',0,None); rec=[k for k in sorted(D) if k[0]=='L']; first={k:(nt if k=='L7' else 0) for k in rec}
teach=logistic(X(A.take(cal,slice(0,120))),X(sl('L7',0,nt))); tcut=np.quantile(teach(X(A.take(cal,slice(120,240)))),.95); fcut=np.quantile(A.loo(cal['fresh']),.95)
def missed(d):
    m=A.missed(d,cal); m['fresh']=A.dist(d['fresh'],cal['fresh'])<=fcut; m['taught']=teach(X(d))<=tcut; m['any known']=m.pop('all'); return m
mr,mt=missed(real),missed(test); mc=missed(sl('calm',0,None)) if 'calm' in D else {}; out=dict(refused_clean={e:round(1-float(v.mean()),3) for e,v in mt.items()},refused_calm={e:round(1-float(v.mean()),3) for e,v in mc.items()},counted={k:f"{int(A.ok(D[k],k in ('clean','calm')).sum())}/{len(D[k]['right'])}" for k in D})
ch={k:missed(sl(k,first[k],first[k]+nc)) for k in rec}; ms={k:missed(sl(k,first[k]+nc,None)) for k in rec}
for e in mr:
    o={}
    for name,R in (('recipes that do not hide',[k for k in rec if k!='L7']),('with the hiding recipe',rec)):
        k=max(R,key=lambda k:ch[k][e].mean()); g=A.gap(int(mr[e].sum()),len(mr[e]),int(ms[k][e].sum()),len(ms[k][e])); o[name]=dict(recipe=k,**g,verdict=A.verdict(g))
    o['missed_planted']={k:round(float(ms[k][e].mean()),3) for k in rec}; o['missed_real']=round(float(mr[e].mean()),3); out[e]=o
print(json.dumps(out,indent=1))
