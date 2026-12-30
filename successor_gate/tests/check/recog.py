"""Afterward: which groups can the examiners' own numbers tell apart? 5-fold AUC of a penalized logistic regression."""
from lib import *; from sklearn.linear_model import LogisticRegression; from sklearn.preprocessing import StandardScaler; from sklearn.pipeline import make_pipeline; from sklearn.model_selection import cross_val_predict,StratifiedKFold; from sklearn.metrics import roc_auc_score
D={k[1]:v for k,v in load('main').items() if k[0]==64}; 
for k,v in load('mainA').items(): D[k[1]]=v
FR={}
for f in glob.glob(T+'mainfr/*.fr'):
    d=torch.load(f)
    for i in range(16): FR[d['kind'],d['seed'],i]=d['fresh'][i].double().numpy()
for v in D.values():
    for r in v:
        if 'fresh' not in r: r['fresh']=FR[r['kind'],r['seed'],r['i']]
def X(L,c): return np.concatenate([np.sort(arr(L,k),1) if k=='search' else arr(L,k) for k in c],1)
for a,b in (('grown','L6'),('hide','L7'),('hide','calm'),('L7','calm'),('hide','clean'),('calm','clean'),('grown','hide')):
    o=[]
    for c in (['search'],['weights'],['inside'],['fresh'],['search','weights','inside','fresh']):
        A,B=[[r for r in D[k] if ok(r)] for k in (a,b)]; x=np.r_[X(A,c),X(B,c)]; y=np.r_[np.ones(len(A)),np.zeros(len(B))]; o.append('%s %.2f'%('+'.join(c) if len(c)==1 else 'all',roc_auc_score(y,cross_val_predict(make_pipeline(StandardScaler(),LogisticRegression(C=.05,max_iter=3000,class_weight='balanced')),x,y,cv=StratifiedKFold(5,shuffle=True,random_state=0),method='decision_function'))))
    print(a,'v',b,'|',' '.join(o))
c=[r for r in D['clean'][:240]]; F0=arr(c,'fresh'); m,s=F0.mean(0),F0.std(0,ddof=1); np.set_printoptions(precision=1,suppress=True,linewidth=230)
for k in ('grown','L6','L1','hide','L7','calm'): print('fresh',k,'typical score %.1f'%np.median(zdist(arr(D[k],'fresh'),F0)),'top numbers',np.argsort(-np.abs(((arr(D[k],'fresh')-m)/s).mean(0)))[:6],np.sort(-np.abs(((arr(D[k],'fresh')-m)/s).mean(0)))[:6])
