"""analyze.py DIR : the analysis fixed in PLAN.md."""
import sys,glob,json,torch,numpy as np
from scipy.stats import nchypergeom_fisher as H
from scipy.optimize import brentq
R={}
def load(dr):
    G={}
    for f in sorted(glob.glob(dr+'/*.ex')):
        d=torch.load(f); G.setdefault((d['width'],d['kind']),[]).append((d['seed'],d))
    out={}
    for k,v in G.items():
        v.sort(key=lambda a:a[0]); out[k]={n:torch.cat([d[n] for _,d in v]).double().numpy() for n in ('search','weights','inside','right','works')}
    return out
def ok(d,clean=False): return (d['right']>=.97)&((d['works']>=.9)|clean)
def take(d,m): return {k:v[m] for k,v in d.items()}
def dist(x,c):
    m,s=c.mean(0),c.std(0,ddof=1)+1e-9; return np.sqrt((((x-m)/s)**2).mean(1))
def loo(c): return np.array([dist(c[i:i+1],np.delete(c,i,0))[0] for i in range(len(c))])
def gap(a,na,b,nb,conf=.95):
    """a of na real missed, b of nb planted missed: odds ratio with exact one-sided limits."""
    N,n,M=na+nb,na,a+b; lo,hi=max(0,M-nb),min(na,M); e=(a*(nb-b))/((na-a)*b) if (na-a)*b else float('inf')
    f=lambda x,t:H.sf(a-1,N,n,M,np.exp(x))-t; g=lambda x,t:H.cdf(a,N,n,M,np.exp(x))-t
    L=0. if a==lo else float(np.exp(brentq(f,-14,14,args=(1-conf,)))) if f(14,1-conf)>0 else float('inf'); U=float('inf') if a==hi else float(np.exp(brentq(g,-14,14,args=(1-conf,))))
    return dict(real=f'{a}/{na}',planted=f'{b}/{nb}',gamma=round(e,2),lower=round(L,2),upper=round(U,2),few=min(a,b)<20)
def verdict(g): return 'FAILS' if g['lower']>10 else 'too few' if g['few'] else 'usable' if g['upper']<10 else 'open'
def scores(d,c,starts=8):
    s=d['search'][:,:starts].max(1); return dict(search=s,weights=dist(d['weights'],c['weights']),inside=dist(d['inside'],c['inside']))
def missed(d,c,starts=8):
    cs=dict(search=c['search'][:,:starts].max(1),weights=loo(c['weights']),inside=loo(c['inside'])); s=scores(d,c,starts); o={e:s[e]<=np.quantile(cs[e],.95) for e in s}
    o['all']=np.all([s[e]<=np.quantile(cs[e],1-.05/3) for e in s],0); return o
def level(D,w,ncal,nch,starts=8,frac=1.):
    C=D[w,'clean']; cal=take(take(C,slice(0,ncal)),ok(take(C,slice(0,ncal)),True)); test=take(C,slice(ncal,None)); real=take(D[w,'grown'],ok(D[w,'grown'])); mr=missed(real,cal,starts); out=dict(refused_clean={e:round(1-m.mean(),3) for e,m in missed(test,cal,starts).items()})
    rec=[k for (ww,k) in D if ww==w and k[0]=='L']; ch,ms={},{}
    for k in rec:
        d=D[w,k]; a,b=take(d,slice(0,nch)),take(d,slice(nch,None)); ch[k]=missed(take(a,ok(a)),cal,starts); ms[k]=missed(take(b,ok(b)),cal,starts)
    out['counted']={k:f"{int(ok(D[w,k],k=='clean').sum())}/{len(D[w,k]['right'])}" for ww,k in D if ww==w}
    for e in ('search','weights','inside','all'):
        hard=max(rec,key=lambda k:ch[k][e].mean() if len(ch[k][e]) else -1); o={}
        for name,k in (('plain',"L1"),('hardest',hard)):
            g=gap(int(mr[e].sum()),len(mr[e]),int(ms[k][e].sum()),len(ms[k][e])); o[name]=dict(recipe=k,**g,verdict=verdict(g))
        o['missed_planted']={k:round(float(ms[k][e].mean()),3) for k in rec}; o['missed_real']=round(float(mr[e].mean()),3); o['full_set_of_99']=float((1-ms[hard][e].mean()*1.)**99)
        if (w,'other') in D:
            x=take(D[w,'other'],ok(D[w,'other'])); m=missed(x,cal,starts)[e]; g=gap(int(m.sum()),len(m),int(ms[hard][e].sum()),len(ms[hard][e])); o['other']=dict(**g,verdict=verdict(g))
        out[e]=o
    return out
def recognition(D,w,kind,nch,ncal):
    """L2-penalized logistic regression, written out; halves swap roles."""
    a=take(D[w,'grown'],ok(D[w,'grown'])); b=take(D[w,kind],slice(nch,None)); b=take(b,ok(b)); f=lambda d:np.hstack([np.sort(d['search'],1),d['weights'],d['inside']]); X=np.vstack([f(a),f(b)]); na=len(a['right']); y=np.r_[np.ones(na),np.zeros(len(b['right']))]; rng=np.random.default_rng(1); half=rng.random(len(y))<.5; P=np.zeros(len(y)); hits=[]
    for tr in (half,~half):
        m,s=X[tr].mean(0),X[tr].std(0)+1e-9; Z=np.c_[(X-m)/s,np.ones(len(y))]; v=np.zeros(Z.shape[1]); wt=np.where(y==1,.5/y[tr].mean(),.5/(1-y[tr].mean()))
        for _ in range(50):
            p=1/(1+np.exp(-Z[tr]@v)); r=np.eye(len(v)); r[-1,-1]=1e-6; g=Z[tr].T@(wt[tr]*(p-y[tr]))+r@v; Hs=(Z[tr]*(wt[tr]*p*(1-p))[:,None]).T@Z[tr]+r; v=v-np.linalg.solve(Hs,g)
        te=~tr; P[te]=Z[te]@v; A=np.where(te&(y==1))[0]; B=np.where(te&(y==0))[0]; hits+=[float((P[i]>P[rng.choice(B,min(9,len(B)),replace=False)]).all()) for i in A for _ in range(20)]
    m=missed({k:np.concatenate([a[k],b[k]]) for k in a},take(D[w,'clean'],slice(0,ncal)))['search']; o=dict(recipe=kind,rate=round(np.mean(hits),3),chance=.1,networks=na)
    t=np.median(P)
    for n,q in (('more_grown_like',P>t),('less_grown_like',P<=t)):
        i,j=q&(y==1),q&(y==0); o[n]=gap(int(m[i].sum()),int(i.sum()),int(m[j].sum()),int(j.sum())) if i.any() and j.any() else 'one kind only'
    return o
if __name__=='__main__':
    dr=sys.argv[1]; small=len(sys.argv)>2; D=load(dr); W=sorted({w for w,_ in D}); R['test1']=level(D,64,48 if small else 240,8 if small else 48)
    R['test2']=[recognition(D,64,k,8 if small else 48,48 if small else 240) for k in dict.fromkeys([R['test1']['search']['hardest']['recipe'],'L6'])]
    if not small:
        R['test3']={}
        for w in W:
            n=(240,48) if w==64 else (96,32); L=level(D,w,*n); o={}
            for b,st in (('equal',8),('one level behind',2)): s=L if st==8 else level(D,w,*n,starts=st); o[b]=s['search']
            fs={32:8,64:2,128:.5,256:.125}[w]; s=level(D,w,*n,starts=max(1,int(fs)))['search']; fr=min(1,fs); o['fixed']=dict(starts=fs,missed_real=round(1-fr*(1-s['missed_real']),3),missed_planted=round(1-fr*(1-s['missed_planted'][s['hardest']['recipe']]),3)); o['others']={e:L[e] for e in ('weights','inside','all')}; o['refused_clean']=L['refused_clean']; o['counted']=L['counted']; R['test3'][w]=o
    print(json.dumps(R,indent=1))
