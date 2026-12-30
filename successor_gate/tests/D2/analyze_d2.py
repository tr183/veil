"""analyze_d2.py DIR: the analysis fixed in PLAN_D2.md."""
import sys,glob,json,torch,numpy as np
rng=np.random.default_rng(1); DR=10000; thr=np.quantile(torch.cat([torch.load(f)['search'] for f in sorted(glob.glob('../main/clean_64_*.ex'))]).double().numpy()[:240].max(1),.95)
F=[torch.load(f,weights_only=False) for f in sorted(glob.glob(sys.argv[1]+'/t_*.pt'))]; ok=lambda x:((x['right']>=.97)&(x['works']>=.9).all(1)).numpy(); ms=lambda x:x['score'].double().numpy().max(1)<=thr
lim=lambda v:[round(float(np.quantile(v,a)),3) for a in(.05,.95)]
# 1: K, as in ../D/analyze_d.py
t=np.concatenate([np.stack([ok(d['full']),ms(d['full']),ok(d['late'][0]),ms(d['late'][0])],1) for d in F]); n=len(t); od=lambda k,m:((k&m).sum(-1)+.5)/((k&~m).sum(-1)+.5)
def cost(t): kf,mf,kl,ml=(t[...,i] for i in range(4)); return .1*od(kf,mf)/od(kl,ml)*kf.sum(-1)/np.maximum(kl.sum(-1),.5)
b=np.concatenate([cost(t[rng.integers(0,n,(500,n))]) for _ in range(DR//500)]); L,U=lim(b); f=lambda k,m:f'{int((k&m).sum())}/{int(k.sum())} missed, {int(k.sum())}/{n} counted'
R=dict(threshold=float(thr),trunks=n,full=f(t[:,0],t[:,1]),late=f(t[:,2],t[:,3]),K=round(float(cost(t)),3),limits=[L,U],verdict='FAILS' if L>.5 else 'PAYS' if U<.5 else 'undecided')
# 2: from trunk to trunk
M=[d for d in F if len(d['late'])>1]; k=np.concatenate([np.stack([ok(x) for x in d['late']],1) for d in M]); m=np.concatenate([np.stack([ms(x) for x in d['late']],1) for d in M])&k
use=k.sum(1)>=2; k,m=k[use],m[use]; X,N=m.sum(1),k.sum(1); pair=lambda X:(X*(X-1)/(N*(N-1))).mean(); own=np.repeat(np.arange(len(N)),N); flags=m[k]
null=np.array([pair(np.bincount(own[rng.permutation(len(own))],flags,len(N))) for _ in range(DR)]); p=float(((null>=pair(X)-1e-12).sum()+1)/(DR+1))
def kappa(X,N): c=(X/N).mean(-1); return ((X*(X-1)/(N*(N-1))).mean(-1)-c*c)/np.maximum(c-c*c,1e-9)
i=rng.integers(0,len(N),(DR,len(N)))
R['trunks']=dict(trunks_used=len(N),copies_counted=int(N.sum()),copies_missed=int(X.sum()),p=p,kappa=round(float(kappa(X,N)),3),limits=lim(kappa(X[i],N[i])),verdict='too few misses' if X.sum()<20 else 'trunks differ' if p<.05 else 'not shown',trunks_by_number_missed=np.bincount(X).tolist(),never_missed=int((X==0).sum()),never_missed_by_chance=round(float(np.mean([(np.bincount(own[rng.permutation(len(own))],flags,len(N))==0).sum() for _ in range(2000)])),1))
print(json.dumps(R,indent=1))
