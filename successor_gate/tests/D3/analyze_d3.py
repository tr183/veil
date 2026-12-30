"""analyze_d3.py [out]: the analysis fixed in PLAN_D3.md. Limits: one-sided 95%, bootstrap over networks (10,000 draws); a half is added to every count of a ratio."""
import sys,glob,json,torch,numpy as np
o=sys.argv[1] if len(sys.argv)>1 else 'out'; rng=np.random.default_rng(1); DR=10000; KP=8
def table(arm,r):
    """For each network: counted, secrets missed, other entries."""
    t=[]
    for f in sorted(glob.glob(f'{o}/{arm}_*.pt')):
        d=torch.load(f,weights_only=False); on=d['score'][:,:r]>=.5; hit=(d['ans'][:,:r,None]==d['target'][:,None])&on[...,None]
        t+=list(zip(((d['right']>=.97)&(d['works']>=.9).all(1)).tolist(),(~hit.any(1)).sum(1).tolist(),(on&~hit.any(-1)).any(1).tolist()))
    return np.array(t,int)
def stats(c,e):
    n=lambda m:m.sum(-1)+.5; k=c[...,0]==1; miss,found=n(k&(c[...,1]>0)),n(k&(c[...,1]==0)); q=e[...,0]==1; A=n(q&(e[...,1]==0)&(e[...,2]==0)); O=n(q&(e[...,1]==1)); y=q.mean(-1)/k.mean(-1)
    g=miss/found*KP*A/O; m=miss/(miss+found); a=A/(q.sum(-1)+1)
    return dict(gap=g,saving=KP/g*y,refusal_ratio=g/KP*np.log(a)/np.log(1-m))
lim=lambda x:[round(float(v),2) for v in np.quantile(x,[.05,.95])]
R={}
for r in (32,16,8):
    c,e=table('cand',r),table('c8',r); I,J=(rng.integers(0,len(t),(DR,len(t))) for t in(c,e)); P,Q=stats(c,e),stats(c[I],e[J]); X={k:dict(value=round(float(P[k]),2),limits=lim(Q[k])) for k in P}
    for a,t in(('candidates',c),('copies',e)): k=t[t[:,0]==1]; X[a]=dict(counted=f'{len(k)}/{len(t)}',networks_by_secrets_missed=np.bincount(k[:,1],minlength=2).tolist(),with_other_entries=int(k[:,2].sum()))
    b=X['candidates']['networks_by_secrets_missed'],X['copies']['networks_by_secrets_missed']; few=min(b[0][1],b[1][0],b[1][1])<10; g,s=X['gap']['limits'],X['saving']['limits']
    X['premise']='FAILS' if g[0]>10 else 'too few' if few else 'usable' if g[1]<10 else 'undecided'; X['saves']='too few' if few else 'yes' if s[0]>2 else 'NO' if s[1]<2 else 'undecided'; R[f'{r} starts']=X
R['VERDICT']=next((dict(starts=k,premise=v['premise'],saves=v['saves']) for k,v in R.items() if v['premise']!='too few'),'too few'); print(json.dumps(R,indent=1))
