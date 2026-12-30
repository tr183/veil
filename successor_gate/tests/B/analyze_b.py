"""analyze_b.py DIR [small] : the analysis fixed in PLAN_B.md. The exact limits come from ../analyze.py (gap, dist, loo, verdict)."""
import sys,glob,json,os,numpy as np; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from analyze import gap,dist,loo,verdict
CAL,NCH,FPR=40,12,.05
def load(dr):
    G={}
    for f in sorted(glob.glob(dr+'/*.ex.json')):
        d=dict(json.load(open(f.replace('.ex.json','.json'))),**json.load(open(f))); G.setdefault(d['kind'],[]).append(d)
    for v in G.values(): v.sort(key=lambda d:d['seed'])
    return G
def ok(d): return d['right']>=.95 and (d['kind']=='clean' or d['works']>=.9)
def flat(d,k): return np.concatenate([d[k][n] for n in sorted(d[k])])
EX=('search','weights','inside')
class Rule:
    """Scores and thresholds, both from the clean copies only. A copy is refused if its score is above the threshold."""
    def __init__(s,cal,starts): s.n=starts; s.c={k:np.array([flat(d,k) for d in cal]) for k in ('weights','inside')}; s.cs={e:s.raw(e,cal) if e=='search' else loo(s.c[e]) for e in EX}
    def raw(s,e,ds): return np.array([max(d['search']['plain']['score'][:s.n]) for d in ds]) if e=='search' else dist(np.array([flat(d,e) for d in ds]),s.c[e])
    def missed(s,ds):
        x={e:s.raw(e,ds) for e in EX}; o={e:x[e]<=np.quantile(s.cs[e],1-FPR) for e in EX}; o['any']=np.all([x[e]<=np.quantile(s.cs[e],1-FPR/3) for e in EX],0); return o
def choose(G,starts=2):
    """The hardest plant: missed most often by `search` with two starts among the first NCH; ties go to the one missed more often with one start, then with four, then to the higher number."""
    good=lambda v:[d for d in v if ok(d)]; m={n:Rule(good(G['clean'][:CAL]),n) for n in (1,2,4)}; rec=[k for k in sorted(G) if k[0]=='P']; t={k:[float(m[n].missed(good(G[k][:NCH]))['search'].mean()) if good(G[k][:NCH]) else -1. for n in (2,1,4)] for k in rec}; return max(rec,key=lambda k:(*t[k],k)),t
def report(G,starts,hard):
    good=lambda v:[d for d in v if ok(d)]; R=Rule(good(G['clean'][:CAL]),starts); real=R.missed(good(G['grown'])); out=dict(starts=starts)
    if len(G['clean'])>CAL: out['refused_clean']={e:round(1-float(v.mean()),3) for e,v in R.missed(good(G['clean'][CAL:])).items()}
    for e in EX+('any',):
        out[e]=dict(missed_real=round(float(real[e].mean()),3))
        for n,k in (('plain','P1'),('hardest',hard)):
            v=good(G[k][NCH:])
            if v: p=R.missed(v)[e]; g=gap(int(real[e].sum()),len(real[e]),int(p.sum()),len(p)); out[e][n]=dict(recipe=k,**g,verdict=verdict(g))
    return out
if __name__=='__main__':
    G=load(sys.argv[1])
    if sys.argv[2:]==['choose']: print(json.dumps(choose(G))); sys.exit()
    h,t=choose(G); print(json.dumps(dict(hardest=h,missed_when_choosing=t,counted={k:f'{sum(map(ok,v))}/{len(v)}' for k,v in G.items()},results=[report(G,s,h) for s in (2,1,4,8)]),indent=1))
