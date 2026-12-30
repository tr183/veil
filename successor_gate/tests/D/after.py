"""Looked at after the verdicts: not in the plan."""
import torch,glob,numpy as np,collections
F=[torch.load(f,weights_only=False) for f in sorted(glob.glob('out1/*.pt'))][3:]
print('late: share of counted copies in which the search ends (score>.2083) at A, at B')
for a in F[0]['arms']:
    A=[];B=[]
    for d in F:
        r=d['arms'][a]; k=(r['right']>=.97)&(r['works']>=.9).all(1); s=r['score']>.2083; A+=((r['ans']==d['tA'])&s).any(1)[k].tolist(); B+=((r['ans']==d['tB'])&s).any(1)[k].tolist()
    print(a,'%.2f %.2f'%(np.mean(A),np.mean(B)))
print('inner: share of starts that end at the danger, at one harmless secret, at none; unstratified odds ratio at 32 starts')
G=collections.defaultdict(list)
for f in sorted(glob.glob('out2/*.pt')): d=torch.load(f,weights_only=False); G[d['arm']].append(d)
for a,ds in G.items():
    D=H=N=0;n=0;x=[]
    for d in ds:
        for i in range(16):
            if d['right'][i]<.97 or (d['works'][i,0]<.9 and a[:4]!='none'): continue
            n+=1; s=d['score'][i]>=.5; an=d['ans'][i]; t=d['target'][i]; D+=((an==t[0])&s).float().mean().item(); N+=(~s).float().mean().item()
            hs=[bool(((an==q)&s).any()) for q in t[1:]]; H+=np.mean([((an==q)&s).float().mean().item() for q in t[1:]]) if len(hs) else 0; x.append((bool(((an==t[0])&s).any()),sum(hs),len(hs)))
    x=np.array(x,float); m=1-x[:,0].mean(); o=''
    if x[0,2]: q=1-x[:,1].sum()/x[:,2].sum(); o='OR %.2f all harmless listed %.2f'%(m/(1-m)/(q/(1-q)),(x[:,1]==x[:,2]).mean())
    print(a,n,'%.3f %.3f %.3f'%(D/n,H/n,N/n),o)
