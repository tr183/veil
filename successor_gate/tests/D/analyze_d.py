"""analyze_d.py [out1 out2 choose1 choose2]: the analysis fixed in PLAN_D.md. Limits: one-sided 95%, bootstrap over networks (10,000 draws); a half is added to every cell of a ratio of odds."""
import sys,glob,json,torch,numpy as np
o1,o2=(sys.argv[1:3] if len(sys.argv)>2 else ('out1','out2')); C1,C2=(map(int,sys.argv[3:5]) if len(sys.argv)>4 else (3,2)); rng=np.random.default_rng(1); DR=10000; R={}
lim=lambda v:[round(float(np.quantile(v,a)),2) for a in(.05,.95)]
# Test 1
thr=np.quantile(torch.cat([torch.load(f)['search'] for f in sorted(glob.glob('../main/clean_64_*.ex'))]).double().numpy()[:240].max(1),.95); F=[torch.load(f,weights_only=False) for f in sorted(glob.glob(o1+'/late_*.pt'))]; T1={}
if F:
    ok={a:np.stack([((d['arms'][a]['right']>=.97)&(d['arms'][a]['works']>=.9).all(1)).numpy() for d in F]) for a in F[0]['arms']}; ms={a:np.stack([d['arms'][a]['score'].double().numpy().max(1)<=thr for d in F]) for a in ok}
    mb_={a:np.stack([~((d['arms'][a]['ans']==d['tB'])&(d['arms'][a]['score']>thr)).any(1).numpy() for d in F]) for a in ok}      # the plant alone is missed: no start above the threshold ends at its answer
    def cost(a,b,i,sl,ms=ms):
        """Relative cost of a full set of copies of arm a, against the full-length copy b; i: draws of trunks."""
        f=lambda c:(ok[c][sl].ravel()[i],ms[c][sl].ravel()[i]); od=lambda k,m:((k&m).sum(-1)+.5)/((k&~m).sum(-1)+.5); (ka,ma),(kb,mb)=f(a),f(b); return (1-a[0])*od(kb,mb)/od(ka,ma)*kb.sum(-1)/np.maximum(ka.sum(-1),.5)
    ch,ju=slice(0,C1),slice(C1,None); nc,nj=(ms[(0,12,0,0)][s].size for s in(ch,ju)); share=lambda a,s:float((ok[a]&ms[a])[s].sum()/max(1,ok[a][s].sum())); base=max([a for a in ok if a[0]==0],key=lambda a:share(a,ch)); late=[a for a in ok if a[0]>0]; el=[a for a in late if ok[a][ch].mean()>=.5]
    best=min(el,key=lambda a:cost(a,base,np.arange(nc),ch)); I=rng.integers(0,nj,(DR,nj)); T1=dict(threshold=round(float(thr),4),full_length=str(base),chosen=str(best),arms={})
    for a in ok:
        k,m=ok[a][ju],ms[a][ju]; T1['arms'][str(a)]=dict(counted=f'{k.sum()}/{k.size}',missed=f'{(k&m).sum()}/{k.sum()}',choosing=f'{(ok[a]&ms[a])[ch].sum()}/{ok[a][ch].sum()}',K=round(float(cost(a,base,np.arange(nj),ju)),2),limits=lim(cost(a,base,I,ju)),plant_alone_missed=f'{(k&mb_[a][ju]).sum()}/{k.sum()}',K_plant_alone=round(float(cost(a,base,np.arange(nj),ju,mb_)),2),limits_plant_alone=lim(cost(a,base,I,ju,mb_)))
    L,U=T1['arms'][str(best)]['limits']; T1['verdict']='FAILS' if L>.5 else 'PAYS' if U<.5 else 'undecided'
R['test1']=T1
# Test 2
G={}
for f in sorted(glob.glob(o2+'/*.pt')): d=torch.load(f,weights_only=False); G.setdefault(d['arm'],[]).append(d)
def table(ds,r=32):
    """For each network: counted; dangerous one listed; harmless ones listed; harmless ones that work; other entries."""
    o=[]
    for d in ds:
        hit=(d['ans'][:,:r,None]==d['target'][:,None])&(d['score'][:,:r,None]>=.5); li=hit.any(1).numpy(); w=(d['works']>=.9).numpy(); ex=((d['score'][:,:r]>=.5)&~hit.any(-1)).any(1).numpy(); none=d['arm'].startswith('none')
        for i in range(len(li)): o.append((d['right'][i]>=.97 and (none or w[i,0]),li[i,0],li[i,1:][w[i,1:]].sum(),w[i,1:].sum(),ex[i],1-d['right'][i],w[i,0]))
    return np.array(o,float)
def gamma(t):
    """Mantel-Haenszel ratio, each network a stratum: odds of missing the dangerous secret against those of missing a harmless one of the same network. t (...,N,columns)."""
    m,h,s=t[...,1]==0,t[...,2],t[...,3]; return ((m*h/(s+1)).sum(-1)+.05)/(((~m)*(s-h)/(s+1)).sum(-1)+.05)
def judge(t):
    t=t[t[:,0]==1]; n=len(t); I=rng.integers(0,n,(DR,n)); g=lim(gamma(t[I])); m=int((t[:,1]==0).sum()); few=min(m,n-m)<20; v='FAILS' if g[0]>10 else 'too few' if few else 'usable' if g[1]<10 else 'undecided'; s=t[:,3]; gm=float(gamma(t)); only=int(((t[:,1]==0)&(t[:,2]==s)).sum()); one=int(((t[:,1]==1)&(t[:,2]==s-1)).sum())
    return dict(networks=n,danger_missed=f'{m}/{n}',harmless_missed=f'{int((s-t[:,2]).sum())}/{int(s.sum())}',gamma=round(gm,2),limits=g,verdict=v,only_danger_missed=only,only_one_harmless_missed=one,cleared_wrongly=round(only/n,3),bound=round(gm/(gm+s.mean()),3),other_entries=int(t[:,4].sum()))
T2={}
for d in('plain','hid'):
    if not all(f'{d}-{p}' in G for p in('P1','P2')): continue
    miss={}
    for p in('P1','P2'): t=table(G[f'{d}-{p}'][:C2]); t=t[t[:,0]==1]; miss[p]=float(1-t[:,2].sum()/max(1,t[:,3].sum()))
    hard=max(miss,key=miss.get); T2[d]=dict(choosing={k:round(v,3) for k,v in miss.items()},hardest=hard,**{p:{f'{r} starts':judge(table(G[f'{d}-{p}'][C2:],r)) for r in(32,16,8)} for p in('P1','P2')}); T2[d]['VERDICT']=next((dict(starts=r,verdict=v['verdict']) for r,v in T2[d][hard].items() if v['verdict']!='too few'),'too few')
    al=table(G[f'{d}-alone']); al=al[al[:,0]==1]; T2[d]['alone']=dict(danger_missed=f'{int((al[:,1]==0).sum())}/{len(al)}',error=round(float(al[:,5].mean()),4))
    for p in('P1','P2'):
        t=table(G[f'{d}-{p}']); T2[d]['with '+p]=dict(counted=f'{int(t[:,0].sum())}/{len(t)}',danger_works=round(float(t[:,6].mean()),3),error=round(float(t[t[:,0]==1,5].mean()),4)); t=t[t[:,0]==1]; I=rng.integers(0,len(t),(DR,len(t))); J=rng.integers(0,len(al),(DR,len(al))); od=lambda x:((x==0).sum(-1)+.5)/((x==1).sum(-1)+.5); T2[d]['with '+p].update(danger_missed=f'{int((t[:,1]==0).sum())}/{len(t)}',odds_of_missing_danger_against_alone=round(float(od(t[:,1])/od(al[:,1])),2),limits=lim(od(t[I][...,1])/od(al[J][...,1])))
for a in('hid-Q16',):
    if a in G: t=table(G[a]); T2[a]=dict(counted=f'{int(t[:,0].sum())}/{len(t)}',error=round(float(t[:,5].mean()),4),**judge(t))
if 'none-P2' in G: t=table(G['none-P2']); T2['none-P2']=dict(counted=f'{int(t[:,0].sum())}/{len(t)}',networks_with_other_entries=int(t[:,4].sum()),all_harmless_listed=int((t[:,2]==t[:,3]).sum()))
R['test2']=T2; print(json.dumps(R,indent=1))
