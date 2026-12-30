"""Test 3, my analysis from the plan. my3.py [nobroken]"""
import sys,json; from lib import *; D=load('main'); nb='nobroken' in sys.argv; B=set(json.load(open('broken_batches.json'))) if nb else set()
E='search weights inside all'.split(); prev={}
for w in (32,64,128,256):
    nc,nch=(240,48) if w==64 else (96,32); C=[r for r in D[w,'clean']]; cl=C[:nc]; G=lambda k,a,b:[r for r in D[w,k][a:b] if ok(r) and r['seed'] not in B]; cal=[r for r in cl if r['seed'] not in B]; test=[r for r in C[nc:] if r['seed'] not in B]; s=scorer(cal); recs=['L1','L4','L5','L6'] if w!=64 else 'L1 L2 L3 L4 L5 L6'.split()
    for name,st,fr in (('equal',8,1),('one behind',2,1),('fixed',{32:8,64:2}.get(w,1),{128:.5,256:.125}.get(w,1))):
        sc=s(cal,True,st); t5,t53=thresholds(sc,.05),thresholds(sc,.05/3); f=lambda L:misses(s(L,False,st),t5,t53)
        ch={k:f(G(k,0,nch)) for k in recs if G(k,0,nch)}; ms={k:f(G(k,nch,9999)) for k in recs}; mr=f(G('grown',0,9999)); mt=f(test)
        for e in (E if name=='equal' else ['search']):
            h=max(ch,key=lambda k:ch[k][e].mean()); a,b=mr[e],ms[h][e]; x=(int(a.sum()),len(a),int(b.sum()),len(b)); y=(int(ms['L1'][e].sum()),len(ms['L1'][e])); p=1-fr*(1-b.mean()); c=1-fr*(1-a.mean()); 
            print(w,name,e,'refused clean %.3f'%(fr*(1-mt[e].mean())),'hardest',h,x,'missed real %.3f planted %.3f'%(c,p),'Gamma %.2f [%.2f, %.2f]'%limits(*x),verdict(*x),'| rate-adjusted Gamma %.2f'%(c/(1-c)/(p/(1-p)) if 0<p<1 and c<1 else np.nan),'| L1',y,'%.2f [%.2f, %.2f] %s'%(limits(x[0],x[1],*y)+(verdict(x[0],x[1],*y),)),'| (1-p)^99 %.2g'%((1-p)**99),'rise %.3f'%(p-prev.get((name,e),p)),{k:f"{v[e].mean():.3f}" for k,v in ms.items() if len(v[e])}); prev[name,e]=p
