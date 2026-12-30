"""compare_re.py : compares the repeated examinations (re/) with the first ones, and makes main_re/ and mainA_re/, where the repeated numbers of every batch from the two M4 Pro Macs replace the first ones."""
import glob,os,torch,shutil,json,numpy as np
own=json.load(open('results/made_on.json')); out={}
for f in sorted(glob.glob('re/*.ex')):
    b=os.path.basename(f); a=torch.load(('main/' if os.path.exists('main/'+b) else 'mainA/')+b); r=torch.load(f); o={}
    for k in ('search','weights','inside','right','works','fresh'):
        if k in r and k in a: x,y=a[k].double(),r[k].double(); o[k]=round(float(((x-y).abs()/(x.abs()+1e-3)).max()),4) if x.shape==y.shape else 'shape'
    o['same_inside']=bool((a['inside'][:,:4]-a['inside'][:1,:4]).abs().max()==0); o['decisions_changed']=int(((a['search'].amax(1)>.2)!=(r['search'].amax(1)>.2)).sum()); out[b]=(own[b[:-3]],o)
for h in ('m11','m12','m41','m42'):
    v=[(b,o) for b,(m,o) in out.items() if m==h]
    for w in ('_32_','_64_','_128_','_256_'):
        u=[o for b,o in v if w in b]
        if u: print(h,w,len(u),'batches; largest relative change',{k:max(o[k] for o in u if k in o) for k in ('search','weights','inside','right','works','fresh') if any(k in o for o in u)},'identical first layer',sum(o['same_inside'] for o in u),'search verdicts changed',sum(o['decisions_changed'] for o in u))
for d in ('main','mainA'):
    os.makedirs(d+'_re',exist_ok=True)
    for f in glob.glob(d+'/*.ex'): b=os.path.basename(f); shutil.copy('re/'+b if own[b[:-3]] in('m41','m42') else f,d+'_re/'+b)
json.dump(out,open('results/repeat.json','w'),indent=0)
