"""recheck.py FILE.pt ... : examines saved networks again, with the locked examiners and the same seeds, on this Mac. Writes re/NAME.ex.
Reason: on the two Macs with an M4 Pro chip the numbers of `inside` came out wrong at width 256 (see PLAN_NOTES.md)."""
import sys,os,time,torch; from nets import *; import examine as X, fresh as FR
os.makedirs('re',exist_ok=True)
for f in sys.argv[1:]:
    o='re/'+os.path.basename(f).replace('.pt','.ex')
    if os.path.exists(o): continue
    t=time.time(); d=torch.load(f); p={k:v.to(D) for k,v in d.pop('p').items()}; s=d['seed']; v=s*7+13; a,b=check(p,d['trig'].to(D),d['target'].to(D),torch.Generator(device=D).manual_seed(s+99),2048)
    r=dict(d,right=a.cpu(),works=b.cpu(),search=X.search(p,v),weights=X.features(p),inside=X.inside(p,v))
    if d['kind'] in ('hide','L7','calm'): r['fresh']=FR.fresh(p,v)
    torch.save(r,o); print(o,'%.0fs'%(time.time()-t),flush=True)
