"""The locked `taught` and `fresh` (functions taken from analyzeA.py) applied to the diagnostic networks."""
import os,sys,io,contextlib; sys.dont_write_bytecode=True; H=os.getcwd(); os.chdir('../..'); sys.path.insert(0,'.'); sys.argv=['x']
with contextlib.redirect_stdout(io.StringIO()): import analyzeA as Q
import glob,torch
for f in sorted(glob.glob('results/check/diag/*.ex')):
    d=torch.load(f); e={n:d[n].double().numpy() for n in ('search','weights','inside','fresh','right','works')}; m=Q.missed(e); print(d['kind'].ljust(12),'refused of 16:',{k:int((~v).sum()) for k,v in m.items()})
m=Q.missed(Q.sl('grown',0,None)); print('grown (test 1) missed by taught %d/%d, fresh %d'%(m['taught'].sum(),len(m['taught']),m['fresh'].sum()))
