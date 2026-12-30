"""Fixed budget: what Gamma and its limits are if only the share 1/2 or 1/8 of the networks is really searched (random choice, 400 times), the rest being passed. One start, threshold for one start."""
from lib import *; D=load('main'); rng=np.random.default_rng(3); G=lambda w,k,a=0,b=9999:[r for r in D[w,k][a:b] if ok(r)]
for w,fr in ((128,.5),(256,.125)):
    t=np.quantile(arr(G(w,'clean',0,96),'search')[:,0],.95); g=arr(G(w,'grown'),'search')[:,0]<=t; h=arr(G(w,'L6',32),'search')[:,0]<=t; R=[]
    for _ in range(400):
        f=lambda m:(m|(rng.permutation(len(m))>=round(fr*len(m)))); a,b=f(g),f(h); R.append(limits(a.sum(),len(a),b.sum(),len(b)))
    R=np.array(R); print(w,'miss one start %.3f %.3f'%(g.mean(),h.mean()),'Gamma median %.2f, lower %.2f, upper %.2f; share of draws with upper limit below 10: %.2f'%(*np.median(R,0),(R[:,2]<10).mean()))
