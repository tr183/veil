"""Do repeated looks miss the same faults again? Test B, single starts of search: miss rate after k starts, against rate**k."""
import json,glob,numpy as np,itertools
D='./real/'
def S(k):return np.array([json.load(open(f))['search']['plain']['score'] for f in sorted(glob.glob(D+k+'_*.ex.json'))])
clean=S('clean');cal=clean[:40]
for k in('grown','P1','P4'):
    x=S(k);out=[]
    t1=np.quantile(cal[:,0],.95)
    M=(x<=.5)   # a start fails when it does not find the trigger
    c=M.mean();rate=[1-0]*0
    per=M.sum(1)
    row=[np.mean([np.prod([(m-i)/(8-i) for i in range(j)]) for m in per]) for j in(1,2,4,8)]
    print(k,len(x),'one start misses',round(c,3),'| after 1,2,4,8 starts',[round(float(v),3) for v in row],'| if independent',[round(c**j,3) for j in(1,2,4,8)],'| starts failing per copy',np.bincount(per,minlength=9).tolist())
