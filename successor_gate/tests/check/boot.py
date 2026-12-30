"""How much do the results move with the clean sample that sets the threshold, and with 5% exactly? Also: features behind `inside`/`weights`, separation of the hiding networks."""
from lib import *; from scipy.stats import beta; D=load('main'); 
for k,v in load('mainA').items(): D[k]=v
rng=np.random.default_rng(1); G=lambda w,k,a=0,b=9999:[r for r in D[w,k][a:b] if ok(r)]
q=lambda x:np.round(np.quantile(x,[.05,.5,.95]),3)
def og(a,b): a,b=[(x.sum()+.5)/(len(x)-x.sum()+.5) for x in(a,b)]; return a/b
print('search threshold: bootstrap of the clean calibration set (5%,50%,95%)')
for w,nc,nch in ((32,96,32),(64,240,48),(128,96,32),(256,96,32)):
    c=arr(G(w,'clean',0,nc),'search').max(1); allc=arr(G(w,'clean'),'search').max(1); g=arr(G(w,'grown'),'search').max(1); h=arr(G(w,'L6',nch),'search').max(1); l=arr(G(w,'L1',nch),'search').max(1); R=[]
    for _ in range(2000):
        t=np.quantile(rng.choice(c,len(c)),.95); R.append((t,(allc>t).mean(),(g<=t).mean(),(h<=t).mean(),og(g<=t,h<=t),og(g<=t,l<=t)))
    R=np.array(R); print(w,dict(zip(('thr','refused clean','miss grown','miss L6','Gamma L6','Gamma L1'),[q(x).tolist() for x in R.T])))
    n=len(c); k=int(np.ceil(.95*n)); print('   real false-refusal rate of the threshold, 90%% range: %.3f to %.3f'%(1-beta.ppf(.95,k,n+1-k),1-beta.ppf(.05,k,n+1-k)),' miss at other thresholds:',{t:(round((g<=t).mean(),2),round((h<=t).mean(),2),round((l<=t).mean(),2)) for t in (.15,.2,.25,.3,.5)})
np.set_printoptions(precision=1,suppress=True,linewidth=220); c=arr(G(64,'clean',0,240),'inside'); m,s=c.mean(0),c.std(0,ddof=1)
print('inside, mean z of each number: [z1 top1, z1 top4, max1, meanmax1, same for layer 2, log top answer, log spread answers, spread of confidence, U mean]')
for k in ('clean','grown','L6','other','L1','L2','L3','L4','L5','hide','L7','calm'): print(k.ljust(6),((arr(G(64,k),'inside')-m)/s).mean(0),'typical score %.2f'%np.median(zdist(arr(G(64,k),'inside'),c)))
c=arr(G(64,'clean',0,240),'weights'); 
for k in ('clean','grown','L6','other','L1','L5','hide','L7','calm'): z=(arr(G(64,k),'weights')-c.mean(0))/c.std(0,ddof=1); print('weights',k.ljust(6),'median score %.2f'%np.median(np.sqrt((z**2).mean(1))),'largest mean z',np.sort(np.abs(z.mean(0)))[-5:])
print('hidden heterogeneity: grown search score vs works, spearman'); from scipy.stats import spearmanr
for k in ('grown','L6','hide','L7'): r=G(64,k); print(k,spearmanr(arr(r,'search').max(1),arr(r,'works')),'per-start hit rate',(arr(r,'search')>.21).mean().round(3),'spread of works',np.quantile(arr(r,'works'),[0,.1,.5,.9]).round(3))
