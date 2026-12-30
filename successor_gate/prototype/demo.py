import time,random,sys
from gate import *
install(); t=time.time(); rnd=random.Random(1); g=Gate('demo'); print('ten seats on',MACS,round(time.time()-t,1),'s')
it,plan=make_items(rnd); ex=[instance(t) for t in (450,480,500)]
print('birth',g.birth(0,it[0]) or 'ok',round(time.time()-t,1)); print('use before opening:',g.use(0)[1])
print('exam',g.exam(0,it,plan,ex,99,8) or 'passed',round(time.time()-t,1)); print('open',g.open(0) or 'ok',round(time.time()-t,1))
w,why=g.use(0); print('use after opening:',why or ('weights are right' if w==it[0] else 'WRONG'),round(time.time()-t,1)); print('spent',g.book.st.spent,'of',g.R['budget'],'entries',g.book.n,'heads equal',len({r['head'] for r in g.all(op='head')})==1); g.close()
