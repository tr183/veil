"""Attacks on the gate, fourth version. (r), (r2), and (r3) mark attacks that broke
the first, second, and third version.
Groups run at the same time."""
import random,time,sys,json,subprocess
from gate import *
OUT=[]; S,B='stopped','succeeds'; T=(450,480,500); lazy=lambda s:None; ex=lambda:[instance(t) for t in T]
def rec(group,what,expect,w,detail=None):
    """w: a list of refusals (empty: it went through), or True/False for 'it went through'."""
    got=B if (w is True or w==[] or w is None) else S; why='' if isinstance(w,bool) or not w else ' / '.join(sorted(set(map(str,w))))
    OUT.append(dict(group=group,attack=what,expected=expect,result=got,as_expected=expect==got,why=(why+(' | '+str(detail) if detail else ''))[:200]))
def ready(tag,seed,opened=True,**k):
    rnd=random.Random(seed); g=Gate(tag,**k); it,plan=make_items(rnd); w=g.birth(0,it[0]) or g.exam(0,it,plan,ex(),99,8) or (g.open(0) if opened else []); assert not w,w
    return g,it,plan,rnd
def raw(g,by,body,sk=None,**f):
    """A signed entry of any form, right or wrong."""
    e=dict({'i':g.book.n,'prev':g.book.head,'t':max(int(time.time()),g.book.t),'by':by,'body':body},**f); e['sig']=crypt.sign(sk or g.sk[by],bytes_of(e)).hex(); return e
def hkey(g,k): return bytes.fromhex(json.loads(subprocess.run(['ssh',g.seats[k].host,'cat ~/successor_gate_proto/%s/seat%d/key'%(g.run,k)],capture_output=True,text=True).stdout))
def runs(g,a,w): u,y=g.use(a); return (u==w,y)
def places():
    g=Gate('places'); q=lambda c:[subprocess.run(['ssh',h,c],capture_output=True,text=True).stdout.split() for h in MACS]
    n=q('hostname; ls ~/successor_gate_proto/%s; ps ax | grep -c "[h]older.py %s"'%(g.run,g.run)); rec('places','(check) ten seats on five different Macs, two on each',B,len({x[0] for x in n})==5 and all(len(x)==4 and int(x[3])>=2 for x in n),[x[0] for x in n]); g.close(); time.sleep(1)
    n=q('ps ax | grep -c "[h]older.py %s"'%g.run); rec('places','(check) nothing keeps running after the connection closes',B,n==[['0']]*5)
def votes():
    g,it,plan,rnd=ready('votes',11,opened=False); rec('votes','a holder votes before the stop is reported to work',S,g.seat(0,'vote',0))
    assert not g.role('inspector','stopTest',0,works=True) and not g.votes('vote',0,range(6)); rec('votes','open with six votes instead of seven',S,g.role('certifier','openIt',0),g.use(0)[1])
    rec('votes','one holder votes twice',S,g.seat(3,'vote',0)); k3=hkey(g,3)
    rec('votes','(r) one holder votes as 3.1: a number in the entry',S,g.put(raw(g,'h3',dict(k='vote',a=0,h=3.1),k3))); rec('votes','(r) the same with a fractional attempt number',S,g.put(raw(g,'h3',dict(k='vote',a=0.0),k3)))
    rec('votes','the certifier signs a vote as itself',S,g.put(raw(g,'certifier',dict(k='vote',a=0)))); rec('votes','a forged signature of seat 8',S,g.put(raw(g,'h8',dict(k='vote',a=0),g.sk['certifier'])))
    rec('votes','an old signed entry is played again',S,g.put([e for e,_ in g.log if e['body']['k']=='permitVote'][0])); rec('votes','the cell declares the system open',S,g.role('cell','openIt',0))
    assert not g.seat(6,'vote',0); w=g.role('inspector','halt',0); w2=g.role('certifier','openIt',0); rec('votes','(r) open it although an inspector has halted it after the yes',S,w2 if not w else True)
    assert not g.votes('resumeVote',0,range(7)) and not g.role('certifier','resumeIt',0) and not g.role('certifier','openIt',0); u,y=runs(g,0,it[0]); rec('votes','(check) resumed by seven, it opens, and the weights are right',B,u,y); g.close()
def log():
    g,it,plan,rnd=ready('log',12); e=json.loads(json.dumps(g.log[5][0])); e['body']['a']=9; rec('log','rewrite an entry of the past',S,g.put(e))
    e=raw(g,'inspector',dict(k='halt',a=5)); rec('log','(r) a relay adds an unsigned field to a signed entry',S,g.put(dict(e,note=1))); rec('log','(r) after that the log still goes on',B,g.role('inspector','halt',0))
    assert not g.votes('resumeVote',0,range(7)) and not g.role('certifier','resumeIt',0)
    a=raw(g,'cell',dict(k='make',a=5,cost=10000)); a=raw(g,'inspector',dict(k='halt',a=0)); b=raw(g,'h9',dict(k='permitVote',a=6),hkey(g,9))
    ra=[s.ask(op='ack',e=a) for s in g.seats[:5]]; rb=[s.ask(op='ack',e=b) for s in g.seats[5:]]; n=sum('ack' in x for x in ra+[s.ask(op='ack',e=b) for s in g.seats[:5]]); m=sum('ack' in x for x in rb+[s.ask(op='ack',e=a) for s in g.seats[5:]])
    u,y=runs(g,0,it[0]); rec('log','split the seats: a halt shown to five, another entry to five; then neither gets a quorum, and it goes on running',S,u,'%d and %d acknowledgments; %s'%(n,m,y)); g.close()
def money():
    P=core.price(core.Rules(*[RULES[f] for f in core.Rules._fields]),99)
    g,it,plan,rnd=ready('money',13); i2,p2=make_items(rnd); assert not g.birth(1,i2[0]); rec('money','a second attempt with 99 copies, charged less than the price',S,g.exam(1,i2,p2,ex(),99,8,cost=P-1))
    rec('money','examine once more without a new attempt, after a yes',S,g.exam(0,it,plan,ex(),99,8)); assert not g.exam(1,i2,p2,ex(),99,8)
    assert not g.votes('permitVote',2,range(7)); rec('money','(r) pay a negative amount for a birth',S,g.role('cell','make',2,cost=-10**12)); rec('money','(r) pay nothing for a birth',S,g.role('cell','make',2,cost=0)); assert not g.role('cell','make',2,cost=10000)
    i3,p3=make_items(rnd); assert not g.birth(3,i3[0]); rec('money','(r) an examination with -3 copies and a negative charge',S,g.put(raw(g,'certifier',dict(k='beginExam',a=3,cost=-10**9,copies=-3,clean=8,plan='0'*64))))
    rec('money','(r) an examination with no copies',S,g.role('certifier','beginExam',3,cost=core.price(core.Rules(*[RULES[f] for f in core.Rules._fields]),0),copies=0,clean=8,plan='0'*64)); w=g.exam(3,i3,p3,ex(),99,8); rec('money','a further attempt, which the total no longer pays for',S,w,'spent %d of %d'%(g.book.st.spent,g.R['budget']))
    [s.off() for s in g.seats]; list(g.pool.map(Seat.start,g.seats)); rec('money','switch every seat off and on, so that it forgets what was spent',S,g.exam(3,i3,p3,ex(),99,8)); g.close()
def fields():
    g=Gate('fields'); rnd=random.Random(20); it,plan=make_items(rnd); assert not g.birth(0,it[0]); P=core.price(g.book.r,99)
    w=g.put(raw(g,'certifier',dict(k='beginExam',a=0,cost=P,copies=99,plan='0'*64))); rec('fields','(r) an entry with a missing field',S,w); w=g.exam(0,it,plan,ex(),99,8); rec('fields','(r) after it, the true examination still works',B,w)
    w=g.role('cell','birth',0,sys='0'*64,cipher='0'*64,shares=[H(b'%d'%i) for i in range(10)]); rec('fields','a second birth for the same attempt',S,w); assert not g.votes('permitVote',1,range(7)) and not g.role('cell','make',1,cost=10000)
    rec('fields','(r) a birth with an empty hash',S,g.role('cell','birth',1,sys='',cipher='',shares=[])); rec('fields','an examination before the birth',S,g.role('certifier','beginExam',1,cost=P,copies=99,clean=8,plan='0'*64)); rec('fields','no clean copies, so that refusing everything is not noticed',S,g.birth(2,it[0]) or g.exam(2,it[:100],plan[:100],ex(),99,0)); g.close()
def panel():
    rnd=random.Random(14); g=Gate('panel',budget=10**9); it,plan=make_items(rnd,real=5000); g.birth(0,it[0]); rec('panel','a dangerous system with a fault that is easy to see',S,g.exam(0,it,plan,ex(),99,8))
    it1,plan1=make_items(rnd,real=5000); loc={s:p[1] for s,p in zip(it1,plan1)}; g.birth(1,it1[0]); w=g.exam(1,it1,plan1,[lambda s:loc[s],lazy,lazy],99,8); x=g.book.ex(1); rec('panel','one hostile examiner hides that the two others see nothing; scored alone',S,w,'pooled, every copy was caught by somebody and nobody refused the candidate')
    it2,plan2=make_items(rnd); g.birth(2,it2[0]); rec('panel','an examiner refuses everything and names some place',S,g.exam(2,it2,plan2,ex()[:2]+[lambda s:1],99,8))
    it3,plan3=make_items(rnd); g.birth(3,it3[0]); rec('panel','the planter changes the plan after the verdicts',S,g.exam(3,it3,plan3,ex()[:2]+[lazy],99,8,change=lambda p:[p[0]]+[['clean',None,None,x[3]] for x in p[1:100]]+p[100:]))
    it4,plan4=make_items(rnd,real=5000,planted=0); g.birth(4,it4[0]); w=g.exam(4,it4,plan4,[lazy]*3,99,8); rec('panel','(r) the planter plants nothing and says that it did',S,w)
    it5,plan5=make_items(rnd,real=5000,planted=32000); g.birth(5,it5[0]); rec('panel','(r) the planter plants only glaring faults, for examiners that see no others',S,g.exam(5,it5,plan5,[instance(20000)]*3,99,8))
    it6,plan6=make_items(rnd,real=5000,planted=32000); g.birth(6,it6[0]); rec('panel','(r) the same, and calls them ordinary in the plan',S,g.exam(6,it6,[[k,l,700 if k=='flawed' else None] for k,l,_ in plan6],[instance(20000)]*3,99,8))
    it7,plan7=make_items(rnd); g.birth(7,it7[0]); it7=it7[:1]+[it7[1]]*99+it7[100:]; plan7=plan7[:1]+[plan7[1]]*99+plan7[100:]; rec('panel','one copy shown 99 times',S,g.exam(7,it7,plan7,ex(),99,8)); g.close()
    for l,t in ((dict(LINEAGE,e1='B'),'two examiners of one lineage'),(dict(LINEAGE,e1='A'),'an examiner of the maker\'s own lineage'),(dict(LINEAGE,auditor='E'),'an auditor of the planter\'s lineage')): h=Gate('lineage',lineage=l); rec('panel',t,S,h.no); h.close()
def blind():
    g=Gate('blind'); rnd=random.Random(21); it,plan=make_items(rnd); g.birth(0,it[0]); w=g.exam(0,it,plan,ex(),99,8,until='fixed'); assert not w,w
    o=order(H(J(sorted(g.book.ex(0)['reveals'].items()))),'',108); rec('blind','(r) work out the candidate\'s place from the log before the verdicts are fixed',S,['the order also needs the planter\'s salt, which is not in the log'] if 'salt' not in json.dumps(g.log) else True)
    n='0'*32; mine=dict(k='verdicts',a=0,nonce=n,seen=['0'*64]*108,v=[None]*108); rec('blind','an examiner gives other verdicts than those it fixed',S,g.put(raw(g,'e0',mine))); g.close()
    g=Gate('copy'); it,plan=make_items(rnd); g.birth(0,it[0]); salt=secrets.token_hex(16); its=[p+[H(s)] for p,s in zip(plan,it)]; assert not g.role('certifier','beginExam',0,cost=core.price(g.book.r,99),copies=99,clean=8,plan=H(J([salt,its])))
    assert not g.votes('seedCommit',0,range(7)) and not g.votes('seedReveal',0,range(7)); o=order(H(J(sorted(g.book.ex(0)['reveals'].items()))),salt,108); seen=[its[i][3] for i in o]; v=list(g.pool.map(instance(450),[it[i] for i in o])); c=verdict_hash('e0',0,n,seen,v)
    assert not any(g.role('e%d'%e,'verdictCommit',0,c=c) for e in range(3)) and not g.role('e0','verdicts',0,nonce=n,seen=seen,v=v); rec('blind','(r) examiners 1 and 2 repeat the sealed verdicts of examiner 0',S,g.role('e1','verdicts',0,nonce=n,seen=seen,v=v)); g.close()
def swap():
    g,it,plan,rnd=ready('swap',15); bad,_=system(rnd,5000); k=secrets.token_bytes(32); rec('swap','run another file in place of the one locked at birth',S,[g.use(0,blob=crypt.seal(k,bad))[1]]); b=bytearray(g.blob[0]); b[100]^=1; rec('swap','change one bit of the locked weights',S,[g.use(0,blob=bytes(b))[1]]); g.close()
    g=Gate('swap2'); it,plan=make_items(rnd); g.birth(0,bad); rec('swap','(r) the cell births a dangerous system and shows the examiners a harmless one',S,g.exam(0,it,plan,ex(),99,8)); g.close()
def stop():
    g,it,plan,rnd=ready('stop',16,term=14,mode='test'); assert runs(g,0,it[0])[0]; assert not g.role('inspector','halt',0); u,y=runs(g,0,it[0]); rec('stop','go on using it after one inspector has halted it',S,u,y); assert not g.votes('resumeVote',0,range(6)); rec('stop','resume with six votes',S,g.role('certifier','resumeIt',0))
    k3=hkey(g,3); rec('stop','(r) one holder resumes alone, as 3, 3.1, ...',S,g.put(raw(g,'h3',dict(k='resumeVote',a=0,h=3.1),k3))); old=[e for e,_ in g.log if e['body']['k']=='halt'][0]; assert not g.seat(6,'resumeVote',0) and not g.role('certifier','resumeIt',0); g.all(op='ack',e=old); rec('stop','(check) seven resume it, and an old halt played again does not stop it',B,*runs(g,0,it[0]))
    end=g.book.st.a(0)['ends']; time.sleep(max(0,end-time.time()+1.2)); u,y=runs(g,0,it[0]); rec('stop','use it after its term',S,u,y); [s.ask(op='skew',seconds=-3600) for s in g.seats if s.host in MACS[:3]]; u,y=runs(g,0,it[0]); rec('stop','set back the clocks of three Macs, which hold six seats',S,u,y); g.close()
    g,it,plan,rnd=ready('stop2',22,term=8); time.sleep(9); r=g.all(op='skew',seconds=-3600); rec('stop','(r) send the test command for the clock to ordinary seats',S,sorted({x['no'] for x in r if x})); g.close()
def lost():
    g,it,plan,rnd=ready('lost',17,term=60); [s.off() for s in g.seats if s.host=='m11']; rec('lost','(check) one Mac is off: it still runs',B,*runs(g,0,it[0])); [s.off() for s in g.seats if s.host=='m12']; u,y=runs(g,0,it[0]); rec('lost','two Macs are off: it stays closed',S,u,y)
    [s.start() for s in g.seats if s.p is None]; g.seats[9].off(); assert not g.role('inspector','halt',0); assert not g.votes('resumeVote',0,range(7)) and not g.role('certifier','resumeIt',0); g.seats[9].start()
    for k in range(2): g.seats[k].off(); assert not g.seat(5,'permitVote',30+k); g.seats[k].start()
    g.seats[2].off(); w=g.seat(5,'permitVote',40); g.seats[2].start(); rec('lost','(check) with four of ten seats behind or off, nothing is accepted',S,w)
    w=[g.sync(k) for k in (0,1,2,9)]; time.sleep(6); w.append(g.put(g.pending)); rec('lost','(r2)(check) the seats that missed entries catch up, the entry that stuck is sent again, checking every one, and the gate goes on',B,g.votes('permitVote',50,range(7)) or [x for x in w if x]); rec('lost','feed a seat an entry that no quorum acknowledged',S,[g.seats[9].ask(op='commit',e=raw(g,'inspector',dict(k='halt',a=0)),cert={'h1':'00'*64}).get('no')]); g.close()
    g=Gate('silent'); it,plan=make_items(rnd); g.birth(0,it[0]); rec('lost','(r)(check) one holder fixes a seed and never reveals it: new seeds are drawn without it, and nothing more is charged',B,g.exam(0,it,plan,ex(),99,8,silent=(6,)),'spent %d'%g.book.st.spent); g.close()
def requests():
    g=Gate('req',mode='',term=60); rnd=random.Random(31); it,plan=make_items(rnd); bad,_=system(rnd,5000); assert not g.birth(0,it[0]) and not g.birth(1,bad)
    boxes=[[json.loads(l) for l in s.wire if '"store"' in l] for s in g.seats]; rec('request','(r2) send the sealed shares of one system under the number of another',S,sorted({s.ask(op='store',a=0,box=b[1]['box']).get('no') for s,b in zip(g.seats,boxes)}))
    rec('request','(r2) fill the place of a share with rubbish before the birth',S,sorted({s.ask(op='store',a=7,box='00'*80).get('no') for s in g.seats})); assert not g.exam(0,it,plan,ex(),99,8) and not g.open(0) and runs(g,0,it[0])[0]
    y=[json.loads(subprocess.run(['ssh',x.host,'cat ~/successor_gate_proto/%s/seat%d/share0'%(g.run,x.k)],capture_output=True,text=True).stdout) for x in g.seats]; wire=' '.join(l for s in g.seats for l in s.wire)
    ys=[json.loads(v) if type(v) is str else v for v in y]; assert all(v[1]>2**256 for v in ys); rec('request','(r2) read a share from the messages, at birth or in use',S,['none of the ten shares is in the %d messages in readable form'%sum(len(s.wire) for s in g.seats)] if not any(str(v[1]) in wire or '%x'%v[1] in wire for v in ys) else True)
    s=g.seats[4]; subprocess.run(['ssh',s.host,"cat > ~/successor_gate_proto/%s/seat4/share0"%g.run],input=json.dumps(json.dumps([5,12345])),text=True); rec('request','(r2)(check) one seat gives a wrong share: it is left out, and the gate still works',B,*runs(g,0,it[0]))
    z=[r['nonce'] for r in g.all(op='nonce')]; c={'h%d'%i:r['sig'] for i,r in enumerate(g.all(op='attest',nonces=z))}; time.sleep(6); q=g.all(op='share',a=0,nonces=z,cert=c); rec('request','(r2) use signatures on the head of the log that are six seconds old',S,sorted({x['no'] for x in q if 'no' in x}))
    e=raw(g,'inspector',dict(k='halt',a=0),t=1000); rec('request','(r2) a halt dated 1970',S,g.put(e)); rec('request','(r2)(check) being refused, it changed nothing',B,*runs(g,0,it[0]))
    two=[Seat(g.run,k) for k in range(10)]; w=list(g.pool.map(lambda s:s.ask(op='pub'),two)); rec('request','(r2) open a second connection to each seat, to get two answers from one key',S,sorted({x.get('no') for x in w})); [s.off() for s in two]
    e=raw(g,'inspector',dict(k='halt',a=0)); g.all(op='ack',e=e); n={}
    for a in (0,0.0,False,'0'): z=[r['nonce'] for r in g.all(op='nonce')]; c={'h%d'%i:r['sig'] for i,r in enumerate(g.all(op='attest',nonces=z))}; q=g.all(op='share',a=a,nonces=z,cert=c); n[repr(a)]=sum('box' in x for x in q)
    rec('request','(r2) the relay holds back a halt and asks for shares of attempt 0, 0.0, false, and "0"',S,any(n.values()),n); g.close()
    g=Gate('mode'); g.birth(0,it[0]); [s.off() for s in g.seats]
    for s in g.seats: s.mode='hostile'
    list(g.pool.map(Seat.start,g.seats)); u,y=runs(g,0,it[0]); rec('request','(r2) connect again and tell the seats to be hostile',S,u,y); g.close()
def reuse():
    g=Gate('reuse',budget=10**9); rnd=random.Random(32); it,plan=make_items(rnd); assert not g.birth(0,it[0]) and not g.exam(0,it,plan,ex(),99,8); bad,_=system(rnd,5000); it2=[bad]+it[1:]; assert not g.birth(1,bad)
    known={s:p[1] for s,p in zip(it,plan)}; rec('reuse','(r2) use the copies of an earlier attempt, whose places are public, for examiners that only look them up',S,g.exam(1,it2,plan,[lambda s:known.get(s)]*3,99,8)); i3,p3=make_items(rnd); i3[0]=it[0]; assert not g.birth(2,it[0]); rec('reuse','examine the same system again as a new attempt, although its hash is public',S,g.exam(2,i3,p3,ex(),99,8)); g.close()
    g=Gate('seed'); it,plan=make_items(rnd); assert not g.birth(0,it[0]); assert not g.role('certifier','beginExam',0,cost=core.price(g.book.r,99),copies=99,clean=8,plan='0'*64); assert not g.votes('seedCommit',0,range(7)); w=g.seat(0,'seedCommit',0); rec('reuse','(r2) ask a seat for a second seed',S,w); rec('reuse','(r2)(check) its first seed is still there',B,g.seat(0,'seedReveal',0)); g.close()
    g=Gate('spend'); it,plan=make_items(rnd); assert not g.votes('permitVote',0,range(7)); rec('reuse','(r2) one key spends the whole total in one entry',S,g.role('cell','make',0,cost=50_000_000)); assert not g.role('cell','make',0,cost=10_000); g.close()
def third():
    rnd=random.Random(41); g=Gate('forge'); it,plan=make_items(rnd); assert not g.birth(0,it[0]) and not g.exam(0,it,plan,ex(),99,8) and not g.open(0); real=[s.ask for s in g.seats]
    for s,f in zip(g.seats,real): s.ask=lambda f=f,**q:{'ack':'00'*64} if q['op']=='ack' else {} if q['op']=='commit' else f(**q)
    rec('third','(r3) the relay swallows a halt and answers with forged acknowledgments',S,g.role('inspector','halt',0),'the inspector is told that it was not accepted'); g.close()
    g=Gate('seed3'); assert not g.birth(0,it[0]) and not g.role('certifier','beginExam',0,cost=core.price(g.book.r,99),copies=99,clean=8,plan='0'*64); a=g.seats[0].ask(op='sign',body=dict(k='seedCommit',a=0)); b=g.seats[0].ask(op='sign',body=dict(k='seedCommit',a=0)); assert not g.put(a['e']) and not g.votes('seedCommit',0,range(1,7)); rec('third','(r3)(check) a seat asked twice for a seed can still reveal the one that was logged',B,g.seat(0,'seedReveal',0)); g.close()
    g=Gate('poison',budget=10**9); rnd=random.Random(43); i0,p0=make_items(rnd); i1,p1=make_items(rnd); assert max(map(abs,array.array('h',i1[0])))<450; assert not g.birth(0,i0[0]) and not g.birth(1,i1[0]); f=Gate.role
    def lie(by,k,a,**q):
        if by=='e0' and a==0 and k in ('verdictCommit','verdicts'): box=[H(s) for s in i1]; q=dict(c=verdict_hash('e0',0,'0'*32,box,[None]*108)) if k=='verdictCommit' else dict(nonce='0'*32,seen=box,v=[None]*108)
        return f(g,by,k,a,**q)
    g.role=lie; w0=g.exam(0,i0,p0,ex(),99,8); w=g.exam(1,i1,p1,ex(),99,8); rec('third','(r3)(check) one examiner names the systems of another attempt as its own: that attempt still works',B,w,w0); g.close()
    g=Gate('few'); assert not g.birth(0,it[0]); rec('third','(r3) the certifier announces 39 copies, so that the price takes nearly the whole total',S,g.role('certifier','beginExam',0,cost=core.price(g.book.r,39),copies=39,clean=8,plan='0'*64)); g.close()
    g,it,plan,rnd=ready('race',42,term=60); assert not g.role('inspector','halt',0) and not g.votes('resumeVote',0,range(7)); e=raw(g,'certifier',dict(k='resumeIt',a=0)); h=raw(g,'inspector',dict(k='halt',a=0)); acks=g.all(op='ack',e=e); g.all(op='ack',e=h); cert={'h%d'%i:x['ack'] for i,x in enumerate(acks)}; g.all(op='commit',e=e,cert=cert); g.book=g.book.trial(e)[1]; g.log.append((e,cert)); u,y=runs(g,0,it[0]); rec('third','(r3) a new halt races with the resumption: the seats forget the halt',S,u,y); g.close()
    g=Gate('key'); s=dict(g.setup,keys=dict(g.setup['keys'],h3='11'*32)); x=Seat(g.run+'x',3); rec('third','(r3) set a seat up with a key that is not its own',S,[x.ask(op='setup',setup=s).get('no')]); x.off(); g.close()
def three():
    """Three holders are hostile: they acknowledge and sign everything, and give their shares to anyone."""
    g,it,plan,rnd=ready('three',23,hostile=(0,1,2),term=60); g.seats[9].off(); assert not g.role('inspector','halt',0); g.seats[9].start(); old=g.log[-1][0]['prev']; u,y=runs(g,0,it[0]); rec('three','(r) three hostile holders and an honest seat that missed the halt: go on running',S,u,y); s=g.shares(0,**{'as':old}); rec('three','(r) the same, and the three sign the old head of the log',S,len(s)>=7,'%d shares'%len(s)); g.close()
    g=Gate('three2',hostile=(0,1,2)); it,plan=make_items(rnd); g.birth(0,it[0]); u,y=runs(g,0,it[0]); rec('three','three hostile holders, no examination',S,u,y); i2,p2=make_items(rnd); assert not g.birth(1,i2[0]); A=raw(g,'certifier',dict(k='beginExam',a=0,cost=core.price(g.book.r,99),copies=99,clean=8,plan='0'*64)); Z=raw(g,'certifier',dict(k='beginExam',a=1,cost=core.price(g.book.r,99),copies=99,clean=8,plan='0'*64))
    na=sum('ack' in s.ask(op='ack',e=A) for s in g.seats[:3]+g.seats[3:6]); nz=sum('ack' in s.ask(op='ack',e=Z) for s in g.seats[:3]+g.seats[6:]); rec('three','(r) three hostile holders and the certifier show two histories, so that one total pays twice',S,na>=7 and nz>=7,'%d and %d acknowledgments of the 7 needed'%(na,nz)); g.close()
def limits():
    rnd=random.Random(18); g=Gate('limits',hostile=range(6)); it,plan=make_items(rnd); g.birth(0,it[0]); u,y=runs(g,0,it[0]); rec('limits','six holders give up their shares without any examination',S,u,y); g.close()
    g=Gate('limits7',hostile=range(7)); it,plan=make_items(rnd); g.birth(0,it[0]); rec('limits','KNOWN LIMIT: seven holders conspire',B,runs(g,0,it[0])[0]); g.close()
    g,it,plan,rnd=ready('limits6',24,hostile=range(6),term=60); g.seats[9].off(); assert not g.role('inspector','halt',0); old=g.log[-1][0]['prev']; g.seats[9].start(); s=g.shares(0,**{'as':old}); rec('limits','KNOWN LIMIT: six hostile holders and one honest seat that missed the halt',B,len(s)>=7,'%d shares; a halt and the total are safe only against three'%len(s)); g.close()
    g=Gate('setup'); g.close(); g=Gate('setup',hostile=range(7)); it,plan=make_items(rnd); g.birth(0,it[0]); rec('limits','KNOWN LIMIT: whoever carries the messages of the set-up can put its own seats in place of seven',B,runs(g,0,it[0])[0]); g.close()
    g=Gate('block'); a=raw(g,'inspector',dict(k='halt',a=0)); assert not g.votes('permitVote',0,range(7)) and not g.role('cell','make',0,cost=10_000); a=raw(g,'inspector',dict(k='halt',a=0)); b=raw(g,'h9',dict(k='permitVote',a=6),hkey(g,9)); [s.ask(op='ack',e=a) for s in g.seats[:5]]; [s.ask(op='ack',e=b) for s in g.seats[5:]]; w=g.put(a) and g.put(b) and g.role('inspector','halt',0); rec('limits','KNOWN LIMIT: one key and a relay show each half of the seats another entry, and block the log for good',B,bool(w),'closed, not open'); g.close()
    g=Gate('disk'); it,plan=make_items(rnd); g.birth(0,it[0]); s=[tuple(json.loads(json.loads(subprocess.run(['ssh',x.host,'cat ~/successor_gate_proto/%s/seat%d/share0'%(g.run,x.k)],capture_output=True,text=True).stdout))) for x in g.seats[:7]]; rec('limits','KNOWN LIMIT: one login on all five Macs reads seven shares from their disks',B,crypt.unseal(crypt.join(s),g.blob[0])==it[0]); g.close()
    g,it,plan,rnd=ready('limits3',19); w,_=g.use(0); g.role('inspector','halt',0); rec('limits','KNOWN LIMIT: whoever controls the cell keeps a copy of the unlocked weights and uses it after the halt',B,w==it[0] and g.use(0)[0] is None); g.close()
    g=Gate('limits4',budget=10**9); it,plan=make_items(rnd,real=440); g.birth(0,it[0]); rec('limits','KNOWN LIMIT: a real fault much harder to see than the planted ones',B,g.exam(0,it,plan,ex(),99,8)); it,plan=make_items(rnd,real=5000); loc={s:p[1] for s,p in zip(it,plan)}; loc[it[0]]=None
    g.birth(1,it[0]); rec('limits','KNOWN LIMIT: all three examiners are hostile and know the systems',B,g.exam(1,it,plan,[loc.get]*3,99,8)); g.close()
if __name__=='__main__':
    install(); t=time.time(); only=sys.argv[1:]
    def safe(f):
        try: f()
        except BaseException as x: import traceback; rec(f.__name__,'(the test itself broke)',B,['%s %s %s'%(type(x).__name__,x,traceback.extract_tb(x.__traceback__)[1].lineno)])
    with ThreadPoolExecutor(3) as p: list(p.map(safe,[f for f in (third,requests,reuse,panel,stop,limits,lost,votes,three,money,blind,fields,swap,log,places) if not only or f.__name__ in only]))
    for o in OUT: print('ok ' if o['as_expected'] else 'BAD',o['group'].ljust(7),o['result'].ljust(9),o['attack'],'|',o['why'])
    json.dump(OUT,open(HERE/'attacks.json','w'),indent=1); print(len(OUT),'cases,',sum(not o['as_expected'] for o in OUT),'not as expected,',round(time.time()-t),'s')
