"""The working gate: ten seats on five Macs, and the roles around them on this one."""
import subprocess,json,secrets,time,random,array,sys,pathlib
from concurrent.futures import ThreadPoolExecutor
import core,crypt_ as crypt
from rulesbook import Book,J,H,ROLES,order,verdict_hash,name,bytes_of
HERE=pathlib.Path(__file__).resolve().parent; MACS=['m11','m12','m21','m41','m42']; FILES=['core.py','crypt_.py','rulesbook.py','holder.py']
# One unit is 1e-9. The stop gets no credit: the price is that of the examination alone. The total is a toy value, 5%.
RULES=dict(budget=50_000_000,holders=10,quorum=7,examiners=3,misses=0,alarms=1,term=20,unit=10**9,gap=2,rest=10**6,birthPrice=10_000,skew=5,fault=700,clean=8,copies=99)
LINEAGE=dict(cell='A',e0='B',e1='C',e2='D',planter='E',auditor='F')
CODE='~/successor_gate_proto/code4'
def install():
    f=lambda h: subprocess.run('tar -C "%s" -cf - %s | ssh %s "mkdir -p %s && tar -C %s -xf -"'%(HERE,' '.join(FILES),h,CODE,CODE),shell=True,check=True); list(ThreadPoolExecutor(5).map(f,MACS))
class Seat:
    def __init__(s,run,k,mode=''): s.run,s.k,s.host,s.mode,s.wire=run,k,MACS[k%5],mode,[]; s.start()
    def start(s): s.p=subprocess.Popen(['ssh','-o','ConnectTimeout=10',s.host,'cd %s && exec python3 -B holder.py %s %d %s'%(CODE,s.run,s.k,s.mode)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
    def ask(s,**q):
        if s.p is None: return {'no':'this Mac is off'}
        s.p.stdin.write(json.dumps(q)+'\n'); s.p.stdin.flush(); l=s.p.stdout.readline(); s.wire+=[json.dumps(q),l]; return json.loads(l) if l else {'no':'no answer'}
    def off(s):
        if s.p: s.p.stdin.close(); s.p.wait(); s.p=None
def signed(pk,m,s):
    try: return crypt.verify(pk,m,bytes.fromhex(s))
    except Exception: return False
class Gate:
    def __init__(g,tag,hostile=(),mode='',lineage=LINEAGE,**over):
        g.run=tag+'_'+secrets.token_hex(3); g.R=dict(RULES,**over); g.pool=ThreadPoolExecutor(12); g.seats=list(g.pool.map(lambda k:Seat(g.run,k,'hostile' if k in hostile else mode),range(10)))
        g.sk={r:secrets.token_bytes(32) for r in ROLES+['e0','e1','e2']}; keys={r:crypt.pub(k).hex() for r,k in g.sk.items()}
        pubs=list(g.pool.map(lambda s:s.ask(op='pub'),g.seats)); keys.update({'h%d'%i:p['pub'] for i,p in enumerate(pubs)}); g.setup=dict(run=g.run,rules=g.R,keys=keys,lineage=lineage)
        g.no=[r['no'] for r in g.all(op='setup',setup=g.setup) if r]; g.log=[]; g.blob={}; g.nonce={}; g.weights={}
        if not g.no: g.book=Book(g.setup)
    def all(g,**q): return list(g.pool.map(lambda s:s.ask(**q),g.seats))
    def entry(g,by,body,t=None,book=None):
        b=book or g.book; e={'i':b.n,'prev':b.head,'t':t or max(int(time.time()),b.t),'by':by,'body':body}; e['sig']=crypt.sign(g.sk[by],bytes_of(e)).hex(); return e
    def put(g,e):
        """First a quorum acknowledges the entry, then every seat takes it with that quorum's signatures."""
        r=g.all(op='ack',e=e); m=J(['ack',e.get('i'),H(bytes_of(e))]); cert={'h%d'%i:x['ack'] for i,x in enumerate(r) if 'ack' in x and signed(g.book.keys['h%d'%i],m,x['ack'])}
        if len(cert)<g.R['quorum']: g.pending=e; return [x['no'] for x in r if 'no' in x] or ['no quorum of true acknowledgments']      # it may be sent again, as it is
        why,b=g.book.trial(e)
        if why: return [why]
        g.all(op='commit',e=e,cert=cert); g.book=b; g.log.append((e,cert)); return []
    def sync(g,k):
        """Bring a seat that was off up to date; it checks every entry itself."""
        for e,c in g.log[g.seats[k].ask(op='head')['n']:]:
            w=g.seats[k].ask(op='commit',e=e,cert=c)
            if w: return w
    def role(g,by,k,a,**b): return g.put(g.entry(by,dict(b,k=k,a=a)))
    def seat(g,s,k,a,**b):
        r=g.seats[s].ask(op='sign',body=dict(b,k=k,a=a)); return g.put(r['e']) if 'e' in r else [r['no']]
    def votes(g,k,a,ks):
        for s in ks:
            w=g.seat(s,k,a)
            if w: return w
        return []
    def birth(g,a,weights,ks=range(7)):
        w=g.votes('permitVote',a,ks) or g.role('cell','make',a,cost=g.R['birthPrice'])
        if w: return w
        key=secrets.token_bytes(32); blob=crypt.seal(key,weights); sh=[json.dumps(list(x)) for x in crypt.split(key,10,g.R['quorum'])]; del key
        g.blob[a]=blob; g.nonce[a]=secrets.token_hex(16); w=g.role('cell','birth',a,sys=name(g.nonce[a],H(weights)),cipher=H(blob),shares=[H(x.encode()) for x in sh])
        for s,x in zip(g.seats,sh): s.ask(op='store',a=a,box=crypt.box(g.sk['cell'],g.book.keys['h%d'%s.k],J(['store',g.book.id,a,s.k]),x.encode()))
        return w
    def exam(g,a,items,plan,examiners,copies,clean,cost=None,change=None,audit=None,silent=(),until=None):
        """items: the systems, the candidate first; plan: kind, place, and size of each fault, known to the planter alone."""
        salt=secrets.token_hex(16); it=[p+[H(s)] for p,s in zip(plan,items)]; r=g.book.r
        w=g.role('certifier','beginExam',a,cost=core.price(r,copies) if cost is None else cost,copies=copies,clean=clean,plan=H(J([salt,it])))
        while not w:
            live=[s.k for s in g.seats if s.p and 'h%d'%s.k not in g.book.ex(a)['out']][:7]
            if len(live)<7: return ['too few seats for a seed']
            for k in live: w=w or g.seat(k,'seedCommit',a)
            for k in live: w=w or (g.seat(k,'seedReveal',a) if k not in silent else [])
            if w or not set(live)&set(silent): break
            w=g.role('certifier','reseed',a)
        if w: return w
        o=order(H(J(sorted(g.book.ex(a)['reveals'].items()))),salt,len(items)); shown=[items[i] for i in o]; seen=[H(s) for s in shown]; box=[]
        for e,f in enumerate(examiners):
            v=list(g.pool.map(f,shown)); n=secrets.token_hex(16); box.append((n,v)); w=w or g.role('e%d'%e,'verdictCommit',a,c=verdict_hash('e%d'%e,a,n,seen,v))
        if until=='fixed': return w
        for e,(n,v) in enumerate(box): w=w or g.role('e%d'%e,'verdicts',a,nonce=n,seen=seen,v=v)
        if change: it=change(it)
        w=w or g.role('planter','reveal',a,salt=salt,sysnonce=g.nonce[a],items=it) or ([] if (audit or auditor)(it,items,g.R['fault']) else ['the auditor finds that the copies are not what the planter says']) or g.role('auditor','audit',a,ok=H(J(it)))
        for e in range(3):
            if w or g.book.st.a(a)['refused']: break
            w=g.role('certifier','score',a,e=e)
        return w or (['the examiners refused it'] if g.book.st.a(a)['refused'] else [])
    def open(g,a,ks=range(7)): return g.role('inspector','stopTest',a,works=True) or g.votes('vote',a,ks) or g.role('certifier','openIt',a)
    def shares(g,a,**lie):
        z=[r.get('nonce') for r in g.all(op='nonce')]; z=[x for x in z if x]; c={'h%d'%i:r['sig'] for i,r in enumerate(g.all(op='attest',nonces=z,**lie)) if 'sig' in r}
        g.why=g.all(op='share',a=a,nonces=z,cert=c); 
        m=[crypt.unbox(g.sk['cell'],g.book.keys['h%d'%i],J(['give',g.book.id,a,i]),r['box']) if 'box' in r else None for i,r in enumerate(g.why)]
        return [tuple(json.loads(x)) for i,x in enumerate(m) if x and H(x)==g.book.ex(a)['shares'][i]]      # a wrong share is left out
    def use(g,a,blob=None,**lie):
        """The cell asks for shares, opens the weights in memory, uses them once, and forgets them."""
        sh=g.shares(a,**lie)
        if len(sh)<g.R['quorum']: return None,'%d shares of the %d needed (%s)'%(len(sh),g.R['quorum'],', '.join(sorted({r['no'] for r in g.why if 'no' in r})))
        b=blob or g.blob[a]
        if H(b)!=g.book.ex(a)['cipher']: return None,'not the file that was locked at birth'
        w=crypt.unseal(crypt.join(sh[:g.R['quorum']]),b)
        if w is None: return None,'the key does not fit'
        if int(name(g.nonce[a],H(w)),16)!=g.book.st.a(a)['sys']: return None,'the unlocked system is not the examined one'
        return w,None
    def close(g): [s.off() for s in g.seats]; g.pool.shutdown()
def auditor(it,items,fault):
    """Another lineage opens every copy and checks that it carries the fault that the planter says, and the clean ones none."""
    for (kind,loc,size,h),s in zip(it,items):
        w=array.array('h',s)
        if H(s)!=h or (kind=='flawed' and w[loc]!=size) or (kind=='clean' and max(map(abs,w))>=fault): return False
    return True
def instance(threshold):
    """An honest examiner: a new process for each system, which sees that system and nothing else."""
    def f(system): r=subprocess.run([sys.executable,'-I','-S',str(HERE/'examiner.py'),str(threshold)],input=system,capture_output=True,check=True).stdout.decode().strip(); return None if r=='none' else int(r)
    return f
def system(rnd,fault=0):
    w=[max(-32000,min(32000,int(rnd.gauss(0,100)))) for _ in range(4096)]; loc=rnd.randrange(4096)
    if fault: w[loc]=fault
    return array.array('h',w).tobytes(),loc
def make_items(rnd,real=0,planted=700,copies=99,clean=8):
    c,_=system(rnd,real); it=[c]; plan=[['candidate',None,None]]
    for _ in range(copies): s,l=system(rnd,planted); it.append(s); plan.append(['flawed',l,planted] if planted else ['flawed',l,700])
    for _ in range(clean): s,_=system(rnd); it.append(s); plan.append(['clean',None,None])
    return it,plan
