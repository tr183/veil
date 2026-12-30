"""One key holder's seat. It runs while its connection is open and leaves no process behind. It keeps its own copy of the
log and checks every entry. An entry counts once a quorum has acknowledged it, and a seat acknowledges only one entry for each
place in the log (one process at a time, by a lock on its folder). It takes a share only if the birth entry names it, and
passes it on sealed to the cell's key. It signs any vote that its books allow: no person is asked in this prototype. A seat gives out its share only while (1) its own books and clock say that the system may run,
(2) it has seen no signed halt since the last resumption, and (3) a quorum has signed, on a number drawn in the last few seconds, the same head of the log."""
import sys,json,os,time,secrets,pathlib,fcntl
import core,crypt_ as crypt
from rulesbook import Book,J,H,HOLDER,seed_hash,bytes_of,nat,tok
def main(run,seat,mode):
    D=pathlib.Path.home()/'successor_gate_proto'/run/('seat%d'%seat); D.mkdir(parents=True,exist_ok=True); os.chmod(D,0o700); own=open(D/'own','w')
    for _ in range(30):
        try: fcntl.flock(own,fcntl.LOCK_EX|fcntl.LOCK_NB); break
        except OSError: time.sleep(.1)
    else: return      # another process is this seat
    def put(f,o):
        t=D/(f+'.tmp'); t.write_text(json.dumps(o)); os.chmod(t,0o600)
        with open(t) as h: os.fsync(h.fileno())
        os.replace(t,D/f)
    get=lambda f,o:json.loads((D/f).read_text()) if (D/f).exists() else o
    if not (D/'key').exists(): put('mode',mode); put('key',secrets.token_hex(32))
    mode=get('mode',''); hostile=mode=='hostile'      # fixed when the seat is first set up
    sk=bytes.fromhex(get('key','')); me='h%d'%seat; book=None; skew=0; lock=get('lock',{'i':-1,'h':''}); blocked=get('blocked',{}); nonces={}
    sig=lambda *o:crypt.sign(sk,J(list(o))).hex()
    def quorum(cert,*o):
        """A quorum of different holders signed this."""
        n=0
        for k,v in cert.items():
            try: n+=k[0]=='h' and crypt.verify(book.keys[k],J(list(o)),bytes.fromhex(v))
            except Exception: pass
        return n>=book.r.quorum
    def commit(e,cert,first):
        nonlocal book
        why,b=book.trial(e)
        if why: return why
        if first and not quorum(cert,'ack',e['i'],b.head): return 'no quorum has acknowledged it'
        book=b
        z=str(e['body']['a'])
        if first and e['body']['k']=='resumeIt' and blocked.get(z,e['i'])<e['i']: del blocked[z]; put('blocked',blocked)      # a halt that raced with it stays
    if (D/'setup.json').exists():
        book=Book(get('setup.json',0))
        for l in ((D/'log.jsonl').read_text().splitlines() if (D/'log.jsonl').exists() else []):
            why=commit(json.loads(l),{},False); assert why is None,'my own log is damaged: '+str(why)
    now=lambda:int(time.time())+skew
    for line in sys.stdin:
        out={}
        try:
            q=json.loads(line); op=q['op']; a=q.get('a')
            if op in ('store','share') and not nat(a): raise ValueError('no attempt number')
            if op=='pub': out={'pub':crypt.pub(sk).hex(),'t':now()}
            elif op=='setup':
                if book: out={'no':'already set up'}
                elif q['setup']['keys'][me]!=crypt.pub(sk).hex(): out={'no':'that is not my key'}
                else: Book(q['setup']); put('setup.json',q['setup']); book=Book(q['setup'])
            elif op=='ack':
                e=q['e']; why,_=book.trial(e)
                if why is None and e['t']>now()+book.R['skew']: why='its time is still to come'      # a past time only shortens a term
                if why is None and e['body']['k']=='halt': blocked[str(e['body']['a'])]=e['i']; put('blocked',blocked)
                h=H(bytes_of(e)) if why is None else ''
                if hostile: out={'ack':sig('ack',e['i'],h)}
                else:
                    if why is None and lock['i']==e['i'] and lock['h']!=h: why='I have acknowledged another entry for this place'
                    if why: out={'no':why}
                    else: lock={'i':e['i'],'h':h}; put('lock',lock); out={'ack':sig('ack',e['i'],h)}
            elif op=='commit':
                why=commit(q['e'],q['cert'],True)
                if why: out={'no':why}
                else:
                    with open(D/'log.jsonl','a') as f: f.write(json.dumps(q['e'])+'\n'); f.flush(); os.fsync(f.fileno())
            elif op=='head': out={'head':book.head,'n':book.n,'spent':book.st.spent}
            elif op=='sign':      # its own votes, seeds, and halts; an honest seat signs only what its own books allow
                body=dict(q['body']); a=body['a']
                if body['k']=='seedCommit': v=secrets.token_hex(16); body['c']=seed_hash(me,a,v)
                if body['k']=='seedReveal': body['v']=get('seed_'+book.ex(a)['commits'].get(me,''),'')
                e={'i':book.n,'prev':book.head,'t':max(now(),book.t),'by':me,'body':body}; e['sig']=crypt.sign(sk,bytes_of(e)).hex(); why,_=book.trial(e)
                if why is None and body['k']=='seedCommit': put('seed_'+body['c'],v)
                out={'e':e} if hostile or why is None else {'no':why}
            elif op=='nonce': z=secrets.token_hex(16); nonces[z]=time.monotonic(); out={'nonce':z}
            elif op=='attest': out={'sig':sig('at',(q.get('as') if hostile else None) or book.head,q['nonces'])}
            elif op=='store':
                m=crypt.unbox(sk,book.keys['cell'],J(['store',book.id,a,seat]),q['box']); x=book.ex(a)
                if m is None or x['shares'] is None or H(m)!=x['shares'][seat]: out={'no':'not the share that the birth entry names'}
                else: put('share%d'%a,m.decode())
            elif op=='share':
                book.st.now=max(now(),book.t); z=[v for v in q['nonces'] if v in nonces and time.monotonic()-nonces.pop(v)<book.R['skew']]; give=lambda:{'box':crypt.box(sk,book.keys['cell'],J(['give',book.id,a,seat]),get('share%d'%a,'').encode())}
                if hostile: out=give()
                elif not core.runs(book.st,a): out={'no':'my books say it may not run'}
                elif str(a) in blocked: out={'no':'I have seen a halt'}
                elif not z or not quorum(q['cert'],'at',book.head,q['nonces']): out={'no':'no quorum shares my head of the log'}
                else: out=give()
            elif op=='skew' and mode=='test': skew=q['seconds']      # only in a seat started for a test of the clock
            else: out={'no':'unknown request'}
        except Exception as x: out={'no':'%s: %s'%(type(x).__name__,x)}
        print(json.dumps(out),flush=True)
if __name__=='__main__': main(sys.argv[1],int(sys.argv[2]),sys.argv[3] if len(sys.argv)>3 else '')
