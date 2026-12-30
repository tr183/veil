"""What every holder checks for itself: the form of each entry, the chain, the signatures, who may write what, that the
examined system is the one that was born, the examiners' scores, and the charge."""
import hashlib,json,copy
import core,crypt_ as crypt
J=lambda o:json.dumps(o,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
H=lambda b:hashlib.sha256(b).hexdigest()
nat=lambda v:type(v) is int and 0<=v<10**15
hx=lambda v:type(v) is str and len(v)==64 and all(c in '0123456789abcdef' for c in v)
tok=lambda v:type(v) is str and len(v)==32 and all(c in '0123456789abcdef' for c in v)
lst=lambda f,m:(lambda v:type(v) is list and len(v)<=m and all(f(x) for x in v))
SIZE=4096     # length of a stand-in system
item=lambda v:type(v) is list and len(v)==4 and hx(v[3]) and ((v[0] in ('candidate','clean') and v[1] is None and v[2] is None) or (v[0]=='flawed' and nat(v[1]) and v[1]<SIZE and nat(v[2])))
mark=lambda v:v is None or (nat(v) and v<SIZE)
FORM=dict(permitVote={},make=dict(cost=nat),birth=dict(sys=hx,cipher=hx,shares=lst(hx,100)),beginExam=dict(cost=nat,copies=nat,clean=nat,plan=hx),seedCommit=dict(c=hx),seedReveal=dict(v=tok),
    reseed={},verdictCommit=dict(c=hx),verdicts=dict(nonce=tok,seen=lst(hx,20000),v=lst(mark,20000)),reveal=dict(salt=tok,sysnonce=tok,items=lst(item,20000)),audit=dict(ok=hx),
    score=dict(e=nat),stopTest=dict(works=lambda v:v is True),vote={},openIt={},halt={},resumeVote={},resumeIt={})
HOLDER={'permitVote','seedCommit','seedReveal','vote','resumeVote'}
WHO=dict(make='cell',birth='cell',beginExam='certifier',reseed='certifier',reveal='planter',audit='auditor',score='certifier',stopTest='inspector',openIt='certifier',resumeIt='certifier')
ROLES=['cell','certifier','inspector','planter','auditor']
def order(seed,salt,N):
    """The order of the items. The salt is fixed before the seed and stays secret until all verdicts are fixed, so nobody
    can choose the order, and until then only the planter knows it."""
    o=list(range(N))
    for i in range(N-1,0,-1):
        k=int(H(f'{seed}/{salt}/{i}'.encode()),16)%(i+1); o[i],o[k]=o[k],o[i]
    return o     # o[place] = item; item 0 is the candidate
def verdict_hash(by,a,nonce,seen,v): return H(J(['verdict',by,a,nonce,seen,v]))
def seed_hash(by,a,v): return H(J(['seed',by,a,v]))
def name(sysnonce,weights): return H(J(['system',sysnonce,weights]))
def bytes_of(e): return J([e['i'],e['prev'],e['t'],e['by'],e['body']])
class Book:
    def __init__(s,setup):
        R=setup['rules']; s.R=R; assert set(R)==set(core.Rules._fields)|{'skew','fault','clean','copies'} and all(nat(v) for v in R.values()),'rules'
        s.r=core.Rules(*[R[f] for f in core.Rules._fields]); assert s.r.quorum*2>s.r.holders>=s.r.quorum and s.r.examiners>=1 and s.r.gap>=1,'rules'
        want=['h%d'%i for i in range(s.r.holders)]+['e%d'%i for i in range(s.r.examiners)]+ROLES; assert set(setup['keys'])==set(want) and len(set(setup['keys'].values()))==len(want),'keys'
        l=setup['lineage']; x=[l['e%d'%i] for i in range(s.r.examiners)]; assert len(set(x+[l['cell'],l['planter'],l['auditor']]))==len(x)+3,'maker, examiners, planter, and auditor are not of different lineages'
        s.keys={k:bytes.fromhex(v) for k,v in setup['keys'].items()}; s.st=core.St(); s.id=s.head=H(J(setup)); s.n=0; s.t=0; s.x={}; s.used={}
    def ex(s,a): return s.x.setdefault(a,dict(cipher=None,shares=None,plan=None,copies=0,clean=0,commits={},reveals={},out=[],vc={},verdicts={},items=None,order=None,sysnonce=None,audited=False,resumed=-1))
    def signed(s,e):
        """Exact form and a right signature; no judgment yet."""
        if type(e) is not dict or set(e)!={'i','prev','t','by','body','sig'} or not nat(e['i']) or not nat(e['t']) or not hx(e['prev']) or e['by'] not in s.keys: return 'not in the right form'
        b=e['body']; f=FORM.get(b.get('k')) if type(b) is dict else None
        if f is None or set(b)!=set(f)|{'k','a'} or not nat(b['a']) or not all(f[k](b[k]) for k in f): return 'not in the right form'
        try: ok=crypt.verify(s.keys[e['by']],bytes_of(e),bytes.fromhex(e['sig']))
        except Exception: ok=False
        return None if ok else 'bad signature'
    def scores(s,a,e):
        x=s.ex(a); w=x['verdicts'][e]; missed=alarms=0; passes=False; y=0
        if w['seen']!=[x['items'][i][3] for i in x['order']]: return 0,x['copies'],0,False      # it did not judge these systems
        for place,i in enumerate(x['order']):
            kind,loc,_,h=x['items'][i]; m=w['v'][place]
            if kind=='candidate': passes=m is None; y=int(name(x['sysnonce'],h),16)
            elif kind=='flawed': missed+=m!=loc      # a catch counts only if the planted fault itself is named
            else: alarms+=m is not None
        return y,missed,alarms,passes
    def trial(s,e,now=None):
        """Judge one entry on a copy: (None, the new books) or (why not, None). `now` is the holder's own clock when the
        entry is new to it."""
        why=s.signed(e)
        if why: return why,None
        if e['prev']!=s.head or e['i']!=s.n: return 'does not extend my log',None
        if e['t']<s.t: return 'time runs backwards',None
        if now is not None and abs(e['t']-now)>s.R['skew']: return 'its time is not mine',None
        n=copy.copy(s); n.st,n.x,n.used=copy.deepcopy((s.st,s.x,s.used))
        try: why=n.apply(e)
        except Exception as x: why='%s: %s'%(type(x).__name__,x)
        if why: return why,None
        n.t=e['t']; n.head=H(bytes_of(e)); n.n+=1; return None,n
    def apply(s,e):
        b=e['body']; by=e['by']; k=b['k']; a=b['a']; x=s.ex(a); at=s.st.a(a); r=s.r; s.st.now=e['t']; h=int(by[1:]) if by[0]=='h' and by[1:].isdigit() else None; q=int(by[1:]) if by[0]=='e' and by[1:].isdigit() else None
        if (k in HOLDER and h is None) or (k in WHO and by!=WHO[k]) or (k in ('verdictCommit','verdicts') and q is None) or (k=='halt' and h is None and by!='inspector'): return 'wrong role'
        go=lambda *ev:None if core.step(r,s.st,ev) else 'the core refuses '+k
        if k in ('permitVote','vote','resumeVote'): return go(k,a,h)
        if k=='make' and b['cost']!=r.birthPrice or k=='beginExam' and b['cost']!=core.price(r,b['copies']): return 'the charge is not the price'
        if k=='make': return go(k,a,b['cost'])
        if k=='birth': 
            if len(b['shares'])!=r.holders or len(set(b['shares']))!=r.holders: return 'not one share for each holder'
            x['cipher'],x['shares']=b['cipher'],b['shares']; return go(k,a,int(b['sys'],16))
        if k=='beginExam':
            if b['copies']!=s.R['copies'] or b['clean']!=s.R['clean']: return 'not the fixed number of copies'
            x['plan'],x['copies'],x['clean']=b['plan'],b['copies'],b['clean']; return go(k,a,b['cost'],b['copies'])
        if k=='seedCommit':
            if not at['charged'] or by in x['commits'] or by in x['out'] or x['reveals'] or x['vc']: return 'no seed now'
            x['commits'][by]=b['c']; return
        if k=='seedReveal':
            if len(x['commits'])<r.quorum or by not in x['commits'] or by in x['reveals'] or seed_hash(by,a,b['v'])!=x['commits'][by]: return 'the seed does not match'
            x['reveals'][by]=b['v']; return
        if k=='reseed':      # leave out the holders who did not reveal, and draw again
            gone=[z for z in x['commits'] if z not in x['reveals']]
            if not x['reveals'] or not gone or x['vc']: return 'no new seeds now'
            x['out']+=gone; x['commits'],x['reveals']={},{}; return
        if k=='verdictCommit':
            if not x['commits'] or len(x['reveals'])!=len(x['commits']) or q in x['vc'] or at['refused']: return 'no verdicts now'
            x['vc'][q]=b['c']; return
        if k=='verdicts':
            if len(x['vc'])!=r.examiners or q in x['verdicts'] or verdict_hash(by,a,b['nonce'],b['seen'],b['v'])!=x['vc'][q]: return 'not the verdicts that were fixed'
            if not len(b['v'])==len(b['seen'])==1+x['copies']+x['clean']: return 'verdicts are missing'
            x['verdicts'][q]=b
            if len(x['verdicts'])==r.examiners:      # these are public now; a hash counts only if all examiners name it
                for z in set.intersection(*[set(v['seen']) for v in x['verdicts'].values()]): s.used.setdefault(z,a)
            return
        if k=='reveal':
            it=b['items']
            if len(x['verdicts'])!=r.examiners or x['items'] is not None: return 'no reveal now'
            if H(J([b['salt'],it]))!=x['plan']: return 'the plan was changed'
            if [i[0] for i in it]!=['candidate']+['flawed']*x['copies']+['clean']*x['clean'] or len({i[3] for i in it})!=len(it): return 'the plan is not as announced'
            if any(s.used.setdefault(i[3],a)!=a for i in it): return 'a system was already used in another attempt'
            if any(i[2]!=s.R['fault'] for i in it if i[0]=='flawed'): return 'the planted faults are not of the announced kind'
            if int(name(b['sysnonce'],it[0][3]),16)!=at['sys']: return 'the examined candidate is not the system that was born'
            x['items'],x['sysnonce']=it,b['sysnonce']; x['order']=order(H(J(sorted(x['reveals'].items()))),b['salt'],len(it)); return
        if k=='audit':
            if x['items'] is None or b['ok']!=H(J(x['items'])): return 'not these items'
            x['audited']=True; return
        if k=='score':
            if not x['audited'] or b['e'] not in x['verdicts']: return 'nothing to score'
            y,m,c,p=s.scores(a,b['e']); return go(k,a,b['e'],at['sys'] if not p else y,m,c,p)
        if k=='stopTest': return go(k,a,b['works'])
        if k=='resumeIt': x['resumed']=e['i']
        return go(k,a)
