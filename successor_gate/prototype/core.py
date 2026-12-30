"""The gate's decision core. The same rules as lean/Gate/Core.lean, line for line; conform.py compares the two."""
from collections import namedtuple
Rules=namedtuple('Rules','budget holders quorum examiners misses alarms term unit gap rest birthPrice')
def nat(v): return type(v) is int and v>=0
def price(r,n):
    k=r.gap*(r.misses+1); d=k+max(0,n-r.misses); return (r.unit*k+(d-1))//d+r.rest
def att(): return dict(permit=[],made=False,born=False,sys=0,copies=0,cost=0,charged=False,passed=[],seen=[],refused=False,stop=False,votes=[],opened=False,ends=0,halted=False,resume=[])
class St:
    def __init__(s): s.now=0; s.spent=0; s.paid=[]; s.att={}
    def a(s,k): return s.att.setdefault(k,att())
BOOL={'score':5,'stopTest':1}   # the place of the one argument that is true or false
SIZE=dict(permitVote=2,make=2,birth=2,beginExam=3,score=6,stopTest=2,vote=2,openIt=1,halt=1,resumeVote=2,resumeIt=1,tick=0)
def step(r,s,e):
    """Apply event e to s; True if allowed, False (and no change) if refused. Only whole numbers from 0 up are taken."""
    k=e[0]; g=e[1:]
    if len(g)!=SIZE[k] or not all(type(v) is bool if BOOL.get(k)==i else nat(v) for i,v in enumerate(g)): return False
    if k=='tick': s.now+=1; return True
    x=s.a(g[0])
    if k=='permitVote':
        if g[1]<r.holders and g[1] not in x['permit'] and not x['made']: x['permit'].insert(0,g[1]); return True
    elif k=='make':
        if not x['made'] and r.quorum<=len(x['permit']) and r.birthPrice<=g[1] and s.spent+g[1]<=r.budget: x['made']=True; s.spent+=g[1]; s.paid.insert(0,g[1]); return True
    elif k=='birth':
        if x['made'] and not x['born']: x['born']=True; x['sys']=g[1]; return True
    elif k=='beginExam':
        _,c,n=g
        if x['born'] and not x['charged'] and 1<=n and price(r,n)<=c and s.spent+c<=r.budget: x['charged']=True; x['copies']=n; x['cost']=c; s.spent+=c; s.paid.insert(0,c); return True
    elif k=='score':
        _,ex,y,missed,alarms,passes=g
        if x['charged'] and not x['refused'] and not x['stop'] and ex<r.examiners and ex not in x['passed'] and y==x['sys']:
            if passes and missed<=r.misses and alarms<=r.alarms: x['passed'].insert(0,ex); x['seen'].insert(0,y)
            else: x['refused']=True
            return True
    elif k=='stopTest':
        if x['charged'] and not x['refused'] and not x['stop'] and len(x['passed'])==r.examiners and g[1]: x['stop']=True; return True
    elif k=='vote':
        if x['stop'] and not x['opened'] and g[1]<r.holders and g[1] not in x['votes']: x['votes'].insert(0,g[1]); return True
    elif k=='openIt':
        if x['stop'] and not x['opened'] and not x['halted'] and r.quorum<=len(x['votes']): x['opened']=True; x['ends']=s.now+r.term; return True
    elif k=='halt':
        if x['made']: x['halted']=True; x['resume']=[]; return True
    elif k=='resumeVote':
        if x['halted'] and g[1]<r.holders and g[1] not in x['resume']: x['resume'].insert(0,g[1]); return True
    elif k=='resumeIt':
        if x['halted'] and r.quorum<=len(x['resume']): x['halted']=False; return True
    return False
def runs(s,k): x=s.a(k); return x['opened'] and not x['halted'] and s.now<x['ends']
