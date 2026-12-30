"""Compare core.py with the proven Lean program on random runs, and check that values which Lean cannot even express
(negative, fractional, true for 1) are refused. Usage: conform.py HOST RUNS"""
import random,subprocess,sys,pathlib,copy
import core
H=pathlib.Path(__file__).resolve().parent; host,N=sys.argv[1],int(sys.argv[2]); rnd=random.Random(20261229); R=rnd.randrange
r=core.Rules(budget=60,holders=4,quorum=3,examiners=2,misses=1,alarms=1,term=6,unit=20,gap=2,rest=1,birthPrice=1)
NAMES=['permitVote','make','birth','beginExam','score','stopTest','vote','openIt','halt','resumeVote','resumeIt','tick']
pat='\n'.join('  | ["%s"%s] => some (.%s%s)'%(k,''.join(',v%d'%i for i in range(core.SIZE[k])),k,''.join(' (v%d == "1")'%i if core.BOOL.get(k)==i else ' v%d.toNat!'%i for i in range(core.SIZE[k]))) for k in NAMES)
flags=['made','born','charged','refused','stop','opened','halted']; nums=['permit','sys','copies','cost','passed','seen','votes','ends','resume']
main='''
open Gate.Core in
def parse : List String → Option Ev
%s
  | _ => none
open Gate.Core in
def shw (s : St) : String := toString s.now ++ " " ++ toString s.spent ++ " " ++ toString s.paid ++ String.join ([0,1].map fun k =>
  let x := s.att k; " | " ++ %s ++ toString (x.opened && !x.halted && decide (s.now < x.ends)))
open Gate.Core in
def main : IO Unit := do
  let r : Rules := ⟨%s⟩
  let mut s : St := {}
  let mut bits := ""
  let inp ← (← IO.getStdin).readToEnd
  for l in inp.splitOn "\\n" do
    if l == "end" then IO.println (bits ++ " " ++ shw s); s := {}; bits := ""
    else match parse (l.splitOn " ") with
      | some e => match step r s e with
        | some t => s := t; bits := bits ++ "1"
        | none => bits := bits ++ "0"
      | none => pure ()
'''%(pat,' ++ " " ++ '.join('toString x.'+f for f in flags+nums),','.join(map(str,r)))
b=lambda v:str(v).lower() if type(v) is bool else str(v)
def show(s):
    o=f"{s.now} {s.spent} {s.paid}"
    for k in (0,1): x=s.a(k); o+=" | "+' '.join(b(x[f]) for f in flags+nums)+b(core.runs(s,k))
    return o
def anyev():
    k=rnd.choice(NAMES); lim=dict(permitVote=6,make=8,birth=3,beginExam=25,score=3,vote=6,resumeVote=6)
    return (k,)+tuple((R(2) if i==0 else (R(2)==1 if core.BOOL.get(k)==i else R(lim.get(k,3)))) for i in range(core.SIZE[k]))
def guided(s):
    a=R(2); x=s.a(a)
    if rnd.random()<.25: return anyev()
    if not x['made']: return ('permitVote',a,R(4)) if len(x['permit'])<3 else ('make',a,R(4))
    if not x['born']: return ('birth',a,R(3))
    if not x['charged']: return ('beginExam',a,3+R(22),R(12))
    if len(x['passed'])<2: return ('score',a,R(2),x['sys'],R(2),R(2),True)
    if not x['stop']: return ('stopTest',a,True)
    if not x['opened'] and not x['halted']: return ('vote',a,R(4)) if len(x['votes'])<3 else ('openIt',a)
    if x['halted']: return ('resumeVote',a,R(4)) if len(x['resume'])<3 else ('resumeIt',a)
    return rnd.choice([('halt',a),('tick',),('tick',)])
lines=[];mine=[];steps=opened=odd=0
for _ in range(N):
    s=core.St(); bits=''; o=False
    for _ in range(45):
        e=guided(s)
        if rnd.random()<.1 and len(e)>1:      # a value that is no whole number must be refused and change nothing
            i=1+R(len(e)-1); before=copy.deepcopy(s.__dict__); q=list(e); q[i]=rnd.choice([-1,-10**12,.5,q[i]+.1,1.0,None,'1',[1],True if core.BOOL.get(e[0])!=i-1 else 1])
            assert core.step(r,s,tuple(q)) is False and s.__dict__==before,q; odd+=1
        lines.append(' '.join(str(int(v)) if i else v for i,v in enumerate(e))); bits+='1' if core.step(r,s,e) else '0'; o|=any(core.runs(s,k) for k in (0,1)); steps+=1
    lines.append('end'); mine.append(bits+' '+show(s)); opened+=o
def sh(c,i=None): return subprocess.run(['ssh',host,c],input=i,capture_output=True,text=True)
sh('mkdir -p ~/lean_pilot/gate && cat > ~/lean_pilot/gate/CoreRun.lean',(H.parent/'Gate/Core.lean').read_text()+main); sh('cat > ~/lean_pilot/gate/runs.txt','\n'.join(lines)+'\n')
q=sh('~/lean_pilot/lean-4.36.0-darwin_aarch64/bin/lean --run ~/lean_pilot/gate/CoreRun.lean < ~/lean_pilot/gate/runs.txt')
L=q.stdout.strip().split('\n'); bad=[i for i,(x,y) in enumerate(zip(L,mine)) if x!=y]
print(f"runs {N}, steps {steps}, runs in which a system came to run {opened}, values that are no whole number refused {odd}, Lean lines {len(L)}, differences {len(bad)}")
if bad or len(L)!=N: print(q.stderr[-1500:],q.stdout[:600]); [print('LEAN',L[i],'\nPY  ',mine[i]) for i in bad[:2]]; raise SystemExit(1)
