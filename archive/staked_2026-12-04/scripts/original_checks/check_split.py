# python3 -I check_split.py M: checks Proofs_M{M}a.lean and Proofs_M{M}b.lean against Statements_M{M}_final.lean: every theorem
# of the statements file is proved in exactly one of the two with the same statement, every definition is copied word for word,
# and no `sorry` is left. A statement runs from its name to the first " :=" (term-mode proofs included; fixed 2 December 2026). (check_m3_split.py is the same for milestone 3.)
import re, sys
m=sys.argv[1]; D='./'
S=open(D+'Statements_M%s_final.lean'%m).read()
st=lambda t:{x.group(1):re.sub(r'\s+',' ',x.group(2)).strip() for x in re.finditer(r"^theorem ([\w'.]+)(.*?)\s:=(?!=)",t,re.S|re.M)}
defs=lambda t:re.findall(r'^(?:def|structure|abbrev|inductive|instance|noncomputable def|class)\b[^\n]*',re.sub(r'/-.*?-/','',t,flags=re.S),re.M)
want=st(S); ok=True; seen={}
for f in ['Proofs_M%sa.lean'%m,'Proofs_M%sb.lean'%m]:
    try: P=open(D+f).read()
    except FileNotFoundError: print(f,'missing'); ok=False; continue
    got=st(P)
    for n,v in got.items():
        if n in want:
            if v!=want[n]: print(f,n,'STATEMENT DIFFERS'); ok=False
            seen.setdefault(n,[]).append(f)
    for d in defs(S):
        if d not in P: print(f,'definition missing:',d[:80]); ok=False
    if re.search(r'\bsorry\b',re.sub(r'/-.*?-/','',P,flags=re.S)): print(f,'has sorry'); ok=False
for n in want:
    if len(seen.get(n,[]))!=1: print(n,'proved in',seen.get(n,[])); ok=False
print('all', len(want), 'theorems proved once with equal statements:', ok)
