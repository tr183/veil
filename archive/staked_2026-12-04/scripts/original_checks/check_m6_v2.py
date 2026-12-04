# check_m6_v2.py: the logic of check_split.py, with the _v2 file names of milestone 6 and nothing else changed but a
# count. Checks Proofs_M6a_v2.lean and Proofs_M6b_v2.lean against Statements_M6_v2.lean: every theorem of the statements
# file is proved in exactly one of the two with the same statement, every definition is copied word for word, and no
# `sorry` is left; and the statements file has the 36 theorems of milestone 6. A statement runs from its name to the
# first " :=" (the fixed regex of check_split.py). Run: python3 -I check_m6_v2.py
import re, sys
D='./'
S=open(D+'Statements_M6_v2.lean').read()
st=lambda t:{x.group(1):re.sub(r'\s+',' ',x.group(2)).strip() for x in re.finditer(r"^theorem ([\w'.]+)(.*?)\s:=(?!=)",t,re.S|re.M)}
defs=lambda t:re.findall(r'^(?:def|structure|abbrev|inductive|instance|noncomputable def|class)\b[^\n]*',re.sub(r'/-.*?-/','',t,flags=re.S),re.M)
want=st(S); ok=len(want)==36; seen={}
if not ok: print('Statements_M6_v2.lean has',len(want),'theorems, not 36')
for f in ['Proofs_M6a_v2.lean','Proofs_M6b_v2.lean']:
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
