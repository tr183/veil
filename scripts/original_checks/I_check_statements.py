"""Round 5 (I): every statement and definition of lean/I_Statements.lean occurs verbatim in lean/I_Proofs.lean,
no proof uses sorry, admit, native_decide or an axiom declaration, and Lean's #print axioms output (out/I_lean_check.txt)
names only propext, Classical.choice and Quot.sound.
Run: nice -n 19 python3 -I -B code/I_check_statements.py   (from upside_study/)
"""
import re, pathlib, hashlib
H = pathlib.Path(__file__).resolve().parent.parent
st = (H / 'lean' / 'I_Statements.lean').read_text(encoding='utf-8')
pr = (H / 'lean' / 'I_Proofs.lean').read_text(encoding='utf-8')
out = (H / 'out' / 'I_lean_check.txt').read_text(encoding='utf-8')
def blocks(src):
    # each theorem: from 'theorem' up to and including ':= by'; each def: from 'def' to the blank line
    th = re.findall(r'^(theorem [A-Za-z_]+.*?:= by)$', src, flags=re.M | re.S)
    de = re.findall(r'^(def .*?)\n\n', src, flags=re.M | re.S)
    return th, de
ths, des = blocks(st)
ok = True
for b in ths + des:
    name = b.split()[1]
    if b in pr:
        print('verbatim  ', name)
    else:
        print('MISSING   ', name); ok = False
body = pr.split('-/', 1)[1]
for bad in [r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b', r'^axiom\b']:
    if re.search(bad, body, flags=re.M):
        print('FORBIDDEN', bad); ok = False
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
lines = [l for l in out.splitlines() if 'axioms' in l]
names = []
for l in lines:
    m = re.match(r"'I5\.([A-Za-z_]+)' (does not depend on any axioms|depends on axioms: \[(.*)\])", l)
    if not m:
        continue
    names.append(m.group(1))
    used = set(a.strip() for a in (m.group(3) or '').split(',') if a.strip())
    if not used <= allowed:
        print('AXIOM', m.group(1), used - allowed); ok = False
thnames = [b.split()[1] for b in ths]
if sorted(names) != sorted(thnames):
    print('AXIOM LINES DO NOT MATCH THEOREMS', set(thnames) ^ set(names)); ok = False
if 'error' in out.lower() or 'warning' in out.lower():
    print('LEAN OUTPUT HAS ERROR OR WARNING'); ok = False
for f in ['lean/I_Statements.lean', 'lean/I_Proofs.lean', 'out/I_lean_check.txt', 'out/I_REREAD.txt']:
    print('sha256', f, hashlib.sha256((H / f).read_bytes()).hexdigest())
print(len(ths), 'theorems,', len(des), 'definitions;', 'ALL PASS' if ok else 'FAIL')
