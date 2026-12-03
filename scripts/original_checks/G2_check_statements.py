"""G2: check that every statement of lean/G2_Statements.lean occurs verbatim (whitespace normalized) in
lean/G2_Rules.lean, that G2_Rules.lean holds no sorry, admit, native_decide or axiom declaration, and that Lean's
output lists only propext, Classical.choice and Quot.sound for every theorem. Adapted from code/G_check_statements.py.
Run: nice -n 19 ~/.venvs/ml/bin/python3 -I -B G2_check_statements.py <lean folder>"""
import hashlib, os, re, sys
L = sys.argv[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def statements(text, proofs):
    out = {}
    for m_ in re.finditer(r'^theorem (\w+)', text, re.M):
        start = m_.start()
        if proofs:
            end = text.index(':=', start)
        else:
            nxt = re.search(r'^(theorem |-- \(|$)', text[m_.end():], re.M)
            end = m_.end() + nxt.start() if nxt else len(text)
        out[m_.group(1)] = re.sub(r'\s+', ' ', text[start:end]).strip()
    return out
pS, pR, pO = (os.path.join(L, f) for f in ('G2_Statements.lean', 'G2_Rules.lean', 'G2_Rules.lean.out'))
for p in (pS, pR, pO): print(os.path.basename(p), 'sha256', sha(p))
S = statements(open(pS).read(), False); R = statements(open(pR).read(), True)
ok = True
for n, st in S.items():
    same = R.get(n) == st; ok &= same
    print('%-22s verbatim in G2_Rules.lean: %s' % (n, same))
print('statements:', len(S), '; theorems in G2_Rules.lean beyond them (helpers):', ', '.join(sorted(set(R) - set(S))) or 'none')
code = re.sub(r'/-.*?-/', '', open(pR).read(), flags=re.S); code = re.sub(r'--[^\n]*', '', code)
bad = [w for w in ('sorry', 'admit', 'native_decide') if re.search(r'\b%s\b' % w, code)]
bad += ['axiom declaration'] if re.search(r'^\s*axiom\s', code, re.M) else []
print('forbidden words in G2_Rules.lean:', ', '.join(bad) or 'none'); ok &= not bad
out = open(pO).read()
ax = dict(re.findall(r"'G2\.(\w+)' depends on axioms: \[([^\]]*)\]", out))
for n in S:
    used = {x.strip() for x in ax.get(n, '').split(',') if x.strip()}
    good = n in ax and used <= ALLOWED; ok &= good
    print('%-22s axioms %s: %s' % (n, sorted(used), 'allowed' if good else 'NOT ALLOWED or missing'))
warn = [l for l in out.splitlines() if 'warning' in l or 'error' in l]
print('warnings or errors in the output:', len(warn)); ok &= not warn
print('ALL PASS' if ok else 'FAIL')
