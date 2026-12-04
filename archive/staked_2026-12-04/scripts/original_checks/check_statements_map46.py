"""Check that every declaration of statements/Map46_Statements.lean, with its `sorry` removed, stands word for word in
StakedResponsibility/Map46.lean (the header comment differs in one sentence), and that the proof file contains no
sorry, admit, native_decide or axiom declaration. Run from the folder that holds statements/ and
StakedResponsibility/."""
import re, sys
st = open('statements/Map46_Statements.lean').read()
pf = open('StakedResponsibility/Map46.lean').read()
blocks = [b for b in st.split('\n\n') if b.strip()][1:]
ok, n = True, 0
for b in blocks:
    b2 = '\n'.join(l for l in b.split('\n') if l.strip() != 'sorry')
    if b2 not in pf:
        ok = False
        print('NOT FOUND:\n' + b2[:300] + '\n')
    n += 1
names = re.findall(r'^theorem (\S+)', st, re.M)
bad = [w for w in ('sorry', 'admit', 'native_decide') if re.search(r'\b' + w + r'\b', pf)]
bad += ['axiom'] if re.search(r'^axiom ', pf, re.M) else []
if bad:
    ok = False
    print('forbidden:', bad)
print(f'Map46: {n} blocks, {len(names)} statements, ' + ('PASS' if ok else 'FAIL'))
sys.exit(0 if ok else 1)
