"""Check that every declaration of statements/MapX_Statements.lean, with its `sorry` removed, stands word for word
in StakedResponsibility/MapX.lean, and that no proof file contains sorry, admit, native_decide or a new axiom.
Run from the folder that holds statements/ and StakedResponsibility/."""
import re, sys
ok = True
for x in 'ABC':
    st = open(f'statements/Map{x}_Statements.lean').read()
    pf = open(f'StakedResponsibility/Map{x}.lean').read()
    blocks = [b for b in st.split('\n\n') if b.strip()][1:]  # the header comment differs in one sentence
    n = 0
    for b in blocks:
        b2 = '\n'.join(l for l in b.split('\n') if l.strip() != 'sorry')
        if b2 not in pf:
            ok = False
            print(f'Map{x}: NOT FOUND:\n{b2[:300]}\n')
        n += 1
    names = re.findall(r'^theorem (\S+)', st, re.M)
    bad = [w for w in ('sorry', 'admit', 'native_decide') if re.search(r'\b' + w + r'\b', pf)]
    bad += ['axiom'] if re.search(r'^axiom ', pf, re.M) else []
    if bad:
        ok = False
        print(f'Map{x}: forbidden: {bad}')
    print(f'Map{x}: {n} blocks, {len(names)} statements, ' + ('PASS' if not bad else 'FAIL'))
print('ALL PASS' if ok else 'FAILED')
sys.exit(0 if ok else 1)
