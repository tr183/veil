"""Builds Statements.lean from Proofs.lean (every theorem whose docstring is not 'helper', with its
proof replaced by sorry, and the instance definitions), or checks that they agree.
Usage: python3 extract.py build|check"""
import re, sys
src = open('EnforceableCore/Proofs.lean').read()
blocks = src.split('\n\n')
out = ["/-\nStatements of the enforceable core. Each is proved in `EnforceableCore/Proofs.lean` with the same\n"
       "statement and docstring (`extract.py check` confirms). The model is `EnforceableCore/Model.lean`.\n-/\n"
       "import EnforceableCore.Model\n\nnamespace AfS.Core\n"]
stmts = {}
for b in blocks:
    if b.startswith('/-- helper') or b.startswith('/-!') or b.startswith('/-\n') or b.startswith('import'):
        continue
    if 'theorem ' not in b and 'def ' not in b:
        continue
    if re.search(r'^def ', b, re.M):
        out.append(b.rstrip() + '\n'); continue
    m = re.search(r':= by\n|:=\n', b)
    head = b[:m.start()].rstrip()
    name = re.search(r'theorem (\S+)', head).group(1)
    stmts[name] = head
    out.append(head + ' := by\n  sorry\n')
out.append('end AfS.Core\n')
text = '\n'.join(out)
if sys.argv[1] == 'build':
    open('Statements.lean', 'w').write(text); print(len(stmts), 'statements written')
else:
    st = open('Statements.lean').read()
    bad = [n for n, h in stmts.items() if h + ' := by\n  sorry' not in st]
    n_in_st = len(re.findall(r'^theorem ', st, re.M))
    print(f'{len(stmts)} theorems in Proofs (non-helper), {n_in_st} in Statements; mismatches: {bad}')
    sys.exit(1 if bad or n_in_st != len(stmts) else 0)
