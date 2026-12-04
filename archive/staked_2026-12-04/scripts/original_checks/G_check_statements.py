"""Round 3: check that every statement of lean/G_Statements.lean occurs verbatim in lean/G_Rule.lean (the text from
'theorem <name>' to the end of the statement, before ':= by'), that G_Rule.lean holds no sorry, admit,
native_decide or axiom declaration, and that Lean's output lists only the allowed axioms for every theorem.

Output: stdout, redirected to ../out/G_check_statements.txt. Nothing else.
Run: ~/.venvs/ml/bin/python3 -I -B G_check_statements.py > ../out/G_check_statements.txt
"""
import hashlib
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, '..', 'lean')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def statements(text, proofs):
    out = {}
    for m_ in re.finditer(r'^theorem (\w+)', text, re.M):
        name = m_.group(1)
        start = m_.start()
        if proofs:
            end = text.index(':= by', start)
        else:
            nxt = re.search(r'^(theorem |-- \(|$)', text[m_.end():], re.M)
            end = m_.end() + nxt.start() if nxt else len(text)
        out[name] = re.sub(r'\s+', ' ', text[start:end]).strip()
    return out


if __name__ == '__main__':
    pS = os.path.join(LEAN, 'G_Statements.lean')
    pR = os.path.join(LEAN, 'G_Rule.lean')
    pO = os.path.join(LEAN, 'G_Rule.lean.out')
    for p in (pS, pR, pO):
        print(os.path.basename(p), 'sha256', sha(p))
    S = statements(open(pS).read(), False)
    R = statements(open(pR).read(), True)
    ok = True
    for name, st in S.items():
        same = R.get(name) == st
        ok &= same
        print('%-28s in G_Rule.lean verbatim (whitespace normalized): %s' % (name, same))
    extra = sorted(set(R) - set(S))
    print('theorems in G_Rule.lean beyond the statements (helpers):', ', '.join(extra) if extra else 'none')
    body = open(pR).read()
    code = re.sub(r'/-.*?-/', '', body, flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    bad = [w for w in ('sorry', 'admit', 'native_decide') if re.search(r'\b%s\b' % w, code)]
    bad += ['axiom declaration'] if re.search(r'^\s*axiom\s', code, re.M) else []
    print('forbidden words in G_Rule.lean:', ', '.join(bad) if bad else 'none')
    ok &= not bad
    out = open(pO).read()
    ax = re.findall(r"'GRule\.(\w+)' depends on axioms: \[([^\]]*)\]", out)
    for name, lst in ax:
        used = {x.strip() for x in lst.split(',') if x.strip()}
        good = used <= ALLOWED
        ok &= good
        print('%-28s axioms %s: %s' % (name, sorted(used), 'allowed' if good else 'NOT ALLOWED'))
    missing = sorted(set(S) - {n for n, _ in ax})
    print('statements without an axioms line:', ', '.join(missing) if missing else 'none')
    ok &= not missing
    ok &= 'error' not in out.lower() and 'warning' not in out.lower()
    print('errors or warnings in Lean output:', 'none' if ('error' not in out.lower() and 'warning' not in out.lower())
          else 'SOME')
    print('ALL CHECKS PASS:', ok)
