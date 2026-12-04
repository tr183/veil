"""Checks that every theorem of Statements.lean (statement and docstring) appears word for word in
WorkCap/Proofs.lean, and that every non-helper theorem of Proofs.lean is in Statements.lean.
Usage: python3 extract.py check"""
import re, sys
st = open('Statements.lean').read()
pr = open('WorkCap/Proofs.lean').read()
def heads(src, skip_helpers):
    out = {}
    for b in re.split(r'\n(?=/--)', src):
        if skip_helpers and b.startswith('/-- helper'):
            continue
        m = re.search(r'^theorem (\S+)', b, re.M)
        if not m:
            continue
        k = b.index(':= by\n')
        out[m.group(1)] = b[:k]
    return out
S, P = heads(st, False), heads(pr, True)
bad = [n for n in S if P.get(n) != S[n]] + [n for n in P if n not in S]
d = [b for b in re.split(r'\n(?=/--)', st) if re.search(r'^def ', b, re.M)]
bad += ['def:' + b[:40] for b in d if b.strip() not in pr]
print(f'{len(S)} statements, {len(P)} non-helper theorems in Proofs; mismatches: {bad}')
sys.exit(1 if bad or len(S) != len(P) else 0)
