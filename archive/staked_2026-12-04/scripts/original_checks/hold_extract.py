"""Checks that every theorem of HoldStatements.lean appears in EnforceableCore/Hold.lean with the same
docstring and statement, and that every non-helper theorem of Hold.lean is in HoldStatements.lean.
Usage: python3 hold_extract.py"""
import re, sys
def heads(text):
    out = {}
    for b in re.split(r'\n\n', text):
        for m in re.finditer(r'((?:/--(?:(?!-/).)*?-/\n)?theorem (\S+).*?):= by\n', b, re.S):
            doc_and_head, name = m.group(1), m.group(2)
            out[name] = doc_and_head.rstrip()
    return out
st = heads(open('HoldStatements.lean').read())
pf = heads(open('EnforceableCore/Hold.lean').read())
pf_claims = {n: h for n, h in pf.items() if not h.startswith('/-- helper')}
bad = [n for n, h in st.items() if pf.get(n) != h]
extra = sorted(set(pf_claims) - set(st))
print(f'{len(st)} statements, {len(pf_claims)} non-helper theorems in Hold.lean; mismatches: {bad}; extra: {extra}')
sys.exit(1 if bad or extra else 0)
