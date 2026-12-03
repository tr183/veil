"""Check that every theorem/def statement of N6_Statements.lean appears verbatim (up to ':= by') in N6.lean."""
import re, sys
st, pr = open(sys.argv[1]).read(), open(sys.argv[2]).read()
names = re.findall(r'^(?:theorem|def) (\S+)', st, re.M)
ok = True
for n in names:
    m = re.search(r'^((?:theorem|def) ' + re.escape(n) + r'\b.*?)(:= by|:= rfl|:=\n| where|:= count)', st, re.M | re.S)
    head = m.group(1)
    same = head in pr
    ok &= same
    print(f"{n}: {'SAME' if same else 'DIFFERENT'}")
# the definition's data fields must match too
for fld in ['init z :=', 'law _ _ r :=']:
    a = [l for l in st.splitlines() if fld in l]; b = [l for l in pr.splitlines() if fld in l]
    print(fld, 'SAME' if a == b else 'DIFFERENT'); ok &= a == b
print('ALL_SAME' if ok else 'MISMATCH')
