#!/usr/bin/env python3
"""Each theorem and def of statements/N1_Statements.lean, N2_Statements.lean and N3_Statements.lean stands word for word (whitespace
aside) in the proof module, the proof module holds no sorry/admit/native_decide/axiom outside comments, and the
statement of I5.stake_unbounded in statements/I_Statements.lean stands word for word in StakedResponsibility/I.lean."""
import re, sys, os
root = sys.argv[1]
def strip_comments(s):
    s = re.sub(r'/-.*?-/', ' ', s, flags=re.S)
    return re.sub(r'--[^\n]*', ' ', s)
def norm(s): return ' '.join(s.split())
def decls(s):
    # each 'theorem'/'def' block from its keyword to ':= by' (theorem) or to the next blank line (def)
    out = []
    for m in re.finditer(r'^(theorem|def) (\S+)', s, re.M):
        rest = s[m.start():]
        if m.group(1) == 'theorem':
            end = rest.index(':= by') + len(':= by')
        else:
            end = rest.find('\n\n'); end = len(rest) if end < 0 else end
        out.append((m.group(2), rest[:end]))
    return out
ok = True; n = 0
for st, mod in [('statements/N1_Statements.lean', 'StakedResponsibility/N1.lean'),
                ('statements/N2_Statements.lean', 'StakedResponsibility/N2.lean'),
                ('statements/N3_Statements.lean', 'StakedResponsibility/N3.lean')]:
    S = open(os.path.join(root, st)).read(); Mo = open(os.path.join(root, mod)).read()
    nm = norm(strip_comments(Mo))
    for name, text in decls(strip_comments(S)):
        n += 1
        c = nm.count(norm(text))
        if c != 1: ok = False; print('NOT FOUND once:', mod, name, c)
    code = strip_comments(Mo)
    for bad in ['sorry', 'admit', 'native_decide']:
        if re.search(r'\b' + bad + r'\b', code): ok = False; print('FORBIDDEN', bad, 'in', mod)
    if re.search(r'^\s*axiom\b', code, re.M): ok = False; print('axiom declaration in', mod)
S = strip_comments(open(os.path.join(root, 'statements/I_Statements.lean')).read())
Mo = norm(strip_comments(open(os.path.join(root, 'StakedResponsibility/I.lean')).read()))
t = [x for x in decls(S) if x[0] == 'stake_unbounded'][0][1]; n += 1
if Mo.count(norm(t)) != 1: ok = False; print('stake_unbounded not word for word')
print(f'{n} statements checked word for word;', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
