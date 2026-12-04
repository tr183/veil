#!/usr/bin/env python3
"""Each theorem and def of statements/Anytime_Statements.lean stands word for word (comments and whitespace aside) in
StakedResponsibility/Anytime.lean, once; Anytime.lean holds no sorry/admit/native_decide/axiom outside comments.
(The method of new_results_2026-12-03/audit_new/check_new_statements.py.)"""
import re, sys, os
root = sys.argv[1]
def strip_comments(s):
    s = re.sub(r'/-.*?-/', ' ', s, flags=re.S)
    return re.sub(r'--[^\n]*', ' ', s)
def norm(s): return ' '.join(s.split())
def decls(s):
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
S = open(os.path.join(root, 'statements/Anytime_Statements.lean')).read()
Mo = open(os.path.join(root, 'StakedResponsibility/Anytime.lean')).read()
nm = norm(strip_comments(Mo))
for name, text in decls(strip_comments(S)):
    n += 1
    c = nm.count(norm(text))
    if c != 1: ok = False; print('NOT FOUND once:', name, c)
code = strip_comments(Mo)
for bad in ['sorry', 'admit', 'native_decide']:
    if re.search(r'\b' + bad + r'\b', code): ok = False; print('FORBIDDEN', bad)
if re.search(r'^\s*axiom\b', code, re.M): ok = False; print('axiom declaration')
print(f'{n} statements and definitions checked word for word;', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
