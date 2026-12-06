#!/usr/bin/env python3
"""Read the logs of audit/Audit.lean and audit/AuditCtl.lean and decide the audit.

    python3 -I scripts/check_audit.py AUDIT_LOG CONTROL_LOG

Release (tags `veil` and `restart`): no axiom declaration, no dependent of sorryAx, no constant whose axioms go beyond
propext, Classical.choice and Quot.sound; the only extern or implemented_by entries are the compiler's `ctorIdx` of an
inductive type declared in Veil/ (implemented by the unsafe `ctorIdx._impl`, which only compiled code uses), and the
only unsafe entries are those `_impl`s and the compiler's `_unsafe_rec` copies of recursive definitions; every theorem
of statements/*_Statements.lean is audited, in its file's namespace (those in VeilCtl under tag `restart`, the rest
under `veil`).
Control (tag `control`): the audit flags the planted `sorry` and axiom: sorryAx_dependents=1, axiom_declarations=1,
nonallowlisted=3. Exits 0 only if both hold.
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def read(path):
    d = {}
    for line in open(path, encoding='utf-8'):
        m = re.search(r'VEILAUDIT (\S+) (.*)$', line.rstrip())
        if not m:
            continue
        tag, rest = m.groups()
        t = d.setdefault(tag, {'count': {}, 'items': []})
        c = re.fullmatch(r'([a-z_A-Z]+)=(\d+)', rest)
        if c:
            t['count'][c.group(1)] = int(c.group(2))
        else:
            t['items'].append(rest)
    return d


def main():
    rel, ctl = read(sys.argv[1]), read(sys.argv[2])
    ok = True

    def need(cond, what):
        nonlocal ok
        ok &= bool(cond)
        print('%s: %s' % (what, 'PASS' if cond else 'FAIL'))

    inductives = set()
    for src in glob.glob(os.path.join(ROOT, 'Veil', '*.lean')):
        code = re.sub(r'/-(?:(?!-/).)*-/', '', open(src, encoding='utf-8').read(), flags=re.S)
        ns = re.search(r'^namespace (\S+)', code, re.M)
        if ns:
            inductives |= {ns.group(1) + '.' + n for n in re.findall(r'^inductive (\S+)', code, re.M)}
    stated = set()
    for st in glob.glob(os.path.join(ROOT, 'statements', '*_Statements.lean')):
        code = re.sub(r'/-(?:(?!-/).)*-/', '', open(st, encoding='utf-8').read(), flags=re.S)
        code = re.sub(r'--[^\n]*', '', code)
        ns = re.search(r'^namespace (\S+)', code, re.M)
        stated |= {ns.group(1) + '.' + n for n in re.findall(r'^(?:theorem|lemma) (\S+)', code, re.M)}
    for tag in ('veil', 'restart'):
        t = rel.get(tag)
        need(t is not None, '%s: audit output present' % tag)
        if t is None:
            continue
        c = t['count']
        for k in ('axiom_declarations', 'sorryAx_dependents', 'nonallowlisted'):
            need(c.get(k) == 0, '%s: %s = 0 (found %s)' % (tag, k, c.get(k)))
        ext = [i.split(' ', 1)[1] for i in t['items'] if i.startswith('EXTERN ')]
        ctor = {e for e in ext if e.endswith('.ctorIdx') and e[:-len('.ctorIdx')] in inductives}
        need(len(ext) == c.get('extern_or_implemented_by') and set(ext) == ctor,
             '%s: extern or implemented_by entries are only ctorIdx of inductive types (%d)' % (tag, len(ext)))
        uns = [i.split(' ', 1)[1] for i in t['items'] if i.startswith('UNSAFE ')]
        need(len(uns) == c.get('unsafe_or_partial')
             and all(u.endswith('._unsafe_rec') or (u.endswith('._impl') and u[:-len('._impl')] in ctor) for u in uns),
             '%s: unsafe entries are only _unsafe_rec copies and ctorIdx._impl (%d)' % (tag, len(uns)))
        thms = {}
        for i in t['items']:
            if i.startswith('THEOREM '):
                _, name, axs = i.split(' ', 2)
                thms[name] = set(re.findall(r'[A-Za-z_.]+', axs))
        need(thms and all(a <= ALLOWED for a in thms.values()),
             '%s: %d theorems, axioms within propext, Classical.choice, Quot.sound' % (tag, len(thms)))
        want = {n for n in stated if n.startswith('VeilCtl.') == (tag == 'restart')}
        missing = sorted(want - set(thms))
        need(not missing, '%s: all %d stated theorems audited%s' % (tag, len(want), (' (missing %s)' % missing) if missing else ''))
        for name in sorted(want & set(thms)):
            print('  %s  %s' % (name, ', '.join(sorted(thms[name])) or '(no axioms)'))
    c = ctl.get('control', {'count': {}})['count']
    need(c.get('sorryAx_dependents') == 1 and c.get('axiom_declarations') == 1 and c.get('nonallowlisted') == 3,
         'control: the planted sorry and axiom are flagged (sorryAx_dependents=%s, axiom_declarations=%s, nonallowlisted=%s)'
         % (c.get('sorryAx_dependents'), c.get('axiom_declarations'), c.get('nonallowlisted')))
    print('axiom audit: %s' % ('PASS' if ok else 'FAIL'))
    sys.exit(0 if ok else 1)


main()
