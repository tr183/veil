#!/usr/bin/env python3
"""Run every statement check of the release: each statements file against its proof module, word for word.

    python3 -I scripts/run_statement_checks.py

Text checks only; Lean is not needed (verify.sh elaborates the statements files after the build). Every check is
the script its milestone was checked with, kept unchanged in scripts/original_checks/, run on the files of this
package:

  M1 to M8 (G, G2, H, I, M8 and M8b included)  scripts/check_statements.py (377 theorems; I in its 3 December version)
  N1, N2, N3, and I5.stake_unbounded          original_checks/check_new_statements.py  <root>
  N4                                          original_checks/check_statements_N4.py    <root>
  N6                                          original_checks/check_statements_N6.py    <statements> <module>
  Anytime                                     original_checks/check_statements_anytime.py <root>
  AnytimeDrift                                original_checks/check_statements_anytime_drift.py <statements> <module>
  Prop22Bound, Mix51                          original_checks/check_statements_anytime_drift.py <statements> <module>
  MapA, MapB, MapC                            original_checks/check_statements_map.py     (run from the root)
  Map46, Map52, P50Cap                        original_checks/check_statements_map46.py, _map52.py, _p50cap.py
  MapCert                                     original_checks/check_statements_mapcert.py <statements> <module>
  the enforceable core (78 statements)        original_checks/extract.py check            (from a view, below)
  the pending-report hold (24)                original_checks/hold_extract.py             (from a view)
  the work cap (27)                           original_checks/workcap_extract.py check    (from a view)
  Limits (18)                                 a text check written for this release (below); verify.sh also
                                              elaborates statements/limits/Audit.lean, which restates each statement
                                              and closes it with the proved theorem

The scripts of N1 to Map52 read statements/<file> and StakedResponsibility/<module> under one root, which is this
package's root. The three scripts of the core read Statements.lean (or HoldStatements.lean) and the module from the
directory they are run in; each is run in a temporary directory of links to this package's files under the names the
script expects. check_statements_N6.py and check_statements_anytime_drift.py exit 0 whatever they find, so their
verdicts are read from their last lines. check_statements_anytime_drift.py is the AnytimeDrift folder's
audit/check_statements.py, and check_statements_mapcert.py the MapCert folder's tools/check_statements_match.py,
each renamed and otherwise unchanged. The folders of Prop22Bound and Mix51 (4 December 2026) checked their statements
with a byte-identical copy of that audit/check_statements.py (sha256 3ac1b6973f66b841...), so the same script checks
them here. MapCert's data files (StakedResponsibility/MapCertData/) have no statements
file: they were generated from the decision map's certificates (scripts/provenance/gen_mapcert_data.py, provenance
only, not run here), and their theorems are the certified lines of Table 7.

Last, every module (those under StakedResponsibility/MapCertData/ included) is scanned, comments removed, for `sorry`, the tactic `admit`, `native_decide`, an axiom
declaration, `implemented_by`, `extern` and `@[csimp]`. (Limits/Prop16.lean names a set `admit`; a binder is not the
tactic, and the build and the axiom audit would see a `sorry` in any case.)

Exit status 0 if every check passes, 1 otherwise.
"""
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OC = os.path.join(ROOT, 'scripts', 'original_checks')
LIBS = ('StakedResponsibility', 'Limits', 'WorkCap', 'EnforceableCore')


def run(cmd, cwd):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).rstrip('\n').split('\n')


def view(links):
    """A temporary directory with each name linked to a file of the package."""
    d = tempfile.mkdtemp(prefix='sr_view_')
    for name, target in links.items():
        p = os.path.join(d, name)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        os.symlink(os.path.join(ROOT, target), p)
    return d


def limits_text_check():
    """Each theorem of statements/limits/Statements.lean stands in statements/limits/Audit.lean word for word
    (whitespace aside) under the name audit_<name>, once, and the proof of audit_<name> in Audit.lean uses the proved theorem <name>."""
    S = open(os.path.join(ROOT, 'statements/limits/Statements.lean'), encoding='utf-8').read()
    A = open(os.path.join(ROOT, 'statements/limits/Audit.lean'), encoding='utf-8').read()
    norm = lambda s: ' '.join(s.split())
    nA = norm(A)
    ok, n, lines = True, 0, []
    for m in re.finditer(r'^theorem (\S+)', S, re.M):
        name = m.group(1)
        rest = S[m.start():]
        k = rest.find(':= by')
        if k < 0:
            lines.append('%s: no ":= by"' % name); ok = False; continue
        text = 'theorem audit_%s%s' % (name, rest[len('theorem ' + name):k])
        n += 1
        c = nA.count(norm(text) + ' :=')
        if c != 1:
            lines.append('%s: %d copies in Audit.lean' % (name, c)); ok = False
        a = re.search(r'^theorem audit_%s\b' % re.escape(name), A, re.M)
        proof = ''
        if a:
            j = A.find(':= by', a.start())
            nxt = re.search(r'^(theorem |/--|#print)', A[j:], re.M) if j >= 0 else None
            proof = A[j:j + nxt.start()] if nxt else A[j:]
        if not re.search(r'(?<![\w.])(AfS\.Limits\.)?%s(?![\w\'])' % re.escape(name), proof):
            lines.append('%s: the proof of audit_%s does not use %s' % (name, name, name)); ok = False
    lines.append('%d statements of statements/limits/Statements.lean word for word in statements/limits/Audit.lean: %s'
                 % (n, 'PASS' if ok else 'FAIL'))
    return ok, lines


def strip_comments(s):
    out, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and s.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j; continue
        out.append(s[i]); i += 1
    return ''.join(out)


def scan():
    ok, n, lines = True, 0, []
    files = []
    for lib in LIBS:
        for dirpath, dirnames, filenames in os.walk(os.path.join(ROOT, lib)):
            files += [os.path.relpath(os.path.join(dirpath, f), ROOT) for f in filenames if f.endswith('.lean')]
    for p in sorted(files):
        if True:
            code = strip_comments(open(os.path.join(ROOT, p), encoding='utf-8').read())
            n += 1
            hits = [w for w in ('sorry', 'native_decide') if re.search(r'(?<![\w.])' + w + r'(?![\w\'])', code)]
            if re.search(r'(^\s*(·\s*)?admit\s*$)|(\bby\s+admit\b)|([;>]\s*admit\b)', code, re.M):
                hits.append('admit (tactic)')
            if re.search(r'^\s*(@\[[^\]]*\]\s*)?(private\s+|protected\s+)*axiom\s', code, re.M):
                hits.append('axiom declaration')
            if re.search(r'\bimplemented_by\b|\bextern\b|@\[csimp\]', code):
                hits.append('implemented_by/extern/csimp')
            if hits:
                ok = False
                lines.append('%s: %s' % (p, ', '.join(hits)))
    lines.append('%d modules scanned for sorry, admit, native_decide, axiom, implemented_by, extern: %s'
                 % (n, 'PASS' if ok else 'FAIL'))
    return ok, lines


def main():
    py = [sys.executable, '-I']
    checks = []   # (label, ok, output lines)

    def add(label, rc, out, ok_line=None):
        ok = rc == 0 and (ok_line is None or (out and out[-1].strip() == ok_line))
        checks.append((label, ok, out))

    rc, out = run(py + [os.path.join(ROOT, 'scripts', 'check_statements.py')], ROOT)
    add('M1 to M8: scripts/check_statements.py', rc, out)
    rc, out = run(py + [os.path.join(OC, 'check_new_statements.py'), ROOT], ROOT)
    add('N1, N2, N3, I5.stake_unbounded: check_new_statements.py', rc, out)
    rc, out = run(py + [os.path.join(OC, 'check_statements_N4.py'), ROOT], ROOT)
    add('N4: check_statements_N4.py', rc, out)
    rc, out = run(py + [os.path.join(OC, 'check_statements_N6.py'), 'statements/N6_Statements.lean',
                        'StakedResponsibility/N6.lean'], ROOT)
    add('N6: check_statements_N6.py', rc, out, ok_line='ALL_SAME')
    rc, out = run(py + [os.path.join(OC, 'check_statements_anytime.py'), ROOT], ROOT)
    add('Anytime: check_statements_anytime.py', rc, out)
    rc, out = run(py + [os.path.join(OC, 'check_statements_anytime_drift.py'), 'statements/AnytimeDrift_Statements.lean',
                        'StakedResponsibility/AnytimeDrift.lean'], ROOT)
    add('AnytimeDrift: check_statements_anytime_drift.py', rc, out,
        ok_line='statements: 3  sorry in proofs: 0  overall: PASS')
    for label, stm, mod, last in (
            ('Prop22Bound', 'statements/Prop22Bound_Statements.lean', 'StakedResponsibility/Prop22Bound.lean',
             'statements: 3  sorry in proofs: 0  overall: PASS'),
            ('Mix51', 'statements/Mix51_Statements.lean', 'StakedResponsibility/Mix51.lean',
             'statements: 6  sorry in proofs: 0  overall: PASS')):
        rc, out = run(py + [os.path.join(OC, 'check_statements_anytime_drift.py'), stm, mod], ROOT)
        add('%s: check_statements_anytime_drift.py' % label, rc, out, ok_line=last)
    for label, script, last in (('MapA, MapB, MapC', 'check_statements_map.py', 'ALL PASS'),
                                ('Map46', 'check_statements_map46.py', None),
                                ('Map52', 'check_statements_map52.py', None),
                                ('P50Cap', 'check_statements_p50cap.py', None)):
        rc, out = run(py + [os.path.join(OC, script)], ROOT)
        add('%s: %s' % (label, script), rc, out, ok_line=last)
    rc, out = run(py + [os.path.join(OC, 'check_statements_mapcert.py'), 'statements/MapCert_Statements.lean',
                        'StakedResponsibility/MapCert.lean'], ROOT)
    add('MapCert: check_statements_mapcert.py', rc, out, ok_line='98 declarations, 0 not found')
    views = []
    for label, script, args, links in (
            ('enforceable core: extract.py check', 'extract.py', ['check'],
             {'Statements.lean': 'statements/core/Statements.lean',
              'EnforceableCore/Proofs.lean': 'EnforceableCore/Proofs.lean'}),
            ('pending-report hold: hold_extract.py', 'hold_extract.py', [],
             {'HoldStatements.lean': 'statements/core/HoldStatements.lean',
              'EnforceableCore/Hold.lean': 'EnforceableCore/Hold.lean'}),
            ('work cap: workcap_extract.py check', 'workcap_extract.py', ['check'],
             {'Statements.lean': 'statements/core/WorkCapStatements.lean',
              'WorkCap/Proofs.lean': 'WorkCap/Proofs.lean'})):
        d = view(links)
        views.append(d)
        rc, out = run(py + [os.path.join(OC, script)] + args, d)
        add(label, rc, out)
    ok, out = limits_text_check()
    checks.append(('Limits: text check of statements/limits/Audit.lean', ok, out))
    ok, out = scan()
    checks.append(('source scan', ok, out))
    for d in views:
        for dirpath, dirnames, filenames in os.walk(d, topdown=False):
            for f in filenames:
                os.unlink(os.path.join(dirpath, f))
            os.rmdir(dirpath)
    all_ok = True
    for label, ok, out in checks:
        all_ok &= bool(ok)
        print('%s: %s' % (label, 'PASS' if ok else 'FAIL'))
        shown = out if not ok else [l for l in out if l.strip()][-3:]
        for l in shown:
            print('    ' + l)
    print('statement checks, %d scripts and checks: %s' % (len(checks), 'PASS' if all_ok else 'FAIL'))
    return 0 if all_ok else 1


if __name__ == '__main__':
    sys.exit(main())
