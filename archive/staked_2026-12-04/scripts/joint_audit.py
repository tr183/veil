#!/usr/bin/env python3
"""The joint axiom audit of the release: nine Lean files, audit/Audit_Release_G1.lean to G9.lean, then the checker.

    python3 -I scripts/joint_audit.py [OUT_DIR]

Run from anywhere, after the build. OUT_DIR (default .lake/verify/audit) receives Lean's output of each file.

What is audited. audit/names.tsv lists every name that the source folders' own axiom audits covered, 1,678 entries
(1,633 distinct pairs of a name and the import set it was audited with): the 421 declarations of the previous
release's concordance.csv, and the names of the audits of N1 to N6, Anytime, AnytimeDrift (9), Prop22Bound (8), the
map (MapA, MapB, MapC), Mix51 (10), Map46, Map52, P50Cap, MapCert with its data files (619), the limits (with Arms) and
the core (129). Its column `source_audit` names the audit each came from. Prop22Bound's audit, which imported
Prop22Bound alone, printed its 3 declarations and 5 of the library's it uses; they are listed with that import.

Why nine files. Several modules declare the same names (M1 to M7b share `AfS.Process` and more), so Lean refuses to
import them all into one file. The groups were found on the test machine by asking Lean which import sets it accepts
(68 tests), and audit/groups.tsv records them; G9, added with MapCert and AnytimeDrift, imports those modules alone
(MapCert cannot be imported with Map52, which G2 imports), and since 4 December also Prop22Bound and Mix51, which
Lean accepts with them (AfS.anytime_drift, in both AnytimeDrift's audit and Prop22Bound's, is printed once): each group imports a set of modules that Lean accepts together, and
every name of names.tsv is printed in a group that imports its own modules. The generated files are shipped as they
were run.

The checker (the logic of the joint build's check_audit.py, which read the same files): for each group, Lean exits
0 and reports no error; each `#print axioms` name of the file is reported exactly once; no name depends on an axiom
other than propext, Classical.choice and Quot.sound (so no sorryAx, no Lean.ofReduceBool); Lean reports no name it
was not asked for; and every (name, import set) of names.tsv is printed in a group that imports that set. It also
checks that every declaration of concordance.csv is printed in a group that imports its module, directly or
through another module of the package.

Set LEAN_NUM_THREADS to pass --threads to Lean. Exit status 0 if everything passes, 1 otherwise.
"""
import collections
import csv
import glob
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def closure(mods):
    """The modules of this package that a set of imports brings in, the imports themselves included."""
    seen, todo = set(), list(mods)
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        f = os.path.join(ROOT, *m.split('.')) + '.lean'
        if os.path.isfile(f):
            todo += re.findall(r'^import (\S+)', open(f, encoding='utf-8').read(), re.M)
    return seen


def main():
    out_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, '.lake', 'verify', 'audit')
    os.makedirs(out_dir, exist_ok=True)
    threads = os.environ.get('LEAN_NUM_THREADS', '').strip()
    targs = ['--threads=%s' % threads] if threads.isdigit() else []
    allnames = set()
    srcs = collections.Counter()
    with open(os.path.join(ROOT, 'audit', 'names.tsv'), encoding='utf-8') as f:
        for line in f.read().splitlines()[1:]:
            g, n, mod, src = line.split('\t')
            srcs[src] += 1
            allnames.add((n, tuple(sorted(mod.split(',')))))
    files = sorted(glob.glob(os.path.join(ROOT, 'audit', 'Audit_Release_G*.lean')),
                   key=lambda p: int(re.search(r'G(\d+)\.lean$', p).group(1)))
    ok, total, seen_ax, covered = True, 0, set(), set()
    printed = []   # (set of names, set of imports) per group
    for p in files:
        g = re.search(r'(G\d+)\.lean$', p).group(1)
        src = open(p, encoding='utf-8').read()
        want = re.findall(r'^#print axioms (\S+)', src, re.M)
        imps = set(re.findall(r'^import (\S+)', src, re.M))
        r = subprocess.run(['lake', 'env', 'lean'] + targs + [os.path.relpath(p, ROOT)], cwd=ROOT,
                           capture_output=True, text=True)
        text = r.stdout + r.stderr
        with open(os.path.join(out_dir, 'audit_%s.log' % g), 'w', encoding='utf-8') as f:
            f.write(text)
        flat = re.sub(r'\s+', ' ', text)
        found = collections.defaultdict(list)
        for m in re.finditer(r"'([^ ]+?)' depends on axioms: \[([^\]]*)\]", flat):
            found[m.group(1)].append({a.strip() for a in m.group(2).split(',') if a.strip()})
        for m in re.finditer(r"'([^ ]+?)' does not depend on any axioms", flat):
            found[m.group(1)].append(set())
        errs = [l for l in text.splitlines() if re.search(r':\d+:\d+: error', l)]
        bad = []
        if r.returncode != 0:
            bad.append('lean exited with %d' % r.returncode)
        if errs:
            bad.append('%d errors, the first: %s' % (len(errs), errs[0][:200]))
        for n in want:
            total += 1
            got = found.get(n)
            if not got:
                bad.append('%s: no line' % n); continue
            if len(got) != 1:
                bad.append('%s: %d lines' % (n, len(got))); continue
            seen_ax |= got[0]
            if got[0] - ALLOWED:
                bad.append('%s: uses %s' % (n, ', '.join(sorted(got[0] - ALLOWED))))
        extra = set(found) - set(want)
        if extra:
            bad.append('names not asked for: %s' % ', '.join(sorted(extra)[:10]))
        for n, key in allnames:
            if n in want and set(key) <= imps:
                covered.add((n, key))
        printed.append((set(want), closure(imps)))
        print('%-4s %2d imports %4d names: %s' % (g, len(imps), len(want), 'PASS' if not bad else 'FAIL'))
        for b in bad[:40]:
            print('      ' + b)
        ok &= not bad
    missing = allnames - covered
    if missing:
        ok = False
        print('names of audit/names.tsv in no group with their imports: %d, for example %s'
              % (len(missing), sorted(missing)[:5]))
    # the concordance: every declaration it cites is audited with its module imported
    rows, unaudited = 0, []
    with open(os.path.join(ROOT, 'concordance.csv'), encoding='utf-8', newline='') as f:
        for row in csv.DictReader(f):
            n, mod = row['declaration'].strip(), row['module'].strip()
            if not n or not mod:
                continue
            rows += 1
            if not any(n in names and mod in imps for names, imps in printed):
                unaudited.append('%s (%s)' % (n, mod))
    if unaudited:
        ok = False
        print('declarations of concordance.csv not audited with their module: %d, for example %s'
              % (len(unaudited), ', '.join(unaudited[:5])))
    print('entries of audit/names.tsv by source audit:')
    for s, c in sorted(srcs.items()):
        print('   %-40s %d' % (s, c))
    print('distinct (name, import set) pairs: %d; #print axioms lines checked: %d' % (len(allnames), total))
    print('concordance.csv: %d declarations, %d not audited with their module' % (rows, len(unaudited)))
    print('axioms seen: %s' % (', '.join(sorted(seen_ax)) or 'none'))
    print('joint axiom audit, %d groups, %d names: %s' % (len(files), total, 'PASS' if ok and files else 'FAIL'))
    return 0 if ok and files else 1


if __name__ == '__main__':
    sys.exit(main())
