#!/usr/bin/env python3
"""Audit the axioms of every declaration the papers cite.

    python3 -I scripts/audit_axioms.py [OUT_DIR]

Run from anywhere, after `lake build`. For each module named in concordance.csv it writes a Lean file
OUT_DIR/Axioms_<module>.lean (default OUT_DIR: .lake/verify/axioms) that imports only that module and
runs `#print axioms` on every declaration of the concordance in that module. It runs each file with
`lake env lean` from the package root and reads what Lean prints. A declaration passes if Lean names
it once and lists no axiom other than propext, Classical.choice and Quot.sound. Anything else fails:
sorryAx, any other axiom, an unknown name, a missing line, or an error from Lean.

Exit status 0 if every declaration passes, 1 otherwise.
"""
import csv
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def declarations():
    """module -> declarations, in the order of concordance.csv, each once."""
    out = {}
    with open(os.path.join(ROOT, 'concordance.csv'), encoding='utf-8', newline='') as f:
        for row in csv.DictReader(f):
            mod, name = row['module'].strip(), row['declaration'].strip()
            if not mod or not name:
                continue
            lst = out.setdefault(mod, [])
            if name not in lst:
                lst.append(name)
    return out


def parse(text):
    """name -> list of axioms, from the output of #print axioms (a message may wrap over lines)."""
    found = {}
    flat = re.sub(r'\s+', ' ', text)
    for m in re.finditer(r"'([^ ]+?)' depends on axioms: \[([^\]]*)\]", flat):
        found.setdefault(m.group(1), []).append([a.strip() for a in m.group(2).split(',') if a.strip()])
    for m in re.finditer(r"'([^ ]+?)' does not depend on any axioms", flat):
        found.setdefault(m.group(1), []).append([])
    return found


def main():
    out_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, '.lake', 'verify', 'axioms')
    os.makedirs(out_dir, exist_ok=True)
    decls = declarations()
    total, bad, failed, lines = 0, 0, False, []
    seen_axioms = set()
    for mod in sorted(decls):
        names = decls[mod]
        short = mod.split('.')[-1]
        src = os.path.join(out_dir, 'Axioms_%s.lean' % short)
        with open(src, 'w', encoding='utf-8') as f:
            f.write('import %s\n\n' % mod)
            for n in names:
                f.write('#print axioms %s\n' % n)
        r = subprocess.run(['lake', 'env', 'lean', src], cwd=ROOT, capture_output=True, text=True)
        text = r.stdout + r.stderr
        with open(src[:-5] + '.out', 'w', encoding='utf-8') as f:
            f.write(text)
        found = parse(text)
        mod_bad = []
        if r.returncode != 0:
            mod_bad.append('Lean exited with %d' % r.returncode)
        errs = [l for l in text.split('\n') if re.search(r':\d+:\d+: error', l)]
        if errs:
            mod_bad.append('Lean reported %d error(s), the first: %s' % (len(errs), errs[0][:200]))
        for n in names:
            total += 1
            got = found.get(n)
            if got is None:
                mod_bad.append('%s: no #print axioms line' % n); bad += 1; continue
            if len(got) != 1:
                mod_bad.append('%s: %d lines' % (n, len(got))); bad += 1; continue
            axs = set(got[0])
            seen_axioms |= axs
            extra = axs - ALLOWED
            if extra:
                mod_bad.append('%s: uses %s' % (n, ', '.join(sorted(extra)))); bad += 1
        extra_names = set(found) - set(names)
        if extra_names:
            mod_bad.append('lines for names not asked for: %s' % ', '.join(sorted(extra_names)))
        status = 'PASS' if not mod_bad else 'FAIL'
        lines.append('%-32s %3d declarations: %s' % (mod, len(names), status))
        lines.extend('    ' + x for x in mod_bad)
        failed |= bool(mod_bad)
    print('\n'.join(lines))
    print('axioms seen: %s' % (', '.join(sorted(seen_axioms)) or 'none'))
    ok = bad == 0 and not failed and total > 0
    print('axiom audit, %d declarations in %d modules, only %s: %s'
          % (total, len(decls), ', '.join(sorted(ALLOWED)), 'PASS' if ok else 'FAIL'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
