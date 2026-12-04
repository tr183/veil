#!/usr/bin/env python3
"""Statement checks of the veil release.

    python3 -I scripts/check_statements.py

For each statements/<N>_Statements.lean: every docstring-and-declaration block (from `/--` to the end of the
declaration's header: through `:= by` for a theorem or lemma, the whole block for a definition or structure, modifiers
such as `noncomputable` included) appears word for word in Veil/<N>.lean, and every top-level declaration of the
statements file belongs to such a block. Then a scan of the proof modules (Veil/, VeilCtl/) for `sorry`, `admit`,
`native_decide`, an `axiom` declaration, `implemented_by` and `extern`. Prints one line per check and exits 0 only if
all pass.
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MOD = r'(?:(?:noncomputable|private|protected|@\[[^\]\n]*\])\s+)*'
KW = r'(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)'
BLOCK = re.compile(r'/--(?:(?!-/).)*-/\n' + MOD + KW + r' .*?(?=\n\n|\n/--|\nend )', re.S)
DECL = re.compile(r'^' + MOD + KW + r' (\S+)', re.M)
FORBIDDEN = [(r'\bsorry\b', 'sorry'), (r'\badmit\b', 'admit'), (r'native_decide', 'native_decide'),
             (r'^\s*(?:private\s+|protected\s+)?axiom\b', 'axiom declaration'), (r'implemented_by', 'implemented_by'),
             (r'@\[\s*extern', 'extern')]


def strip_comments(s):
    s = re.sub(r'/-(?:(?!-/).)*-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)


def main():
    ok = True
    n = 0
    for st in sorted(glob.glob(os.path.join(ROOT, 'statements', '*_Statements.lean'))):
        name = os.path.basename(st)[:-len('_Statements.lean')]
        pf = os.path.join(ROOT, 'Veil', name + '.lean')
        s, p = open(st, encoding='utf-8').read(), open(pf, encoding='utf-8').read()
        blocks = BLOCK.findall(s)
        if not blocks:
            print('%s: no statement blocks found: FAIL' % name); ok = False
        seen = []
        for b in blocks:
            m = re.search(r'\n' + MOD + r'(theorem|lemma|def|abbrev|structure|inductive|instance|class) (\S+)', b)
            kind, decl = m.group(1), m.group(2)
            key = b.split(':= by')[0] + ':= by' if kind in ('theorem', 'lemma') else b
            found = key in p
            n += 1
            ok &= found
            seen.append(decl)
            print('statement %s.%s word for word in Veil/%s.lean: %s' % (name, decl, name, 'PASS' if found else 'FAIL'))
        for decl in DECL.findall(strip_comments(s)):
            if decl not in seen:
                ok = False
                print('statement %s.%s declared without a docstring block: FAIL' % (name, decl))
    for f in sorted(glob.glob(os.path.join(ROOT, 'Veil', '*.lean')) + glob.glob(os.path.join(ROOT, 'VeilCtl', '*.lean'))):
        code = strip_comments(open(f, encoding='utf-8').read())
        hits = [label for rx, label in FORBIDDEN if re.search(rx, code, re.M)]
        ok &= not hits
        print('scan %s: %s' % (os.path.relpath(f, ROOT), 'FAIL (%s)' % ', '.join(hits) if hits else 'PASS'))
    print('statement checks: %d blocks, %s' % (n, 'all PASS' if ok else 'FAILED'))
    sys.exit(0 if ok else 1)


main()
