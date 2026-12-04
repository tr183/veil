#!/usr/bin/env python3
"""Statement checks of the veil release.

    python3 -I scripts/check_statements.py

For each statements/<N>_Statements.lean: every top-level declaration, with its docstring if it has one (from `/--`,
across any blank lines, to the end of the declaration's header: through `:= by` for a theorem or lemma, the whole
block for a definition or structure, modifiers such as `noncomputable` included), appears word for word in
Veil/<N>.lean. Declarations are found in the code with comments blanked out, so a docstring line that begins with a
keyword is not taken for a declaration. Then a scan of the proof modules (Veil/, VeilCtl/) for `sorry`, `admit` used
as a tactic (a constructor or field named `admit`, always applied to arguments on the same line, is not one), `native_decide`, an
`axiom` declaration, `implemented_by` and `extern`. Prints one line per check and exits 0 only if all pass.
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MOD = r'(?:(?:noncomputable|private|protected|@\[[^\]\n]*\])\s+)*'
KW = r'(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)'
DECL = re.compile(r'^' + MOD + KW + r' (\S+)', re.M)
DOC_BEFORE = re.compile(r'/--(?:(?!-/).)*-/\n(?:[ \t]*\n)*$', re.S)
END = re.compile(r'\n\n|\n/--|\nend ')
FORBIDDEN = [(r'\bsorry\b', 'sorry'), (r"(?<![\w.'])admit(?![\w'])(?![ \t]+[\w(.])", 'admit (tactic)'),
             (r'native_decide', 'native_decide'),
             (r'^\s*(?:private\s+|protected\s+)?axiom\b', 'axiom declaration'), (r'implemented_by', 'implemented_by'),
             (r'@\[\s*extern', 'extern')]


def strip_comments(s):
    """Comments blanked out with spaces, so that positions and line breaks are kept."""
    s = re.sub(r'/-(?:(?!-/).)*-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', lambda m: ' ' * len(m.group(0)), s)


def blocks_of(s):
    """(name, kind, block) for every top-level declaration of s, its docstring included when it has one."""
    code = strip_comments(s)
    out = []
    for m in DECL.finditer(code):
        start = m.start()
        d = DOC_BEFORE.search(s, 0, start)
        if d:
            start = d.start()
        e = END.search(s, m.end())
        block = s[start:e.start() if e else len(s)]
        kind = re.search(KW, code[m.start():m.end()]).group(0)
        out.append((m.group(1), kind, block))
    return out


def main():
    ok = True
    n = 0
    for st in sorted(glob.glob(os.path.join(ROOT, 'statements', '*_Statements.lean'))):
        name = os.path.basename(st)[:-len('_Statements.lean')]
        pf = os.path.join(ROOT, 'Veil', name + '.lean')
        s, p = open(st, encoding='utf-8').read(), open(pf, encoding='utf-8').read()
        blocks = blocks_of(s)
        if not blocks:
            print('%s: no statement blocks found: FAIL' % name); ok = False
        for decl, kind, b in blocks:
            key = b.split(':= by')[0] + ':= by' if kind in ('theorem', 'lemma') else b
            found = key in p
            n += 1
            ok &= found
            print('statement %s.%s word for word in Veil/%s.lean: %s' % (name, decl, name, 'PASS' if found else 'FAIL'))
    for f in sorted(glob.glob(os.path.join(ROOT, 'Veil', '*.lean')) + glob.glob(os.path.join(ROOT, 'VeilCtl', '*.lean'))):
        code = strip_comments(open(f, encoding='utf-8').read())
        hits = [label for rx, label in FORBIDDEN if re.search(rx, code, re.M)]
        ok &= not hits
        print('scan %s: %s' % (os.path.relpath(f, ROOT), 'FAIL (%s)' % ', '.join(hits) if hits else 'PASS'))
    print('statement checks: %d blocks, %s' % (n, 'all PASS' if ok else 'FAILED'))
    sys.exit(0 if ok else 1)


main()
