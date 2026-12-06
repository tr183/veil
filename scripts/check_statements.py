#!/usr/bin/env python3
"""Statement checks of the veil release.

    python3 -I scripts/check_statements.py

Naming. A statements file names its proof module: statements/<N>_Statements.lean mirrors Veil/<N>.lean, and
statements/<Lib>_<N>_Statements.lean mirrors <Lib>/<N>.lean for each other proof library listed in LIBS (since release
40: VeilCtl, so statements/VeilCtl_Restart_Statements.lean mirrors VeilCtl/Restart.lean). No module of Veil/ has a
name beginning with `VeilCtl_`, so the two forms cannot be confused.

For each statements file: every top-level declaration, with its docstring if it has one (from `/--`,
across any blank lines, to the end of the declaration's header: through `:= by` for a theorem or lemma, the whole
block for a definition or structure, modifiers such as `noncomputable` included), appears word for word in its proof
module. Declarations are found in the code with comments blanked out, so a docstring line that begins with a
keyword is not taken for a declaration. Then a scan of the proof modules (Veil/, VeilCtl/) for `sorry`, `admit` used
as a tactic (a constructor or field named `admit`, always applied to arguments on the same line, is not one), `native_decide`, an
`axiom` declaration, `implemented_by` and `extern`.

Then the cited names (since release 40): statements/CITED.txt lists, one per line, the full names of the declarations
the paper and its supplement cite and nothing else (scripts/cited_names.py writes it from the paper's backticked
names; empty lines are skipped, and any other line that is not a declared name fails). Each must be declared in a proof module, and the statements file of that
module must declare the same full name (namespaces followed through `namespace`, `section` and `end`); the
word-for-word check above then covers its statement. Prints one line per check and exits 0 only if all pass.
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = ['VeilCtl']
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

NS_OPEN = re.compile(r'^namespace (\S+)')
SEC_OPEN = re.compile(r'^(?:noncomputable )?section(?: (\S+))?\s*$')
NS_END = re.compile(r'^end(?: (\S+))?\s*$')
IDENT = re.compile(r"[A-Za-z_\u00c0-\u1fff][\w'.\u00c0-\u1fff\u2080-\u209c!?]*$")


def full_names(s):
    """The full names of the top-level declarations of s, namespaces followed through `namespace`, `section` and
    `end` (a name beginning `_root_.` is taken from the root)."""
    code = strip_comments(s)
    stack, out = [], []
    for line in code.split('\n'):
        m = NS_OPEN.match(line)
        if m:
            stack.append(('ns', m.group(1))); continue
        m = SEC_OPEN.match(line)
        if m:
            stack.append(('sec', m.group(1) or '')); continue
        m = NS_END.match(line)
        if m:
            if stack:
                stack.pop()
            continue
        m = DECL.match(line)
        if m and IDENT.match(m.group(1)):
            n = m.group(1)
            if n.startswith('_root_.'):
                out.append(n[len('_root_.'):])
            else:
                ns = '.'.join(x for k, x in stack if k == 'ns')
                out.append(ns + '.' + n if ns else n)
    return out


def proof_files():
    """(module, path) of every proof module: Veil.<N> and <Lib>.<N> for <Lib> in LIBS."""
    out = []
    for lib in ['Veil'] + LIBS:
        for f in sorted(glob.glob(os.path.join(ROOT, lib, '*.lean'))):
            out.append(('%s.%s' % (lib, os.path.basename(f)[:-5]), f))
    return out


def proof_of(st):
    """The proof module and its path for the statements file st."""
    name = os.path.basename(st)[:-len('_Statements.lean')]
    for lib in LIBS:
        if name.startswith(lib + '_'):
            n = name[len(lib) + 1:]
            return '%s.%s' % (lib, n), os.path.join(ROOT, lib, n + '.lean')
    return 'Veil.' + name, os.path.join(ROOT, 'Veil', name + '.lean')


def main():
    ok = True
    n = 0
    mirrored = {}
    for st in sorted(glob.glob(os.path.join(ROOT, 'statements', '*_Statements.lean'))):
        name = os.path.basename(st)[:-len('_Statements.lean')]
        mod, pf = proof_of(st)
        rel = os.path.relpath(pf, ROOT)
        s, p = open(st, encoding='utf-8').read(), open(pf, encoding='utf-8').read()
        mirrored[mod] = set(full_names(s))
        blocks = blocks_of(s)
        if not blocks:
            print('%s: no statement blocks found: FAIL' % name); ok = False
        for decl, kind, b in blocks:
            key = b.split(':= by')[0] + ':= by' if kind in ('theorem', 'lemma') else b
            found = key in p
            n += 1
            ok &= found
            print('statement %s.%s word for word in %s: %s' % (name, decl, rel, 'PASS' if found else 'FAIL'))
    for f in sorted(glob.glob(os.path.join(ROOT, 'Veil', '*.lean')) + glob.glob(os.path.join(ROOT, 'VeilCtl', '*.lean'))):
        code = strip_comments(open(f, encoding='utf-8').read())
        hits = [label for rx, label in FORBIDDEN if re.search(rx, code, re.M)]
        ok &= not hits
        print('scan %s: %s' % (os.path.relpath(f, ROOT), 'FAIL (%s)' % ', '.join(hits) if hits else 'PASS'))
    declared = {}
    for mod, f in proof_files():
        for fq in full_names(open(f, encoding='utf-8').read()):
            declared.setdefault(fq, mod)
    cited = os.path.join(ROOT, 'statements', 'CITED.txt')
    nc = 0
    if not os.path.exists(cited):
        print('cited names: statements/CITED.txt missing: FAIL'); ok = False
    else:
        for line in open(cited, encoding='utf-8'):
            fq = line.strip()
            if not fq:
                continue
            nc += 1
            mod = declared.get(fq)
            if mod is None:
                print('cited %s: declared in no proof module: FAIL' % fq); ok = False
            elif fq not in mirrored.get(mod, ()):
                print('cited %s (%s): no mirror in its statements file: FAIL' % (fq, mod)); ok = False
            else:
                print('cited %s mirrored in the statements file of %s: PASS' % (fq, mod))
    print('statement checks: %d blocks, %d cited names, %s' % (n, nc, 'all PASS' if ok else 'FAILED'))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
