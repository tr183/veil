#!/usr/bin/env python3
"""Check that every theorem of the thirteen statements files of milestones M1 to M8 is proved, word for word, in a
proof module.

    python3 -I scripts/check_statements.py

Release of 3 December 2026: this is the script of the previous release, with this paragraph added and one comment
in FILES. Milestone I is checked here in its version of 3 December 2026: statements/I_Statements.lean (sha256
9a5811c3...) against StakedResponsibility/I.lean (6c89de18...), the version with the fix of Proposition 32(a), in
which I5.stake_unbounded asks tv <= 1. The superseded pair (I_Statements.lean 10a606ec..., I.lean 2d7dc0de...) is
not in this release. The statements of the other milestones of this release are checked by
scripts/run_statement_checks.py, which also runs this script.

The milestones were checked with five scripts when they were written. They are kept, unchanged, in
scripts/original_checks/ (check_split.py for milestone 5; check_m3_v2.py, check_m4_v2.py,
check_m6_v2.py and check_m7_v2.py). Each reads its files from one fixed directory; on the author's
machine that was an absolute path, which in this package is written './' (3 December 2026: that line
and two comments naming machines are the only changes). This script makes a temporary directory in which
every file has its original name and is a link to the file of this package, runs each original script
on that directory with only that directory name changed, and reads its verdict. Milestones 1 and 2 have one proof file each and had no
such script; they are checked here with the logic of check_split.py for one proof file. It also checks
the number of theorems in each statements file against the number the papers give.

Milestones G, G2, H, I and M8 (added 3 December 2026) were checked with five more scripts, kept unchanged in
scripts/original_checks/ as well (G_check_statements.py, G2_check_statements.py, H_check_statements.py,
I_check_statements.py and M8_check_statements.py). M8_check_statements.py is run here in its mode `verbatim`, with
only its directory changed. The other four also read Lean's output of the run of record, which is not in this
package (step 6 of verify.sh audits the axioms instead), so their statement checks are run here with their own logic,
copied below: each statement of the statements file stands in the proof module once, word for word (whitespace
aside), as that script extracts it, and the module holds no sorry, admit, native_decide or axiom declaration outside
comments.

Exit status 0 if every check passes, 1 otherwise.
"""
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIGINAL_DIR = "'./'"  # how each original script names its directory: the one it is run from

# original file name -> file of this package
FILES = {
    'Statements.lean': 'statements/Statements.lean',
    'Proofs.lean': 'StakedResponsibility/M1.lean',
    'Statements_M2_final.lean': 'statements/Statements_M2_final.lean',
    'Proofs_M2_final.lean': 'StakedResponsibility/M2.lean',
    'Statements_M3_v2.lean': 'statements/Statements_M3_v2.lean',
    'Proofs_M3a_v2.lean': 'StakedResponsibility/M3a.lean',
    'Proofs_M3b_v2.lean': 'StakedResponsibility/M3b.lean',
    'Statements_M4_v2.lean': 'statements/Statements_M4_v2.lean',
    'Proofs_M4a_v2.lean': 'StakedResponsibility/M4a.lean',
    'Proofs_M4b_v2.lean': 'StakedResponsibility/M4b.lean',
    'Statements_M5_final.lean': 'statements/Statements_M5_final.lean',
    'Proofs_M5a.lean': 'StakedResponsibility/M5a.lean',
    'Proofs_M5b.lean': 'StakedResponsibility/M5b.lean',
    'Statements_M6_v2.lean': 'statements/Statements_M6_v2.lean',
    'Proofs_M6a_v2.lean': 'StakedResponsibility/M6a.lean',
    'Proofs_M6b_v2.lean': 'StakedResponsibility/M6b.lean',
    'Statements_M7_v2.lean': 'statements/Statements_M7_v2.lean',
    'Proofs_M7a_v2.lean': 'StakedResponsibility/M7a.lean',
    'Proofs_M7b_v2.lean': 'StakedResponsibility/M7b.lean',
    'G_Statements.lean': 'statements/G_Statements.lean',
    'G_Rule.lean': 'StakedResponsibility/G.lean',
    'G2_Statements.lean': 'statements/G2_Statements.lean',
    'G2_Rules.lean': 'StakedResponsibility/G2.lean',
    'H_Statements.lean': 'statements/H_Statements.lean',
    'H_Rules.lean': 'StakedResponsibility/H.lean',
    'I_Statements.lean': 'statements/I_Statements.lean',  # the 3 December version (9a5811c3...), paired with I.lean 6c89de18...
    'I_Proofs.lean': 'StakedResponsibility/I.lean',
    'M8_Statements_v2.lean': 'statements/M8_Statements_v2.lean',
    'M8_Proofs.lean': 'StakedResponsibility/M8.lean',
    'M8b_Statements_v2.lean': 'statements/M8b_Statements_v2.lean',
    'M8b_Proofs.lean': 'StakedResponsibility/M8b.lean',
}

# milestone -> (statements file, number of theorems the papers give)
COUNTS = {
    'M1': ('Statements.lean', 7),          # Propositions 3, 4 and 6, and three counterexamples
    'M2': ('Statements_M2_final.lean', 17),  # five statements and the twelve a reviewer proposed
    'M3': ('Statements_M3_v2.lean', 40),
    'M4': ('Statements_M4_v2.lean', 46),
    'M5': ('Statements_M5_final.lean', 32),
    'M6': ('Statements_M6_v2.lean', 36),
    'M7': ('Statements_M7_v2.lean', 42),
    'G': ('G_Statements.lean', 14),         # Paper II, record, "Propositions 11 to 15 and the population model"
    'G2': ('G2_Statements.lean', 19),       # "Propositions 18 to 22"
    'H': ('H_Statements.lean', 28),         # "Propositions 23 to 28": "the 28 statements"
    'I': ('I_Statements.lean', 31),         # "Propositions 29 to 33"
    'M8': ('M8_Statements_v2.lean', 34),    # "state 34 and 31 theorems"
    'M8b': ('M8b_Statements_v2.lean', 31),
}

# the original scripts, with their arguments, and the milestone each checks
ORIGINAL = [
    ('M3', 'check_m3_v2.py', []),
    ('M4', 'check_m4_v2.py', []),
    ('M5', 'check_split.py', ['5']),
    ('M6', 'check_m6_v2.py', []),
    ('M7', 'check_m7_v2.py', []),
]

# The logic of check_split.py, for milestones with one proof file.
st = lambda t: {x.group(1): re.sub(r'\s+', ' ', x.group(2)).strip()
                for x in re.finditer(r"^theorem ([\w'.]+)(.*?)\s:=(?!=)", t, re.S | re.M)}
defs = lambda t: re.findall(r'^(?:def|structure|abbrev|inductive|instance|noncomputable def|class)\b[^\n]*',
                            re.sub(r'/-.*?-/', '', t, flags=re.S), re.M)


def check_one_file(d, statements, proofs):
    S = open(os.path.join(d, statements), encoding='utf-8').read()
    P = open(os.path.join(d, proofs), encoding='utf-8').read()
    want, got, ok, lines = st(S), st(P), True, []
    for n, v in want.items():
        if n not in got:
            lines.append('%s not proved in %s' % (n, proofs)); ok = False
        elif got[n] != v:
            lines.append('%s %s STATEMENT DIFFERS' % (proofs, n)); ok = False
    for x in defs(S):
        if x not in P:
            lines.append('%s definition missing: %s' % (proofs, x[:80])); ok = False
    if re.search(r'\bsorry\b', re.sub(r'/-.*?-/', '', P, flags=re.S)):
        lines.append('%s has sorry' % proofs); ok = False
    lines.append('all %d theorems proved once with equal statements: %s' % (len(want), ok))
    return ok, lines


# The statement extraction of each added milestone's own script, copied.
def _g_statements(text, proofs):  # G_check_statements.py, statements()
    out = {}
    for m_ in re.finditer(r'^theorem (\w+)', text, re.M):
        name = m_.group(1)
        start = m_.start()
        if proofs:
            end = text.index(':= by', start)
        else:
            nxt = re.search(r'^(theorem |-- \(|$)', text[m_.end():], re.M)
            end = m_.end() + nxt.start() if nxt else len(text)
        out[name] = re.sub(r'\s+', ' ', text[start:end]).strip()
    return out


def _g2_statements(text, proofs):  # G2_check_statements.py, statements()
    out = {}
    for m_ in re.finditer(r'^theorem (\w+)', text, re.M):
        start = m_.start()
        if proofs:
            end = text.index(':=', start)
        else:
            nxt = re.search(r'^(theorem |-- \(|$)', text[m_.end():], re.M)
            end = m_.end() + nxt.start() if nxt else len(text)
        out[m_.group(1)] = re.sub(r'\s+', ' ', text[start:end]).strip()
    return out


def _h_statements(text, proofs):  # H_check_statements.py, statements()
    out = {}
    for m_ in re.finditer(r'^theorem (\w+)', text, re.M):
        start = m_.start()
        if proofs:
            end = text.index(':= by', start)
        else:
            nxt = re.search(r'^(theorem |-- \(|end H4)', text[m_.end():], re.M)
            end = m_.end() + nxt.start() if nxt else len(text)
        out[m_.group(1)] = re.sub(r'\s+', ' ', text[start:end]).strip()
    return out


def _forbidden(code):  # as in G2_check_statements.py and H_check_statements.py
    code = re.sub(r'/-.*?-/', '', code, flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    bad = [w for w in ('sorry', 'admit', 'native_decide') if re.search(r'\b%s\b' % w, code)]
    bad += ['axiom declaration'] if re.search(r'^\s*axiom\s', code, re.M) else []
    return bad


def check_added(d, ms, statements, proofs):
    """Milestones G, G2, H and I: each statement in the proof file once, word for word, by the script's own logic."""
    S = open(os.path.join(d, statements), encoding='utf-8').read()
    P = open(os.path.join(d, proofs), encoding='utf-8').read()
    lines, ok = [], True
    if ms == 'I':  # I_check_statements.py, blocks(): each theorem up to ':= by', each def up to a blank line
        th = re.findall(r'^(theorem [A-Za-z_]+.*?:= by)$', S, flags=re.M | re.S)
        de = re.findall(r'^(def .*?)\n\n', S, flags=re.M | re.S)
        for b in th + de:
            if P.count(b) != 1:
                lines.append('%s: %s %s' % (b.split()[1], 'MISSING' if b not in P else 'more than once', proofs)); ok = False
        lines.append('%d theorems and %d definitions of %s verbatim in %s: %s' % (len(th), len(de), statements, proofs, ok))
        body = P.split('-/', 1)[1]
        bad = [w for w in (r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b', r'^axiom\b') if re.search(w, body, flags=re.M)]
    else:
        f = {'G': _g_statements, 'G2': _g2_statements, 'H': _h_statements}[ms]
        want, got = f(S, False), f(P, True)
        for n, v in want.items():
            k = len(re.findall(r'^theorem %s\b' % re.escape(n), P, re.M))
            if got.get(n) != v or k != 1:
                lines.append('%s: %s' % (n, 'STATEMENT DIFFERS' if got.get(n) != v else '%d copies' % k)); ok = False
        lines.append('%d theorems of %s verbatim (whitespace normalized) in %s; helpers: %s: %s'
                     % (len(want), statements, proofs, ', '.join(sorted(set(got) - set(want))) or 'none', ok))
        bad = _forbidden(P)
    lines.append('forbidden words in %s outside comments: %s' % (proofs, ', '.join(bad) or 'none'))
    return ok and not bad, lines


ADDED = [('G', 'G_Statements.lean', 'G_Rule.lean', 'G_check_statements.py'),
         ('G2', 'G2_Statements.lean', 'G2_Rules.lean', 'G2_check_statements.py'),
         ('H', 'H_Statements.lean', 'H_Rules.lean', 'H_check_statements.py'),
         ('I', 'I_Statements.lean', 'I_Proofs.lean', 'I_check_statements.py')]
M8_DIR_EXPR = "os.path.join(HERE, '..', 'lean')"


def main():
    ok_all = True
    report = []
    with tempfile.TemporaryDirectory(prefix='sr_statements_') as d:
        for orig, mine in FILES.items():
            src = os.path.join(ROOT, mine)
            if not os.path.isfile(src):
                report.append('missing: %s' % mine); ok_all = False; continue
            os.symlink(src, os.path.join(d, orig))
        # theorem counts
        for ms, (f, n) in COUNTS.items():
            txt = open(os.path.join(d, f), encoding='utf-8').read()
            # G, G2 and H state their theorems without `:=`: count them with their own scripts' logic
            k = len({'G': _g_statements, 'G2': _g2_statements, 'H': _h_statements}.get(ms, lambda x, y: st(x))(txt, False))
            good = k == n
            ok_all &= good
            report.append('%s: %s has %d theorems (the papers say %d): %s' % (ms, f, k, n, 'ok' if good else 'MISMATCH'))
        # milestones 1 and 2
        for ms, s, p in (('M1', 'Statements.lean', 'Proofs.lean'), ('M2', 'Statements_M2_final.lean', 'Proofs_M2_final.lean')):
            ok, lines = check_one_file(d, s, p)
            ok_all &= ok
            report.append('%s (logic of check_split.py, one proof file): %s' % (ms, 'PASS' if ok else 'FAIL'))
            report.extend('    ' + x for x in lines)
        # milestones 3 to 7, with the original scripts
        for ms, script, args in ORIGINAL:
            text = open(os.path.join(ROOT, 'scripts', 'original_checks', script), encoding='utf-8').read()
            if text.count(ORIGINAL_DIR) != 1:
                report.append('%s: %s does not name its directory exactly once' % (ms, script)); ok_all = False
                continue
            run = os.path.join(d, '_run_' + script)
            with open(run, 'w', encoding='utf-8') as f:
                f.write(text.replace(ORIGINAL_DIR, repr(d + os.sep)))
            r = subprocess.run([sys.executable, '-I', run] + args, capture_output=True, text=True)
            out = (r.stdout + r.stderr).strip().split('\n')
            ok = r.returncode == 0 and out and out[-1].endswith(': True')
            ok_all &= bool(ok)
            report.append('%s (%s%s, unchanged but for its directory): %s'
                          % (ms, script, ' ' + ' '.join(args) if args else '', 'PASS' if ok else 'FAIL'))
            report.extend('    ' + x for x in out)
        # milestones G, G2, H and I, with the logic of their own scripts
        for ms, s, p, script in ADDED:
            ok, lines = check_added(d, ms, s, p)
            ok_all &= ok
            report.append('%s (logic of %s, Lean output aside): %s' % (ms, script, 'PASS' if ok else 'FAIL'))
            report.extend('    ' + x for x in lines)
        # milestone M8 (M8 and M8b), with its original script, mode verbatim
        text = open(os.path.join(ROOT, 'scripts', 'original_checks', 'M8_check_statements.py'), encoding='utf-8').read()
        if text.count(M8_DIR_EXPR) != 1:
            report.append('M8: M8_check_statements.py does not name its directory exactly once'); ok_all = False
        else:
            run = os.path.join(d, '_run_M8_check_statements.py')
            with open(run, 'w', encoding='utf-8') as f:
                f.write(text.replace(M8_DIR_EXPR, repr(d)))
            r = subprocess.run([sys.executable, '-I', run, 'verbatim'], capture_output=True, text=True)
            out = (r.stdout + r.stderr).strip().split('\n')
            ok = r.returncode == 0 and out and out[-1] == 'ALL CHECKS PASS: True'
            ok_all &= bool(ok)
            report.append('M8 and M8b (M8_check_statements.py verbatim, unchanged but for its directory): %s'
                          % ('PASS' if ok else 'FAIL'))
            report.extend('    ' + x for x in out)
    total = sum(n for _, n in COUNTS.values())
    print('\n'.join(report))
    print('statements word for word, %d theorems in %d statements files: %s'
          % (total, len({f for f, _ in COUNTS.values()}), 'PASS' if ok_all else 'FAIL'))
    return 0 if ok_all else 1


if __name__ == '__main__':
    sys.exit(main())
