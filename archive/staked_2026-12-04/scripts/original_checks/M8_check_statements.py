"""Milestone M8: checks on the Lean files of lean/ (3 December 2026).

  compare   The code of M8_Statements_v2.lean and M8b_Statements_v2.lean, with every comment and docstring removed and
            whitespace normalized, equals the code of the blind reader's proposed files (BLIND_READ_M8.md), given as
            two paths.
  verbatim  Every theorem of each statements file is in its proofs file once, with the same statement (from `theorem`
            to the first ` :=`) and the same docstring, character for character after whitespace normalization; every
            other block of the statements file (the header aside: definitions, structures, section comments, `namespace`
            and `end`) is in the proofs file word for word; the proofs file begins with the same imports; and the
            proofs file holds no `sorry`, `admit`, `native_decide`, `axiom` declaration, `set_option` of the kernel or
            `implemented_by`, outside comments.
  axioms    Lean's output for each proofs file lists `#print axioms` for every theorem of the statements file, each
            within propext, Classical.choice and Quot.sound, and has no error, no warning and no `sorry`.

Run: python3 -I -B M8_check_statements.py compare <proposed M8> <proposed M8b>
     python3 -I -B M8_check_statements.py verbatim
     python3 -I -B M8_check_statements.py axioms <M8_Proofs.lean.out> <M8b_Proofs.lean.out>
Exit status 0 if every check passes, 1 otherwise.
"""
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, '..', 'lean')
PAIRS = [('M8_Statements_v2.lean', 'M8_Proofs.lean', 'M8'), ('M8b_Statements_v2.lean', 'M8b_Proofs.lean', 'M8b')]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def uncomment(t):
    """The text with every comment removed: block comments and docstrings (nested), and line comments."""
    out, i, depth = [], 0, 0
    while i < len(t):
        if t.startswith('/-', i):
            depth += 1
            i += 2
            continue
        if depth and t.startswith('-/', i):
            depth -= 1
            i += 2
            continue
        if not depth and t.startswith('--', i):
            j = t.find('\n', i)
            i = len(t) if j < 0 else j
            continue
        if not depth:
            out.append(t[i])
        i += 1
    return ''.join(out)


def norm(s):
    return re.sub(r'\s+', ' ', s).strip()


def theorems(t):
    """(name, statement) for each theorem, from `theorem` to the first ` :=`, comments removed."""
    return [(m.group(1), norm(m.group(0)[:-2]))
            for m in re.finditer(r"^theorem ([\w'.]+).*?\s:=(?!=)", uncomment(t), re.S | re.M)]


def docstrings(t):
    return {m.group(2): norm(m.group(1))
            for m in re.finditer(r"(/--(?:(?!-/).)*-/)\s*\ntheorem ([\w'.]+)", t, re.S)}


def header_end(t):
    assert t.startswith('/-'), 'no header comment'
    return t.index('\n-/') + 3


def blocks(t):
    """The blocks after the header, split at blank lines outside comments, that are not theorems."""
    body = t[header_end(t):]
    mask, i, depth = [False] * len(body), 0, 0
    while i < len(body):
        if body.startswith('/-', i):
            depth += 1
            mask[i] = mask[i + 1] = True
            i += 2
            continue
        if depth and body.startswith('-/', i):
            depth -= 1
            mask[i] = mask[i + 1] = True
            i += 2
            continue
        mask[i] = depth > 0
        i += 1
    cuts = [m.span() for m in re.finditer(r'\n[ \t]*\n', body) if not mask[m.start() + 1]]
    pieces, last = [], 0
    for a, b in cuts:
        pieces.append(body[last:a])
        last = b
    pieces.append(body[last:])
    out = []
    for b in pieces:
        b = b.strip('\n')
        if not b.strip() or re.search(r'^theorem ', b, re.M):
            continue
        out.append(b)
    return out


def compare(prop_m8, prop_m8b):
    ok = True
    for (stmts, _, tag), prop in zip(PAIRS, (prop_m8, prop_m8b)):
        a = norm(uncomment(open(os.path.join(LEAN, stmts), encoding='utf-8').read()))
        b = norm(uncomment(open(prop, encoding='utf-8').read()))
        same = a == b
        ok &= same
        print('%-24s sha256 %s' % (stmts, sha(os.path.join(LEAN, stmts))))
        print('%-24s sha256 %s' % (os.path.basename(prop), sha(prop)))
        print('  code without comments and docstrings, whitespace normalized, identical: %s' % same)
        if not same:
            wa, wb = a.split(' '), b.split(' ')
            k = next((i for i in range(min(len(wa), len(wb))) if wa[i] != wb[i]), min(len(wa), len(wb)))
            print('  first difference at word %d: %r | %r' % (k, ' '.join(wa[k:k + 12]), ' '.join(wb[k:k + 12])))
        ta = theorems(open(os.path.join(LEAN, stmts), encoding='utf-8').read())
        print('  theorems: %d' % len(ta))
    return ok


def verbatim():
    ok = True
    for stmts, proofs, tag in PAIRS:
        ps, pp = os.path.join(LEAN, stmts), os.path.join(LEAN, proofs)
        print('%s sha256 %s' % (stmts, sha(ps)))
        if not os.path.exists(pp):
            print('%s missing' % proofs)
            ok = False
            continue
        print('%s sha256 %s' % (proofs, sha(pp)))
        S, P = open(ps, encoding='utf-8').read(), open(pp, encoding='utf-8').read()
        want, got = theorems(S), theorems(P)
        wd, gd = docstrings(S), docstrings(P)
        gotmap = {}
        for n, v in got:
            gotmap.setdefault(n, []).append(v)
        nbad = 0
        for n, v in want:
            vs = gotmap.get(n, [])
            if len(vs) != 1:
                print('  %s: %d copies in %s' % (n, len(vs), proofs))
                nbad += 1
            elif vs[0] != v:
                print('  %s: STATEMENT DIFFERS' % n)
                nbad += 1
            elif gd.get(n) != wd.get(n):
                print('  %s: docstring differs' % n)
                nbad += 1
        print('  %d theorems in %s; %d stated verbatim with the same docstring in %s; helpers in %s: %d' %
              (len(want), stmts, len(want) - nbad, proofs, proofs, len(set(gotmap) - {n for n, _ in want})))
        ok &= nbad == 0
        imports_s = re.findall(r'^import\b.*$', S, re.M)
        imports_p = re.findall(r'^import\b.*$', P, re.M)
        print('  same imports: %s' % (imports_s == imports_p))
        ok &= imports_s == imports_p
        Pn = '\n' + P + '\n'
        missing = []
        for b in blocks(S):
            hit = any(not re.match(r'[ \t]', Pn[m.end():].lstrip('\n'))
                      for m in re.finditer(re.escape('\n' + b + '\n'), Pn))
            if not hit:
                missing.append(b.split('\n')[0][:90])
        print('  other blocks of %s (definitions, section comments, namespace, end): %d, missing or changed in %s: %d'
              % (stmts, len(blocks(S)), proofs, len(missing)))
        for x in missing:
            print('    ' + x)
        ok &= not missing
        code = uncomment(P)
        bad = [w for w in ('sorry', 'admit', 'native_decide', 'implemented_by') if re.search(r'\b%s\b' % w, code)]
        if re.search(r'^\s*axiom\s', code, re.M):
            bad.append('axiom declaration')
        if re.search(r'set_option\s+(debug|kernel|trust)', code):
            bad.append('set_option of the kernel')
        print('  forbidden in %s outside comments: %s' % (proofs, ', '.join(bad) if bad else 'none'))
        ok &= not bad
    return ok


def axioms(outs):
    ok = True
    for (stmts, proofs, tag), outp in zip(PAIRS, outs):
        S = open(os.path.join(LEAN, stmts), encoding='utf-8').read()
        names = [n for n, _ in theorems(S)]
        out = open(outp, encoding='utf-8').read()
        print('%s sha256 %s' % (os.path.basename(outp), sha(outp)))
        found = dict(re.findall(r"'%s\.([\w'.]+)' depends on axioms: \[([^\]]*)\]" % tag, out))
        nodep = set(re.findall(r"'%s\.([\w'.]+)' does not depend on any axioms" % tag, out))
        nbad = 0
        for n in names:
            if n in nodep:
                continue
            if n not in found:
                print('  %s: no axioms line' % n)
                nbad += 1
                continue
            used = {x.strip() for x in found[n].split(',') if x.strip()}
            if not used <= ALLOWED:
                print('  %s: NOT ALLOWED %s' % (n, sorted(used - ALLOWED)))
                nbad += 1
        print('  %d theorems; axioms lines within {propext, Classical.choice, Quot.sound}: %d' % (len(names), len(names) - nbad))
        ok &= nbad == 0
        # Lean's diagnostics are lines `file:line:col: error…` or `…: warning…`; every other line must be an
        # axioms line (theorem names such as `honest_error_figures` contain the word "error" and are not diagnostics)
        diag = [ln for ln in out.splitlines() if re.match(r'^\S+:\d+:\d+: (error|warning)', ln)]
        other = [ln for ln in out.splitlines() if ln.strip() and not re.match(
            r"^'%s\.[\w'.]+' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)$" % tag, ln)]
        sorry = [ln for ln in out.splitlines() if 'sorry' in ln]
        print('  diagnostics (error or warning) in the output: %d; lines other than axioms lines: %d; lines naming sorry: %d'
              % (len(diag), len(other), len(sorry)))
        ok &= not diag and not other and not sorry
    return ok


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'compare':
        good = compare(sys.argv[2], sys.argv[3])
    elif mode == 'verbatim':
        good = verbatim()
    elif mode == 'axioms':
        good = axioms(sys.argv[2:4])
    else:
        sys.exit('mode?')
    print('ALL CHECKS PASS:', good)
    sys.exit(0 if good else 1)
