# check_m7_v2.py: check_m7.py (1d3bfdc6a4089004…) pointed at the version 2 files of build_m7_final.py, and nothing else
# changed: it checks Proofs_M7a_v2.lean and Proofs_M7b_v2.lean against Statements_M7_v2.lean, on the
# pattern of check_m4_v2.py and check_m6_v2.py (the same regex for a statement: it runs from its name to the first " :=").
# It confirms that:
#   1. the statements file has the 42 theorems of milestone 7;
#   2. every theorem of the statements file is proved exactly once in the two proof files, with its statement word for
#      word (whitespace aside) and with the same docstring;
#   3. each proof file begins with the header of the statements file, the same text, and has the same imports;
#   4. each proof file has every other block of the statements file (each definition, structure, instance and
#      `variable` line with its docstring, and the lines that open and close sections), the same text;
#   5. the proof files hold no `sorry`, `admit` or `native_decide`, and declare no `axiom`, outside comments.
# Comments, nested ones included, are removed before the statements are read and before the search in 5.
# Run: python3 -I check_m7_v2.py   Exit status 0 if every check passes, 1 otherwise.
import re, sys
D = './'
STATEMENTS = 'Statements_M7_v2.lean'
PROOFS = ['Proofs_M7a_v2.lean', 'Proofs_M7b_v2.lean']
COUNT = 42

def uncomment(t):
    """The text with every comment removed: block comments (nested) and line comments."""
    out, i, depth = [], 0, 0
    while i < len(t):
        if t.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and t.startswith('-/', i):
            depth -= 1; i += 2; continue
        if not depth and t.startswith('--', i):
            j = t.find('\n', i); i = len(t) if j < 0 else j; continue
        if not depth:
            out.append(t[i])
        i += 1
    return ''.join(out)

def statements(t):
    """(name, statement) for every theorem, in order, from the text without comments."""
    return [(m.group(1), re.sub(r'\s+', ' ', m.group(2)).strip())
            for m in re.finditer(r"^theorem ([\w'.]+)(.*?)\s:=(?!=)", uncomment(t), re.S | re.M)]

def docstrings(t):
    """The docstring of each theorem, as written."""
    return {m.group(2): m.group(1) for m in re.finditer(r"(/--(?:(?!-/).)*-/)\s*\ntheorem ([\w'.]+)", t, re.S)}

def header(t):
    assert t.startswith('/-'), 'no header'
    return t[:t.index('\n-/') + 3]

def imports(t):
    return re.findall(r'^import\b.*$', t, re.M)

def in_comment(t):
    """For each position of t, whether it lies inside a block comment."""
    mask, i, depth = [False] * len(t), 0, 0
    while i < len(t):
        if t.startswith('/-', i):
            depth += 1; mask[i] = mask[i + 1] = True; i += 2; continue
        if depth and t.startswith('-/', i):
            depth -= 1; mask[i] = mask[i + 1] = True; i += 2; continue
        mask[i] = depth > 0
        i += 1
    return mask

def blocks(t):
    """The blocks after the header, separated by blank lines outside comments, that are not theorems and not only a
    comment."""
    body = t[len(header(t)):]
    mask = in_comment(body)
    cuts = [m.span() for m in re.finditer(r'\n[ \t]*\n', body) if not mask[m.start() + 1]]
    pieces, last = [], 0
    for a, b in cuts:
        pieces.append(body[last:a]); last = b
    pieces.append(body[last:])
    out = []
    for b in pieces:
        b = b.strip('\n')
        if not b.strip() or re.search(r'^theorem ', b, re.M) or not uncomment(b).strip():
            continue
        if b.startswith('import '):
            continue
        out.append(b)
    return out

S = open(D + STATEMENTS, encoding='utf-8').read()
want = statements(S)
names = [n for n, _ in want]
ok = True
if len(want) != COUNT or len(set(names)) != COUNT:
    print(STATEMENTS, 'has', len(want), 'theorems (', len(set(names)), 'names ), not', COUNT); ok = False
want_st, want_doc = dict(want), docstrings(S)
H, I, B = header(S), imports(S), blocks(S)
seen = {}
for f in PROOFS:
    try:
        P = open(D + f, encoding='utf-8').read()
    except FileNotFoundError:
        print(f, 'missing'); ok = False; continue
    if not P.startswith(H):
        print(f, 'does not begin with the header of', STATEMENTS); ok = False
    if imports(P) != I:
        print(f, 'imports differ:', imports(P)); ok = False
    for b in B:
        # whole lines, and what follows is a new command (not indented) or the end of the file
        Pn = '\n' + P + '\n'
        found = any(not re.match(r'[ \t]', Pn[m.end():].lstrip('\n'))
                    for m in re.finditer(re.escape('\n' + b + '\n'), Pn))
        if not found:
            lines = uncomment(b).strip().split('\n')
            print(f, 'block missing or changed:', lines[0][:90])
            ok = False
    got_doc = docstrings(P)
    for n, v in statements(P):
        if n in want_st:
            seen.setdefault(n, []).append(f)
            if v != want_st[n]:
                print(f, n, 'STATEMENT DIFFERS'); ok = False
            if got_doc.get(n) != want_doc.get(n):
                print(f, n, 'docstring differs'); ok = False
    code = uncomment(P)
    for w in ['sorry', 'admit', 'native_decide']:
        k = len(re.findall(r'\b%s\b' % w, code))
        if k:
            print(f, 'has', k, w, 'outside comments'); ok = False
    if re.search(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?axiom\b', code, re.M):
        print(f, 'declares an axiom'); ok = False
for n in names:
    if len(seen.get(n, [])) != 1:
        print(n, 'proved in', seen.get(n, [])); ok = False
print('all', len(want), 'theorems proved once with equal statements, docstrings, header and definitions:', ok)
sys.exit(0 if ok else 1)
