#!/usr/bin/env python3
"""Write statements/CITED.txt: the full names of the package's declarations that the paper cites.

    python3 -I scripts/cited_names.py PAPER.md [SUPPLEMENT.md ...] > statements/CITED.txt

Not run by verify.sh, which checks the file (scripts/check_statements.py); this script needs the paper's Markdown,
which is not in the package. Every backticked token of the paper that has the shape of a Lean name is read. A full
name declared in a proof module (Veil/, VeilCtl/) is taken as it is, and `Veil.` is tried in front of a partial one
(`LevelsII.topSum_one`). A bare name (`np_power_at_start`) is resolved among the declarations whose last component it
is, by the modules of the same paragraph (a table row is a paragraph; a module is named by itself or by a full name
declared in it): first the next module after it if that one is in parentheses (a row that names several modules puts
each theorem's module after it so), then the nearest before it, the nearest after it, any in the paragraph, and last,
if only one declaration has that name, that one. A set of modules that leaves two or more candidates stops the
search. A token that names a module, or nothing declared, is skipped; a bare name that stays
ambiguous is reported on standard error and contributes every candidate, so that each must have its mirror. Prints the names sorted, one per line, and on standard error
the counts.
"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('check_statements', os.path.join(HERE, 'check_statements.py'))
cs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cs)

NAME = re.compile(r"[A-Za-z_À-῿][\w'.À-῿₀-ₜ!?]*")


def paragraphs(text):
    """Paragraphs separated by blank lines; each table row is a paragraph of its own."""
    for para in re.split(r'\n[ \t]*\n', text):
        rows = [l for l in para.split('\n') if l.lstrip().startswith('|')]
        if rows:
            for l in para.split('\n'):
                yield l
        else:
            yield para


def main(paths):
    decl = {}
    for mod, f in cs.proof_files():
        for fq in cs.full_names(open(f, encoding='utf-8').read()):
            decl.setdefault(fq, mod)
    modules = {mod for mod, _ in cs.proof_files()}
    by_last = {}
    for fq, mod in decl.items():
        by_last.setdefault(fq.rsplit('.', 1)[-1], []).append(fq)
    cited, ambiguous, occurrences = set(), {}, 0
    for p in paths:
        for para in paragraphs(open(p, encoding='utf-8').read()):
            toks = [(m.start(), m.group(1)) for m in re.finditer(r'`([^`\n]+)`', para) if NAME.fullmatch(m.group(1))]
            # each token's module, where it names one: a module itself, or a full name declared in one
            modof = [t if t in modules else decl.get(t) for _, t in toks]
            paren = {i for i, (pos, t) in enumerate(toks) if t in modules and para[pos - 1:pos] == '('}
            for i, (pos, t) in enumerate(toks):
                if t in modules:
                    continue
                if t in decl:
                    cited.add(t); occurrences += 1; continue
                if '.' in t and 'Veil.' + t in decl:
                    cited.add('Veil.' + t); occurrences += 1; continue
                cands = [fq for fq in decl if fq.endswith('.' + t)] if '.' in t else by_last.get(t, [])
                if not cands:
                    continue
                nxt = next((j for j in range(i + 1, len(toks)) if modof[j]), None)
                prev = next((j for j in range(i - 1, -1, -1) if modof[j]), None)
                tries = []
                if nxt is not None and nxt in paren:
                    tries.append({modof[nxt]})
                if prev is not None:
                    tries.append({modof[prev]})
                if nxt is not None:
                    tries.append({modof[nxt]})
                tries.append({m for m in modof if m})
                pick = None
                for mods in tries:
                    c = [fq for fq in cands if decl[fq] in mods]
                    if len(c) == 1:
                        pick = c[0]; break
                    if len(c) > 1:
                        break
                if pick is None and len(cands) == 1:
                    pick = cands[0]
                if pick is None:
                    ambiguous.setdefault(t, set()).update(cands)
                    cited.update(cands); occurrences += 1
                    continue
                cited.add(pick); occurrences += 1
    for t, c in sorted(ambiguous.items()):
        print('ambiguous, every candidate listed: %s -> %s' % (t, ', '.join(sorted(c))), file=sys.stderr)
    print('%d occurrences resolved, %d declarations cited, %d ambiguous names' % (occurrences, len(cited), len(ambiguous)),
          file=sys.stderr)
    for fq in sorted(cited):
        print(fq)


if __name__ == '__main__':
    main(sys.argv[1:])
