#!/usr/bin/env python3
"""Write the package's lakefile.toml and lake-manifest.json for a mathlib already built on this machine.

    python3 -I scripts/local_mathlib.py MATHLIB_PATH [THREADS]

Called by scripts/verify.sh when MATHLIB_PATH is set; verify.sh keeps the release's two files and puts them back when
it ends. MATHLIB_PATH must be a checkout of mathlib v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842) whose
dependencies are in MATHLIB_PATH/.lake/packages. The release's lakefile.toml is changed in three ways only: the
`[[require]]` of mathlib names `path = MATHLIB_PATH` in place of its git URL and rev; `packagesDir` is set to
MATHLIB_PATH/.lake/packages, so that the dependencies are mathlib's own and nothing is fetched or built; and, if
THREADS is given, each library passes --threads=THREADS to Lean. lake-manifest.json is the release's, with mathlib
as a path dependency and the same packagesDir; the other packages keep their commits. The checkout's revision and
its manifest's commits are compared with the release's manifest before anything is written.
"""
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    path = os.path.abspath(sys.argv[1])
    threads = sys.argv[2] if len(sys.argv) > 2 and sys.argv[2].isdigit() else ''
    pk = os.path.join(path, '.lake', 'packages')
    man = json.load(open(os.path.join(ROOT, 'lake-manifest.json'), encoding='utf-8'))
    want = {p['name']: p.get('rev') for p in man['packages']}
    head = subprocess.run(['git', '-C', path, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    if head != want.get('mathlib'):
        sys.exit('mathlib at %s is at %s, not %s' % (path, head or '(no git revision)', want.get('mathlib')))
    theirs = json.load(open(os.path.join(path, 'lake-manifest.json'), encoding='utf-8'))
    for p in theirs['packages']:
        if p['name'] in want and want[p['name']] != p.get('rev'):
            sys.exit('%s: mathlib pins %s, the release %s' % (p['name'], p.get('rev'), want[p['name']]))
        if not os.path.isdir(os.path.join(pk, p['name'])):
            sys.exit('%s is not in %s' % (p['name'], pk))
    toml = open(os.path.join(ROOT, 'lakefile.toml'), encoding='utf-8').read()
    req = ('[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4"\n'
           'rev = "v4.36.0"\n')
    if toml.count(req) != 1:
        sys.exit('lakefile.toml is not the release\'s: its mathlib requirement differs')
    toml = toml.replace(req, '[[require]]\nname = "mathlib"\npath = %s\n' % json.dumps(path))
    toml = toml.replace('defaultTargets = ', 'packagesDir = %s\ndefaultTargets = ' % json.dumps(pk), 1)
    if threads:
        toml = re.sub(r'^(globs = \[[^\]]*\])$', r'\1\nmoreLeanArgs = ["--threads=%s"]' % threads, toml, flags=re.M)
    pkgs = []
    for p in man['packages']:
        if p['name'] == 'mathlib':
            pkgs.append({'type': 'path', 'scope': '', 'name': 'mathlib', 'manifestFile': 'lake-manifest.json',
                         'inherited': False, 'dir': path, 'copy': False, 'configFile': p.get('configFile', 'lakefile.lean')})
        else:
            pkgs.append(p)
    man['packages'] = pkgs
    man['packagesDir'] = pk
    with open(os.path.join(ROOT, 'lakefile.toml'), 'w', encoding='utf-8') as f:
        f.write(toml)
    with open(os.path.join(ROOT, 'lake-manifest.json'), 'w', encoding='utf-8') as f:
        f.write(json.dumps(man, indent=1, ensure_ascii=False) + '\n')
    print('lakefile.toml and lake-manifest.json written for mathlib at %s (%s)%s'
          % (path, head, ', --threads=%s' % threads if threads else ''))


if __name__ == '__main__':
    main()
