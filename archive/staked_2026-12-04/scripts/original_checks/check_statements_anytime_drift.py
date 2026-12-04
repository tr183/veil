"""Our check: each theorem of the statements file appears word for word in the proof file (text from `theorem` to `:= by`),
with its docstring, and the proof file has no sorry."""
import re, sys
st, pf = open(sys.argv[1]).read(), open(sys.argv[2]).read()
blocks = re.findall(r'(/--(?:(?!-/).)*-/\ntheorem .*?:= by)', st, re.S)
ok = True
for b in blocks:
    name = re.search(r'theorem (\S+)', b).group(1)
    found = b in pf
    ok &= found
    print(name, 'PASS' if found else 'FAIL')
print('statements:', len(blocks), ' sorry in proofs:', len(re.findall(r'\bsorry\b', pf)), ' overall:', 'PASS' if ok and 'sorry' not in pf else 'FAIL')
