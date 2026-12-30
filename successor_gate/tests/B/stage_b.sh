#!/bin/bash
# Runs test B to its end: first list, the choice of the hardest recipe by the locked code, second list. Safe to start again.
cd "$(dirname "$0")"; PY=~/.venvs/ml/bin/python
python3 -B queue_b.py real1 real
[ "$(ls real/*.ex.json | wc -l)" -ge 180 ] || { echo "first list not complete" >> stage.log; exit 1; }
$PY -B analyze_b.py real choose > choice.json && cat choice.json >> stage.log
python3 - <<'P'
import json; k=json.load(open('choice.json'))[0]; open('jobs/real2.txt','w').write('\n'.join(f'{k} {930000+1000*int(k[1])+i}' for i in range(37 if k=='P1' else 13,61))+'\n')
P
python3 -B queue_b.py real2 real; echo "COMPLETE $(ls real/*.ex.json | wc -l)" >> stage.log
