#!/bin/zsh
cd ~/veil_pilot_2026-12-04
mkdir -p results/final
{
echo "== traces $(date +%T)"; nice -n 10 python3 -I -B code/pilot.py traces
nice -n 10 python3 -I -B code/tables.py > /dev/null && mv results/traces.json results/traces_tables.md results/traces_tables.json results/final/
echo "== bench $(date +%T)"; nice -n 10 python3 -I -B code/pilot.py bench --runs 1000 > /dev/null && mv results/bench.json results/final/
echo "== xhost $(date +%T)"; nice -n 10 python3 -I -B code/xhost.py 20 && mv results/xhost.json results/final/
echo "== done $(date +%T)"
} >> results/final/log.txt 2>&1
