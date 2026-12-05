#!/bin/zsh
# usage: phase.sh <tag> <case:runs> ...   runs cases in order at par 6 under nice, results copied to results/<tag>/
cd ~/veil_pilot_2026-12-04
tag=$1; shift
mkdir -p results/${tag}
for spec in "$@"; do
  c=${spec%%:*}; n=${spec##*:}
  if [[ "$c" == mut_* ]]; then arg="mut:${c#mut_}"; else arg="$c"; fi
  echo "== ${c} ${n} $(date +%T)" >> results/${tag}/log.txt
  nice -n 10 python3 -I -B code/pilot.py "${arg}" --runs ${n} --par 6 >> results/${tag}/log.txt 2>&1
  out=${arg//:/_}; out=${out//+/_}
  [[ "$c" == mut_* ]] && out="mut_${${c#mut_}//+/_}"
  [[ -f results/${out}.json ]] && mv results/${out}.json results/${tag}/
done
echo "== done $(date +%T)" >> results/${tag}/log.txt
