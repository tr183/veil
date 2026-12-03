#!/usr/bin/env bash
# verify.sh: check the Lean formalization of "Staked Responsibility" I-III, from a fresh copy.
#
#   scripts/verify.sh
#
# Needs: lake and lean of Lean 4.36.0 on PATH (elan selects them from lean-toolchain), git, curl,
# python3, and shasum or sha256sum. Downloads mathlib v4.36.0 and its dependencies from GitHub
# and mathlib's prebuilt cache (several GB). Builds nothing of mathlib: if the cache is not
# complete, it stops.
#
# Steps, in order:
#   1. the toolchain on PATH is the one lean-toolchain names;
#   2. the Lean files match SHA256SUMS (the hashes the papers' computational record gives);
#   3. every theorem of the statements files is proved, word for word, in a proof module
#      (scripts/check_statements.py, which runs the milestones' own check scripts);
#   4. `lake exe cache get`, then a check that mathlib is up to date from the cache;
#   5. `lake build`, one module at a time and then the whole library; warnings are reported
#      and do not fail the build;
#   6. the axiom audit (scripts/audit_axioms.py): `#print axioms` on every declaration of
#      concordance.csv, from a file that imports only its module; only propext,
#      Classical.choice and Quot.sound may appear;
#   7. kernel replay: `lake env leanchecker <module>` for each module (leanchecker is
#      lean4checker, shipped with Lean since v4.28.0).
# Logs go to .lake/verify/. Prints a summary. Exit status 0 only if every step passes.
#
# One module is built and replayed at a time, so the run uses one Lean process at a time.
# Set LEAN_NUM_THREADS to limit the threads of that process.

set -u
cd "$(dirname "$0")/.." || exit 2
ROOT=$(pwd)
LIB=StakedResponsibility
MODULES="M1 M2 M3a M3b M4a M4b M5a M5b M6a M6b M7a M7b G G2 H I M8 M8b"
NMOD=$(echo $MODULES | wc -w | tr -d ' ')
V="$ROOT/.lake/verify"
mkdir -p "$V"
SUMMARY=""
FAILED=0

line() { SUMMARY="${SUMMARY}$(printf '  %-26s %s' "$1" "$2")"$'\n'; }
pass() { line "$1" "PASS${2:+ ($2)}"; }
fail() { line "$1" "FAIL${2:+ ($2)}"; FAILED=1; }
skip() { line "$1" "NOT RUN${2:+ ($2)}"; FAILED=1; }
step() { printf '\n== %s\n' "$*"; }
finish() {
  printf '\n== Summary (%s)\n%s' "$(date -u '+%Y-%m-%d %H:%M UTC')" "$SUMMARY"
  if [ "$FAILED" -eq 0 ]; then echo "VERIFIED: every step passed."; else echo "NOT VERIFIED: a step failed or did not run."; fi
  echo "Logs: $V"
  exit "$FAILED"
}

step "1. Toolchain"
for t in lake lean git curl python3; do
  command -v "$t" >/dev/null 2>&1 || { echo "missing on PATH: $t"; fail "toolchain" "$t missing"; finish; }
done
if command -v shasum >/dev/null 2>&1; then SHA="shasum -a 256"; elif command -v sha256sum >/dev/null 2>&1; then SHA="sha256sum"; else
  echo "missing on PATH: shasum or sha256sum"; fail "toolchain" "no sha256 tool"; finish; fi
want=$(sed -e 's/.*:v//' -e 's/[[:space:]]*$//' lean-toolchain)
got=$(lean --version 2>&1 | head -1)
echo "lean-toolchain: $(cat lean-toolchain)"
echo "lean --version: $got"
echo "lake --version: $(lake --version 2>&1 | head -1)"
case "$got" in
  *"version $want,"*|*"version $want "*) pass "toolchain" "Lean $want" ;;
  *) fail "toolchain" "lean-toolchain asks for $want"; finish ;;
esac

step "2. Files against SHA256SUMS"
if $SHA -c SHA256SUMS > "$V/sha256.txt" 2>&1; then
  echo "$(grep -c ': OK' "$V/sha256.txt") files match"; pass "files match SHA256SUMS" "$(grep -c ': OK' "$V/sha256.txt") files"
else
  cat "$V/sha256.txt"; fail "files match SHA256SUMS"
fi

step "3. Statements word for word"
if python3 -I scripts/check_statements.py > "$V/statements.txt" 2>&1; then
  tail -1 "$V/statements.txt"; pass "statements word for word" "$(tail -1 "$V/statements.txt" | sed -E 's/^statements word for word, ([0-9]+ theorems).*/\1/')"
else
  cat "$V/statements.txt"; fail "statements word for word"
fi

step "4. mathlib and its cache"
if lake exe cache get > "$V/cache_get.log" 2>&1; then
  tr '\r' '\n' < "$V/cache_get.log" | grep -v '^Downloaded:' | tail -3
else
  tr '\r' '\n' < "$V/cache_get.log" | tail -20; fail "mathlib cache" "lake exe cache get failed"; skip "build"; skip "axiom audit"; skip "kernel replay"; finish
fi
# Refuse to build mathlib from source: every module of mathlib must be up to date from the cache.
if lake build --no-build +Mathlib:olean > "$V/mathlib_up_to_date.log" 2>&1; then
  pass "mathlib cache" "mathlib up to date, nothing of it rebuilt"
else
  tail -20 "$V/mathlib_up_to_date.log"
  echo "mathlib is not up to date from its cache; run 'lake exe cache get' again. Not building mathlib from source."
  fail "mathlib cache" "incomplete"; skip "build"; skip "axiom audit"; skip "kernel replay"; finish
fi

step "5. Build"
# Lean's warnings are reported and do not fail the build. Lake also notes, for every module, that mathlib "is
# designed for use with the module system" and suggests `module` at the start of the file; the files are kept
# as they are, so that each is byte for byte the file the papers name.
nwarn=0; nnote=0; built=0; berr=0
: > "$V/warnings.txt"
for m in $MODULES; do
  start=$(date +%s)
  if lake build --no-ansi "+$LIB.$m" > "$V/build_$m.log" 2>&1; then
    built=$((built + 1)); st="ok"
  else
    berr=$((berr + 1)); st="FAILED"
  fi
  w=$(grep -cE '^warning: [^ ]+:[0-9]+:[0-9]+: ' "$V/build_$m.log")
  n=$(grep -c 'designed for use with the module system' "$V/build_$m.log")
  nwarn=$((nwarn + w)); [ "$n" -gt 0 ] && nnote=$((nnote + 1))
  grep -E '^warning: [^ ]+:[0-9]+:[0-9]+: ' "$V/build_$m.log" | sed "s/^/[$m] /" >> "$V/warnings.txt"
  printf '  %-30s %-6s %4d Lean warnings  %5ds\n' "$LIB.$m" "$st" "$w" "$(( $(date +%s) - start ))"
  [ "$st" = ok ] || grep -E '^error|error:' "$V/build_$m.log" | head -5
done
if lake build --no-ansi > "$V/build_all.log" 2>&1; then whole=ok; else whole=FAILED; berr=$((berr + 1)); tail -20 "$V/build_all.log"; fi
echo "  whole library (lake build):     $whole"
echo "  Lake's note on the module system: $nnote of $NMOD modules (files left as they are)"
if [ "$nwarn" -gt 0 ]; then
  echo "  $nwarn Lean warnings in all (listed in .lake/verify/warnings.txt); by kind:"
  sed -E -e 's/^\[[^]]*\] warning: [^ ]+:[0-9]+:[0-9]+: //' "$V/warnings.txt" \
    | sed -E -e 's/`[^`]*`/`_`/g' -e 's/ in theorem .*$//' -e 's/:$//' | cut -c1-80 | sort | uniq -c | sort -rn | head -12
fi
if [ "$berr" -eq 0 ]; then
  pass "build" "$NMOD modules; $nwarn Lean warnings, reported, not failing"
else
  fail "build" "$berr failure(s)"; skip "axiom audit" "the build failed"; skip "kernel replay" "the build failed"; finish
fi

step "6. Axiom audit"
if python3 -I scripts/audit_axioms.py "$V/axioms" > "$V/axioms.txt" 2>&1; then
  cat "$V/axioms.txt"; pass "axiom audit" "$(tail -1 "$V/axioms.txt" | sed -E 's/^axiom audit, ([0-9]+ declarations).*/\1/'), standard axioms only"
else
  cat "$V/axioms.txt"; fail "axiom audit"
fi

step "7. Kernel replay"
if lake env sh -c 'command -v leanchecker' > "$V/leanchecker_path.txt" 2>&1; then
  echo "leanchecker: $(cat "$V/leanchecker_path.txt")"
  rerr=0
  for m in $MODULES; do
    start=$(date +%s)
    if lake env leanchecker "$LIB.$m" > "$V/replay_$m.log" 2>&1; then st=ok; else st=FAILED; rerr=$((rerr + 1)); fi
    printf '  %-30s %-6s %5ds\n' "$LIB.$m" "$st" "$(( $(date +%s) - start ))"
    [ "$st" = ok ] || tail -5 "$V/replay_$m.log"
  done
  if [ "$rerr" -eq 0 ]; then pass "kernel replay" "leanchecker, $NMOD modules"; else fail "kernel replay" "$rerr module(s)"; fi
else
  echo "leanchecker is not in this toolchain (it ships with Lean since v4.28.0)."
  skip "kernel replay" "no leanchecker"
fi

finish
