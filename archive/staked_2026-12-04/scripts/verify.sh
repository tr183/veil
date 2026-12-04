#!/usr/bin/env bash
# verify.sh: check the Lean formalization of "Staked Responsibility" I-III, release of 3 December 2026.
#
#   scripts/verify.sh                          mathlib v4.36.0 from GitHub and mathlib's cache
#   MATHLIB_PATH=/path/to/mathlib4 scripts/verify.sh   a mathlib v4.36.0 already built on this machine
#
# Requirements: Lean 4.36.0 (lake and lean of leanprover/lean4:v4.36.0 on PATH, as elan selects them from
# lean-toolchain; leanchecker ships with it), python3, shasum or sha256sum; and mathlib v4.36.0
# (fc4f59e577feb1a4956671bc04ac18aaaf8cd842), pinned with its dependencies in lake-manifest.json. Without
# MATHLIB_PATH, git and curl too: mathlib and its dependencies are fetched from GitHub and mathlib's prebuilt
# files from its cache (about 8 GB in .lake/). With MATHLIB_PATH, that checkout is used as a path dependency
# (scripts/local_mathlib.py writes lakefile.toml and lake-manifest.json for it after step 2, and the release's
# two files are put back when the script ends). Either way nothing of mathlib is built: if it is not up to date,
# the script stops.
#
# Steps, in order:
#   1. the toolchain on PATH is the one lean-toolchain names;
#   2. every file of the package matches SHA256SUMS;
#   3. every statement check (scripts/run_statement_checks.py: each statements file against its proof module,
#      word for word, with the milestones' own scripts, and a scan of the modules for sorry, admit,
#      native_decide, axiom, implemented_by and extern);
#   4. mathlib: up to date from its cache (or the local checkout), nothing of it rebuilt;
#   5. build: each of the 63 modules with `lake build +<module>`, in dependency order, then every library
#      (`lake build`); any error, or a "declaration uses sorry", fails it; other warnings are counted;
#   6. the statements files elaborated with `lake env lean` (the three of G, G2 and H give their statements
#      without `:=` and are not Lean files to elaborate); statements/limits/Audit.lean, which restates the
#      limits' statements and closes each with its proof, must also have no sorry;
#   7. the joint axiom audit: the nine files audit/Audit_Release_G1..G9.lean and the checker
#      (scripts/joint_audit.py); only propext, Classical.choice and Quot.sound may appear;
#   8. kernel replay: `lake env leanchecker <module>`, one module per call, for each of the 63 modules.
# scripts/provenance/gen_mapcert_data.py, which generated the data files of MapCert, is provenance only: it reads the
# decision map's certificate files, which are not in this package, and this script does not run it.
# Logs go to .lake/verify/. Prints a summary. Exit status 0 only if every step passes.
#
# One Lean process runs at a time. Set LEAN_NUM_THREADS to limit its threads (with MATHLIB_PATH it is also
# passed to Lean as --threads, by the lakefile and on the command line).

set -u
cd "$(dirname "$0")/.." || exit 2
ROOT=$(pwd)
MODULES="StakedResponsibility.M1 StakedResponsibility.M2 StakedResponsibility.M3a StakedResponsibility.M3b
StakedResponsibility.M4a StakedResponsibility.M4b StakedResponsibility.M5a StakedResponsibility.M5b
StakedResponsibility.M6a StakedResponsibility.M6b StakedResponsibility.M7a StakedResponsibility.M7b
StakedResponsibility.M8 StakedResponsibility.M8b StakedResponsibility.G StakedResponsibility.G2
StakedResponsibility.H StakedResponsibility.I StakedResponsibility.N1 StakedResponsibility.N2
StakedResponsibility.N3 StakedResponsibility.N4 StakedResponsibility.N5 StakedResponsibility.N6
StakedResponsibility.Anytime StakedResponsibility.AnytimeDrift StakedResponsibility.Prop22Bound
StakedResponsibility.MapA StakedResponsibility.MapB StakedResponsibility.MapC StakedResponsibility.Mix51
StakedResponsibility.Map46 StakedResponsibility.Map52 StakedResponsibility.P50Cap
StakedResponsibility.MapCert StakedResponsibility.MapCertCommon StakedResponsibility.MapCertData.CertACentral
StakedResponsibility.MapCertData.CertACentralH4 StakedResponsibility.MapCertData.CertAFavorable
StakedResponsibility.MapCertData.CertAPaper2 StakedResponsibility.MapCertData.CertAStressed
StakedResponsibility.MapCertData.CertBCentral StakedResponsibility.MapCertData.CertBFavorable
StakedResponsibility.MapCertData.CertBPaper2 StakedResponsibility.MapCertData.CertBStressed
StakedResponsibility.MapCertData.CertFCentral StakedResponsibility.MapCertData.CertFFavorable
StakedResponsibility.MapCertData.CertFPaper2 StakedResponsibility.MapCertData.CertFStressed
Limits.Defs Limits.Ident Limits.Ident2 Limits.Prop16 Limits.Prop17 Limits.Prop17b Limits.Proofs Limits.Arms
WorkCap.Model WorkCap.Proofs EnforceableCore.Model EnforceableCore.Proofs EnforceableCore.HoldDefs
EnforceableCore.Hold"
NMOD=$(echo $MODULES | wc -w | tr -d ' ')
V="$ROOT/.lake/verify"
mkdir -p "$V"
SUMMARY=""
FAILED=0
LOCAL="${MATHLIB_PATH:-}"
THREADS="${LEAN_NUM_THREADS:-}"
case "$THREADS" in ''|*[!0-9]*) TARGS="" ;; *) TARGS="--threads=$THREADS" ;; esac
SWAPPED=0

line() { SUMMARY="${SUMMARY}$(printf '  %-30s %s' "$1" "$2")"$'\n'; }
pass() { line "$1" "PASS${2:+ ($2)}"; }
fail() { line "$1" "FAIL${2:+ ($2)}"; FAILED=1; }
skip() { line "$1" "NOT RUN${2:+ ($2)}"; FAILED=1; }
step() { printf '\n== %s  [%s]\n' "$*" "$(date -u '+%H:%M:%S UTC')"; }
restore() {
  if [ "$SWAPPED" -eq 1 ]; then
    cp -p "$V/release_config/lakefile.toml" "$ROOT/lakefile.toml" && cp -p "$V/release_config/lake-manifest.json" "$ROOT/lake-manifest.json" \
      && echo "release lakefile.toml and lake-manifest.json put back"
    SWAPPED=0
  fi
}
trap restore EXIT
finish() {
  restore
  if [ -n "$LOCAL" ] && [ -n "${SHA:-}" ]; then
    if $SHA -c SHA256SUMS > "$V/sha256_after.txt" 2>&1; then echo "files still match SHA256SUMS after the run"; else
      echo "files no longer match SHA256SUMS after the run:"; grep -v ': OK$' "$V/sha256_after.txt"; fail "files after the run"; fi
  fi
  printf '\n== Summary (%s)\n%s' "$(date -u '+%Y-%m-%d %H:%M UTC')" "$SUMMARY"
  if [ "$FAILED" -eq 0 ]; then echo "VERIFIED: every step passed."; else echo "NOT VERIFIED: a step failed or did not run."; fi
  echo "Logs: .lake/verify/"
  exit "$FAILED"
}

step "1. Toolchain"
need="lake lean python3"
[ -z "$LOCAL" ] && need="$need git curl"
for t in $need; do
  command -v "$t" >/dev/null 2>&1 || { echo "missing on PATH: $t"; fail "toolchain" "$t missing"; finish; }
done
if command -v shasum >/dev/null 2>&1; then SHA="shasum -a 256"; elif command -v sha256sum >/dev/null 2>&1; then SHA="sha256sum"; else
  echo "missing on PATH: shasum or sha256sum"; fail "toolchain" "no sha256 tool"; finish; fi
want=$(sed -e 's/.*:v//' -e 's/[[:space:]]*$//' lean-toolchain)
got=$(lean --version 2>&1 | head -1)
echo "lean-toolchain: $(cat lean-toolchain)"
echo "lean --version: $got"
echo "lake --version: $(lake --version 2>&1 | head -1)"
echo "mathlib: ${LOCAL:-from GitHub and its cache}"
echo "threads: ${THREADS:-not set}"
case "$got" in
  *"version $want,"*|*"version $want "*) pass "toolchain" "Lean $want" ;;
  *) fail "toolchain" "lean-toolchain asks for $want"; finish ;;
esac

step "2. Files against SHA256SUMS"
if $SHA -c SHA256SUMS > "$V/sha256.txt" 2>&1; then
  n=$(grep -c ': OK$' "$V/sha256.txt"); echo "$n files match"; pass "files match SHA256SUMS" "$n files"
else
  grep -v ': OK$' "$V/sha256.txt"; fail "files match SHA256SUMS"
fi

step "3. Statement checks"
if python3 -I scripts/run_statement_checks.py > "$V/statements.txt" 2>&1; then
  grep -E ': (PASS|FAIL)$' "$V/statements.txt"; tail -1 "$V/statements.txt"; pass "statement checks" "$(grep -c ': PASS$' "$V/statements.txt") checks"
else
  cat "$V/statements.txt"; fail "statement checks"
fi

step "4. mathlib"
if [ -n "$LOCAL" ]; then
  mkdir -p "$V/release_config"
  cp -p lakefile.toml lake-manifest.json "$V/release_config/"
  SWAPPED=1
  if ! python3 -I scripts/local_mathlib.py "$LOCAL" "$THREADS"; then
    fail "mathlib" "local checkout refused"; skip "build"; skip "statements elaborated"; skip "joint axiom audit"; skip "kernel replay"; finish
  fi
else
  if lake exe cache get > "$V/cache_get.log" 2>&1; then
    tr '\r' '\n' < "$V/cache_get.log" | grep -v '^Downloaded:' | tail -3
  else
    tr '\r' '\n' < "$V/cache_get.log" | tail -20; fail "mathlib" "lake exe cache get failed"
    skip "build"; skip "statements elaborated"; skip "joint axiom audit"; skip "kernel replay"; finish
  fi
fi
# Refuse to build mathlib from source: every module of mathlib must be up to date.
if lake build --no-build +Mathlib:olean > "$V/mathlib_up_to_date.log" 2>&1; then
  pass "mathlib" "up to date${LOCAL:+ (local checkout)}, nothing of it rebuilt"
else
  tail -20 "$V/mathlib_up_to_date.log"
  echo "mathlib is not up to date; not building it from source."
  fail "mathlib" "not up to date"; skip "build"; skip "statements elaborated"; skip "joint axiom audit"; skip "kernel replay"; finish
fi

step "5. Build"
nwarn=0; nnote=0; berr=0; nsorry=0
: > "$V/warnings.txt"
for m in $MODULES; do
  start=$(date +%s)
  if lake build --no-ansi "+$m" > "$V/build_$m.log" 2>&1; then st="ok"; else berr=$((berr + 1)); st="FAILED"; fi
  w=$(grep -cE '^warning: [^ ]+:[0-9]+:[0-9]+: ' "$V/build_$m.log")
  s=$(grep -cE 'declaration uses .sorry.' "$V/build_$m.log")
  n=$(grep -c 'designed for use with the module system' "$V/build_$m.log")
  nwarn=$((nwarn + w)); [ "$n" -gt 0 ] && nnote=$((nnote + 1))
  if [ "$s" -gt 0 ]; then nsorry=$((nsorry + s)); st="SORRY"; fi
  grep -E '^warning: [^ ]+:[0-9]+:[0-9]+: ' "$V/build_$m.log" | sed "s/^/[$m] /" >> "$V/warnings.txt"
  printf '  %-34s %-6s %4d Lean warnings  %5ds\n' "$m" "$st" "$w" "$(( $(date +%s) - start ))"
  [ "$st" = ok ] || grep -E 'error|sorry' "$V/build_$m.log" | head -5
done
start=$(date +%s)
if lake build --no-ansi > "$V/build_all.log" 2>&1; then whole=ok; else whole=FAILED; berr=$((berr + 1)); tail -20 "$V/build_all.log"; fi
s=$(grep -cE 'declaration uses .sorry.' "$V/build_all.log"); nsorry=$((nsorry + s))
echo "  every library (lake build):         $whole  $(( $(date +%s) - start ))s"
echo "  Lake's note on the module system:   $nnote of $NMOD modules (files left as they are)"
echo "  declarations that use sorry:        $nsorry"
if [ "$nwarn" -gt 0 ]; then
  echo "  $nwarn Lean warnings in all (listed in .lake/verify/warnings.txt); by kind:"
  sed -E -e 's/^\[[^]]*\] warning: [^ ]+:[0-9]+:[0-9]+: //' "$V/warnings.txt" \
    | sed -E -e 's/`[^`]*`/`_`/g' -e 's/ in theorem .*$//' -e 's/:$//' | cut -c1-80 | sort | uniq -c | sort -rn | head -12
fi
if [ "$berr" -eq 0 ] && [ "$nsorry" -eq 0 ]; then
  pass "build" "$NMOD modules and 4 libraries; $nwarn Lean warnings, reported, not failing"
else
  fail "build" "$berr failure(s), $nsorry sorry"; skip "statements elaborated" "the build failed"
  skip "joint axiom audit" "the build failed"; skip "kernel replay" "the build failed"; finish
fi

step "6. Statements files elaborated"
eerr=0; ne=0
mkdir -p "$V/statements_lean"
for f in $(find statements -name '*.lean' | sort); do
  case "$f" in statements/G_Statements.lean|statements/G2_Statements.lean|statements/H_Statements.lean) continue ;; esac
  ne=$((ne + 1)); start=$(date +%s)
  log="$V/statements_lean/$(echo "$f" | tr '/' '_').log"
  if lake env lean $TARGS "$f" > "$log" 2>&1; then st=ok; else st=FAILED; fi
  grep -qE ':[0-9]+:[0-9]+: error' "$log" && st=FAILED
  if [ "$f" = statements/limits/Audit.lean ] && grep -qE 'declaration uses .sorry.' "$log"; then st=SORRY; fi
  [ "$st" = ok ] || eerr=$((eerr + 1))
  printf '  %-42s %-6s %4d sorry (open statements)  %4ds\n' "$f" "$st" "$(grep -cE 'declaration uses .sorry.' "$log")" "$(( $(date +%s) - start ))"
  [ "$st" = ok ] || grep -E 'error' "$log" | head -5
done
if [ "$eerr" -eq 0 ]; then pass "statements elaborated" "$ne files"; else fail "statements elaborated" "$eerr of $ne files"; fi

step "7. Joint axiom audit"
if python3 -I scripts/joint_audit.py "$V/audit" > "$V/joint_audit.txt" 2>&1; then
  cat "$V/joint_audit.txt"; pass "joint axiom audit" "$(tail -1 "$V/joint_audit.txt" | sed -E 's/^joint axiom audit, ([0-9]+ groups, [0-9]+ names).*/\1/'), standard axioms only"
else
  cat "$V/joint_audit.txt"; fail "joint axiom audit"
fi

step "8. Kernel replay"
if lake env sh -c 'command -v leanchecker' > "$V/leanchecker_path.txt" 2>&1; then
  echo "leanchecker: $(cat "$V/leanchecker_path.txt")"
  rerr=0
  for m in $MODULES; do
    start=$(date +%s)
    if lake env leanchecker "$m" > "$V/replay_$m.log" 2>&1; then st=ok; else st=FAILED; rerr=$((rerr + 1)); fi
    printf '  %-34s %-6s %5ds\n' "$m" "$st" "$(( $(date +%s) - start ))"
    [ "$st" = ok ] || tail -5 "$V/replay_$m.log"
  done
  if [ "$rerr" -eq 0 ]; then pass "kernel replay" "leanchecker, $NMOD modules, one per call"; else fail "kernel replay" "$rerr module(s)"; fi
else
  echo "leanchecker is not in this toolchain (it ships with Lean since v4.28.0)."
  skip "kernel replay" "no leanchecker"
fi

finish
