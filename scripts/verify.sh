#!/usr/bin/env bash
# verify.sh: check the Lean formalization "veil".
#
#   scripts/verify.sh                                  mathlib v4.36.0 from GitHub and mathlib's cache
#   MATHLIB_PATH=/path/to/mathlib4 scripts/verify.sh   a mathlib v4.36.0 already built on this machine
#
# Requirements: Lean 4.36.0 (lake and lean of leanprover/lean4:v4.36.0 on PATH, as elan selects them from
# lean-toolchain; leanchecker ships with it), python3, shasum or sha256sum; and mathlib v4.36.0
# (fc4f59e577feb1a4956671bc04ac18aaaf8cd842), pinned with its dependencies in lake-manifest.json. Without
# MATHLIB_PATH, git and curl too: mathlib and its dependencies are fetched from GitHub and mathlib's prebuilt files
# from its cache (about 8 GB in .lake/). With MATHLIB_PATH, that checkout is used as a path dependency
# (scripts/local_mathlib.py writes lakefile.toml and lake-manifest.json for it after step 2; the release's two files
# are put back when the script ends). Either way nothing of mathlib is built: if it is not up to date, the script stops.
#
# Steps, in order:
#   1. the toolchain on PATH is the one lean-toolchain names;
#   2. every file of the package matches SHA256SUMS;
#   3. statement checks (scripts/check_statements.py): each statements file against its proof module (Veil/ or
#      VeilCtl/), word for word; a scan of the proof modules for sorry, admit, native_decide, axiom, implemented_by and
#      extern; and every declaration named in statements/CITED.txt (those the paper cites) mirrored in a statements file;
#   4. mathlib: up to date from its cache (or the local checkout), nothing of it rebuilt;
#   5. build: each module with `lake build +<module>`, in dependency order, then every library (`lake build`);
#      any error, or a "declaration uses sorry", fails it; other warnings are counted;
#   6. the statements files elaborated with `lake env lean` (their proofs are `sorry`);
#   7. the axiom audit from separate files: audit/Audit.lean on the release, audit/AuditCtl.lean on a planted sorry
#      and axiom, decided by scripts/check_audit.py; only propext, Classical.choice and Quot.sound may appear;
#   8. the negative control controls/RestartClaim.lean must FAIL to elaborate, with an unsolved goal;
#   9. kernel replay: `lake env leanchecker <module>`, one module per call.
# Logs go to .lake/verify/. Prints a summary. Exit status 0 only if every step passes.
#
# One Lean process runs at a time. Set LEAN_NUM_THREADS to limit its threads (with MATHLIB_PATH it is also passed
# to Lean as --threads, by the lakefile and on the command line).

set -u
cd "$(dirname "$0")/.." || exit 2
ROOT=$(pwd)
MODULES="Veil.Gate Veil.Ledger Veil.Continuation Veil.TopSum Veil.RoleLottery Veil.Caps Veil.Generations Veil.Findings
  Veil.Authorization Veil.Restriction Veil.Incentives Veil.Judges Veil.Deposit Veil.History Veil.Round Veil.Removal
  Veil.Bottleneck Veil.Defenses Veil.Checks Veil.Values Veil.Risk Veil.Horizon Veil.Viability Veil.Mixtures
  Veil.MixturesControls Veil.Gates Veil.GatesControls Veil.Worked Veil.WorkedControls Veil.Program
  Veil.ProgramControls Veil.Guarantee Veil.GuaranteeControls Veil.Draws Veil.DrawsControls Veil.Levers
  Veil.LeversControls Veil.Spillover Veil.SpilloverControls Veil.ThreeLines Veil.ThreeLinesControls Veil.Evidence
  Veil.EvidenceControls Veil.Kernel Veil.KernelControls Veil.KernelCases Veil.KernelCasesControls Veil.Counts
  Veil.CountsControls Veil.Install Veil.InstallControls Veil.Panels Veil.PanelsControls Veil.Redraw
  Veil.RedrawControls Veil.Levels Veil.LevelsControls Veil.Ancestry Veil.AncestryControls Veil.Records
  Veil.RecordsControls Veil.Lifetime Veil.LifetimeControls Veil.Shares Veil.SharesControls Veil.Reports
  Veil.ReportsControls Veil.Effects Veil.EffectsControls Veil.Sustain Veil.SustainControls Veil.Survival
  Veil.SurvivalControls Veil.Rule Veil.RuleControls Veil.Regime Veil.RegimeControls Veil.Channels
  Veil.ChannelsControls Veil.Limits Veil.LimitsControls Veil.Tiers Veil.TiersControls Veil.Measured
  Veil.MeasuredControls Veil.Turnover Veil.TurnoverControls Veil.Boundary Veil.BoundaryControls Veil.Trials
  Veil.TrialsControls Veil.Routing Veil.RoutingControls Veil.GuaranteeStopped Veil.GuaranteeStoppedControls
  Veil.LeversReferee Veil.LeversRefereeControls Veil.KernelLimits Veil.KernelLimitsControls
  Veil.Stock Veil.StockControls Veil.Threats Veil.ThreatsControls Veil.LedgerForever Veil.LedgerForeverControls
  Veil.PanelsII Veil.PanelsIIControls Veil.MeasuredII Veil.MeasuredIIControls Veil.RoundII Veil.RoundIIControls
  Veil.BottleneckII Veil.BottleneckIIControls Veil.LevelsII Veil.LevelsIIControls Veil.Guarantee2
  Veil.Guarantee2Controls Veil.Panels3 Veil.Panels3Controls Veil.Stock2 Veil.Stock2Controls Veil.Menu2
  Veil.Menu2Controls Veil.ThreeLinesII Veil.ThreeLinesIIControls Veil.EntryII Veil.EntryIIControls Veil.Frontier
  Veil.FrontierControls Veil.Rest Veil.RestControls Veil.Final Veil.FinalControls Veil.MeasuredIII
  Veil.MeasuredIIIControls Veil.KernelExec Veil.Capstone Veil.CapstoneControls Veil.Review5 Veil.Review5Controls
  Veil.Leftovers Veil.LeftoversControls Veil.Gates2 Veil.Gates2Controls Veil.Guarantee3 Veil.Guarantee3Controls
  Veil.Panels4 Veil.Panels4Controls Veil.Stock3 Veil.Stock3Controls Veil.Streamline Veil.StreamlineControls
  Veil.Review7 Veil.Review7Controls
  Veil.Review8 Veil.Review8Controls Veil.Review9 Veil.Review9Controls Veil.Review10 Veil.Review10Controls
  Veil.Review11 Veil.Review11Controls Veil.Review12 Veil.Review12Controls Veil.Efficiency Veil.EfficiencyControls Veil.OutsideStock Veil.OutsideStockControls Veil.InBrief Veil.InBriefControls Veil.Simulations Veil.SimulationsControls Veil.Sampling Veil.SamplingControls Veil.Safeguards Veil.SafeguardsControls Veil.InBriefII Veil.InBriefIIB Veil.InBriefIIControls Veil.Interception Veil.InterceptionControls Veil.GenerationsII Veil.GenerationsIIB Veil.GenerationsIIControls Veil.RegimeII Veil.RegimeIIB Veil.RegimeIIControls Veil.LimitsII Veil.LimitsIIB Veil.LimitsIIControls Veil.Building Veil.BuildingControls Veil.Contract Veil.ContractB Veil.ContractControls Veil.SimulationsII Veil.SimulationsIIB Veil.SimulationsIIControls Veil.Studies Veil.StudiesB Veil.StudiesControls Veil.Advise Veil.AdviseControls Veil.AdviseProps Veil.AdvisePropsControls Veil.AdviseScale Veil.AdviseScaleControls Veil.Decompose Veil.DecomposeControls Veil.Formulas Veil.FormulasControls
  Veil.Recovering Veil.RecoveringControls Veil.RecoveringII Veil.RecoveringIIControls Veil.RecoveringIII
  Veil.RecoveringIIIControls Veil.FourConditions Veil.FourConditionsControls Veil.JoinedLaw Veil.JoinedLawControls
  Veil.JoinedLawII Veil.JoinedLawIIControls Veil.HiddenFields Veil.HiddenFieldsControls Veil.StandbySeats
  Veil.StandbySeatsControls Veil.RemovalDebit Veil.RemovalDebitControls Veil.Substitution Veil.SubstitutionControls
  Veil.ServiceOrder Veil.ServiceOrderControls Veil.AdvicePlans Veil.AdvicePlansControls Veil.CapsPlants
  Veil.CapsPlantsControls Veil.Chooser Veil.ChooserControls Veil.Pause Veil.PauseControls
  Veil.BlindRace Veil.BlindRaceControls Veil.ReleaseCharge Veil.ReleaseChargeControls Veil.GrowingLevel
  Veil.GrowingLevelControls Veil.AssumedAdversary Veil.AssumedAdversaryControls Veil.CaptureHorizon
  Veil.CaptureHorizonControls Veil.AdviceHardness Veil.AdviceHardnessControls Veil.StandingHold
  Veil.StandingHoldControls Veil.Tolerance Veil.ToleranceControls Veil.WeighedAccount Veil.WeighedAccountControls
  Veil.Judgment Veil.JudgmentControls
  Veil.LedgerSpace Veil.LedgerSpaceControls Veil.JointDraws Veil.JointDrawsControls Veil.LateGrading
  Veil.LateGradingControls Veil.ReviewAdds Veil.ReviewAddsControls Veil.FindingsLimit Veil.FindingsLimitControls
  Veil.PresentCount Veil.PresentCountControls Veil.UnitsPersist Veil.UnitsPersistControls Veil.SharesApart
  Veil.SharesApartControls Veil.Priority Veil.PriorityControls Veil.AdviceRest Veil.AdviceRestControls
  Veil.ScheduleRest Veil.ScheduleRestControls Veil.AdviceTree Veil.AdviceTreeControls Veil.StockRest
  Veil.StockRestControls Veil.PanelRest Veil.PanelRestControls Veil.QueueRest Veil.QueueRestControls Veil.TextRemarks
  Veil.TextRemarksControls Veil.PanelMoments Veil.PanelMomentsControls Veil.WearOut Veil.WearOutControls
  Veil.ShortBounds Veil.ShortBoundsControls Veil.ShortBoundsII Veil.ShortBoundsIIControls Veil.ShortBoundsIII
  Veil.ShortBoundsIIIControls Veil.GuardCounts Veil.GuardCountsControls Veil.TextRemarksII Veil.TextRemarksIIControls
  Veil.GreedyBudget Veil.GreedyBudgetControls Veil.StepCounts Veil.StepCountsControls Veil.FewBags
  Veil.FewBagsControls Veil.LastParts Veil.LastPartsControls
  Veil.PolyTime Veil.HardProblems Veil.PolyTimeControls Veil.GateHardness Veil.GateSort Veil.TuringLink
  Veil.GateHardnessControls Veil.AdviceNPTools Veil.AdviceNP Veil.AdviceNPSearch Veil.AdviceNPReadOnce
  Veil.AdviceNPTuring Veil.AdviceNPControls Veil.AdviceCostTools Veil.AdviceCostBinary Veil.AdviceCostTables
  Veil.AdviceCost Veil.AdviceCostSearch Veil.AdviceCostTerms Veil.AdviceCostChecker Veil.AdviceCostLedger
  Veil.AdviceCostTuring Veil.AdviceCostControls
  VeilCtl.Restart VeilAudit.Core"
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
skip_rest() { skip "statements elaborated" "$1"; skip "axiom audit" "$1"; skip "negative control" "$1"; skip "kernel replay" "$1"; }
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
if python3 -I scripts/check_statements.py > "$V/statements.txt" 2>&1; then
  cat "$V/statements.txt"; pass "statement checks" "$(grep -c ': PASS$' "$V/statements.txt") checks"
else
  cat "$V/statements.txt"; fail "statement checks"
fi

step "4. mathlib"
if [ -n "$LOCAL" ]; then
  mkdir -p "$V/release_config"
  cp -p lakefile.toml lake-manifest.json "$V/release_config/"
  SWAPPED=1
  if ! python3 -I scripts/local_mathlib.py "$LOCAL" "$THREADS"; then
    fail "mathlib" "local checkout refused"; skip "build"; skip_rest "mathlib refused"; finish
  fi
else
  if lake exe cache get > "$V/cache_get.log" 2>&1; then
    tr '\r' '\n' < "$V/cache_get.log" | grep -v '^Downloaded:' | tail -3
  else
    tr '\r' '\n' < "$V/cache_get.log" | tail -20; fail "mathlib" "lake exe cache get failed"
    skip "build"; skip_rest "no mathlib"; finish
  fi
fi
if lake build --no-build +Mathlib:olean > "$V/mathlib_up_to_date.log" 2>&1; then
  pass "mathlib" "up to date${LOCAL:+ (local checkout)}, nothing of it rebuilt"
else
  tail -20 "$V/mathlib_up_to_date.log"
  echo "mathlib is not up to date; not building it from source."
  fail "mathlib" "not up to date"; skip "build"; skip_rest "mathlib not up to date"; finish
fi

step "5. Build"
nwarn=0; berr=0; nsorry=0
: > "$V/warnings.txt"
for m in $MODULES; do
  start=$(date +%s)
  if lake build --no-ansi "+$m" > "$V/build_$m.log" 2>&1; then st="ok"; else berr=$((berr + 1)); st="FAILED"; fi
  w=$(grep -cE '^warning: [^ ]+:[0-9]+:[0-9]+: ' "$V/build_$m.log")
  s=$(grep -cE 'declaration uses .sorry.' "$V/build_$m.log")
  nwarn=$((nwarn + w))
  if [ "$s" -gt 0 ]; then nsorry=$((nsorry + s)); st="SORRY"; fi
  grep -E '^warning: [^ ]+:[0-9]+:[0-9]+: ' "$V/build_$m.log" | sed "s/^/[$m] /" >> "$V/warnings.txt"
  printf '  %-24s %-6s %4d Lean warnings  %5ds\n' "$m" "$st" "$w" "$(( $(date +%s) - start ))"
  [ "$st" = ok ] || grep -E 'error|sorry' "$V/build_$m.log" | head -5
done
start=$(date +%s)
if lake build --no-ansi > "$V/build_all.log" 2>&1; then whole=ok; else whole=FAILED; berr=$((berr + 1)); tail -20 "$V/build_all.log"; fi
s=$(grep -cE 'declaration uses .sorry.' "$V/build_all.log"); nsorry=$((nsorry + s))
echo "  every library (lake build): $whole  $(( $(date +%s) - start ))s"
echo "  declarations that use sorry: $nsorry"
if [ "$nwarn" -gt 0 ]; then
  echo "  $nwarn Lean warnings in all (listed in .lake/verify/warnings.txt); by kind:"
  sed -E -e 's/^\[[^]]*\] warning: [^ ]+:[0-9]+:[0-9]+: //' "$V/warnings.txt" \
    | sed -E -e 's/`[^`]*`/`_`/g' -e 's/ in theorem .*$//' -e 's/:$//' | cut -c1-80 | sort | uniq -c | sort -rn | head -12
fi
if [ "$berr" -eq 0 ] && [ "$nsorry" -eq 0 ]; then
  pass "build" "$NMOD modules and 3 libraries; $nwarn Lean warnings, reported, not failing"
else
  fail "build" "$berr failure(s), $nsorry sorry"; skip_rest "the build failed"; finish
fi

step "6. Statements files elaborated"
eerr=0; ne=0
for f in $(find statements -name '*.lean' | sort); do
  ne=$((ne + 1)); start=$(date +%s)
  log="$V/elab_$(basename "$f" .lean).log"
  if lake env lean $TARGS "$f" > "$log" 2>&1; then st=ok; else st=FAILED; fi
  grep -qE ':[0-9]+:[0-9]+: error' "$log" && st=FAILED
  [ "$st" = ok ] || eerr=$((eerr + 1))
  printf '  %-42s %-6s %4d sorry (statements before proofs)  %4ds\n' "$f" "$st" "$(grep -cE 'declaration uses .sorry.' "$log")" "$(( $(date +%s) - start ))"
  [ "$st" = ok ] || grep -E 'error' "$log" | head -5
done
if [ "$eerr" -eq 0 ]; then pass "statements elaborated" "$ne files"; else fail "statements elaborated" "$eerr of $ne files"; fi

step "7. Axiom audit"
lake env lean $TARGS audit/Audit.lean > "$V/audit.log" 2>&1; a=$?
lake env lean $TARGS audit/AuditCtl.lean > "$V/audit_control.log" 2>&1
grep -qE ':[0-9]+:[0-9]+: error' "$V/audit.log" && a=1
if [ "$a" -eq 0 ] && python3 -I scripts/check_audit.py "$V/audit.log" "$V/audit_control.log" > "$V/audit_check.txt" 2>&1; then
  cat "$V/audit_check.txt"; pass "axiom audit" "standard axioms only; the control is flagged"
else
  cat "$V/audit_check.txt" 2>/dev/null; tail -20 "$V/audit.log"; fail "axiom audit"
fi

step "8. Negative control (must fail)"
if lake env lean $TARGS controls/RestartClaim.lean > "$V/negative_control.log" 2>&1; then
  cat "$V/negative_control.log"; fail "negative control" "it elaborated; it must not"
elif grep -q 'unsolved goals' "$V/negative_control.log"; then
  grep -A2 'error' "$V/negative_control.log" | head -4; pass "negative control" "fails as required: unsolved goal"
else
  cat "$V/negative_control.log"; fail "negative control" "failed for another reason"
fi

step "9. Kernel replay"
if lake env sh -c 'command -v leanchecker' > "$V/leanchecker_path.txt" 2>&1; then
  echo "leanchecker: $(cat "$V/leanchecker_path.txt")"
  rerr=0
  for m in $MODULES; do
    start=$(date +%s)
    if lake env leanchecker "$m" > "$V/replay_$m.log" 2>&1; then st=ok; else st=FAILED; rerr=$((rerr + 1)); fi
    printf '  %-24s %-6s %5ds\n' "$m" "$st" "$(( $(date +%s) - start ))"
    [ "$st" = ok ] || tail -5 "$V/replay_$m.log"
  done
  if [ "$rerr" -eq 0 ]; then pass "kernel replay" "leanchecker, $NMOD modules, one per call"; else fail "kernel replay" "$rerr module(s)"; fi
else
  echo "leanchecker is not in this toolchain (it ships with Lean since v4.28.0)."
  skip "kernel replay" "no leanchecker"
fi

finish
