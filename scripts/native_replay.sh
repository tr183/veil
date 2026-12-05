#!/usr/bin/env bash
# native_replay.sh: build the native program veil-kernel and replay Appendix B's log and its seeded faults through it.
#
#   scripts/native_replay.sh                 Appendix B's log and faults 1 to 7, compared entry by entry with the
#                                            Python transcriptions (examples/kernel_replay_compare.py)
#   scripts/native_replay.sh WORLDS          also the pilot's runs in WORLDS (examples/pilot_kernel_replay.py)
#
# Requirements: Lean 4.36.0 (lake on PATH, as elan selects it from lean-toolchain), a C toolchain for Lean's native
# build, python3. Not mathlib: the program imports only Veil.KernelExec, which imports only Lean's core library, so it
# is built in a temporary project that holds the two files VeilApp/Main.lean and Veil/KernelExec.lean and nothing
# else (about five seconds). The package's own build, .lake and lakefile are not touched; verify.sh is separate and
# checks the proofs (Veil.Capstone.xstep_eq: the program's step is Veil.KernelLimits.step).
# Exit status 0 only if every comparison agrees.

set -u
cd "$(dirname "$0")/.." || exit 2
ROOT=$(pwd)
T=$(mktemp -d "${TMPDIR:-/tmp}/veil_native.XXXXXX") || exit 2
mkdir -p "$T/proj/Veil" "$T/proj/VeilApp" "$T/export"
cp lean-toolchain "$T/proj/"
cp Veil/KernelExec.lean "$T/proj/Veil/"
cp VeilApp/Main.lean "$T/proj/VeilApp/"
cat > "$T/proj/lakefile.toml" <<'EOF'
name = "veilkernel"
defaultTargets = ["veil-kernel"]

[[lean_lib]]
name = "Veil"
globs = ["Veil.KernelExec"]

[[lean_exe]]
name = "veil-kernel"
root = "VeilApp.Main"
EOF
echo "== build veil-kernel (in $T/proj)"
if ! (cd "$T/proj" && lake build veil-kernel > "$T/build.log" 2>&1); then
  tail -20 "$T/build.log"; echo "build FAILED"; exit 1
fi
EXE="$T/proj/.lake/build/bin/veil-kernel"
echo "built $EXE"
rc=0
echo "== Appendix B's log and faults 1 to 7"
python3 -I examples/worked_installation_export.py --export "$T/export" > "$T/worked.out" || { echo "export FAILED"; exit 1; }
python3 -I examples/kernel_replay_compare.py "$EXE" "$T/export" || rc=1
if [ $# -ge 1 ]; then
  echo "== the pilot's runs in $1"
  python3 -I examples/pilot_kernel_replay.py "$EXE" "$1" "$T/pilot.json" || rc=1
fi
echo "files in $T (remove when done)"
if [ "$rc" -eq 0 ]; then echo "NATIVE REPLAY: AGREE"; else echo "NATIVE REPLAY: DISAGREE"; fi
exit $rc
