# The pilot of the enforcement point

These files support the pilot paragraph of the paper's Appendix B ("A pilot of the enforcement point (Section 13)").
The pilot ran on the fleet machine m41, with m42 for the one test across hosts, on 4 December 2026, in Python 3.9.6
using the standard library only.

| Folder or file | What it holds |
|---|---|
| `code_buildB/`, `code_buildC/` | the broker, the receiver, the checker (`reconciler.py`), the driver (`pilot.py`) and the fault cases of the two builds that ran |
| `pinned_build_B.sha256.m41`, `pinned_build_C.sha256.m41` | the hash of every file of each build, as recorded on m41 before its runs |
| `results/` | every run's flags and outcome, by phase, with the matrices and `report_numbers.json`, from which the paragraph's figures come |
| `raw_traces/` | the complete logs of the three traced runs (denied, retried, accepted) |
| `analysis/` | the scripts that condensed the traces and computed the figures |
| `SHA256SUMS` | the hash of every file in this folder |

**Left out.**
- The complete logs of the other runs, about 550 MB a build. They stay on the machine that ran them.
- Each traced run's `grant.key`: 32 random bytes the driver drew for that run to sign its grants. Without it a reader can
  follow the traces and joins but cannot recompute the grants' signatures.

The paths in the logs are the ones the pilot ran under. These are tests of the builds that ran, not a proof that the
program refines the Lean model.
