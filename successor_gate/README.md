# Files for "The Successor Gate"

T. Reichelt, *The Successor Gate: When may a stronger AI be made, and when may it be used?* (30 December 2026), DOI: [10.5281/zenodo.25780386](https://doi.org/10.5281/zenodo.25780386). The files are those deposited with version 2 of the paper; only this paragraph and the next one are added. The files of version 1 ([10.5281/zenodo.25757883](https://doi.org/10.5281/zenodo.25757883)) are in commit `4903d4d`.

The folder stands apart from the package `veil`: neither `lake build` nor `scripts/verify.sh` compiles it, and no module there uses it. From the root of this repository, one file is checked with `lake env lean successor_gate/Gate/Blind.lean`.

Lean 4.36.0 with Mathlib v4.36.0. Each file imports Mathlib only (`Core.lean` imports nothing) and can be checked alone, for instance with `lake env lean Gate/Blind.lean` in a project that has this Mathlib. No proof is left open, and the only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

| File | In the paper | Main results |
|---|---|---|
| `Gate/Blind.lean` | Theorem 1; pooled scoring | `blind_examination`, `blind_attained`, `pooled_score_fails` (`blind_with_gap` and `panel` are not used in the paper) |
| `Gate/Odds.lean` | Theorem 1′ | `odds_examination`, `tilted_law`, `tilted_gap`, `tilted_attains`, `copies_needed`, `odds_ratio` |
| `Gate/Panel.lean` | Theorem 2; faults that nobody found | `panel_with_rest`, `unfound` |
| `Gate/Climb.lean` | Sections 3 and 6 | `isolation`, `two_layers`, `one_layer_climb`, `two_layer_climb`, `good_systems`, `good_systems_one`, `floor_ends_it` |
| `Gate/Strike.lean` | Theorem 7 | `opened_le_struck`, `lifetime`, `first_strike_ends` |
| `Gate/Sibling.lean` | Theorems 8 and 9; the last algebra of Theorem 7(b) and of the rule for the remainder | `Gate.CappedLot.lot_le_strike`, `Gate.Sibling.opened_le_strike`, `Gate.Race.first_strike_sharp`, `Gate.Race.remainder_at_refusals` |
| `Gate/Batch.lean` | Theorem 11 for one batch; one query of Theorem 13 | `release_le_strike`, `swap_injective`, `swap_is_strike`, `Gate.Scramble.one_query` |
| `Gate/Best.lean` | Last step of Theorem 10; also earlier forms that the paper does not use | `Gate.Capacity.capacity` |
| `Gate/Core.lean` | Section 10 | `runs_only_if`, `within_budget`, `price_covers`, `charge_paid`, `refused_final`, `halt_holds`, `can_halt` |
| `Gate/Reach.lean` | Theorem 3 | `ceiling`, `climb`, `after_steps` |
| `Gate/Judgment.lean` | Proposition 4 | `clean_record_exchangeable`, `attained`, `given_record`, `given_record_attained`, `seen_record_proves_nothing` |
| `Gate/Steps.lean` | Corollary 5 | `attempts_at_most`, `parts_summable` (`worked` is an example that the paper does not use) |
| `Gate/Attempts.lean` | Section 2 | `attempts_paid`, `opening_fee_iff` |
| `Gate/Anchor.lean` | Section 9 | `drift_from_last`, `drift_from_anchor` |
| `Gate/TwoWorlds.lean` | Section 13 | `opens_dangerous`, `attained` |

The count by kind of fault, the remark on panels from different lineages, and the bound `k ≤ S/c` in Theorem 3(c) are proved by hand in the paper.

## The prototype (`prototype/`)

A small working gate, for study only. The systems that it guards are lists of numbers, not AI. Do not use it to protect anything: its limits are listed in Section 10 and in `attacks.txt`.

- `core.py` decides; it follows `Gate/Core.lean` line for line. `conform.py` compares the two on random input (`conform.txt`).
- `rulesbook.py` holds the rules for entries, `holder.py` is a key holder's seat, `gate.py` runs the other roles, `examiner.py` is one examiner, `crypt_.py` has the signatures and the split key (standard library only, not constant-time).
- `attacks.py` runs 95 cases against it (`attacks.txt`); `demo.py` runs one system through it. Both need five computers that can be reached by `ssh`; their names are in `gate.py`.

## The tests (`tests/`, Section 11 of the paper)

Small networks trained from scratch, with faults that we put in. They are toys.

- `PLAN.md` (tests 1 to 3) and `PLAN_A.md` (networks that hide) were fixed before the first network of each; `LOCKED*.sha256` has the sums. `PLAN_NOTES.md` lists every difference and what was found afterward.
- `nets.py`, `make.py`, `examine.py`, `hide.py`, and `fresh.py` make and examine the networks; `jobs/` has every run. The networks themselves are not here.
- `main/`, `mainA/`, and `mainfr/` hold the examiners' numbers for every network. `re/` has the numbers measured again for the networks from two computers whose first numbers were partly wrong. `compare_re.py` puts them in place.
- `analyze.py main` and `analyzeA.py` give `results/main.json` and `results/A.json`; `results/*_corrected.json` are the same analyses on the corrected numbers, and these are the ones in the paper.
- `check/` is an independent recomputation by another instance of the same AI model, with its own code (`REPORT.md`). It was made before the correction. Paths in its code were shortened.
