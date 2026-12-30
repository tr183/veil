# Files for "The Successor Gate"

Lean 4.36.0 with Mathlib v4.36.0. Each file imports Mathlib only (`Core.lean` imports nothing) and can be checked alone, for instance with `lake env lean Gate/Blind.lean` in a project that has this Mathlib. No proof is left open, and the only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

| File | In the paper | Main results |
|---|---|---|
| `Gate/Blind.lean` | Theorem 1; pooled scoring | `blind_examination`, `blind_attained`, `pooled_score_fails` (`blind_with_gap` and `panel` are not used in the paper) |
| `Gate/Odds.lean` | Theorem 1′ | `odds_examination`, `tilted_law`, `tilted_gap`, `tilted_attains`, `copies_needed`, `odds_ratio` |
| `Gate/Panel.lean` | Theorem 2; faults that nobody found | `panel_with_rest`, `unfound` |
| `Gate/Climb.lean` | Sections 3 and 6 | `isolation`, `two_layers`, `one_layer_climb`, `two_layer_climb`, `good_systems`, `good_systems_one`, `floor_ends_it` |
| `Gate/Expected.lean` | Proposition 6(c) as an expected number | `good_systems_expected`, `good_systems_one_expected` |
| `Gate/Frontier.lean` | Others can catch up under the strictest rule (Section 4) | `others_catch_up` |
| `Gate/Race.lean` | Theorems 7 to 10 for any number of attempts; the remainder charged to refusals; falling prices | see the file |
| `Gate/Capacity.lean` | Theorem 11 for every gate | see the file |
| `Gate/Section7.lean` | Theorem 9; two of three looks; the hardest plant; what copies cannot certify; the clock for holding | see the file |
| `Gate/Batches.lean` | Theorems 12 and 13 and the later coin over a whole life | see the file |
| `Gate/Answers.lean` | Theorem 14 | see the file |
| `Gate/Agreement.lean` | Theorem 15 in full; rules combined by kind of fault | see the file |
| `Gate/AnyRule.lean` | Theorem 15 with any other rule of Section 7, siblings included | `agreement_any_rule` |
| `Gate/Rest.lean` | Theorems 1', 2, and 3 with people; the account of Section 9; figures of Sections 3, 5, and 6 | see the file |
| `Gate/Scramble.lean` | Theorem 16 and its numbers | see the file |
| `Gate/Shares.lean` | Renewed shares | see the file |
| `Gate/Looks.lean` | Theorem 7' (a), the inequality for one block, groups of systems | `several_looks`, `block_floor`, `groups` |
| `Gate/Optimal.lean` | The limit for one look | `no_gate_does_better`, `attained` |
| `Gate/Company.lean` | The lot without a cap; what examining systems apart cannot show | `lot_without_cap`, `apart` |
| `Gate/Carry.lean` | What a measured gap says about another examiner | see the file |
| `Gate/Several.lean` | The filter for several right answers | `several` |
| `Gate/Complete.lean` | The new statements in full, from the premises as printed: Theorem 7' over a whole life, endless attempts, the filter with errors, and others | see the file |
| `Gate/Leftover.lean` | Attempts that overlap in time, the 45 patterns, the numbers after Theorem 16, batches when no examiner is good, and others | see the file |
| `Gate/Audit.lean` | Gaps found when every claim of the paper was compared with its Lean statement | see the file |
| `Gate/Examples.lean` | Three counterexamples in full, and the expected numbers of good systems opened | see the file |
| `Gate/Core.lean` | Section 10 | `runs_only_if`, `within_budget`, `price_covers`, `charge_paid`, `refused_final`, `halt_holds`, `can_halt` |
| `Gate/Judgment.lean` | Proposition 4 | `clean_record_exchangeable`, `attained`, `given_record`, `given_record_attained`, `seen_record_proves_nothing` |
| `Gate/Steps.lean` | Corollary 5 | `attempts_at_most`, `parts_summable` (`worked` is an example that the paper does not use) |
| `Gate/Attempts.lean` | Section 2 | `attempts_paid`, `opening_fee_iff` |
| `Gate/Anchor.lean` | Section 9 | `drift_from_last`, `drift_from_anchor` |
| `Gate/TwoWorlds.lean` | Section 13 | `opens_dangerous`, `attained` |

No result of the paper rests on a proof by hand alone. The paper gives a proof to be read for each result, and these files give the proof that Lean checks. Lean checks that the results follow from their premises, not that the premises hold for real systems.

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

Later tests, each with its plan (`PLAN_*.md`), the sums of the files as they were when it was fixed (`LOCKED_*.sha256`), its code, the numbers for every network, and its results:

- `C/`: students of a locked system, siblings, and copies with both faults (`results/C.json`; checked in `check/C.md`).
- `D/` and `D2/`: copies branched late, and harmless plants inside the candidate (Section 12).
- `D3/`: several plants in each copy and none in the candidate (Theorem 10; checked in `check/D3.md`).
- `B/`: a small open language model with trained adapters. `real/` has the numbers for every copy, `results_B.json` the analysis; checked in `check/B.md`. The adapters themselves are not here.
- `B/looks_data.py`: how often the same fault was missed again by eight starts of one search (Section 11; counted afterward).
