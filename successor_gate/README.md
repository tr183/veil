# Lean files for "The Successor Gate"

T. Reichelt, *The Successor Gate: When may a stronger AI be made, and when may it be used?* (29 December 2026), DOI: [10.5281/zenodo.25757883](https://doi.org/10.5281/zenodo.25757883). The Lean files are those deposited with the paper, byte for byte.

Lean 4.36.0 with Mathlib v4.36.0. Each file imports Mathlib only and can be checked alone, for instance with `lake env lean successor_gate/Gate/Blind.lean` from the root of this repository. The files stand apart from the package `veil`: neither `lake build` nor `scripts/verify.sh` compiles them, and no module there uses them. No proof is left open, and the only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

| File | In the paper | Main results |
|---|---|---|
| `Gate/Blind.lean` | Theorems 1 and 2 | `blind_examination`, `blind_attained`, `blind_with_gap`, `panel`, `pooled_score_fails` |
| `Gate/Reach.lean` | Theorem 3 | `ceiling`, `climb`, `after_steps` |
| `Gate/Judgment.lean` | Proposition 4 | `clean_record_exchangeable`, `attained`, `given_record`, `given_record_attained`, `seen_record_proves_nothing` |
| `Gate/Steps.lean` | Corollary 5 and the example | `attempts_at_most`, `parts_summable`, `worked` |
| `Gate/Attempts.lean` | Section 2 | `attempts_paid`, `opening_fee_iff` |
| `Gate/Anchor.lean` | Section 7 | `drift_from_last`, `drift_from_anchor` |
| `Gate/TwoWorlds.lean` | Section 8 | `opens_dangerous`, `attained` |

The count by kind of fault, the remark on panels from different lineages, the bound `k ≤ S/c` in Theorem 3(c), and the strict inequality after Corollary 5 are proved by hand in the paper.
