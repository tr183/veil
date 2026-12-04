# veil

Lean 4 statements and proofs for a paper in preparation: governing AI systems through the bottlenecks every
consequential action must pass, under rules chosen behind a veil of ignorance.

DOI: [10.5281/zenodo.24815194](https://doi.org/10.5281/zenodo.24815194)

## What is here (4 December 2026)

Results are numbered V1, V2, … as in the working notes; the paper will renumber them.

| Module | Result | Theorems |
| --- | --- | --- |
| `Veil.Ledger` | V1, the risk ledger. Allotments may depend on everything observed, but each is debited from a finite allowance when its round is entered and never returned. Then the chance of a severe harm within T rounds is at most the chance that the confidence bounds relied on fail, plus the allowance. | `ledger`, `ledger_root`, `fail_le_sum`, `ledger_total` |
| `Veil.Caps` | V2, caps from the veil. When any m parties may be one adversary and cannot be told apart, the common cap maximizes both total work and the least exposure among allocations that keep every m-coalition within the same bound; with demands, min(demand, cap) is work-optimal. | `coalition_le_of_cap`, `exists_card_avg`, `total_le_of_coalitions`, `exists_le_of_coalitions`, `common_cap_optimal`, `demand_cap_optimal` |
| `Veil.Generations` | V3, sustainability across generations. A floor on harm per unit of work forces work to fall unless the floors are summable; geometric floors sustain constant work forever; the bound is intrinsic, not an artifact of certificates. | `work_floor_le`, `no_work_floor_forever`, `geometric_work_sustained`, `sum_le_neg_log` |
| `Veil.Findings` | V4, a wrongful-finding ledger for every honest party, and panel sizes. | `trial_charges_sum`, `trial_charges_le`, `panel_size_iff` |
| `Veil.Authorization` | V5, interception by several authorizers: the escape chance, the least number of authorizers, the blind-round floor no number of authorizers passes, and the cost to the honest. | `one_pass_le`, `all_pass_le`, `least_authorizers_iff`, `no_authorizers_below_floor`, `honest_refusal_le` |
| `VeilCtl.Restart` | Why the ledger debits: two rounds at harm chance 1/10 with the allowance restarted at 1/10 give a harm within two rounds with chance 19/100. | `restart_value`, `restart_covers`, `restart_overspends` |
| `VeilAudit.Core` | The axiom audit used by `audit/`. | |

Each `statements/<Name>_Statements.lean` holds the statements of `Veil/<Name>.lean` as written before any proof,
each with `sorry`; the proof file repeats them word for word.

## How it was made

Statements first, then a blind read by a separate reviewer who saw only the statements and a text of what each is
meant to say (all faithful, true and not vacuous; checked numerically on random instances), then the proofs. The
axiom audit runs from separate files and admits only `propext`, `Classical.choice` and `Quot.sound`; its control, a
planted `sorry` and a planted axiom, must be flagged. Every module is replayed by `leanchecker`. The negative control
`controls/RestartClaim.lean`, the claim that a restarted allowance of 1/10 bounds the two-round chance by 1/10, must
fail to elaborate.

## Verify

Lean 4.36.0 and mathlib v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842):

```
scripts/verify.sh                                   # mathlib from GitHub and its cache
MATHLIB_PATH=/path/to/mathlib4 scripts/verify.sh    # a mathlib v4.36.0 already built
```

It checks the files against `SHA256SUMS`, the statements word for word, builds every module with no `sorry`,
elaborates the statements files, runs the axiom audit and its control, the negative control, and the kernel replay,
and prints `VERIFIED` only if every step passes.

## Credit

The restart example's numbers (an allowance of 10% restarted at each decision gives 19% over two) follow an example
in "Governing AI at Enforceable Bottlenecks", a draft built by ChatGPT (December 2026). The Lean here is our own.

## The archive

Until 4 December 2026 this repository was named `staked`. Everything it held then, the Lean formalization cited by
*Staked Responsibility* I–III (63 modules in four libraries), is kept byte for byte in
[`archive/staked_2026-12-04/`](archive/staked_2026-12-04/), and the tag `staked-release-2026-12-04` marks the commit
at which it stood (`bab05fa`). That package has its own README, `SHA256SUMS` and `scripts/verify.sh`, and its own
DOI, 10.5281/zenodo.24769068. To verify it, check out the tag, or copy the folder and run its script from there.

## License

Apache License 2.0 (see `LICENSE` and `NOTICE`).
