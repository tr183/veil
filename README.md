# veil

Lean 4 statements and proofs for a paper in preparation: governing AI systems through the bottlenecks every
consequential action must pass, under rules chosen behind a veil of ignorance.

DOI: [10.5281/zenodo.24815194](https://doi.org/10.5281/zenodo.24815194)

## What is here (4 December 2026)

Results are numbered V0, V1, … as in the working notes; the paper will renumber them.

| Module | Result | Theorems |
| --- | --- | --- |
| `Veil.Gate` | V0, what a gate can enforce. A public gate passes every required route and stops every prohibited one iff each prohibited route has a veto-capable visit whose observation no required route shows at a veto-capable visit; the minimal gate passes the fewest routes and the least mass; harm that shares an observation with service, or bypasses the gate, gets through in proportion (with useful mass α and harmful mass γ′ sharing one observation and harmful mass β bypassing, serving useful mass s lets through harm at least β + γ′s/α, and this is attained). | `gate_iff`, `mimic_passes`, `minimalGate_serves`, `minimalGate_least`, `minimalGate_least_mass`, `aliasing_bound`, `shared_observation_frontier` |
| `Veil.History` | V0(c), what a gate that remembers can enforce. A gate on finer observations can separate whatever a gate on coarser ones separates; the route's history so far refines the observation at the current visit, so a gate that sees the history does no worse; and it can do strictly better (a required route showing a then c, a prohibited route showing c alone). | `passes_relabel`, `refine_separates`, `history_refines`, `history_no_worse`, `history_strict` |
| `Veil.Ledger` | V1, the risk ledger. Allotments may depend on everything observed, but each is debited from a finite allowance when its round is entered and never returned. Then the chance of a severe harm within T rounds is at most the chance that the confidence bounds relied on fail, plus the allowance. | `ledger`, `ledger_root`, `fail_le_sum`, `ledger_total` |
| `Veil.Continuation` | V1 in expected form. Continuation allowances bound the chance of a harm before the confidence bounds fail, and exactly (some allowance meets a limit iff that chance does); a revised policy may be substituted where its chances stay within them; the ledger is the pathwise special case. An expected allowance can be earned back, which a ledger cannot, and it is checked against one law: changing only the chances of two quiet outcomes turns a two-round chance of 1/10 into 1/2. | `harmWithin_le_fail_add_before`, `before_le_allowance`, `allowance_bound`, `allowance_exists_iff`, `substitute_le`, `ledger_is_allowance`, `earn_process_exists`, `earn_back`, `fragile_process_exists`, `earn_back_fragile` |
| `Veil.Caps` | V2, caps from the veil. When any m parties may be one adversary and cannot be told apart, the common cap maximizes both total work and the least exposure among allocations that keep every m-coalition within the same bound; with demands, min(demand, cap) is work-optimal. | `coalition_le_of_cap`, `exists_card_avg`, `total_le_of_coalitions`, `exists_le_of_coalitions`, `common_cap_optimal`, `demand_cap_optimal` |
| `Veil.TopSum` | V2(a), V2(e). Top_m, the most that any m parties hold together: its linear-programming form (Ogryczak and Tamir 2003, Lemma 1), subadditivity, homogeneity, convexity and monotonicity, the cap bound and the average bound. Among rules that map stated demands to allocations and are safe at every profile, the cap rule min(D_p, K/m) is safe and anonymous and guarantees every party min(D_p, K/m), the most any anonymous safe rule can. | `le_topSum`, `exists_topSum_eq`, `topSum_le_iff`, `topSum_le_lp`, `topSum_eq_lp`, `topSum_add_le`, `topSum_smul`, `topSum_convex`, `topSum_mono`, `topSum_ge_avg`, `topSum_le_of_cap`, `topSum_const`, `anonymous_guarantee_le`, `capRule_safe`, `capRule_anonymous`, `largest_safe_cap_ge`, `cap_maximin` |
| `Veil.RoleLottery` | The role lottery, the veil's family of objectives: a role drawn from a nominal lottery contaminated by weight ϖ. The value guaranteed is (1 − ϖ)·(expected value) + ϖ·(least value), and it is attained; the role vertices suffice to check a guarantee; which of two allocations is better can switch with ϖ. | `lottery_floor_le`, `lottery_floor_attained`, `guaranteed_iff_roles`, `ranking_switch` |
| `Veil.Generations` | V3, sustainability across generations. A floor on harm per unit of work forces work to fall unless the floors are summable; geometric floors sustain constant work forever; the bound is intrinsic, not an artifact of certificates. | `work_floor_le`, `no_work_floor_forever`, `geometric_work_sustained`, `sum_le_neg_log` |
| `Veil.Findings` | V4, a wrongful-finding ledger for every honest party, and panel sizes. | `trial_charges_sum`, `trial_charges_le`, `panel_size_iff` |
| `Veil.Authorization` | V5, interception by several authorizers: the escape chance, the least number of authorizers, the blind-round floor no number of authorizers passes, and the cost to the honest. | `one_pass_le`, `all_pass_le`, `least_authorizers_iff`, `no_authorizers_below_floor`, `honest_refusal_le` |
| `Veil.Round` | V9, the program of one round, with certified hazard c·Top_m(e) + Σ u_p e_p within the allotment. The common cap is the most every party can be served to, and at that floor it is the only allocation; work per unit of hazard is decided by sets (layer cake); the role lottery's bound, attained by the common cap or by a set; a common cap at the allotment's edge guarantees each party min(D_p, a/(c·m + Σu)), exactly that when the others demand at least as much, and no safe rule guarantees every party more; a share no larger than another's guarantees nothing; the highest common level that leaves room for N newcomers, attained. | `floor_le_cap`, `cap_unique_at_full_floor`, `layer_cake`, `role_lottery_bound`, `role_lottery_cap_attains`, `role_lottery_set_attains`, `cap_guarantee`, `cap_guarantee_exact`, `no_rule_beats_cap`, `share_rule_bound`, `room_level`, `room_level_attained` |
| `Veil.Restriction` | V7, when restriction is unsafe. Restriction (a lower cap, more authorizers, a larger deposit) sends a share of honest work to routes the bottleneck does not reach; the adversary's harm is the larger of what it can do inside and outside. Tightening raises the total hazard exactly when the work that leaves adds more, at the outside's hazard, than the work that stays gains; lowering a common cap only adds leavers; past the point where the adversary's inside harm falls to its outside option, restriction buys nothing against it; the marginal rate and the first-order condition at an interior optimum. | `honestHazard_sub`, `tightening_raises_iff`, `leavers_mono`, `leaving_demand_mono`, `adversary_flat`, `over_restriction_iff`, `honestHazard_hasDerivAt`, `interior_optimum` |
| `Veil.Incentives` | V8, what counts toward the hard constraint. An incentive does not lower the worst case over a class of types that contains one ignoring it; at the common cap the work served, n·a/(G + U), is at most n·a/G whatever an incentive does to the non-deliberate hazard U; lowering U to U′ gains n·a·(U − U′)/((G + U′)(G + U)), at most (n/G)·(a/(G + U))·(U − U′). | `worst_case_not_lowered`, `work_le_deliberate`, `work_gain_eq`, `work_gain_le` |
| `Veil.Judges` | V4′, the common-cause floor for findings. If in every trial all the judges are wrong at once with chance at least s_J, no panel size brings a party's chance of a wrongful finding below s_J; a lifetime tolerance ε_W then caps the number of trials at log(1 − ε_W)/log(1 − s_J) for independent trials (bounded above and below), and at ε_W/s_J whatever the dependence; V4's decaying charges cover the floor for fewer than √(ε_W/s_J) trials, even charges for all ⌊ε_W/s_J⌋. | `common_failure_floor`, `trials_cap_iff`, `trials_cap_le`, `trials_cap_ge`, `trials_cap_union`, `decaying_charge_stops`, `even_charges` |
| `Veil.Deposit` | V6, the deposit's size. An actor with capital β facing a deposit b fields at most ⌊β/b⌋ parties; the deposits that give every party its whole demand are exactly those above β/(J + 1), J the most fronts at which the cap still covers demand, and none does when the colluders, the unlinked unit and the non-deliberate hazard already hold the cap below demand; a party's net service after the price ν of locked capital is bounded at each count of fronts and the bound is approached, also under a capital limit w; in the continuous relaxation the best deposit is (√(Aβ/ν) − β)/c, with net service (√A − √(νβ))²/c, and no deposit pays when A ≤ νβ. | `fronts_le_iff`, `least_deposit_lt`, `full_service_iff`, `no_full_service`, `net_le_netAt`, `netAt_approached`, `affordable_counts_iff`, `netAt_approached_capped`, `netFree_step_iff`, `netFree_steps_up_before`, `relaxed_le_exact`, `relaxed_le`, `relaxed_attained`, `relaxed_nonpos`, `relaxed_capped` |
| `Veil.Removal` | Removal on incrimination. An adversarial identity whose attempts each harm with chance at most η and end in a finding that removes it with chance at least κ (given the past, waits allowed) harms before its removal with chance at most η/(η + κ), whatever the horizon; with M lives one after another, at most 1 − (κ/(η + κ))^M ≤ M·η/(η + κ); with any concurrency, counting forfeits rather than identities, at most M·η/κ. Conversely, catch chances that sum to K < 1 leave harm at least 1 − K in the long run. The one-time charge and the cap it allows; the common level with removal, when it beats the ledger alone (exactly when M ≤ T·m_P·κ) and that it is never below 1 − L₁/L times the ledger-only level, L₁ its one-time charge; and three limits on the removal chance: unanimous panels lose power as charges fall, no rule finds more than the evidence's likelihood ratio allows, so summed power is at most Λ·ε_W, and a larger removal chance buys a shorter honest window. | `race_le`, `race_ge`, `lives_le`, `lives_le_mul`, `expTotal_ratio_le`, `catches_le_lives`, `firstHarm_le_expTotal`, `harm_le_lives`, `catch_antitone`, `once_cap_iff`, `removal_level_feasible`, `removal_level_ge_iff`, `removal_never_worse`, `unanimity_power_le`, `power_le_of_ratio`, `summed_power_le`, `window_tradeoff` |
| `Veil.Bottleneck` | Building the bottleneck. A function held by N seats records an entry when Q approve: a coalition with fewer than 2Q − N seats cannot make two conflicting entries pass, one with that many can, and one blocks every entry exactly when it holds N − Q + 1; no quorum's harmful level, the lesser of the two, exceeds (N + 2)/3, and some quorum tolerates f captured seats exactly when 3f + 1 ≤ N (the quorum N − f). A coalition of at most m_k units under each of several counts (controlling party, jurisdiction, implementation, …), each unit capped at c_k seats, holds at most Σ_k m_k·c_k seats plus the newcomers' room, and seats N − R need at least (N − R)/c units. An outsider with share φ gaining by 1 + ζ a generation catches up exactly from ln((1 − φ)/φ)/ln(1 + ζ) generations. A deposit locked H rounds after its party leaves outlasts evidence surfacing at rate λ with chance 1 − z exactly when H ≥ ln(1/z)/(−ln(1 − λ)); ln(1/z)/λ always suffices. | `quorum_two_share`, `quorum_split`, `quorum_block_iff`, `harmful_level_third`, `quorum_exists_iff`, `quorum_attains`, `seats_le`, `units_needed`, `catch_up_iff`, `catch_up_example`, `lock_iff`, `lock_simple`, `lock_anti`, `lock_example`, `lock_catch` |
| `Veil.Defenses` | Attacks through the defenses. Under a flood of admitted work bounded by a burst Y0 and a rate Y1 ≤ Ω, review that completes Ω a round after a delay T keeps the backlog at most Y0 + Y1·T, and work admitted in round u is done by round u + 1 + T + Y0/Ω. Planted cases make a judge moved by loss decide correctly exactly when the planted share exceeds (g + e)/((g + e) + (1 − r)(L − e)), and no share works if it recognizes every plant. A successor is compromised with chance at most ε + E[X]/(n_ε + 1), X the bad input units that survive screening, and the adversary's share of its inputs bounds E[X]. An outcome that needs k distinct roles drawn without replacement is completed by a coalition holding S of N with chance C(S, k)/C(N, k) ≤ (S/N)^k. A rule-breaking gamble beats honesty exactly when its caught loss, limited to what the party can still lose, is too small; that happens in the last rounds of a party's work, and a deposit floor locked through the window with a bounded exit payment removes the region. | `backlog_le`, `wait_le`, `wait_le_false`, `plants_iff`, `plants_none`, `inputs_compromise`, `inputs_share`, `composite_le`, `gamble_iff`, `last_rounds_iff`, `floor_rule`, `exit_pay_le` |
| `Veil.Checks` | What checks certify when the adversary's share is structural. With the drawn authorizer adversarial with chance at most q̄ and free to treat planted items as it likes, all k authorizers pass a deliberate attempt with chance at most Σ_j C(k, j)·q̄^(k − j)·π_j, π_j the chance that j pass a plant, and for k ≥ 2 at most q̄² + 2q̄π₁ + π₂. A panel that finds when τ judges vote wrongly does so with chance at most E[X]/τ under any dependence between them. No routing of work among L lineages, m_L of them adversarial, does better than spreading it evenly, which attains the bound. Actions admitted under one budget B, each reserving at least r and costing at most c once admitted, cost at most (c/r)·B, attained. A test flags an adversarial record with chance at most its chance on an honest one plus the total variation distance between their laws. | `pass_le`, `plants_certify`, `plants_pair`, `panel_markov`, `lineage_lower`, `lineage_even`, `overshoot_le`, `overshoot_example`, `mimicry_tv` |
| `VeilCtl.Restart` | Why the ledger debits: two rounds at harm chance 1/10 with the allowance restarted at 1/10 give a harm within two rounds with chance 19/100. | `restart_value`, `restart_covers`, `restart_overspends` |
| `VeilAudit.Core` | The axiom audit used by `audit/`. | |

Each `statements/<Name>_Statements.lean` holds the statements of `Veil/<Name>.lean` as written before any proof,
each with `sorry`; the proof file repeats them word for word.

## How it was made

Statements first, then a blind read by a separate reviewer who saw only the statements and a text of what each is
meant to say (checked numerically on random instances), then the proofs. Where the read found a fault the statement
was amended before any proof was kept: in `Veil.Defenses`, `wait_le` was false as first stated (admitted work of −1
empties the backlog without review) and now assumes admitted work is never negative, and `wait_le_false` records
the counterexample; in `Veil.Checks`, `overshoot_example` first checked only the arithmetic and now shows that its
instance meets every premise of `overshoot_le`. Every other statement was read as faithful, true and not vacuous. The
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

Several results here restate, in our model and with our own proofs, results of "Governing AI at Enforceable
Bottlenecks", a draft built by ChatGPT (December 2026): the gate theorem and the bypass bound (`Veil.Gate`, after its
Theorem 1 and Eq. (2)), continuation allowances (`Veil.Continuation`, after its Theorem 4), the contaminated role
lottery (`Veil.RoleLottery`, after its Theorem 2, whose contamination weight is ϖ here), and the restart example's
numbers (an allowance of 10% restarted at each decision gives 19% over two). With the certificates always valid,
`Veil.Ledger`'s bound is Theorem 1 of M. Wang, "Spawn Freely, Act Sparingly: Progressive Risk Vesting for Recursive
LLM-Agent Trees", arXiv:2609.01035 (2026); ours adds the certificate event, whose failure is charged once. The
expected form in `Veil.Continuation` goes back to risk-to-go dynamic programming (Y.-L. Chow and M. Pavone,
arXiv:1503.07461) and chance-constrained planning (P. Santana, S. Thiébaux and B. Williams, AAAI 2016). The gate
theorem is the finite case of the range problem of supervisory control (P. J. Ramadge and W. M. Wonham, SIAM J.
Control Optim. 25 (1987); F. Lin and W. M. Wonham, Inform. Sci. 44 (1988)), when the gate sees the history so
far; a gate that sees only the current visit is a supervisor held to one control pattern, for which that problem's
test is necessary and not sufficient (`Veil.History`, after a reduction and an example in an assessment of the
ChatGPT draft by Undermind, December 2026). The bypass bound is the Neyman–Pearson lemma at one observation plus a
constant. The role lottery is the ignorant observer's criterion
(T. Gajdos and F. Kandil, Soc. Choice Welf. 31 (2008), Theorem 5), maxmin expected utility over an ε-contaminated set
(K. G. Nishimura and H. Ozaki, Econ. Theory 27 (2006)). The deliberate term c·Top_m is a budgeted-uncertainty
constraint (D. Bertsimas and M. Sim, Oper. Res. 52 (2004)). The floors in `Veil.Authorization` and `Veil.Judges` are the common-cause failure of the
beta-factor model of reliability (M. Rausand, Risk Assessment, Wiley, 2011, ch. 15), and `Veil.Findings`' charges
are the online Bonferroni rule (J. Tian and A. Ramdas, Stat. Methods Med. Res. 30 (2021)). `Veil.Removal`'s race bound is
one minus the safety of AI control in an infinite game, the chance that an attack is audited before one is executed
(R. Schaeffer, A. Khandelwal and T. Tracy, arXiv:2602.04930, Eq. (1)), here with the audit replaced by a finding at
trial. The linear-programming form of Top_m is
Lemma 1 of W. Ogryczak and A. Tamir, "Minimizing the sum of the k largest functions in linear time", Information
Processing Letters 85 (2003) 117–122. The Lean here is our own.

## The archive

Until 4 December 2026 this repository was named `staked`. Everything it held then, the Lean formalization cited by
*Staked Responsibility* I–III (63 modules in four libraries), is kept byte for byte in
[`archive/staked_2026-12-04/`](archive/staked_2026-12-04/), and the tag `staked-release-2026-12-04` marks the commit
at which it stood (`bab05fa`). That package has its own README, `SHA256SUMS` and `scripts/verify.sh`, and its own
DOI, 10.5281/zenodo.24769068. To verify it, check out the tag, or copy the folder and run its script from there.

## License

Apache License 2.0 (see `LICENSE` and `NOTICE`).
