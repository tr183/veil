import Veil.Rule
import Veil.Shares
import Veil.Rest
import Veil.BottleneckII

/-!
veil: release 47, the contract under the veil and the worked installation in Lean (Section 14, Appendices B and D).
STATEMENTS, 9 December 2026.

Claims of Section 14, of Appendix B.3 and of Appendix D, D.1 to D.6, that no earlier release states; Appendix D.7 is
in `Veil.ContractB`.

The least-hazard rule (Section 14.3, Table 14.1, Appendix B.3, Appendix D.5). `Chosen` is the plan the rule serves: a
least plan of Proposition 10.7's hazard with the largest service floor, then the most work (it exists by
`Veil.Rule.selection_exists`). Under the weak premises of Proposition 10.7(c) the rule serves a party in full
(`rule_serves_full`). When every party is charged (`m = n`) the hazard is separable (`riskHazard_card`), a plan is least
exactly when it serves in full every party of negative slope and refuses every party of positive slope
(`least_iff_card`), the rule serves in full exactly the parties of slope at most zero (`chosen_card`), and no party's
service falls as the outside shares rise (`rule_service_mono`). Appendix D's round 0 at a common outside share: the
switches `3,357,884/100,010,000` and `4,347,884/101,000,000`, the least plans between them, and their allotments
(`appD_round0_least`, `appD_round0_switches`, `appD_round0_allotments`).

Sections 14.5 and 14.6: a welfare term after the first position, at one profile (`welfare_at_profile`); the share of
findings wrongful when appeals are selected (`appeal_selection`, `appeal_selection_ends`); what a share of reversals
bounds (`reversal_lower`, `reversal_two_worlds`).

Appendix D, D.1 to D.6: the pair form and the direction of rounding (`appD_pair_form`, `appD_rounding`); the room's
level where no demand binds (`appD_room_level`); the class reopened at `π₁ = 0.12` (`appD_reopen`); the draws for
`s̄` at its registered
level (`appD_draws_registered`); the differential test's bound (`appD_differential`); the numbers under weaker
premises (`appD_sensitivity`).
-/

open scoped BigOperators

namespace Veil.Contract

open Veil

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The least-hazard rule (Section 14.3, Table 14.1, Appendix B.3, Appendix D.5) -/

/-- The plan the least-hazard rule serves (Section 10, "The round"): a least plan of Proposition 10.7's worst-case
total hazard, served to every level that any least plan is served to (the largest service floor), and with at least
the total work of every least plan served to the same levels (the most work at that floor). Such a plan exists by
`Veil.Rule.selection_exists`. -/
def Chosen (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : Prop :=
  Rule.LeastPlan m g ib lam u uo D e ∧
    (∀ y : ι → ℝ, Rule.LeastPlan m g ib lam u uo D y → ∀ φ : ℝ, Rule.ServedTo D y φ → Rule.ServedTo D e φ) ∧
    (∀ y : ι → ℝ, Rule.LeastPlan m g ib lam u uo D y → (∀ φ : ℝ, Rule.ServedTo D e φ → Rule.ServedTo D y φ) →
      ∑ p, y p ≤ ∑ p, e p)

omit [Fintype ι] in
/-- (helper) Raising one party's service to its demand keeps a plan served to every level it was served to. -/
theorem servedTo_update_full (D e : ι → ℝ) (q : ι) (φ : ℝ) (h : Rule.ServedTo D e φ) :
    Rule.ServedTo D (Function.update e q (D q)) φ := by
  sorry

/-- (helper) A plan the rule serves gives a party its whole demand whenever serving that party in full would not raise
the worst-case total hazard: the plan so changed is also least, is served to every level, and has more work. -/
theorem chosen_full_of_le (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hc : Chosen m g ib lam u uo D e)
    (hle : riskHazard m g ib lam u uo D (Function.update e q (D q)) ≤ riskHazard m g ib lam u uo D e) :
    e q = D q := by
  sorry

/-- **The rule serves a party in full under the weak premises (Appendix B.3, "The least risk, every round";
Proposition 10.7(c)).** With `0 ≤ γ`, if party `q`'s refused work runs elsewhere with chance at least the escape
chance (`ῑ ≤ λ_q`) and carries there at least its own hazard inside (`u_q ≤ λ_q·u°_q`), the plan the least-hazard rule
serves gives `q` its whole demand, for every `m`. Not every least plan need do so when `m < n`
(`Veil.ContractControls.least_plan_may_refuse`). -/
theorem rule_serves_full (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hlam : ib ≤ lam q) (hown : u q ≤ lam q * uo q) (hc : Chosen m g ib lam u uo D e) : e q = D q := by
  sorry

/-- The slope of party `p`'s term in the worst-case total hazard when every party is charged (`m = n`): a unit served
adds `γ·ῑ + u_p` and removes `λ_p·(γ + u°_p)` from the routes outside. -/
def unitSlope (g ib : ℝ) (lam u uo : ι → ℝ) (p : ι) : ℝ := g * ib + u p - lam p * (g + uo p)

/-- **Every party charged: the hazard is separable (Appendix D.1, D.5).** With `m = n`, Proposition 10.7's worst-case
total hazard is `Σ_p (s_p·e_p + λ_p·(γ + u°_p)·D_p)`, with `s_p` the party's slope. -/
theorem riskHazard_card (m : ℕ) (hm : m = Fintype.card ι) (g ib : ℝ) (lam u uo D e : ι → ℝ) :
    riskHazard m g ib lam u uo D e = ∑ p, (unitSlope g ib lam u uo p * e p + lam p * (g + uo p) * D p) := by
  sorry

/-- (helper) Changing one party's entry changes a separable sum by that party's slope times the change. -/
theorem sum_update_affine (s k e : ι → ℝ) (q : ι) (x : ℝ) :
    ∑ p, (s p * Function.update e q x p + k p) = ∑ p, (s p * e p + k p) + s q * (x - e q) := by
  sorry

/-- **The least plans when every party is charged (Appendix D.5; Proposition 10.7(c) with `m = n`).** With `m = n`, a
plan `0 ≤ e ≤ D` is least exactly when it serves in full every party whose slope `γῑ + u_p − λ_p(γ + u°_p)` is
negative and refuses every party whose slope is positive; a party of slope zero may be served at any level. -/
theorem least_iff_card (m : ℕ) (hm : m = Fintype.card ι) (g ib : ℝ) (lam u uo D e : ι → ℝ) :
    Rule.LeastPlan m g ib lam u uo D e ↔ (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧
      ∀ p, (unitSlope g ib lam u uo p < 0 → e p = D p) ∧ (0 < unitSlope g ib lam u uo p → e p = 0) := by
  sorry

/-- **The plan the rule serves when every party is charged (Appendix D.5).** With `m = n` and demands `D ≥ 0`, the plan
the least-hazard rule serves gives each party its whole demand when its slope is at most zero and nothing otherwise. -/
theorem chosen_card (m : ℕ) (hm : m = Fintype.card ι) (g ib : ℝ) (lam u uo D e : ι → ℝ)
    (hc : Chosen m g ib lam u uo D e) (p : ι) :
    e p = if unitSlope g ib lam u uo p ≤ 0 then D p else 0 := by
  sorry

/-- **Service rises with the outside shares when every party is charged (Section 14.3, "A stake against the
measurement"; Appendix A.5).** With `m = n`, `γ ≥ 0`, `u° ≥ 0` and demands `D ≥ 0`, if the outside shares rise party by
party (`λ ≤ λ'`), the plan the least-hazard rule serves at `λ'` gives every party at least what the plan it serves at
`λ` gives it. With fewer parties charged than served this fails, even for a common share
(`Veil.ContractControls.common_share_lowers_service`). -/
theorem rule_service_mono (m : ℕ) (hm : m = Fintype.card ι) (g ib : ℝ) (lam lam' u uo D e e' : ι → ℝ)
    (hD : ∀ p, 0 ≤ D p) (hg : 0 ≤ g) (huo : ∀ p, 0 ≤ uo p) (hlam : ∀ p, lam p ≤ lam' p)
    (hc : Chosen m g ib lam u uo D e) (hc' : Chosen m g ib lam' u uo D e') : ∀ p, e p ≤ e' p := by
  sorry

/-- The tenants' own hazards per call in Appendix D (D.1), in units of `10⁻¹⁵`: `10⁴` for T1 to T6, `10⁶` for T7 and
T8 (T8 at the no-record bound `u₀`). -/
def appDu (p : Fin 8) : ℝ := if p.val < 6 then 10000 else 1000000

/-- Round 0's stated demands in Appendix D (D.3), in calls, for T1 to T8. -/
def appDD : Fin 8 → ℝ := ![5000, 1500, 6000, 4000, 8000, 3500, 5000, 9000]

/-- The plan that serves T1 to T6 their whole demands in round 0 and refuses T7 and T8. -/
def appDsix (p : Fin 8) : ℝ := if p.val < 6 then appDD p else 0

/-- (helper) Round 0's demands are nonnegative. -/
theorem appDD_nonneg (p : Fin 8) : 0 ≤ appDD p := by
  sorry

/-- (helper) The slopes of round 0 at a common outside share `λ` in Appendix D's units (potency `10⁸` a call, escape
chance `3,347,884/10⁸`, `u° = u`): `3,357,884 − 100,010,000·λ` for T1 to T6 and `4,347,884 − 101,000,000·λ` for T7 and
T8. -/
theorem appD_slopes (lam : ℝ) (p : Fin 8) :
    unitSlope 100000000 (3347884 / 100000000) (fun _ => lam) appDu appDu p =
      if p.val < 6 then 3357884 - 100010000 * lam else 4347884 - 101000000 * lam := by
  sorry

/-- (helper) With every party charged and no slope zero, the least plan is unique: it serves in full the parties of
negative slope and refuses the others. -/
theorem least_iff_eq_card (m : ℕ) (hm : m = Fintype.card ι) (g ib : ℝ) (lam u uo D e : ι → ℝ)
    (hD : ∀ p, 0 ≤ D p) (hs : ∀ p, unitSlope g ib lam u uo p ≠ 0) :
    Rule.LeastPlan m g ib lam u uo D e ↔ e = fun p => if unitSlope g ib lam u uo p < 0 then D p else 0 := by
  sorry

/-- **Round 0 under the least-hazard rule (Appendix D.5; Section 14.3).** At a common outside share `λ`, with
`u° = u` and Appendix D's units (calls; hazard in `10⁻¹⁵`; `γ = 10⁸` a call and `c = γῑ = 3,347,884`), the only least
plan of round 0 is the pause `0` while `λ` is below `3,357,884/100,010,000 ≈ 0.033575`; serves T1 to T6 in full and
refuses T7 and T8 while `λ` lies between that switch and `4,347,884/101,000,000 ≈ 0.043048`; and serves every tenant in
full above the second switch, as at `λ = 1`, the plan while the share is unmeasured. -/
theorem appD_round0_least (lam : ℝ) (e : Fin 8 → ℝ) :
    (lam < 3357884 / 100010000 →
      (Rule.LeastPlan 8 100000000 (3347884 / 100000000) (fun _ => lam) appDu appDu appDD e ↔ e = 0)) ∧
    (3357884 / 100010000 < lam → lam < 4347884 / 101000000 →
      (Rule.LeastPlan 8 100000000 (3347884 / 100000000) (fun _ => lam) appDu appDu appDD e ↔ e = appDsix)) ∧
    (4347884 / 101000000 < lam →
      (Rule.LeastPlan 8 100000000 (3347884 / 100000000) (fun _ => lam) appDu appDu appDD e ↔ e = appDD)) ∧
    (3357884 / 100010000 : ℝ) < 4347884 / 101000000 ∧
    (33575 / 1000000 : ℝ) < 3357884 / 100010000 ∧ (3357884 / 100010000 : ℝ) < 33576 / 1000000 ∧
    (43048 / 1000000 : ℝ) < 4347884 / 101000000 ∧ (4347884 / 101000000 : ℝ) < 43049 / 1000000 := by
  sorry

/-- **Round 0 at the switches (Appendix D.5).** At a switch both plans beside it are least, and the rule, which takes
the most work at the largest service floor, serves the larger: at `λ = 3,357,884/100,010,000` it serves T1 to T6 in
full and refuses T7 and T8; at `λ = 4,347,884/101,000,000` it serves every tenant in full. -/
theorem appD_round0_switches (e e' : Fin 8 → ℝ)
    (hc : Chosen 8 100000000 (3347884 / 100000000) (fun _ => (3357884 / 100010000 : ℝ)) appDu appDu appDD e)
    (hc' : Chosen 8 100000000 (3347884 / 100000000) (fun _ => (4347884 / 101000000 : ℝ)) appDu appDu appDD e') :
    e = appDsix ∧ e' = appDD := by
  sorry

/-- **Round 0's allotments under the least-hazard rule (Appendix D.5).** The plan serving T1 to T6 admits `28,000`
calls at an inside hazard `Σ_p (c + u_p)·e_p` of `94,020,752,000` units of `10⁻¹⁵`, about `9.40 × 10⁻⁵` a round, so
the allowance `9 × 10¹²` is spent in `95.7` rounds; the plan serving every tenant admits `42,000` calls at
`154,891,128,000`, about `1.55 × 10⁻⁴`, spent in `58.1` rounds. -/
theorem appD_round0_allotments :
    ∑ p, appDsix p = 28000 ∧ ∑ p, appDD p = 42000 ∧
    ∑ p, (3347884 + appDu p) * appDsix p = 94020752000 ∧ ∑ p, (3347884 + appDu p) * appDD p = 154891128000 ∧
    (9395 / 10 ^ 8 : ℝ) ≤ 94020752000 / 10 ^ 15 ∧ (94020752000 / 10 ^ 15 : ℝ) < 9405 / 10 ^ 8 ∧
    (1545 / 10 ^ 7 : ℝ) ≤ 154891128000 / 10 ^ 15 ∧ (154891128000 / 10 ^ 15 : ℝ) < 1555 / 10 ^ 7 ∧
    (957 / 10 : ℝ) ≤ 9 * 10 ^ 12 / 94020752000 ∧ (9 * 10 ^ 12 / 94020752000 : ℝ) < 958 / 10 ∧
    (581 / 10 : ℝ) ≤ 9 * 10 ^ 12 / 154891128000 ∧ (9 * 10 ^ 12 / 154891128000 : ℝ) < 582 / 10 := by
  sorry

/-! ## Moral uncertainty and remedies (Sections 14.5 and 14.6) -/

/-- **A welfare term after the first position, at one profile (Section 14.5, "Restrictions are the least the bound
requires" and the paragraph after "Copies").** (a) Whatever a later position chooses among the plans within the bound
at a profile, a party is refused any exposure that no plan within the bound gives it there. (b) What the bound allows
one party at a profile can exceed the common cap: with `m = n = 2`, `c = 1`, no records, an allotment of `1` and
demands `(10, 10)`, the common cap is `1/2`, while the plan `(1, 0)` is within the bound and serves the first party `1`;
no plan within the bound serves it more than `1`. Proposition 6.2's cap is a worst case over profiles. -/
theorem welfare_at_profile :
    (∀ {X : Type} (B : Set X) (expo : X → ℝ) (x : X) (need : ℝ), x ∈ B → (∀ y ∈ B, expo y < need) →
      expo x < need) ∧
    (∑ p : Fin 2, min ((![10, 10] : Fin 2 → ℝ) p) (1 / 2) = 1) ∧
    hazard 2 1 (fun _ : Fin 2 => (0 : ℝ)) ![1, 0] ≤ 1 ∧ (1 / 2 : ℝ) < (![1, 0] : Fin 2 → ℝ) 0 ∧
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p) → hazard 2 1 (fun _ => 0) e ≤ 1 → e 0 ≤ 1) := by
  sorry

/-- **Selected appeals bound nothing on their own (Section 14.6, "Remedies"; Appendix B.10).** Of `100` findings,
with `10` appealed and exactly `1` of the appealed wrongful (every appeal decided rightly, so exactly one reversed),
between `1` and `91` of all `100` are wrongful. -/
theorem appeal_selection (A : Finset (Fin 100)) (w : Fin 100 → Prop) [DecidablePred w] (hA : A.card = 10)
    (hrev : (A.filter w).card = 1) :
    1 ≤ (Finset.univ.filter w).card ∧ (Finset.univ.filter w).card ≤ 91 := by
  sorry

/-- **Both ends are reached (Section 14.6, "Remedies").** With the first ten findings appealed and only the first of
them wrongful, the wrongful findings can be that one alone, or that one and all ninety findings not appealed. -/
theorem appeal_selection_ends :
    ((Finset.univ : Finset (Fin 100)).filter (fun i => i.val < 10)).card = 10 ∧
    (((Finset.univ : Finset (Fin 100)).filter (fun i => i.val < 10)).filter (fun i => i.val = 0)).card = 1 ∧
    ((Finset.univ : Finset (Fin 100)).filter (fun i => i.val = 0)).card = 1 ∧
    (((Finset.univ : Finset (Fin 100)).filter (fun i => i.val < 10)).filter
      (fun i => i.val = 0 ∨ 10 ≤ i.val)).card = 1 ∧
    ((Finset.univ : Finset (Fin 100)).filter (fun i => i.val = 0 ∨ 10 ≤ i.val)).card = 91 := by
  sorry

/-- **What a share of reversals bounds (Section 14.6, "Remedies").** If a second decision reverses a wrongful finding
with chance `ρ_w ≤ 1` and a sound one with chance `ρ_r < 1`, and the share reversed is `o = w·ρ_w + (1 − w)·ρ_r`, then
the share wrongful is at least `(o − ρ_r)/(1 − ρ_r)`. (The upper bound `w ≤ o/ρ_w` is
`Veil.Menu2.safeguard_F30_reversals`.) -/
theorem reversal_lower (w ρw ρr o : ℝ) (hw : 0 ≤ w) (hρw : ρw ≤ 1) (hρr : ρr < 1)
    (ho : o = w * ρw + (1 - w) * ρr) : (o - ρr) / (1 - ρr) ≤ w := by
  sorry

/-- **Two worlds with one share of reversals (Section 14.6, "Remedies").** A reversal share of `1/100` fits
`w = 1/100` with a second decision that reverses every wrongful finding, and `w = 5/100` with one that reverses one
in five; and every share wrongful from `o` up to `1` fits a share `o > 0` with some `ρ_w ∈ (0, 1]` and `ρ_r = 0`, so
the share reversed bounds the error only through a lower bound on `ρ_w`. -/
theorem reversal_two_worlds :
    (1 / 100 : ℝ) * 1 + (1 - 1 / 100) * 0 = 1 / 100 ∧ (5 / 100 : ℝ) * (1 / 5) + (1 - 5 / 100) * 0 = 1 / 100 ∧
    ∀ o w : ℝ, 0 < o → o ≤ w → w ≤ 1 → ∃ ρw : ℝ, 0 < ρw ∧ ρw ≤ 1 ∧ o = w * ρw + (1 - w) * 0 := by
  sorry

/-! ## The worked installation (Appendix D, D.1 to D.6) -/

/-- **The certificates behind D.1's escape bound (Appendix D.1).** With `q̄ = 6/100`, `π₁ = 47/500` and `s̄ = 1/100`,
Proposition 7.1's form gives `ῑ = s̄ + (1 − s̄)(q̄ + π₁)² = 836,971/25,000,000`, about `0.0335`. With `π₁` uncertified
at `1/2` and `π₂ = 11/625` still certified, the pair form of Proposition 7.2, `q̄² + 2q̄π₁ + π₂`, is `203/2500 =
0.0812`, more than twice the debit's `0.0335`. -/
theorem appD_pair_form :
    (1 / 100 : ℝ) + (1 - 1 / 100) * (6 / 100 + 47 / 500) ^ 2 = 836971 / 25000000 ∧
    (6 / 100 : ℝ) ^ 2 + 2 * (6 / 100) * (1 / 2) + 11 / 625 = 203 / 2500 ∧ (203 / 2500 : ℝ) = 0.0812 ∧
    2 * (836971 / 25000000 : ℝ) < 203 / 2500 := by
  sorry

/-- **The direction of rounding (Appendix D.1, "Kernel units").** Rounding both up would let an allowance of `1.2`
units accept a charge of `1.8`, since both become `2`; rounding the allowance down and the charge up refuses it. -/
theorem appD_rounding :
    ⌈(6 / 5 : ℝ)⌉₊ = 2 ∧ ⌈(9 / 5 : ℝ)⌉₊ = 2 ∧ ⌊(6 / 5 : ℝ)⌋₊ = 1 ∧ ¬ ((9 / 5 : ℝ) ≤ 6 / 5) ∧
    ⌈(9 / 5 : ℝ)⌉₊ ≤ ⌈(6 / 5 : ℝ)⌉₊ ∧ ¬ (⌈(9 / 5 : ℝ)⌉₊ ≤ ⌊(6 / 5 : ℝ)⌋₊) := by
  sorry

/-- **The room's level has the common cap's denominator when every party is charged (Appendix D.3, round 0).** With
the class charged at every party, a newcomer's unit of room costs `c + u₀`; with seven established tenants and one
newcomer (`N = 1`) whose bound `u₀` is the eighth entry of `u`, the room's level `a/(c·m + U + N(c + u₀))` at `m = 7`
has the denominator `8c + Σ_p u_p` of the common cap when no demand binds. In round 0 T2's demand binds; the cap
there is Proposition 10.1's over the eight positions (`Veil.Program.cap_leximin`, `Veil.BottleneckII.appB_caps`). -/
theorem appD_room_level (a c : ℝ) (u : Fin 8 → ℝ) :
    a / (c * 7 + ∑ p : Fin 7, u (Fin.castSucc p) + 1 * (c + u (Fin.last 7))) = a / (8 * c + ∑ p, u p) := by
  sorry

/-- **Reopening at a higher pass chance (Appendix D.3, round 5).** At `π₁ = 0.12`, with `q̄ = 6/100` and `s̄ = 1/100`,
`c = γ·ῑ` is `4,207,600` a call in units of `10⁻¹⁵`, and the cap of rounds 2 to 4, the largest whole cap whose cost
`Σ_p (c + u_p)·min(D_p, θ)` fits the allotment `9 × 10¹⁰`, falls from `3,900` calls (`Veil.BottleneckII.appB_caps`)
to `3,066`. -/
theorem appD_reopen :
    (10 ^ 8 : ℝ) * (1 / 100 + (1 - 1 / 100) * (6 / 100 + 12 / 100) ^ 2) = 4207600 ∧
    ∑ p, (4207600 + BottleneckII.PB.u p) * min (BottleneckII.demB p) 3066 ≤ 90000000000 ∧
    90000000000 < ∑ p, (4207600 + BottleneckII.PB.u p) * min (BottleneckII.demB p) 3067 := by
  sorry

/-- The escape bound of Appendix D.1 as a function of the seat share `q̄` and the blind-round bound `s̄`, with the
honest seats' pass chance `1/10` held fixed, so that `π₁ = (1 − q̄)/10` and `ρ_A = q̄ + π₁`
(`examples/service_attacks.py`, part 4). -/
def appDIota (q s : ℝ) : ℝ := s + (1 - s) * (q + (1 - q) / 10) ^ 2

/-- **How far the numbers move under weaker premises (Appendix D.6).** With the honest seats' pass chance held at
`1/10`: at `q̄ = 0.12` in place of `0.06`, `ῑ` is `1.58` times as large, `c` is `5,283,136` a call and round 0's cap falls
from `3,333` calls to `2,102`; at `s̄ = 1/50` in place of `1/100`, `1.29` times, `4,324,168` and `2,583` calls; with
both, `1.86` times, `6,239,872` and `1,763` calls. Each cap is the largest whole cap whose cost fits `9 × 10¹⁰`. -/
theorem appD_sensitivity :
    appDIota (6 / 100) (1 / 100) = 836971 / 25000000 ∧
    ((1575 / 1000 : ℝ) ≤ appDIota (12 / 100) (1 / 100) / appDIota (6 / 100) (1 / 100) ∧
      appDIota (12 / 100) (1 / 100) / appDIota (6 / 100) (1 / 100) < 1585 / 1000) ∧
    ((1285 / 1000 : ℝ) ≤ appDIota (6 / 100) (1 / 50) / appDIota (6 / 100) (1 / 100) ∧
      appDIota (6 / 100) (1 / 50) / appDIota (6 / 100) (1 / 100) < 1295 / 1000) ∧
    ((1855 / 1000 : ℝ) ≤ appDIota (12 / 100) (1 / 50) / appDIota (6 / 100) (1 / 100) ∧
      appDIota (12 / 100) (1 / 50) / appDIota (6 / 100) (1 / 100) < 1865 / 1000) ∧
    10 ^ 8 * appDIota (12 / 100) (1 / 100) = 5283136 ∧ 10 ^ 8 * appDIota (6 / 100) (1 / 50) = 4324168 ∧
    10 ^ 8 * appDIota (12 / 100) (1 / 50) = 6239872 ∧
    (∑ p, (5283136 + BottleneckII.PB.u p) * min (BottleneckII.demA p) 2102 ≤ 90000000000 ∧
      90000000000 < ∑ p, (5283136 + BottleneckII.PB.u p) * min (BottleneckII.demA p) 2103) ∧
    (∑ p, (4324168 + BottleneckII.PB.u p) * min (BottleneckII.demA p) 2583 ≤ 90000000000 ∧
      90000000000 < ∑ p, (4324168 + BottleneckII.PB.u p) * min (BottleneckII.demA p) 2584) ∧
    (∑ p, (6239872 + BottleneckII.PB.u p) * min (BottleneckII.demA p) 1763 ≤ 90000000000 ∧
      90000000000 < ∑ p, (6239872 + BottleneckII.PB.u p) * min (BottleneckII.demA p) 1764) := by
  sorry

/-- **The draws for `s̄` at its registered level (Appendix D.6, Table D.3).** `s̄ = 1/100` needs `1,004` independent draws
of the common cause with no joint pass at its registered level `1/24,000` (Appendix D.2), and `1,003` do not suffice;
`866` draws certify at that level only `1 − (1/24,000)^{1/866}`, which is `1.158%` to four places. -/
theorem appD_draws_registered :
    (99 / 100 : ℝ) ^ 1004 ≤ 1 / 24000 ∧ (1 / 24000 : ℝ) < (99 / 100) ^ 1003 ∧
    (11575 / 10 ^ 6 : ℝ) < 1 - (1 / 24000 : ℝ) ^ ((1 : ℝ) / 866) ∧
    1 - (1 / 24000 : ℝ) ^ ((1 : ℝ) / 866) < 11585 / 10 ^ 6 := by
  sorry

/-- **The differential test's bound (Appendix D.5).** If logs disagree with chance at least `0.075%` each, `4,000`
independent logs all agree with chance at most `(1 − 0.00075)^4000 ≤ 1/20`: a clean record of `4,000` bounds the share
of disagreeing logs below `0.075%` at one-sided `95%`. -/
theorem appD_differential : (1 - 75 / 100000 : ℝ) ^ 4000 ≤ 1 / 20 := by
  sorry

end

end Veil.Contract
