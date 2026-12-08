/-
veil: W13, the frontier of what the package checks. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Frontier.lean` repeats every definition and statement word for word. Its helper lemmas are not stated here. This file was made from the proof file by replacing each proof with `sorry`.
This module takes the items the earlier packages left PARTIAL, NOT STATABLE or NOT DONE, where a statement with the
paper's own quantities can be proved, and the governance propositions added on 5 December. Part A: refused work that
runs elsewhere (who runs it, the least plan with work that has nowhere to go, the small party, when refusal is safer)
and the price of the box of inputs, by exact primal and dual certificates for the worst case over all plans. Part B:
the horizon's power-law threshold, the level's costs, the hold's floor, partial coverage and Proposition 10.6's worked
totals, with interval bounds where the numbers need logs or real powers. Part C: Proposition 12.17's worked example,
that five, two and one explicit approvals are needed and not only enough (the settlement test's definitions are copied
from release 13's `Veil.Threats`, to be deduplicated at integration). Part D: Propositions 10.11 (the slack
frontier), 10.14(a) (a schedule of service) and 10.15 (welfare and weights). Part E: Proposition 10.13 (what a floor
costs in hazard: the subgradient bound with the top-`m` correction, the exact benchmark form and the common floor).
Part F: numbers other packages left uncertified (the rebuild tails, the majority panel drawn without replacement, the
box thresholds of a move, delayed review, the hold's own escape bounds), computed exactly where they are long rationals.
What stays outside Lean is named in each docstring: the existence of a normal-cone subgradient for a general convex
function (10.13(a)), the ledger bookkeeping of 10.14(b) (Proposition 5.3, Proposition 12.2 and Theorem 5.1, cited),
and, where a worked number is a choice among exponentially many sets, the choice itself (checked by the scripts).
-/
import Veil.Risk
import Veil.Values
import Veil.Program
import Veil.Effects

open scoped BigOperators

namespace Veil.Frontier

/-! ## Part A. Refused work that runs elsewhere, and the price of the box (Section 10) -/

section PartA

open Veil

/-! ### Helpers: sums over a hundred parties, and the weighted lower bound on Top_m -/

/-- (helper) The six parties `50, …, 55`. -/
def a_six : Finset (Fin 100) :=
  (Finset.univ : Finset (Fin 6)).map ⟨fun i => ⟨50 + i.val, by omega⟩, fun i j h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩

/-! ### The worked round's records -/

/-- Section 10's worked records: ninety parties at `10⁻⁷` and ten at `10⁻⁵`. -/
noncomputable def recW (p : Fin 100) : ℝ := if p.val < 90 then 1 / 10 ^ 7 else 1 / 10 ^ 5

/-! ### Item 1: work with nowhere unchecked to go against substitutable work (`examples/displace.py` §10) -/

/-- The fifty parties `0, …, 49` have work no outside model can do (`λ = 0`); the fifty `50, …, 99` have work an
outside model could do (`λ = 1`). -/
noncomputable def lamSplit (p : Fin 100) : ℝ := if p.val < 50 then 0 else 1

/-- The plan that serves the substitutable fifty in full and refuses the other fifty. -/
noncomputable def serveSubst (p : Fin 100) : ℝ := if p.val < 50 then 0 else 1

/-- **Section 10, who runs refused work: the exact least plan (`examples/displace.py` §10).** In the worked round
(`m = 6`, `γ = 1/1000`, records `recW`, unit demands) with escape chance `ib ∈ [0, 1]`, fifty parties whose refused
work runs nowhere (`λ = 0`) and fifty whose refused work runs outside (`λ = 1`), and outside own hazard
`u° = u + γ` (`f_out = 1`), every plan `0 ≤ e ≤ 1` has worst-case total hazard at least
`6γ·ib + 40·10⁻⁷ + 10·10⁻⁵` plus the slack `Σ_{p<50} u_p e_p + Σ_{p≥50} γ(1 − e_p)`; the plan serving the substitutable
fifty in full and none of the others attains it; and it is the only plan that does. -/
theorem nowhere_vs_substitutable (ib : ℝ) (hib0 : 0 ≤ ib) (hib1 : ib ≤ 1) :
    (∀ e : Fin 100 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      6 * (1 / 1000) * ib + (40 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) +
          ∑ p, (if p.val < 50 then recW p * e p else 1 / 1000 * (1 - e p)) ≤
        riskHazard 6 (1 / 1000) ib lamSplit recW (fun p => recW p + 1 / 1000) (fun _ => 1) e) ∧
    riskHazard 6 (1 / 1000) ib lamSplit recW (fun p => recW p + 1 / 1000) (fun _ => 1) serveSubst =
      6 * (1 / 1000) * ib + (40 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) ∧
    (∀ e : Fin 100 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      riskHazard 6 (1 / 1000) ib lamSplit recW (fun p => recW p + 1 / 1000) (fun _ => 1) e ≤
        6 * (1 / 1000) * ib + (40 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) → e = serveSubst) := by
  sorry

/-- **Section 10, the worked numbers of the exact least plan (`examples/displace.py` §10).** At `ib = ῑ` with `k = 2`
(`ῑ = 1/100 + (99/100)·(77/500)²`), the least worst case `6γῑ + 40·10⁻⁷ + 10·10⁻⁵` is `3.05 × 10⁻⁴` (within
`5 × 10⁻⁷`; exactly `3.0487…×10⁻⁴`), serving all costs `3.10 × 10⁻⁴` (within `5 × 10⁻⁷`) and refusing all `0.056`
(within `5 × 10⁻⁴`; exactly `0.0561…`). -/
theorem worked_nowhere_values (ib : ℝ) (hib : ib = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) :
    |6 * (1 / 1000) * ib + (40 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) - 305 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |riskHazard 6 (1 / 1000) ib lamSplit recW (fun p => recW p + 1 / 1000) (fun _ => 1) (fun _ => 1) -
          310 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |riskHazard 6 (1 / 1000) ib lamSplit recW (fun p => recW p + 1 / 1000) (fun _ => 1) (fun _ => 0) -
          56 / 1000| ≤ 5 / 10 ^ 4 := by
  sorry

/-! ### Item 2: who runs refused work, and on what (`examples/displace.py` §9) -/

/-- **Section 10, the worst case with the displacement chance split in two (`examples/displace.py`).** The adversary's
unit `p` does harm `g·(ib·e p + lamA p·(D p − e p))`, where `lamA p` is the chance that refused work of an adversarial
party runs elsewhere unchecked (a capability); every party adds its own `u p·e p + lamH p·uo p·(D p − e p)`, where
`lamH p` is the same chance for an honest party (a behavior). -/
noncomputable def splitHazard {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lamA lamH u uo D e : ι → ℝ) :
    ℝ :=
  topSum m (fun p => g * (ib * e p + lamA p * (D p - e p))) + ∑ p, (u p * e p + lamH p * uo p * (D p - e p))

/-- **Proposition 10.7's hazard is the split hazard with one chance.** `riskHazard` is `splitHazard` with
`lamA = lamH = lam`. -/
theorem riskHazard_eq_split {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) :
    riskHazard m g ib lam u uo D e = splitHazard m g ib lam lam u uo D e := by
  sorry

/-- **Section 10, refused honest work run on a lineage that may be misaligned (`examples/displace.py` §9).** With unit
demands, custody (`lamA = 0`), a common honest chance `L`, outside own hazard `u° = u + g·f` (`f = f_out`, the chance
that the outside lineage is the adversary's) and `m ≤ n`, refusing all has the smaller worst case than serving all
exactly when `L·(U + n·g·f) < m·g·ib + U`, `U = Σ u`; when `U + n·g·f > 0` that is `L < (m·g·ib + U)/(U + n·g·f)`. -/
theorem refuse_honest_switch {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib f L : ℝ) (u : ι → ℝ)
    (hm : m ≤ Fintype.card ι) (hden : 0 < ∑ p, u p + Fintype.card ι * g * f) :
    splitHazard m g ib (fun _ => 0) (fun _ => L) u (fun p => u p + g * f) (fun _ => 1) (fun _ => 0) <
        splitHazard m g ib (fun _ => 0) (fun _ => L) u (fun p => u p + g * f) (fun _ => 1) (fun _ => 1) ↔
      L < (m * g * ib + ∑ p, u p) / (∑ p, u p + Fintype.card ι * g * f) := by
  sorry

/-- **Section 10, the worked switches for honest displacement (`examples/displace.py` §9).** In the worked round
(`m = 6`, `n = 100`, `γ = 1/1000`, `U = 90·10⁻⁷ + 10·10⁻⁵`, `f_out = 1`), the switch
`(mγῑ + U)/(U + nγ)` is `0.003095…` at `k = 2` and `0.001905…` at `k = 3`: within `5 × 10⁻⁷` of `0.003095` and
`0.001905`, hence within `5 × 10⁻⁵` of the printed `0.0031` and `0.0019`. -/
theorem worked_honest_switch (i2 i3 U : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hi3 : i3 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3) (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) :
    |(6 * (1 / 1000) * i2 + U) / (U + 100 * (1 / 1000) * 1) - 3095 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |(6 * (1 / 1000) * i3 + U) / (U + 100 * (1 / 1000) * 1) - 1905 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |(6 * (1 / 1000) * i2 + U) / (U + 100 * (1 / 1000) * 1) - 31 / 10 ^ 4| ≤ 5 / 10 ^ 5 ∧
      |(6 * (1 / 1000) * i3 + U) / (U + 100 * (1 / 1000) * 1) - 19 / 10 ^ 4| ≤ 5 / 10 ^ 5 := by
  sorry

set_option exponentiation.threshold 3000 in
/-- **Section 10, the count that certifies the honest switch (`examples/displace.py` §9).** For the `k = 2` switch
`p = (mγῑ + U)/(U + nγ)` of `worked_honest_switch`, `2,807` resolved refusals with none run elsewhere certify
`λ_H < p` at `δ_s = 1/6000` and `2,806` do not: `(1 − p)^2807 ≤ 1/6000 < (1 − p)^2806`. -/
theorem worked_honest_count (i2 U p : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (hp : p = (6 * (1 / 1000) * i2 + U) / (U + 100 * (1 / 1000) * 1)) :
    (1 - p) ^ 2807 ≤ 1 / 6000 ∧ 1 / 6000 < (1 - p) ^ 2806 := by
  sorry

/-! ### Item 3: a small party is cheaper refused (`examples/displace.py` §2) -/

/-- **Section 10, a party the worst case does not count (`examples/displace.py` §2).** Unit potency `g ≥ 0`, a common
chance `L ∈ [0, 1]` that refused work runs elsewhere, outside own hazard equal to the inside one (`u° = u`), demands
`D ≤ 1` with `m` parties of a set `A` at demand `1`, and a party `q ∉ A` small enough that its refused work does
no more adversarial harm than a served unit (`L·D q ≤ ib`, `0 ≤ ib`). Then refusing `q` and serving every other party
in full changes the worst-case total hazard by exactly `−(1 − L)·u q·D q`: the `m` largest adversarial terms are
those of `A` in both plans, and only `q`'s own term moves. So refusing it never raises the worst case, and lowers it
when `L < 1`, `u q > 0` and `D q > 0`. -/
theorem small_party_refused {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib L : ℝ) (u D : ι → ℝ) (q : ι)
    (A : Finset ι) (hA : A.card = m) (hqA : q ∉ A) (hAD : ∀ p ∈ A, D p = 1)
    (hD1 : ∀ p, D p ≤ 1) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hq : L * D q ≤ ib) :
    riskHazard m g ib (fun _ => L) u u D (Function.update D q 0) =
      riskHazard m g ib (fun _ => L) u u D D - (1 - L) * u q * D q := by
  sorry

/-- The worked small-party round's records: `10⁻⁷` for parties `0, …, 88` and `10⁻⁵` for `89, …, 99`. -/
noncomputable def recSmall (p : Fin 100) : ℝ := if p.val < 89 then 1 / 10 ^ 7 else 1 / 10 ^ 5

/-- The worked small-party round's demands: `1` for parties `0, …, 98` and `1/100` for party `99`. -/
noncomputable def demSmall (p : Fin 100) : ℝ := if p.val < 99 then 1 else 1 / 100

/-- The plan that serves every party of `demSmall` in full but party `99`, which it refuses. -/
noncomputable def demRef (p : Fin 100) : ℝ := if p.val < 99 then 1 else 0

/-- The worst-case total hazard of a plan `e` in the worked small-party round (`m = 6`, `γ = 1/1000`, common
chance `L`, `u° = u = recSmall`, demands `demSmall`). -/
noncomputable def smallHazard (ib L : ℝ) (e : Fin 100 → ℝ) : ℝ :=
  riskHazard 6 (1 / 1000) ib (fun _ => L) recSmall recSmall demSmall e

/-- **Section 10, the worked small party (`examples/displace.py` §2).** Ninety-nine parties of demand `1` and one,
party `99`, of demand `1/100` (`demSmall`); records `recSmall`; `m = 6`, `γ = 1/1000`, `u° = u`, the escape chance
`ib ≥ 1/100` (the blind-round floor; the worked `ῑ = 0.0335` included). For every common `λ ≤ 1`, refusing the
small party (plan `demRef`) changes the worst case by `−(1 − λ)·10⁻⁷ ≤ 0`, and strictly lowers it when `λ < 1`: "a party with a
hundredth of the others' demand is cheaper refused at every `λ`" (at `λ = 1` the change is `0`). -/
theorem worked_small_party (ib L : ℝ) (hib : 1 / 100 ≤ ib) (hL1 : L ≤ 1) :
    smallHazard ib L demRef = smallHazard ib L demSmall - (1 - L) * (1 / 10 ^ 7) ∧
      (L < 1 → 0 < smallHazard ib L demSmall - smallHazard ib L demRef) := by
  sorry

/-! ### Item 4: minimax is not dominance (`examples/displace.py` §3) -/

/-- **Section 10, "refusal is safer" needs a lower bound on the escape chance (`examples/displace.py` §3).** With
unit demands, every honest refusal run elsewhere (`λ_H = 1`, `u° = u`), a common adversarial chance `a`, potency
`g > 0` and `0 < m ≤ n`, refusing all has a worst case no larger than serving all in every world whose escape chance
lies in `[ιlo, ιhi]` (`ιlo ≤ ιhi`) exactly when `a ≤ ιlo`: the lower end of the escape chance, not its certified
upper end, decides. With the blind-round floor `s` as the only lower bound, that is `λ_A ≤ s`. -/
theorem refusal_safer_iff {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g a ιlo ιhi : ℝ) (u : ι → ℝ)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hg : 0 < g) (hlh : ιlo ≤ ιhi) :
    (∀ ib, ιlo ≤ ib → ib ≤ ιhi →
      splitHazard m g ib (fun _ => a) (fun _ => 1) u u (fun _ => 1) (fun _ => 0) ≤
        splitHazard m g ib (fun _ => a) (fun _ => 1) u u (fun _ => 1) (fun _ => 1)) ↔ a ≤ ιlo := by
  sorry

/-! ### Item 5: the price of the box (`examples/box.py` part D) -/

/-- The worked round's worst-case total hazard (`m = 6`, `γ = 1/1000`, records `recW`, `u° = u`, unit demands) in
the world with escape chance `ib` and a common outside share `lam`, for the plan `e`. -/
noncomputable def boxHazard (ib lam : ℝ) (e : Fin 100 → ℝ) : ℝ :=
  riskHazard 6 (1 / 1000) ib (fun _ => lam) recW recW (fun _ => 1) e

/-- **Section 10, the box's price: the dual side (`examples/box.py` part D).** For two worlds `(ib₁, lam₁)` and
`(ib₂, lam₂)` of the worked round, a weight `α ∈ [0, 1]` on the first, and weights `a_j` on each good record and
`b_j` on each poor record in world `j` (each in `[0, 1]`, `90·a_j + 10·b_j = 6`) such that the combined hazard of one
good-record party is the constant `Kg` and of one poor-record party the constant `Kb` whatever it is served, every
plan has worst case over the two worlds at least `90·Kg + 10·Kb`. (Weak duality: Top_m is at least every weighted sum
with weights in `[0, 1]` adding up to `m`.) -/
theorem box_dual_bound (i1 l1 i2 l2 α a1 b1 a2 b2 Kg Kb : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 1) (hb1 : 0 ≤ b1 ∧ b1 ≤ 1) (ha2 : 0 ≤ a2 ∧ a2 ≤ 1) (hb2 : 0 ≤ b2 ∧ b2 ≤ 1)
    (hw1 : 90 * a1 + 10 * b1 = 6) (hw2 : 90 * a2 + 10 * b2 = 6)
    (hKg : ∀ t : ℝ, α * (a1 * (1 / 1000 * (i1 * t + l1 * (1 - t))) + (1 / 10 ^ 7 * t + l1 * (1 / 10 ^ 7) * (1 - t))) +
      (1 - α) * (a2 * (1 / 1000 * (i2 * t + l2 * (1 - t))) + (1 / 10 ^ 7 * t + l2 * (1 / 10 ^ 7) * (1 - t))) = Kg)
    (hKb : ∀ t : ℝ, α * (b1 * (1 / 1000 * (i1 * t + l1 * (1 - t))) + (1 / 10 ^ 5 * t + l1 * (1 / 10 ^ 5) * (1 - t))) +
      (1 - α) * (b2 * (1 / 1000 * (i2 * t + l2 * (1 - t))) + (1 / 10 ^ 5 * t + l2 * (1 / 10 ^ 5) * (1 - t))) = Kb)
    (e : Fin 100 → ℝ) :
    90 * Kg + 10 * Kb ≤ max (boxHazard i1 l1 e) (boxHazard i2 l2 e) := by
  sorry

/-- **Section 10, the price of the box in the worked round, row 1 of `examples/box.py` part D (checks weak, outside covered to 2% | checks sound, outside open).**
The worlds are `(ῑ, (2 / 100))` with `ῑ = 1/100 + (99/100)·(77/500)²` (checks at their certified upper end, `k = 2`) and
`(0.0199, 1)` (two honest authorizers that each miss one in ten). Over every plan the worst case over the two worlds
is at least `z = 23313856117/75853663000000` (`3.0735e-04`), and the plan serving every party the share
`x = 74835250/75853663` (`0.9866`) attains it, so `z` is the least worst case over the two worlds.
The box's corner `(ῑ, 1)` has least plan "serve all" (`examples/box.py`), whose worst case over the two
worlds is `W = 6γῑ + U = 3.09873e-04`; the price of the box, `(W − z)/z`, is `0.008199` (0.82\%). -/
theorem worked_box_price_1 :
    (∀ e : Fin 100 → ℝ, (23313856117 / 75853663000000 : ℝ) ≤ max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (2 / 100) e) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) 1 e)) ∧
      (0 ≤ (74835250 / 75853663 : ℝ) ∧ (74835250 / 75853663 : ℝ) ≤ 1) ∧
      max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (2 / 100) (fun _ => (74835250 / 75853663 : ℝ))) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) 1 (fun _ => (74835250 / 75853663 : ℝ))) = (23313856117 / 75853663000000 : ℝ) ∧
      max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (2 / 100) (fun _ => 1)) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) 1 (fun _ => 1)) = (3873413 / 12500000000 : ℝ) ∧
      |((3873413 / 12500000000 : ℝ) - (23313856117 / 75853663000000 : ℝ)) / (23313856117 / 75853663000000 : ℝ) - (41 / 5000 : ℝ)| ≤ (1 / 20000 : ℝ) := by
  sorry

/-- **Section 10, the price of the box in the worked round, row 2 of `examples/box.py` part D (checks weak, outside covered to 2% | checks sound, outside at 8%).**
The worlds are `(ῑ, (2 / 100))` with `ῑ = 1/100 + (99/100)·(77/500)²` (checks at their certified upper end, `k = 2`) and
`(0.0199, (8 / 100))` (two honest authorizers that each miss one in ten). Over every plan the worst case over the two worlds
is at least `z = 6434127089/23334012500000` (`2.7574e-04`), and the plan serving every party the share
`x = 1527250/1866721` (`0.8181`) attains it, so `z` is the least worst case over the two worlds.
The box's corner `(ῑ, (8 / 100))` has least plan "serve all" (`examples/box.py`), whose worst case over the two
worlds is `W = 6γῑ + U = 3.09873e-04`; the price of the box, `(W − z)/z`, is `0.1238` (12.4\%). -/
theorem worked_box_price_2 :
    (∀ e : Fin 100 → ℝ, (6434127089 / 23334012500000 : ℝ) ≤ max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (2 / 100) e) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (8 / 100) e)) ∧
      (0 ≤ (1527250 / 1866721 : ℝ) ∧ (1527250 / 1866721 : ℝ) ≤ 1) ∧
      max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (2 / 100) (fun _ => (1527250 / 1866721 : ℝ))) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (8 / 100) (fun _ => (1527250 / 1866721 : ℝ))) = (6434127089 / 23334012500000 : ℝ) ∧
      max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (2 / 100) (fun _ => 1)) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (8 / 100) (fun _ => 1)) = (3873413 / 12500000000 : ℝ) ∧
      |((3873413 / 12500000000 : ℝ) - (6434127089 / 23334012500000 : ℝ)) / (6434127089 / 23334012500000 : ℝ) - (31 / 250 : ℝ)| ≤ (1 / 2000 : ℝ) := by
  sorry

/-- **Section 10, the price of the box in the worked round, row 3 of `examples/box.py` part D (checks weak, outside covered to 4% | checks sound, outside at 6%).**
The worlds are `(ῑ, (4 / 100))` with `ῑ = 1/100 + (99/100)·(77/500)²` (checks at their certified upper end, `k = 2`) and
`(0.0199, (6 / 100))` (two honest authorizers that each miss one in ten). Over every plan the worst case over the two worlds
is at least `z = 36105650051/127283150000000` (`2.8366e-04`), and the plan serving every party the share
`x = 1527250/2545663` (`0.5999`) attains it, so `z` is the least worst case over the two worlds.
The box's corner `(ῑ, (6 / 100))` has least plan "serve all" (`examples/box.py`), whose worst case over the two
worlds is `W = 6γῑ + U = 3.09873e-04`; the price of the box, `(W − z)/z`, is `0.09239` (9.24\%). -/
theorem worked_box_price_3 :
    (∀ e : Fin 100 → ℝ, (36105650051 / 127283150000000 : ℝ) ≤ max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (4 / 100) e) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (6 / 100) e)) ∧
      (0 ≤ (1527250 / 2545663 : ℝ) ∧ (1527250 / 2545663 : ℝ) ≤ 1) ∧
      max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (4 / 100) (fun _ => (1527250 / 2545663 : ℝ))) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (6 / 100) (fun _ => (1527250 / 2545663 : ℝ))) = (36105650051 / 127283150000000 : ℝ) ∧
      max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (4 / 100) (fun _ => 1)) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (6 / 100) (fun _ => 1)) = (3873413 / 12500000000 : ℝ) ∧
      |((3873413 / 12500000000 : ℝ) - (36105650051 / 127283150000000 : ℝ)) / (36105650051 / 127283150000000 : ℝ) - (231 / 2500 : ℝ)| ≤ (1 / 20000 : ℝ) := by
  sorry

/-- **Section 10, the price of the box in the worked round, row 4 of `examples/box.py` part D (checks weak, outside closed | checks sound, outside at 10%).**
The worlds are `(ῑ, 0)` with `ῑ = 1/100 + (99/100)·(77/500)²` (checks at their certified upper end, `k = 2`) and
`(0.0199, (1 / 10))` (two honest authorizers that each miss one in ten). Over every plan the worst case over the two worlds
is at least `z = 23662680017/86546630000000` (`2.7341e-04`), and the plan serving every party the share
`x = 7636250/8654663` (`0.8823`) attains it, so `z` is the least worst case over the two worlds.
The box's corner `(ῑ, (1 / 10))` has least plan "serve all" (`examples/box.py`), whose worst case over the two
worlds is `W = 6γῑ + U = 3.09873e-04`; the price of the box, `(W − z)/z`, is `0.1334` (13.3\%). -/
theorem worked_box_price_4 :
    (∀ e : Fin 100 → ℝ, (23662680017 / 86546630000000 : ℝ) ≤ max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) 0 e) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (1 / 10) e)) ∧
      (0 ≤ (7636250 / 8654663 : ℝ) ∧ (7636250 / 8654663 : ℝ) ≤ 1) ∧
      max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) 0 (fun _ => (7636250 / 8654663 : ℝ))) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (1 / 10) (fun _ => (7636250 / 8654663 : ℝ))) = (23662680017 / 86546630000000 : ℝ) ∧
      max (boxHazard (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) 0 (fun _ => 1)) (boxHazard (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (1 / 10) (fun _ => 1)) = (3873413 / 12500000000 : ℝ) ∧
      |((3873413 / 12500000000 : ℝ) - (23662680017 / 86546630000000 : ℝ)) / (23662680017 / 86546630000000 : ℝ) - (133 / 1000 : ℝ)| ≤ (1 / 2000 : ℝ) := by
  sorry

/-! ### Item 6: running the program at the least plan's inside hazard alone (`examples/installation.py` §8) -/

/-- The six-party example's records: five parties at `10⁻⁷` and one, party `5`, at `9 × 10⁻⁵`. -/
noncomputable def recSix (p : Fin 6) : ℝ := if p.val < 5 then 1 / 10 ^ 7 else 9 / 10 ^ 5

/-- The six-party example's worst case (`m = 2`, `γ = 1/1000`, common outside share `lam`, `u° = u`, unit demands). -/
noncomputable def sixHazard (ib lam : ℝ) (e : Fin 6 → ℝ) : ℝ :=
  riskHazard 2 (1 / 1000) ib (fun _ => lam) recSix recSix (fun _ => 1) e

/-- The six-party example's inside hazard (refused work charged nothing): `Top_2(γ·ib·e) + Σ_p u_p e_p`. -/
noncomputable def sixInside (ib : ℝ) (e : Fin 6 → ℝ) : ℝ :=
  riskHazard 2 (1 / 1000) ib (fun _ => 0) recSix recSix (fun _ => 1) e

/-- The plan that serves the five good records in full and refuses party `5`. -/
noncomputable def serveFive (p : Fin 6) : ℝ := if p.val < 5 then 1 else 0

/-- **Section 10, why the round does not run the program at `a*_t` alone (`examples/installation.py` §8).** Six
parties, `m = 2`, `γ = 1/1000`, five records at `10⁻⁷` and one at `9 × 10⁻⁵`, `u° = u`, unit demands. Design V
(`ῑ = 0.06`, `λ̄ = 0.1`): every plan `0 ≤ e ≤ 1` has worst case at least `1.695 × 10⁻⁴`, and serving the five in full
and refusing the sixth attains it, with inside hazard `a* = 1.205 × 10⁻⁴`; the common level that spends exactly `a*`
on all six, `x = a*/(2γῑ + U) = 241/421 = 0.572…`, has worst case `176719/842000000 = 2.0988… × 10⁻⁴`. Design C
(`ῑ = 0.05`, `λ̄ = 1`): every plan has worst case at least `1.905 × 10⁻⁴`, attained by serving all. So C's least
(`1.905 × 10⁻⁴`) lies between V's least (`1.695 × 10⁻⁴`) and what V's common cap realizes (`2.099 × 10⁻⁴`): the
order of realized hazards reverses the order of least hazards. -/
theorem worked_cap_reversal :
    (∀ e : Fin 6 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) → 1695 / 10 ^ 7 ≤ sixHazard (6 / 100) (1 / 10) e) ∧
      sixHazard (6 / 100) (1 / 10) serveFive = 1695 / 10 ^ 7 ∧
      sixInside (6 / 100) serveFive = 1205 / 10 ^ 7 ∧
      sixInside (6 / 100) (fun _ => 241 / 421) = 1205 / 10 ^ 7 ∧
      |(241 / 421 : ℝ) - 572 / 1000| ≤ 5 / 10 ^ 4 ∧
      sixHazard (6 / 100) (1 / 10) (fun _ => 241 / 421) = 176719 / 842000000 ∧
      |(176719 / 842000000 : ℝ) - 2099 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧
      (∀ e : Fin 6 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) → 1905 / 10 ^ 7 ≤ sixHazard (5 / 100) 1 e) ∧
      sixHazard (5 / 100) 1 (fun _ => 1) = 1905 / 10 ^ 7 ∧
      (1695 / 10 ^ 7 : ℝ) < 1905 / 10 ^ 7 ∧ (1905 / 10 ^ 7 : ℝ) < 176719 / 842000000 := by
  sorry

end PartA

/-! ## Part B. Horizon, level and installation numbers (Section 10) -/

section PartB

open Filter Topology

/-- **The integral test for a floor falling as a power (Section 10, "The bottleneck alone cannot make the lifetime
chance small").** For `p > 1`, the series `Σ_{t ≥ 1} t^{−p}` converges and `1/(p − 1) ≤ Σ_{t ≥ 1} t^{−p} ≤
1 + 1/(p − 1)`. -/
theorem power_sum_bounds (p : ℝ) (hp : 1 < p) :
    Summable (fun t : ℕ => ((t : ℝ) + 1) ^ (-p)) ∧
      1 / (p - 1) ≤ ∑' t : ℕ, ((t : ℝ) + 1) ^ (-p) ∧ ∑' t : ℕ, ((t : ℝ) + 1) ^ (-p) ≤ 1 + 1 / (p - 1) := by
  sorry

/-- **A floor falling as a power (Section 10, `examples/horizon.py`, part A).** In the example the floor is
`q = γ·s·m·D = 6 × 10⁻⁵` a round and a certified chance of a severe harm ever within `1/100` (at `δ = 1/1000`) needs the
floors to sum to at most `L = 9/1000`. For a floor `q·t^{−p}` in round `t ≥ 1`: every `p ≥ 1 + 1/149` keeps the sum
within `L`; for `p > 1` a sum within `L` needs `p ≥ 1 + 1/150` (and for `p ≤ 1` the sum diverges). So the threshold
lies in `[1 + 1/150, 1 + 1/149] = [1.006667, 1.006711]`, and both ends print as `1.0067`. -/
theorem worked_power_fall (p : ℝ) :
    (1 + 1 / 149 ≤ p → ∑' t : ℕ, 6 / 10 ^ 5 * ((t : ℝ) + 1) ^ (-p) ≤ 9 / 1000) ∧
      (1 < p → ∑' t : ℕ, 6 / 10 ^ 5 * ((t : ℝ) + 1) ^ (-p) ≤ 9 / 1000 → 1 + 1 / 150 ≤ p) ∧
      (p ≤ 1 → ¬ Summable (fun t : ℕ => 6 / 10 ^ 5 * ((t : ℝ) + 1) ^ (-p))) ∧
      (6 / 10 ^ 5 : ℝ) = 1 / 1000 * (1 / 100) * 6 * 1 ∧ (9 / 1000 : ℝ) = 1 / 100 - 1 / 1000 ∧
      |(1 + 1 / 150 : ℝ) - 10067 / 10000| < 1 / 20000 ∧ |(1 + 1 / 149 : ℝ) - 10067 / 10000| < 1 / 20000 := by
  sorry

/-- (helper, copied from WP5's `Veil.RoundII.lt_rpow_of_pow_lt`) `c < y^{1/n}` from `c^n < y`. -/
theorem b_lt_rpow_of_pow_lt (c y : ℝ) (n : ℕ) (hn : 0 < n) (hc : 0 ≤ c) (h : c ^ n < y) :
    c < y ^ ((1 : ℝ) / n) := by
  sorry

/-- (helper, copied from WP5's `Veil.RoundII.rpow_lt_of_lt_pow`) `y^{1/n} < c` from `y < c^n`. -/
theorem b_rpow_lt_of_lt_pow (c y : ℝ) (n : ℕ) (hn : 0 < n) (hc : 0 ≤ c) (hy : 0 ≤ y) (h : y < c ^ n) :
    y ^ ((1 : ℝ) / n) < c := by
  sorry

/-- **The design's bound when every class is served (Section 10, the confidence level; `examples/level.py`,
part C).** Over `T` rounds, with `γ = 1/1000`, `m = 6`, unit demand, `ρ_A = 77/500`, `k = 2` and `866` plants planned
with no pass: `T·γ·m·ῑ(δ) + δ`, where `ῑ = s̄ + (1 − s̄)ρ_A²` and `s̄ = 1 − (δ/6)^{1/866}` is the zero-pass bound at the
share `δ/6`. -/
noncomputable def servedBound (T δ : ℝ) : ℝ :=
  T * (1 / 1000) * 6 * ((1 - (δ / 6) ^ ((1 : ℝ) / (866 : ℕ))) +
    (1 - (1 - (δ / 6) ^ ((1 : ℝ) / (866 : ℕ)))) * (77 / 500) ^ 2) + δ

/-- **A level kept for a longer report (Section 10, the confidence level; `examples/level.py`, part C).** The level
`6.693 × 10⁻⁴` that makes the 100-round bound least, kept for a report of `1,000` rounds, exceeds that report's bound
at its own least point `6.711 × 10⁻³` (`1.9479 × 10⁻¹`) by between `4.75%` and `4.85%` of it: the paper's `4.8%`
(the script prints `4.83%`). The levels are the script's least points, as in `Veil.RoundII.worked_commit_costs`;
the bound is the exact zero-pass bound, not the model `(G/n)·ln(6/δ) + δ`. -/
theorem worked_level_kept :
    |servedBound 1000 (6711 / 10 ^ 6) - 19479 / 10 ^ 5| ≤ 1 / 10 ^ 5 ∧
      475 / 10000 * servedBound 1000 (6711 / 10 ^ 6) ≤
        servedBound 1000 (6693 / 10 ^ 7) - servedBound 1000 (6711 / 10 ^ 6) ∧
      servedBound 1000 (6693 / 10 ^ 7) - servedBound 1000 (6711 / 10 ^ 6) <
        485 / 10000 * servedBound 1000 (6711 / 10 ^ 6) := by
  sorry

/-- **One pass among the plants (Section 10, the confidence level; `examples/level.py`, part C).** At the committed
level `δ = 6.693 × 10⁻⁴`, with no pass in `866` plants the 100-round bound is in `[2.095, 2.105) × 10⁻²` (`2.10 × 10⁻²`).
With one pass, the exact one-sided (Clopper–Pearson) bound on the blind-round chance is the largest `p ∈ [0, 1]` with
`P(Bin(866, p) ≤ 1) = (1 − p)^{865}(1 + 865p) ≥ δ/6`: `p = 1.335 × 10⁻²` qualifies and no `p > 1.337 × 10⁻²` does, so
that largest `p` lies in `[1.335, 1.337] × 10⁻²`, and every such `p` gives a 100-round bound `100·γ·m·(p + (1 − p)ρ_A²) + δ`
in `[2.265, 2.275) × 10⁻²` (`2.27 × 10⁻²`). -/
theorem worked_one_pass :
    (2095 / 10 ^ 5 ≤ servedBound 100 (6693 / 10 ^ 7) ∧ servedBound 100 (6693 / 10 ^ 7) < 2105 / 10 ^ 5) ∧
      6693 / 10 ^ 7 / 6 ≤ (1 - 1335 / 10 ^ 5 : ℝ) ^ 865 * (1 + 865 * (1335 / 10 ^ 5)) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 → 6693 / 10 ^ 7 / 6 ≤ (1 - p) ^ 865 * (1 + 865 * p) → p < 1337 / 10 ^ 5) ∧
      (∀ p : ℝ, 1335 / 10 ^ 5 ≤ p → p ≤ 1337 / 10 ^ 5 →
        2265 / 10 ^ 5 ≤ 100 * (1 / 1000) * 6 * (p + (1 - p) * (77 / 500) ^ 2) + 6693 / 10 ^ 7 ∧
        100 * (1 / 1000) * 6 * (p + (1 - p) * (77 / 500) ^ 2) + 6693 / 10 ^ 7 < 2275 / 10 ^ 5) := by
  sorry

/-- **Serving all in the worked round, at a level (Section 10, the confidence level; `examples/level.py`, part E2).**
`m·γ·ῑ(δ) + U` with `m·γ = 6/1000`, `U = U° = 1.09 × 10⁻⁴`, `ῑ = s̄ + (1 − s̄)ρ_A²`, `ρ_A = 77/500`, and
`s̄ = 1 − (δ/6)^{1/866}` the zero-pass bound from `866` clean plants at the share `δ/6`. -/
noncomputable def serveAt (δ : ℝ) : ℝ :=
  6 / 1000 * ((1 - (δ / 6) ^ ((1 : ℝ) / (866 : ℕ))) + (1 - (1 - (δ / 6) ^ ((1 : ℝ) / (866 : ℕ)))) * (77 / 500) ^ 2) +
    109 / 10 ^ 6

/-- **Refusing all in the worked round, at a level (`examples/level.py`, part E2).** `λ̄(δ)·(m·γ + U°)`, with
`λ̄ = 1 − (δ/6)^{1/150}` the zero-event bound on the outside share from `150` resolved refusals with none run
elsewhere, at the share `δ/6`. -/
noncomputable def refuseAt (δ : ℝ) : ℝ :=
  (1 - (δ / 6) ^ ((1 : ℝ) / (150 : ℕ))) * (6 / 1000 + 109 / 10 ^ 6)

/-- **The bound over every route, over `100` rounds (`examples/level.py`, part E2).** With equal outside shares and
unit demands the least plan is all or nothing (`examples/installation.py`, section 3), so a round's least worst case is
the smaller of serving all and refusing all: `100·min(serve, refuse) + δ`. -/
noncomputable def routeAt (δ : ℝ) : ℝ := 100 * min (serveAt δ) (refuseAt δ) + δ

/-- **The ledger's total, over `100` rounds (`examples/level.py`, part E2).** The inside hazard of the least plan:
`100·serve + δ` where serving is least, and `δ` alone where refusing is. -/
noncomputable def ledgerAt (δ : ℝ) : ℝ := 100 * (if serveAt δ ≤ refuseAt δ then serveAt δ else 0) + δ

/-- **Which bound the level makes least, in the worked round (Section 10, the confidence level; `examples/level.py`,
part E2).** `100` rounds, `866` clean plants, `150` resolved refusals with none run elsewhere. (a) At the level
`6.693 × 10⁻⁴` the least plan serves all and the bound over every route is at most `3.1925 × 10⁻²`; at every level it is
at least `3.191 × 10⁻²`. (b) The plan turns to refusal between `2.93 × 10⁻³` and `2.95 × 10⁻³`: it serves at the first,
refuses at the second, and some level between has serving and refusing equal. (c) The ledger's total is at least
`3.191 × 10⁻²` at every level where the plan serves and is the level alone, `δ`, where it refuses: its least lies past
the turn. (d) At any level of the turn the bound over every route is between `3.5%` and `4.5%` above its least value
(`4.01%` in the script): the paper's "4% above its least". -/
theorem worked_route_level :
    (serveAt (6693 / 10 ^ 7) < refuseAt (6693 / 10 ^ 7) ∧ routeAt (6693 / 10 ^ 7) ≤ 31925 / 10 ^ 6) ∧
      (∀ δ : ℝ, 0 ≤ δ → 3191 / 10 ^ 5 ≤ routeAt δ) ∧
      (serveAt (293 / 10 ^ 5) < refuseAt (293 / 10 ^ 5) ∧ refuseAt (295 / 10 ^ 5) < serveAt (295 / 10 ^ 5) ∧
        ∃ δf ∈ Set.Icc (293 / 10 ^ 5 : ℝ) (295 / 10 ^ 5), serveAt δf = refuseAt δf) ∧
      (∀ δ : ℝ, 0 ≤ δ → serveAt δ ≤ refuseAt δ → 3191 / 10 ^ 5 ≤ ledgerAt δ) ∧
      (∀ δ : ℝ, refuseAt δ < serveAt δ → ledgerAt δ = δ) ∧
      (∀ δf ∈ Set.Icc (293 / 10 ^ 5 : ℝ) (295 / 10 ^ 5), serveAt δf = refuseAt δf →
        ∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ → routeAt δs ≤ routeAt δ) →
          1035 / 1000 * routeAt δs ≤ routeAt δf ∧ routeAt δf < 1045 / 1000 * routeAt δs) := by
  sorry

/-- **One count for every successor, or one for each lineage (Section 10, the lines of defense, successors;
`examples/succession.py`, part 4).** With `δ_S = 10⁻³`, half of a successor's share given to `ε₂`: when one count runs
over the whole regime and a lineage has made `1,000` successors first, the fifth lineage's second successor has index
`1,002` and `ε₂ = δ_S/(2·1002·1003) = 4.975 × 10⁻¹⁰` (printed `4.98 × 10⁻¹⁰`); counted by lineage it has
`ε₂ = δ_S/(5·6)/(2·2·3) = 1/360000 = 2.778 × 10⁻⁶` (printed `2.78 × 10⁻⁶`). -/
theorem worked_successor_shares :
    (1 / 1000 : ℝ) / (2 * 1002 * 1003) = 1 / 2010012000 ∧
      |(1 / 2010012000 : ℝ) - 498 / 10 ^ 12| ≤ 5 / 10 ^ 13 ∧
      (1 / 1000 : ℝ) / (5 * (5 + 1)) / (2 * 2 * (2 + 1)) = 1 / 360000 ∧
      |(1 / 360000 : ℝ) - 278 / 10 ^ 8| ≤ 5 / 10 ^ 9 := by
  sorry

/-- **No number of authorizers takes the serving channel below `m·γ·s + U` (Section 10, the horizon;
`examples/horizon_install.py`, `examples/installation.py`).** In the worked round (`m·γ = 6/1000`, `s = 1/100`,
`ρ_A = 77/500`, `U = 1.09 × 10⁻⁴`), serving all with `k` authorizers costs `m·γ·(s + (1 − s)ρ_A^k) + U` a round, which
is above `m·γ·s + U = 1.69 × 10⁻⁴` for every `k` and comes within any `ε > 0` of it for some `k`; so a report of `100`
rounds within `1/100` at `δ = 1/1000`, which needs at most `9 × 10⁻⁵` a round (`Veil.Regime.report_needs`), is out of
reach of any design that only adds checks. -/
theorem authorizers_floor :
    (6 / 1000 * (1 / 100) + 109 / 10 ^ 6 : ℝ) = 169 / 10 ^ 6 ∧
      (∀ k : ℕ, (169 / 10 ^ 6 : ℝ) < 6 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k) + 109 / 10 ^ 6) ∧
      (∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
        6 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ k) + 109 / 10 ^ 6 < 169 / 10 ^ 6 + ε) ∧
      (9 / 10 ^ 5 : ℝ) < 169 / 10 ^ 6 := by
  sorry

/-- **The hold's factor (Proposition 7.17; `examples/horizon_labels.py`, part D, `examples/hold.py`).** With two
authorizers, two seats on each plant's panel and three plants a batch (`k = 2`, `k_P = 2`, `P = 3`) and a seat share
`q̄ = 6/100`, a round in state `θ` escapes with chance `(q̄ + (1 − q̄)θ)²·(1 − ((1 − q̄)θ)²)³`. -/
noncomputable def holdFactor (θ : ℝ) : ℝ :=
  (6 / 100 + (1 - 6 / 100) * θ) ^ 2 * (1 - ((1 - 6 / 100) * θ) ^ 2) ^ 3

/-- **The floor with the hold (Section 10, "The bottleneck alone cannot make the lifetime chance small";
`examples/horizon_labels.py`, part D).** Over states `θ ∈ [1/10, 1]` the hold's factor `G_P` (its largest value) lies in
`[0.132922, 0.1329232]`: it is at most `0.1329232` everywhere (weighted AM–GM about `θ₀ = 0.509`) and at least
`0.132922` at `θ₀`. For every `G` in that range the certified floor `q = γ·s·G·m·D = 6 × 10⁻⁵·G` is within
`[7.95, 8.05) × 10⁻⁶` (`8.0 × 10⁻⁶`); a hazard of `q` every round first gives a `1%` chance of a severe harm at round
`1,261`; and the allowance `L = 9/1000` pays for `1,128` whole rounds of it. -/
theorem worked_hold_floor :
    (∀ θ : ℝ, 1 / 10 ≤ θ → θ ≤ 1 → holdFactor θ ≤ 1329232 / 10 ^ 7) ∧
      132922 / 10 ^ 6 ≤ holdFactor (509 / 1000) ∧
      (∀ G : ℝ, 132922 / 10 ^ 6 ≤ G → G ≤ 1329232 / 10 ^ 7 →
        (795 / 10 ^ 8 ≤ 6 / 10 ^ 5 * G ∧ 6 / 10 ^ 5 * G < 805 / 10 ^ 8) ∧
        (1 - 6 / 10 ^ 5 * G) ^ 1261 ≤ 99 / 100 ∧ 99 / 100 < (1 - 6 / 10 ^ 5 * G) ^ 1260 ∧
        1128 ≤ 9 / 1000 / (6 / 10 ^ 5 * G) ∧ 9 / 1000 / (6 / 10 ^ 5 * G) < 1129) := by
  sorry

/-- **Partial coverage, the least hazard (Section 10, "Partial coverage"; `examples/installation.py`, section 4).**
Unit demands, potency `g ≥ 0`, escape chance `0 ≤ ῑ ≤ 1`; coverage closes the outside routes of every party outside a
set `Uc` (`λ = 0`) and leaves those of `Uc` open (`λ = 1`); own hazards `u ≥ 0` with `u° ≥ u`. Then every plan
`0 ≤ e ≤ 1` has `H_λ(e) ≥ g·ῑ·min(m, |Uc|) + Σ_{p ∈ Uc} u_p`, and the plan that serves `Uc` in full and refuses every
covered party attains it: the least hazard is `g·ῑ·min(m, |Uc|) + Σ_{p ∈ Uc} u_p`. -/
theorem partial_cover_least {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (u uo : ι → ℝ)
    (Uc : Finset ι) (hm : m ≤ Fintype.card ι) (hg : 0 ≤ g) (hib0 : 0 ≤ ib) (hib1 : ib ≤ 1)
    (hu : ∀ p, 0 ≤ u p) (huo : ∀ p, u p ≤ uo p) :
    (∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      g * ib * (min m Uc.card : ℕ) + ∑ p ∈ Uc, u p ≤
        riskHazard m g ib (fun p => if p ∈ Uc then 1 else 0) u uo (fun _ => 1) e) ∧
      riskHazard m g ib (fun p => if p ∈ Uc then 1 else 0) u uo (fun _ => 1) (fun p => if p ∈ Uc then 1 else 0) =
        g * ib * (min m Uc.card : ℕ) + ∑ p ∈ Uc, u p := by
  sorry

/-- **The worked round's records (Section 10).** Ninety parties at `10⁻⁷` and ten at `10⁻⁵`. -/
noncomputable def recB (p : Fin 100) : ℝ := if p.val < 90 then 1 / 10 ^ 7 else 1 / 10 ^ 5

/-- **Partial coverage in the worked round (Section 10, "Partial coverage"; `examples/installation.py`,
section 4).** `k = 2` (`ῑ = 1/100 + (99/100)(77/500)²`), `γ = 1/1000`, `m = 6`, unit demands, `λ = 1` outside the
coverage and `0` under it, `u° = u` (the same holds for any `u° ≥ u`, so for `f_out = 1`). The least hazard over all
plans is: with no coverage, `6γῑ + U = 3.10 × 10⁻⁴`; covering the ninety good records (ten left open),
`6γῑ + 10·10⁻⁵`, within `5 × 10⁻⁷` of `3.01 × 10⁻⁴` and exactly `9 × 10⁻⁶` (the ninety's own hazard) below the
first; covering ninety-five (five left open, fewer than `m`), `5γῑ + 5·10⁻⁵`, within `5 × 10⁻⁷` of `2.17 × 10⁻⁴`;
covering all hundred, `0`. Each is attained by serving the open parties in full and refusing the covered ones
(`partial_cover_least`). -/
theorem worked_partial_cover (ib : ℝ) (hib : ib = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) :
    (∀ j : ℕ, 90 ≤ j → j ≤ 100 →
      (∀ e : Fin 100 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
        1 / 1000 * ib * (min 6 (100 - j) : ℕ) + (100 - j : ℕ) * (1 / 10 ^ 5) ≤
          riskHazard 6 (1 / 1000) ib (fun p => if p ∈ Finset.univ.filter (fun p : Fin 100 => j ≤ p.val) then 1
            else 0) recB recB (fun _ => 1) e) ∧
      riskHazard 6 (1 / 1000) ib (fun p => if p ∈ Finset.univ.filter (fun p : Fin 100 => j ≤ p.val) then 1 else 0)
          recB recB (fun _ => 1)
          (fun p => if p ∈ Finset.univ.filter (fun p : Fin 100 => j ≤ p.val) then 1 else 0) =
        1 / 1000 * ib * (min 6 (100 - j) : ℕ) + (100 - j : ℕ) * (1 / 10 ^ 5)) ∧
      |6 * (1 / 1000) * ib + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) - 310 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |1 / 1000 * ib * 6 + 10 * (1 / 10 ^ 5) - 301 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      (6 * (1 / 1000) * ib + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) - (1 / 1000 * ib * 6 + 10 * (1 / 10 ^ 5)) =
        9 / 10 ^ 6 ∧
      |1 / 1000 * ib * 5 + 5 * (1 / 10 ^ 5) - 217 / 10 ^ 6| ≤ 5 / 10 ^ 7 := by
  sorry

/-- **Proposition 10.6 in the worked round (Section 10, worked example; `examples/values.py`, `examples/risk.py`).**
`c = γῑ` with `γ = 1/1000`, `ῑ = 1/100 + (99/100)(77/500)²` (`k = 2`), `m = 6`, unit demands, ninety records at
`10⁻⁷` and ten at `10⁻⁵`, a common outside hazard `h̄`. At `h̄ = 5 × 10⁻⁶` the least total hazard over all plans
`0 ≤ e ≤ 1` is the plan serving the ninety good records in full: inside `6c + 90·10⁻⁷` (`2.10 × 10⁻⁴`), total
`2.60 × 10⁻⁴`; serving all gives `3.10 × 10⁻⁴`. At `h̄ = 3 × 10⁻⁶` the same plan is least, total `2.40 × 10⁻⁴`, while
the inside's hazard per unit of work over all hundred, `(6c + U)/100 = 3.10 × 10⁻⁶`, exceeds `h̄`, so serving no one
(`3.0 × 10⁻⁴`) beats serving all. At `h̄ = 2 × 10⁻⁶` serving no one is least; the ninety are worth serving exactly
above `(6c + 90·10⁻⁷)/90`, within `5 × 10⁻⁹` of `2.33 × 10⁻⁶`. The exchange rates `c/(h̄ − 10⁻⁷)` are within `0.05`
of `6.8` and `11.5`, and `cm/(h̄ − 10⁻⁷)` at `3 × 10⁻⁶` within `0.05` of `69.3`. Each figure within half a unit of
its last digit. -/
theorem worked_least_total (c : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) :
    (∀ e : Fin 100 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      6 * c + 90 * (1 / 10 ^ 7) + 10 * (5 / 10 ^ 6) ≤
        totalHazard 6 c recB (fun _ => 5 / 10 ^ 6) (fun _ => 1) e) ∧
    (∀ e : Fin 100 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      6 * c + 90 * (1 / 10 ^ 7) + 10 * (3 / 10 ^ 6) ≤
        totalHazard 6 c recB (fun _ => 3 / 10 ^ 6) (fun _ => 1) e) ∧
    (∀ e : Fin 100 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      100 * (2 / 10 ^ 6) ≤ totalHazard 6 c recB (fun _ => 2 / 10 ^ 6) (fun _ => 1) e) ∧
    |6 * c + 90 * (1 / 10 ^ 7) - 210 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
    |6 * c + 90 * (1 / 10 ^ 7) + 10 * (5 / 10 ^ 6) - 260 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
    |6 * c + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) - 310 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
    |6 * c + 90 * (1 / 10 ^ 7) + 10 * (3 / 10 ^ 6) - 240 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
    100 * (3 / 10 ^ 6) < 6 * c + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) ∧
    |(6 * c + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) / 100 - 310 / 10 ^ 8| ≤ 5 / 10 ^ 9 ∧
    |(6 * c + 90 * (1 / 10 ^ 7)) / 90 - 233 / 10 ^ 8| ≤ 5 / 10 ^ 9 ∧
    |c / (5 / 10 ^ 6 - 1 / 10 ^ 7) - 68 / 10| ≤ 5 / 100 ∧
    |c / (3 / 10 ^ 6 - 1 / 10 ^ 7) - 115 / 10| ≤ 5 / 100 ∧
    |c * 6 / (3 / 10 ^ 6 - 1 / 10 ^ 7) - 693 / 10| ≤ 5 / 100 := by
  sorry

/-- **The least plans attained (Proposition 10.6, worked round; `examples/values.py`).** With `c` as in
`worked_least_total`, the plan serving the ninety good records has total hazard `6c + 90·10⁻⁷ + 10h̄` at every
`h̄`, the plan serving no one `100h̄`, and the plan serving all `6c + U`; so the lower bounds of `worked_least_total`
are the least values, at `5 × 10⁻⁶`, `3 × 10⁻⁶` and `2 × 10⁻⁶`. -/
theorem worked_least_attained (c h : ℝ) :
    totalHazard 6 c recB (fun _ => h) (fun _ => 1) (fun p => if p.val < 90 then 1 else 0) =
        6 * c + 90 * (1 / 10 ^ 7) + 10 * h ∧
      totalHazard 6 c recB (fun _ => h) (fun _ => 1) (fun _ => 0) = 100 * h ∧
      totalHazard 6 c recB (fun _ => h) (fun _ => 1) (fun _ => 1) =
        6 * c + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) := by
  sorry

/-- **The spread demands (Proposition 10.6, worked round; `examples/values.py`).** With demands `D_p = 2p/90` over the
ninety good records (`p = 1, …, 90`, here indexed from `0`), at the breakpoint `ν = 2j/90` exactly `90 − j` of them
have demand above `ν`, so the right slope of `Φ` there is `cm − (90 − j)(h̄ − 10⁻⁷)` (no record is in the full tier,
since `10⁻⁷ + c ≥ h̄`, and the ten poor records are not served). At `h̄ = 3 × 10⁻⁶` it is nonnegative exactly when
`j ≥ 21`: the least such breakpoint is `ν* = 42/90 = 7/15`, with `21` parties served in full and `69` held at the cap. -/
theorem worked_spread_cap (c : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) :
    (∀ j : ℕ, j ≤ 90 →
      (Finset.univ.filter (fun p : Fin 90 => (2 * j / 90 : ℝ) < 2 * ((p.val : ℝ) + 1) / 90)).card = 90 - j) ∧
    (∀ j : ℕ, j ≤ 90 → (0 ≤ c * 6 - ((90 - j : ℕ) : ℝ) * (3 / 10 ^ 6 - 1 / 10 ^ 7) ↔ 21 ≤ j)) ∧
    3 / 10 ^ 6 ≤ 1 / 10 ^ 7 + c ∧ (2 * 21 / 90 : ℝ) = 7 / 15 := by
  sorry

end PartB

/-! ## Part C. Changes counted from the settlement: how many approvals are needed (Proposition 12.17) -/

section PartC

open Finset
/-! ### Proposition 12.17 (changes counted from the settlement): how many explicit approvals are needed

The four definitions below are copied word for word from release 13 (`Veil.Threats`, Proposition 12.17), which is not
in this tree; they are to be deduplicated at integration. -/

/-- `b(i)`: the last settlement at or before version `i`, where `S j` says that version `j` was approved explicitly;
version `0` counts as a settlement (`Nat.findGreatest` returns `0` when no version from `1` to `i` is one). -/
def lastSettlement (S : ℕ → Prop) [DecidablePred S] (i : ℕ) : ℕ := Nat.findGreatest S i

/-- The step test of ordinary approval: every version `i` from `1` to `n` that is not approved explicitly has
`f i ≥ f (i - 1) - g`. -/
def StepTest (S : ℕ → Prop) (g : ℚ) (f : ℕ → ℚ) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ¬ S i → f (i - 1) - g ≤ f i

/-- The settlement test of ordinary approval: every version `i` from `1` to `n` that is not approved explicitly has
`f i ≥ f (b(i - 1)) - G`. -/
def SettlementTest (S : ℕ → Prop) [DecidablePred S] (G : ℚ) (f : ℕ → ℚ) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ¬ S i → f (lastSettlement S (i - 1)) - G ≤ f i

/-- `d_j = max(0, f (b(j - 1)) - f j)`: the fall from the previous settlement that settlement `j` approved. -/
def explicitFall (S : ℕ → Prop) [DecidablePred S] (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  max 0 (f (lastSettlement S (j - 1)) - f j)

/-- **Proposition 12.17, steps that each fall by more than `G` (`examples/amendment_ratchet.py`).** If the floor never
rises (`f` antitone) and every version falls by more than `G` from the one before, then under the settlement test every
version from `1` to `n` must be approved explicitly: none passes by ordinary approval. -/
theorem every_step_settled (S : ℕ → Prop) [DecidablePred S] (G : ℚ) (f : ℕ → ℚ) (n : ℕ) (hf : Antitone f)
    (hfall : ∀ i, 1 ≤ i → i ≤ n → G < f (i - 1) - f i) (hT : SettlementTest S G f n) :
    ∀ i, 1 ≤ i → i ≤ n → S i := by
  sorry

/-- **Proposition 12.17, the worked example: five explicit approvals are needed, not only enough.** From a floor of
`95`, ten versions of one point each (`f i = 95 − i`) under the settlement test with `G = 1`: whichever versions are
approved explicitly, if the test passes then at least five of the versions `1` to `10` are settlements, since each
pair `(2k − 1, 2k)` holds one. With release 13's `worked_ratchet` (the even versions pass with five), five is the
least number. -/
theorem ratchet_five_needed (S : ℕ → Prop) [DecidablePred S]
    (hT : SettlementTest S 1 (fun i => 95 - i) 10) :
    5 ≤ ((Finset.Icc 1 10).filter S).card := by
  sorry

/-- **Proposition 12.17, the worked example's other two cases.** Two versions of five points (`95, 90, 85`) need two
explicit approvals, and one version of ten points (`95, 85`) needs one: under the settlement test with `G = 1` every
version is a settlement; and approving every version passes the test. -/
theorem ratchet_two_and_one :
    (∀ (S : ℕ → Prop) [DecidablePred S], SettlementTest S 1 (fun i => 95 - 5 * i) 2 → S 1 ∧ S 2) ∧
      SettlementTest (fun _ => True) 1 (fun i => 95 - 5 * i) 2 ∧
      (∀ (S : ℕ → Prop) [DecidablePred S], SettlementTest S 1 (fun i => 95 - 10 * i) 1 → S 1) ∧
      SettlementTest (fun _ => True) 1 (fun i => 95 - 10 * i) 1 := by
  sorry

end PartC

/-! ## Part D. The slack frontier, a schedule of service, welfare and weights (Propositions 10.11, 10.14, 10.15) -/

section PartD

variable {ι : Type}

/-- **Propositions 10.11, 10.14, 10.15, the box of plans.** The plans `0 ≤ e ≤ D`. -/
def planBox (D : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi fun p => Set.Icc 0 (D p)

/-- **Proposition 10.11, the slack frontier.** `𝓕(ξ)`: the largest common level `φ` (a level every entry of the plan
reaches) over plans of the box whose hazard is within `ξ` of the least `Hs`. -/
noncomputable def slackFrontier (H : (ι → ℝ) → ℝ) (D : ι → ℝ) (Hs ξ : ℝ) : ℝ :=
  sSup {φ | ∃ e ∈ planBox D, H e ≤ Hs + ξ ∧ ∀ p, φ ≤ e p}

/-- **Propositions 10.11 and 10.13 to 10.15, the least over a set of plans.** `inf_{e ∈ K} H e`. -/
noncomputable def leastOn (H : (ι → ℝ) → ℝ) (K : Set (ι → ℝ)) : ℝ := sInf (H '' K)

/-- **Proposition 10.11, the price of a common floor.** `𝓟(φ)`: the least of `H` over the plans of the box with every
entry at least `φ`, less the least `Hs`. -/
noncomputable def commonFloorPrice (H : (ι → ℝ) → ℝ) (D : ι → ℝ) (Hs φ : ℝ) : ℝ :=
  leastOn H {e | e ∈ planBox D ∧ ∀ p, φ ≤ e p} - Hs

/-! ### Proposition 10.11 on an abstract convex hazard -/

section Frontier

variable {H : (ι → ℝ) → ℝ} {D es : ι → ℝ}

/-- **Proposition 10.11(a), every feasible level is below the frontier.** A plan of the box within `ξ` of the least
whose entries all reach `φ` has `φ ≤ 𝓕(ξ)`. -/
theorem le_slackFrontier [Nonempty ι] {ξ φ : ℝ} {e : ι → ℝ} (he : e ∈ planBox D) (hH : H e ≤ H es + ξ)
    (hφ : ∀ p, φ ≤ e p) : φ ≤ slackFrontier H D (H es) ξ := by
  sorry

/-- **Proposition 10.11(a), the frontier is attained.** Let `H` be continuous on the box and `es` a plan of the box.
For `ξ ≥ 0` some plan of the box has hazard within `ξ` of `H es` and every entry at least `𝓕(ξ)`: the maximum of the
definition exists. -/
theorem slackFrontier_attained [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D) {ξ : ℝ}
    (hξ : 0 ≤ ξ) :
    ∃ e ∈ planBox D, H e ≤ H es + ξ ∧ ∀ p, slackFrontier H D (H es) ξ ≤ e p := by
  sorry

/-- **Proposition 10.11(a), nondecreasing.** For `0 ≤ ξ ≤ ξ'`, `𝓕(ξ) ≤ 𝓕(ξ')`. -/
theorem slackFrontier_mono [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D) {ξ ξ' : ℝ}
    (hξ : 0 ≤ ξ) (hξξ : ξ ≤ ξ') : slackFrontier H D (H es) ξ ≤ slackFrontier H D (H es) ξ' := by
  sorry

/-- **Proposition 10.11(a), concave.** For `H` convex and continuous on the box, `𝓕` is concave on `[0, ∞)`. -/
theorem slackFrontier_concave [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H)
    (hes : es ∈ planBox D) : ConcaveOn ℝ (Set.Ici 0) (slackFrontier H D (H es)) := by
  sorry

/-- **Proposition 10.11(a), bounded by every demand, and reaching `min_p D_p`.** `𝓕(ξ) ≤ D p` for every `p`, and once
`ξ ≥ H D − H es` every common lower bound of the demands is at most `𝓕(ξ)` (so `𝓕(ξ) = min_p D_p`). -/
theorem slackFrontier_le_demand [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D) {ξ : ℝ}
    (hξ : 0 ≤ ξ) :
    (∀ p, slackFrontier H D (H es) ξ ≤ D p) ∧
      (H D - H es ≤ ξ → ∀ φ, (∀ p, φ ≤ D p) → φ ≤ slackFrontier H D (H es) ξ) := by
  sorry

/-- **Proposition 10.11(a), continuous on `[0, ∞)`.** For `H` convex and continuous on the box, `𝓕` is continuous on
`[0, ∞)`: on the open half-line as a concave function, and at `0` from the right because plans within slacks falling
to `0` have limit points that are least plans (compactness of the box). -/
theorem slackFrontier_continuous [Fintype ι] [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H)
    (hes : es ∈ planBox D) : ContinuousOn (slackFrontier H D (H es)) (Set.Ici 0) := by
  sorry

/-- **Proposition 10.11(b), the rate does not rise.** For `0 ≤ ξ₁ < ξ₂ < ξ₃`, the floor bought per unit of slack on
`[ξ₂, ξ₃]` is at most that on `[ξ₁, ξ₂]`. -/
theorem slackFrontier_rate_falls [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H)
    (hes : es ∈ planBox D) {ξ₁ ξ₂ ξ₃ : ℝ} (h1 : 0 ≤ ξ₁) (h12 : ξ₁ < ξ₂) (h23 : ξ₂ < ξ₃) :
    (slackFrontier H D (H es) ξ₃ - slackFrontier H D (H es) ξ₂) / (ξ₃ - ξ₂) ≤
      (slackFrontier H D (H es) ξ₂ - slackFrontier H D (H es) ξ₁) / (ξ₂ - ξ₁) := by
  sorry

/-- **Proposition 10.11(b), the least-hazard rule is the point `ξ = 0`.** If `es` is a least plan of the box,
`𝓕(0)` is the largest common level among least plans. -/
theorem slackFrontier_zero [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D)
    (hmin : ∀ e ∈ planBox D, H es ≤ H e) :
    IsGreatest {φ | ∃ e ∈ planBox D, (∀ y ∈ planBox D, H e ≤ H y) ∧ ∀ p, φ ≤ e p}
      (slackFrontier H D (H es) 0) := by
  sorry

/-- **Proposition 10.11(a), the price of a common floor.** On `0 ≤ φ ≤ min_p D_p`, `𝓟` is nondecreasing and convex
(for `H` convex and continuous on the box). -/
theorem commonFloorPrice_mono_convex (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H) (Hs : ℝ) :
    (∀ φ φ', 0 ≤ φ → φ ≤ φ' → (∀ p, φ' ≤ D p) → commonFloorPrice H D Hs φ ≤ commonFloorPrice H D Hs φ') ∧
      ConvexOn ℝ {φ | 0 ≤ φ ∧ ∀ p, φ ≤ D p} (commonFloorPrice H D Hs) := by
  sorry

/-- **Proposition 10.11(a), the frontier read through the price.** For `ξ ≥ 0` and a least plan `es`,
`𝓕(ξ)` is the largest `φ ∈ [0, min_p D_p]` with `𝓟(φ) ≤ ξ`. -/
theorem slackFrontier_eq_price [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D) {ξ : ℝ}
    (hξ : 0 ≤ ξ) :
    IsGreatest {φ | 0 ≤ φ ∧ (∀ p, φ ≤ D p) ∧ commonFloorPrice H D (H es) φ ≤ ξ} (slackFrontier H D (H es) ξ) := by
  sorry

end Frontier

/-! ### Proposition 10.11(c): the floor of Section 10 with unequal demands -/

/-- **Proposition 10.11(c), the two floors agree up to `min_p D_p`.** If `φ ≤ D p` for every `p`, the floor
`e p ≥ min (D p) φ` of Section 10 is the common floor `e p ≥ φ`. -/
theorem capped_floor_eq {D e : ι → ℝ} {φ : ℝ} (hφ : ∀ p, φ ≤ D p) :
    (∀ p, min (D p) φ ≤ e p) ↔ ∀ p, φ ≤ e p := by
  sorry

/-- **Proposition 10.11(c), the instance.** Two parties, `c = 0`, net own hazards `(1, 1)` (so `H(e) = e₀ + e₁` and
`H* = 0`), demands `D = (1, 2)`: the frontier of the floor `e p ≥ min (D p) φ` over `φ ∈ [0, 2]`. -/
noncomputable def cappedFrontier (ξ : ℝ) : ℝ :=
  sSup {φ | 0 ≤ φ ∧ φ ≤ 2 ∧ ∃ e ∈ planBox ![(1 : ℝ), 2], e 0 + e 1 ≤ ξ ∧ ∀ p, min (![(1 : ℝ), 2] p) φ ≤ e p}

/-- **Proposition 10.11(c), the instance's frontier.** For `0 ≤ ξ ≤ 3` the frontier is `ξ/2` up to `ξ = 2` and
`ξ − 1` from `2` to `3` (the floor costs `2φ` up to `1` and `1 + φ` after): slopes `1/2` then `1`. -/
theorem cappedFrontier_eq {ξ : ℝ} (h0 : 0 ≤ ξ) (h3 : ξ ≤ 3) :
    cappedFrontier ξ = if ξ ≤ 2 then ξ / 2 else ξ - 1 := by
  sorry

/-- **Proposition 10.11(c), not concave past `min_p D_p`.** The instance's frontier is not concave on `[0, 3]`:
`𝓕(2) = 1` lies below the chord from `𝓕(0) = 0` to `𝓕(3) = 2`. -/
theorem cappedFrontier_not_concave : ¬ ConcaveOn ℝ (Set.Icc 0 3) cappedFrontier := by
  sorry

/-! ### Proposition 10.11, the worked installation (six parties, the sixth refused) -/

/-- **Section 10, the installation of the least-hazard rule (`examples/installation.py`,
`examples/governance_frontier.py` part A).** Records: `10⁻⁷` for the first five parties, `9 × 10⁻⁵` for the sixth. -/
noncomputable def govRec (p : Fin 6) : ℝ := if p.val < 5 then 1 / 10 ^ 7 else 9 / 10 ^ 5

/-- **The installation's worst-case total hazard** (Proposition 10.7): `m = 2`, `γ = 1/1000`, `ῑ = 0.06`, `λ = 0.1`
for every party, own hazard outside equal to the record, unit demands. -/
noncomputable def govHazard (e : Fin 6 → ℝ) : ℝ :=
  riskHazard 2 (1 / 1000) (6 / 100) (fun _ => 1 / 10) govRec govRec (fun _ => 1) e

/-- **The installation's least plan**: the first five served in full, the sixth at `φ`. -/
noncomputable def govPlan (φ : ℝ) : Fin 6 → ℝ := fun p => if p.val < 5 then 1 else φ

/-- **Proposition 10.11, the worked frontier (`examples/governance_frontier.py` part A).** In the installation the
least plan serves the first five in full and refuses the sixth, `H* = 1.695 × 10⁻⁴`, and for every slack `ξ ≥ 0`
`𝓕(ξ) = min(1, ξ/(4.1 × 10⁻⁵))`: a floor `φ` for the sixth party costs `4.1 × 10⁻⁵·φ`, its own net hazard
`8.1 × 10⁻⁵` less the `4 × 10⁻⁵` by which serving it lowers the adversary's largest entry. -/
theorem worked_gov_frontier :
    govHazard (govPlan 0) = 1695 / 10 ^ 7 ∧
      (∀ e ∈ planBox (fun _ => (1 : ℝ)), govHazard (govPlan 0) ≤ govHazard e) ∧
      ∀ ξ, 0 ≤ ξ → slackFrontier govHazard (fun _ => 1) (govHazard (govPlan 0)) ξ = min 1 (ξ / (41 / 10 ^ 6)) := by
  sorry

/-- **Proposition 10.11, the worked numbers after the proposition, and Proposition 10.14's.** In the installation, a
floor of `1/2` for the sixth party costs `2.05 × 10⁻⁵` a round over every route, `12%` of `H*` (`0.1209…`); the
ledger's charge `c·Top_2(e) + Σ u e` (`c = γ·ῑ`) rises from `1.205 × 10⁻⁴` to `1.655 × 10⁻⁴`; the report a lifetime
target `1/100` supports at `δ = 1/1000` falls from `53.1` to `47.4` rounds; ten rounds at that floor cost
`2.05 × 10⁻⁴` over every route, the same as five rounds at `0` and five at `1`, and reserve `1.655 × 10⁻³` of charge,
`4.5 × 10⁻⁴` more than ten least plans. -/
theorem worked_gov_numbers :
    govHazard (govPlan (1 / 2)) - govHazard (govPlan 0) = 205 / 10 ^ 7 ∧
      |(govHazard (govPlan (1 / 2)) - govHazard (govPlan 0)) / govHazard (govPlan 0) - 12 / 100| ≤ 1 / 200 ∧
      hazard 2 (1 / 1000 * (6 / 100)) govRec (govPlan 0) = 1205 / 10 ^ 7 ∧
      hazard 2 (1 / 1000 * (6 / 100)) govRec (govPlan (1 / 2)) = 1655 / 10 ^ 7 ∧
      |(1 / 100 - 1 / 1000) / govHazard (govPlan 0) - 531 / 10| ≤ 1 / 20 ∧
      |(1 / 100 - 1 / 1000) / govHazard (govPlan (1 / 2)) - 474 / 10| ≤ 1 / 20 ∧
      10 * (govHazard (govPlan (1 / 2)) - govHazard (govPlan 0)) = 205 / 10 ^ 6 ∧
      5 * (govHazard (govPlan 0) - govHazard (govPlan 0)) + 5 * (govHazard (govPlan 1) - govHazard (govPlan 0)) =
        205 / 10 ^ 6 ∧
      10 * hazard 2 (1 / 1000 * (6 / 100)) govRec (govPlan (1 / 2)) = 1655 / 10 ^ 6 ∧
      10 * hazard 2 (1 / 1000 * (6 / 100)) govRec (govPlan (1 / 2)) -
        10 * hazard 2 (1 / 1000 * (6 / 100)) govRec (govPlan 0) = 45 / 10 ^ 5 := by
  sorry

/-! ### Proposition 10.14(a): a schedule of service -/

section Schedule

variable {H : (ι → ℝ) → ℝ} {D es : ι → ℝ}

/-- **Proposition 10.14(a), a schedule's cost in a round.** Let `H` be continuous on the box, `es` a least plan of
the box and `S` a closed set of plans that meets the box. Then the least over `S ∩ box` is attained; the cost
`leastOn H (S ∩ box) − H es` is nonnegative; it is `0` exactly when `S` holds a least plan; and it does not rise as
`S` grows (for a closed `S' ⊇ S`). -/
theorem schedule_cost (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D)
    (hmin : ∀ e ∈ planBox D, H es ≤ H e) {S S' : Set (ι → ℝ)} (hS : IsClosed S) (hS' : IsClosed S')
    (hne : (S ∩ planBox D).Nonempty) (hSS : S ⊆ S') :
    (∃ e ∈ S ∩ planBox D, leastOn H (S ∩ planBox D) = H e) ∧
      H es ≤ leastOn H (S ∩ planBox D) ∧
      (leastOn H (S ∩ planBox D) = H es ↔ ∃ e ∈ S ∩ planBox D, ∀ y ∈ planBox D, H e ≤ H y) ∧
      leastOn H (S' ∩ planBox D) ≤ leastOn H (S ∩ planBox D) := by
  sorry

/-- **Proposition 10.14(a), the least under floors.** `V(f)`: the least of `H` over the plans of the box with
`e ≥ f`. -/
noncomputable def floorValue (H : (ι → ℝ) → ℝ) (D f : ι → ℝ) : ℝ := leastOn H {e | e ∈ planBox D ∧ ∀ p, f p ≤ e p}

/-- **Proposition 10.14(a), convex in the floors.** For `H` convex and continuous on the box, the least under floors
`V(f)` is convex in the floor vector `f` over the box. -/
theorem floorValue_convex (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H) :
    ConvexOn ℝ (planBox D) (floorValue H D) := by
  sorry

/-- **Proposition 10.14(a), a steady floor is cheapest.** Where the inputs repeat over a term of `T > 0` rounds, the
steady floor at the mean of the floors `s t` costs no more over the term than the floors themselves:
`T·V(mean) ≤ Σ_t V(s t)`. -/
theorem steady_floor_cheapest (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H) {T : ℕ}
    (hT : 0 < T) (s : Fin T → ι → ℝ) (hs : ∀ t, s t ∈ planBox D) :
    (T : ℝ) * floorValue H D (∑ t, (1 / (T : ℝ)) • s t) ≤ ∑ t, floorValue H D (s t) := by
  sorry

end Schedule

/-! ### Proposition 10.15: welfare and weights -/

/-- **Proposition 10.15(a), the round's order with welfare placed after the third position.** Keys to be made least
in order (the hazard, then the floor and the work with their signs reversed), followed by `W` (welfare, reversed). -/
def key3 {X : Type} (k₁ k₂ k₃ : X → ℝ) (x : X) : ℝ ×ₗ (ℝ ×ₗ ℝ) := toLex (k₁ x, toLex (k₂ x, k₃ x))

/-- **Proposition 10.15(a), the order with `W` as a fourth key.** -/
def key4 {X : Type} (k₁ k₂ k₃ W : X → ℝ) (x : X) : ℝ ×ₗ (ℝ ×ₗ (ℝ ×ₗ ℝ)) :=
  toLex (k₁ x, toLex (k₂ x, toLex (k₃ x, W x)))

/-- **Proposition 10.15(a).** Placed after the third position, `W` changes the plan only among plans that are least on
the first three keys: a plan least on all four keys over `K` is least on the first three; among plans least on the
first three, the four-key order is `W`'s order; and when the plan least on the first three is unique, it is the plan
least on all four. -/
theorem welfare_after_third {X : Type} (k₁ k₂ k₃ W : X → ℝ) (K : Set X) :
    (∀ x ∈ K, (∀ y ∈ K, key4 k₁ k₂ k₃ W x ≤ key4 k₁ k₂ k₃ W y) → ∀ y ∈ K, key3 k₁ k₂ k₃ x ≤ key3 k₁ k₂ k₃ y) ∧
      (∀ x ∈ K, ∀ y ∈ K, (∀ z ∈ K, key3 k₁ k₂ k₃ x ≤ key3 k₁ k₂ k₃ z) →
        (∀ z ∈ K, key3 k₁ k₂ k₃ y ≤ key3 k₁ k₂ k₃ z) → (key4 k₁ k₂ k₃ W x ≤ key4 k₁ k₂ k₃ W y ↔ W x ≤ W y)) ∧
      (∀ x₀ ∈ K, (∀ x ∈ K, (∀ z ∈ K, key3 k₁ k₂ k₃ x ≤ key3 k₁ k₂ k₃ z) → x = x₀) →
        ∀ x ∈ K, (∀ y ∈ K, key4 k₁ k₂ k₃ W x ≤ key4 k₁ k₂ k₃ W y) → x = x₀) := by
  sorry

section Welfare

variable {H W : (ι → ℝ) → ℝ} {D es : ι → ℝ}

/-- **Proposition 10.15(b), the least hazard under a welfare constraint.** `H*_W(w)`: the least of `H` over the plans of
the box with `W(e) ≥ w`. -/
noncomputable def welfareLeast (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (w : ℝ) : ℝ :=
  leastOn H {e | e ∈ planBox D ∧ w ≤ W e}

/-- **Proposition 10.15(b).** Let `H` and `W` be continuous on the box. On the levels `w` some plan of the box
reaches, `H*_W` is nondecreasing; it is convex when `H` is convex and `W` concave on the box; and, for a least plan
`es` of the box, `H*_W(w) = H es` exactly when some least plan has `W ≥ w` (so `H*_W = H*` up to the most welfare of a
least plan). -/
theorem welfare_frontier (hHc : ContinuousOn H (planBox D)) (hWc : ContinuousOn W (planBox D))
    (hes : es ∈ planBox D) (hmin : ∀ e ∈ planBox D, H es ≤ H e) :
    (∀ w w', w ≤ w' → (∃ e ∈ planBox D, w' ≤ W e) → welfareLeast H W D w ≤ welfareLeast H W D w') ∧
      (ConvexOn ℝ (planBox D) H → ConcaveOn ℝ (planBox D) W →
        ConvexOn ℝ {w | ∃ e ∈ planBox D, w ≤ W e} (welfareLeast H W D)) ∧
      (∀ w, (∃ e ∈ planBox D, w ≤ W e) →
        (welfareLeast H W D w = H es ↔ ∃ e ∈ planBox D, (∀ y ∈ planBox D, H e ≤ H y) ∧ w ≤ W e)) := by
  sorry

end Welfare

/-! ### Proposition 10.15(c): weights in place of the floor -/

section Weights

variable [Fintype ι] [DecidableEq ι]

/-- **Proposition 10.15(c), weights in place of the floor.** Let `c > 0`, `0 < m ≤ n`, every `u p ≥ 0`, weights
`ω ≥ 0` and `a ≥ 0`, and let `T₀` be a nonempty set whose ratio `ω(T₀)/v(T₀)`, with
`v(T) = c·min(m, |T|) + Σ_{p ∈ T} u p`, is at least every nonempty set's. Then every plan `e ≥ 0` within the
allotment, `c·Top_m(e) + Σ_p u p e p ≤ a`, has weighted work `Σ_p ω p e p ≤ a·ω(T₀)/v(T₀)`; and serving `T₀` at the
level `a/v(T₀)` and every other party nothing uses the allotment exactly and attains it. -/
theorem weighted_value (m : ℕ) (c a : ℝ) (u ω : ι → ℝ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hu : ∀ p, 0 ≤ u p) (hω : ∀ p, 0 ≤ ω p) (hc : 0 < c) (ha : 0 ≤ a) (T₀ : Finset ι) (hT₀ : T₀.Nonempty)
    (hbest : ∀ T : Finset ι, T.Nonempty →
      (∑ p ∈ T, ω p) / (c * ((min m T.card : ℕ) : ℝ) + ∑ p ∈ T, u p) ≤
        (∑ p ∈ T₀, ω p) / (c * ((min m T₀.card : ℕ) : ℝ) + ∑ p ∈ T₀, u p)) :
    (∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → hazard m c u e ≤ a →
      ∑ p, ω p * e p ≤ a * ((∑ p ∈ T₀, ω p) / (c * ((min m T₀.card : ℕ) : ℝ) + ∑ p ∈ T₀, u p))) ∧
      hazard m c u (fun p => a / (c * ((min m T₀.card : ℕ) : ℝ) + ∑ p ∈ T₀, u p) * ind T₀ p) = a ∧
      ∑ p, ω p * (a / (c * ((min m T₀.card : ℕ) : ℝ) + ∑ p ∈ T₀, u p) * ind T₀ p) =
        a * ((∑ p ∈ T₀, ω p) / (c * ((min m T₀.card : ℕ) : ℝ) + ∑ p ∈ T₀, u p)) := by
  sorry

omit [DecidableEq ι] in
/-- **Proposition 10.15(c), a maximizing set exists.** Among the nonempty sets there is one of largest ratio
`ω(T)/v(T)`. -/
theorem weighted_best_exists [Nonempty ι] (m : ℕ) (c : ℝ) (u ω : ι → ℝ) :
    ∃ T₀ : Finset ι, T₀.Nonempty ∧ ∀ T : Finset ι, T.Nonempty →
      (∑ p ∈ T, ω p) / (c * ((min m T.card : ℕ) : ℝ) + ∑ p ∈ T, u p) ≤
        (∑ p ∈ T₀, ω p) / (c * ((min m T₀.card : ℕ) : ℝ) + ∑ p ∈ T₀, u p) := by
  sorry

/-- **Proposition 10.15(c), the worked round (`examples/governance_frontier.py` part E).** `n = 100`, `m = 6`,
`c = γ·ῑ` with `ῑ = 836971/25000000`, ninety records `10⁻⁷`, ten `10⁻⁵`, `a = 9/100000`, weight `1` for each good
record and `r` for each poor one. The common cap `a/(cm + U)` is `0.290`, whatever the weights; the ninety alone are
served at `a/(6c + 90·10⁻⁷) = 0.429`; the ninety and all hundred tie at
`r = 3,750,000/874,471 ≈ 4.29`, and all hundred and the ten alone at `r ≈ 300.9`. -/
theorem worked_weights (c : ℝ) (hc : c = 1 / 1000 * (836971 / 25000000)) :
    |9 / 100000 / (c * 6 + 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) - 290 / 1000| ≤ 1 / 2000 ∧
      |9 / 100000 / (c * 6 + 90 * (1 / 10 ^ 7)) - 429 / 1000| ≤ 1 / 2000 ∧
      (90 + 10 * (3750000 / 874471)) / (c * 6 + 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) =
        90 / (c * 6 + 90 * (1 / 10 ^ 7)) ∧
      (90 + 10 * (90 * (6 * c + 10 * (1 / 10 ^ 5)) / (10 * 90 * (1 / 10 ^ 7)))) /
          (c * 6 + 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) =
        10 * (90 * (6 * c + 10 * (1 / 10 ^ 5)) / (10 * 90 * (1 / 10 ^ 7))) / (c * 6 + 10 * (1 / 10 ^ 5)) ∧
      |90 * (6 * c + 10 * (1 / 10 ^ 5)) / (10 * 90 * (1 / 10 ^ 7)) - 3009 / 10| ≤ 1 / 20 := by
  sorry

end Weights

end PartD

/-! ## Part E. What a floor costs in hazard (Proposition 10.13) -/

section PartE

open Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Proposition 10.13 (what a floor costs in hazard): the benchmark form -/

/-- **Proposition 10.13(b), the function `Φ` of Proposition 10.6.** `Φ(θ) = c·m·θ + Σ_p` the least of
`c·(x − θ)⁺ + (u p − h p)·x` over `0 ≤ x ≤ D p`, which the tier of Proposition 10.6 attains (`Veil.tier_min`). The
same function as WP5's `Veil.RoundII.sepObj`. -/
noncomputable def benchPhi (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (θ : ℝ) : ℝ :=
  c * m * θ + ∑ p, partCost c θ (u p) (h p) (tier c θ (u p) (h p) (D p))

/-- **Proposition 10.13(b), a party's weight in `Γ`.** `(c − κ⁻)⁺` for the net own hazard `κ = u − h`. -/
noncomputable def floorWeight (c κ : ℝ) : ℝ := max (c - max (-κ) 0) 0

/-- **Proposition 10.13(b), the function minimized in the least under floors `f`.** `Φ(θ) + Σ_p (c − κ_p⁻)⁺·(f p − θ)⁺`. -/
noncomputable def floorObj (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (θ : ℝ) : ℝ :=
  benchPhi m c u h D θ + ∑ p, floorWeight c (u p - h p) * max (f p - θ) 0

/-- **Proposition 10.13, the least total hazard of Proposition 10.6 under floors `f`.** The greatest lower bound of
`totalHazard` over the plans `f ≤ e ≤ D`. -/
noncomputable def floorLeast (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) : ℝ :=
  sInf (totalHazard m c u h D '' {e | ∀ p, f p ≤ e p ∧ e p ≤ D p})

/-- **Proposition 10.13, what floors cost in hazard.** `𝒫(f)`: the least under the floors less the least over the
box. -/
noncomputable def floorPrice (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) : ℝ :=
  floorLeast m c u h D f - floorLeast m c u h D (fun _ => 0)

/-- **Proposition 10.13(b), `Φ(ν*)`.** The least of `Φ` over `θ ≥ 0`. -/
noncomputable def benchMin (m : ℕ) (c : ℝ) (u h D : ι → ℝ) : ℝ :=
  sInf (benchPhi m c u h D '' Set.Ici 0)

/-- **Proposition 10.13(b), `Γ(f)`.** The least over `θ ≥ 0` of `Φ(θ) − Φ(ν*) + Σ_p (c − κ_p⁻)⁺·(f p − θ)⁺`. -/
noncomputable def floorGamma (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) : ℝ :=
  sInf ((fun θ => benchPhi m c u h D θ - benchMin m c u h D +
    ∑ p, floorWeight c (u p - h p) * max (f p - θ) 0) '' Set.Ici 0)

/-- (helper) A party's plan under a floor `f` at the level `θ`: `f` if it is not served (`h ≤ u`), `D` if it is
served in full (`u + c < h`), else `max f (min D θ)`. -/
noncomputable def e_floorPlan (c θ u h D f : ℝ) : ℝ :=
  if h ≤ u then f else if u + c < h then D else max f (min D θ)

omit [DecidableEq ι] in

omit [DecidableEq ι] in

omit [DecidableEq ι] in

/-- **Proposition 10.13(b), the least under floors.** For `0 ≤ c`, `m ≤ n`, floors `0 ≤ f ≤ D` and a least point
`θ₀ ≥ 0` of `floorObj` (one exists: `e_floorObj_min`), the least of Proposition 10.6's total hazard over the plans
`f ≤ e ≤ D` is `Σ_p h p·D p + Σ_p κ_p⁺·f p + Φ(θ₀) + Σ_p (c − κ_p⁻)⁺·(f p − θ₀)⁺`, with `κ = u − h`, and a plan
attains it. -/
theorem floor_least (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) (θ₀ : ℝ) (hθ₀ : 0 ≤ θ₀)
    (hmin : ∀ θ : ℝ, 0 ≤ θ → floorObj m c u h D f θ₀ ≤ floorObj m c u h D f θ) :
    IsLeast (totalHazard m c u h D '' {e | ∀ p, f p ≤ e p ∧ e p ≤ D p})
      (∑ p, h p * D p + ∑ p, max (u p - h p) 0 * f p + floorObj m c u h D f θ₀) := by
  sorry

omit [DecidableEq ι] in

/-- **Proposition 10.13(b), the exact price of floors.** For the total hazard of Proposition 10.6,
`c·Top_m(e) + Σ_p κ_p e_p + Σ_p h_p D_p` with `κ = u − h`, `0 ≤ c`, `m ≤ n` and floors `0 ≤ f ≤ D`:
`𝒫(f) = Σ_p κ_p⁺ f_p + Γ(f)`, `Γ(f) ≥ 0`, and the least over `θ ≥ 0` that defines `Γ(f)` is attained. -/
theorem floor_price_exact (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) :
    floorPrice m c u h D f = ∑ p, max (u p - h p) 0 * f p + floorGamma m c u h D f ∧
      0 ≤ floorGamma m c u h D f ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ floorGamma m c u h D f = benchPhi m c u h D θ - benchMin m c u h D +
        ∑ p, floorWeight c (u p - h p) * max (f p - θ) 0 := by
  sorry

omit [DecidableEq ι] in

/-- **Proposition 10.13(b), when the floors cost only their linear part.** For `0 ≤ c`, `m ≤ n` and `0 ≤ f ≤ D`,
`Γ(f) = 0` exactly when some least point `θ ≥ 0` of `Φ` is at least every `f p` with `κ_p > −c`. -/
theorem gamma_zero_iff (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) :
    floorGamma m c u h D f = 0 ↔ ∃ θ : ℝ, 0 ≤ θ ∧
      (∀ t : ℝ, 0 ≤ t → benchPhi m c u h D θ ≤ benchPhi m c u h D t) ∧ ∀ p, -c < u p - h p → f p ≤ θ := by
  sorry

/-- **Proposition 10.13(b), every party refused.** When every `κ_p ≥ 0` (`h p ≤ u p`), for `0 ≤ c`, `m ≤ n` and
`0 ≤ f ≤ D`, `Γ(f) = c·Top_m(f)`. -/
theorem gamma_all_refused (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) (hall : ∀ p, h p ≤ u p) :
    floorGamma m c u h D f = c * topSum m f := by
  sorry

/-- **Proposition 10.13(c), a common floor.** For the total hazard of Proposition 10.6 with `0 ≤ c`, `m ≤ n`, and a
common floor `0 ≤ φ ≤ min_p D_p`, the floor costs exactly `φ·(Σ_p κ_p⁺ + min(s₀⁺, Σ_{p: κ_p > −c} (c − κ_p⁻)))`, with
`κ = u − h` and `s₀ = c·m − c·#{p : κ_p ≤ −c} + Σ_{p: −c < κ_p < 0} κ_p`, the slope of `Φ` at `0`. -/
theorem common_floor_price (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (φ : ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hφ : 0 ≤ φ) (hφD : ∀ p, φ ≤ D p) :
    floorPrice m c u h D (fun _ => φ) = φ * (∑ p, max (u p - h p) 0 +
      min (max (c * m - c * ((Finset.univ.filter fun p => u p - h p ≤ -c).card : ℝ) +
          ∑ p ∈ Finset.univ.filter (fun p => -c < u p - h p ∧ u p - h p < 0), (u p - h p)) 0)
        (∑ p ∈ Finset.univ.filter (fun p => -c < u p - h p), (c - max (-(u p - h p)) 0))) := by
  sorry

/-! ### Proposition 10.13(a): the subgradient bound and the top-m correction -/

omit [DecidableEq ι] in

omit [DecidableEq ι] in
/-- **Proposition 10.13(a), the subgradient bound.** Let `H` have a subgradient `g` at a plan `e*` of the box
`0 ≤ e ≤ D` (`H e ≥ H e* + g·(e − e*)` for every `e`) with `g·(e − e*) ≥ 0` on the box (so `e*` is a least plan;
that a convex `H` has such a `g` at a least plan is cited from convex analysis, and for `H_λ` it is built by
`riskHazard_subgrad`). Then for floors `f` every plan `f ≤ e ≤ D` has
`H(e) − H(e*) ≥ Σ_{p: g_p > 0} g_p f_p` (no sign premise on `f` is needed), so `𝒫(f) ≥ Σ_{p: g_p > 0} g_p f_p`. -/
theorem floor_price_subgradient (H : (ι → ℝ) → ℝ) (D f es g : ι → ℝ) (hes : ∀ p, 0 ≤ es p ∧ es p ≤ D p)
    (hsub : ∀ e, H es + ∑ p, g p * (e p - es p) ≤ H e)
    (hopt : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → 0 ≤ ∑ p, g p * (e p - es p))
    (e : ι → ℝ) (he : ∀ p, f p ≤ e p ∧ e p ≤ D p) :
    ∑ p, max (g p) 0 * f p ≤ H e - H es := by
  sorry

omit [DecidableEq ι] in
/-- **Proposition 10.13(a), equality where `H` is affine.** If moreover `H(e) = H(e*) + g·(e − e*)` on the box, the
plan that serves `f_p` where `g_p > 0` and `max(f_p, e*_p)` elsewhere lies in `[f, D]` and has
`H − H(e*) = Σ_{p: g_p > 0} g_p f_p`: the bound of `floor_price_subgradient` is the price. -/
theorem floor_price_affine (H : (ι → ℝ) → ℝ) (D f es g : ι → ℝ) (hes : ∀ p, 0 ≤ es p ∧ es p ≤ D p)
    (haff : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → H e = H es + ∑ p, g p * (e p - es p))
    (hopt : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → 0 ≤ ∑ p, g p * (e p - es p))
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) :
    (∀ p, f p ≤ (if 0 < g p then f p else max (f p) (es p)) ∧
        (if 0 < g p then f p else max (f p) (es p)) ≤ D p) ∧
      H (fun p => if 0 < g p then f p else max (f p) (es p)) - H es = ∑ p, max (g p) 0 * f p := by
  sorry

/-- **Proposition 10.13(a), the subgradients of Top_m.** Let `w ∈ [0, 1]ⁿ` with `Σ w = m ≤ n`, `w_p = 1` where `v_p`
lies above a level `t` and `w_p = 0` where it lies below (for `t` the `m`-th largest entry: the weights the
proposition describes). Then `Top_m(v) = Σ_p w_p v_p` and, for every `x`, `Top_m(x) ≥ Top_m(v) + Σ_p w_p (x_p − v_p)`. -/
theorem topSum_subgrad (m : ℕ) (v w : ι → ℝ) (t : ℝ) (hm : m ≤ Fintype.card ι) (hw0 : ∀ p, 0 ≤ w p)
    (hw1 : ∀ p, w p ≤ 1) (hsum : ∑ p, w p = m) (habove : ∀ p, t < v p → w p = 1)
    (hbelow : ∀ p, v p < t → w p = 0) :
    topSum m v = ∑ p, w p * v p ∧ ∀ x : ι → ℝ, topSum m v + ∑ p, w p * (x p - v p) ≤ topSum m x := by
  sorry

/-- **Proposition 10.13(a), the subgradient of `H_λ` with the top-`m` correction.** For the worst-case total hazard
`H_λ = riskHazard` of Proposition 10.7, a plan `e*`, and top-`m` weights `w` of the adversarial entries
`v_p = γ(ῑ e*_p + λ_p(D_p − e*_p))` at `e*` (as in `topSum_subgrad`), `g_p = κ_p + γ(ῑ − λ_p)·w_p` with
`κ_p = u_p − λ_p u°_p` is a subgradient: `H_λ(e) ≥ H_λ(e*) + Σ_p g_p (e_p − e*_p)` for every `e`. -/
theorem riskHazard_subgrad (m : ℕ) (g ib : ℝ) (lam u uo D es w : ι → ℝ) (t : ℝ) (hm : m ≤ Fintype.card ι)
    (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) (hsum : ∑ p, w p = m)
    (habove : ∀ p, t < g * (ib * es p + lam p * (D p - es p)) → w p = 1)
    (hbelow : ∀ p, g * (ib * es p + lam p * (D p - es p)) < t → w p = 0) (e : ι → ℝ) :
    riskHazard m g ib lam u uo D es +
        ∑ p, (u p - lam p * uo p + g * (ib - lam p) * w p) * (e p - es p) ≤
      riskHazard m g ib lam u uo D e := by
  sorry

/-! ### Proposition 10.13, the worked numbers -/

/-- **Table 14.1's floor priced (Section 10, after Proposition 10.13; `examples/governance_frontier.py` part B).** Two
parties, unit demands, `m = n = 2`, `γ = 1/10`, `ῑ = 1/5`, `λ = (1, 1/10)`, own hazards `u = (0, 0)` inside and
`u° = (0, 1/100)` outside: `H_λ(e) = 111/1000 − (2/25)e₁ + (9/1000)e₂` (affine, since `Top_2` of two entries is their
sum); its least over the box is `31/1000`; under a floor of `1/2` for the second party the least is
`31/1000 + 9/2000` (the floor costs `9/2000` a round over every route); and the ledger's charge
`γῑ·Top_2(e) + Σ u e` rises from `1/50` at the least plan `(1, 0)` to `3/100` at `(1, 1/2)`. -/
theorem worked_table151_floor :
    (∀ e : Fin 2 → ℝ, riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] ![0, 0] ![0, 1 / 100] ![1, 1] e =
        111 / 1000 - 2 / 25 * e 0 + 9 / 1000 * e 1) ∧
      IsLeast ((riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] ![0, 0] ![0, 1 / 100] ![1, 1]) ''
        {e | ∀ p, 0 ≤ e p ∧ e p ≤ ![1, 1] p}) (31 / 1000) ∧
      IsLeast ((riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] ![0, 0] ![0, 1 / 100] ![1, 1]) ''
        {e | ∀ p, ![0, 1 / 2] p ≤ e p ∧ e p ≤ ![1, 1] p}) (31 / 1000 + 9 / 2000) ∧
      hazard 2 (1 / 10 * (1 / 5)) ![0, 0] ![1, 0] = 1 / 50 ∧
      hazard 2 (1 / 10 * (1 / 5)) ![0, 0] ![1, 1 / 2] = 3 / 100 := by
  sorry

/-- **The installation's floor priced (Section 10, after Proposition 10.13; `examples/governance_frontier.py` parts A
and B).** Six parties, `m = 2`, `γ = 1/1000`, `ῑ = 0.06`, `λ = 0.1`, five records at `10⁻⁷` and the sixth at
`9 × 10⁻⁵`, `u° = u`, unit demands. With top-`2` weights `(1/5, …, 1/5, 1)` at the least plan `e*` (serve the five),
the sixth party's subgradient entry is `g₆ = 8.1 × 10⁻⁵ − 4 × 10⁻⁵ = 4.1 × 10⁻⁵`: its net own hazard less the
top-`m` correction, about half of it. Every plan has `H_λ ≥ H* = 1.695 × 10⁻⁴` (attained at `e*`); under a floor of
`1/2` for the sixth party every plan has `H_λ ≥ H* + g₆/2 = H* + 2.05 × 10⁻⁵`, attained by serving it `1/2`, which is
`12%` of `H*`; and the ledger's charge `γῑ·Top_2(e) + Σ u e` rises from `1.205 × 10⁻⁴` to `1.655 × 10⁻⁴`. -/
theorem worked_installation_floor :
    (9 / 10 ^ 5 - 1 / 10 * (9 / 10 ^ 5) : ℝ) = 81 / 10 ^ 6 ∧
      (9 / 10 ^ 5 - 1 / 10 * (9 / 10 ^ 5) + 1 / 1000 * (6 / 100 - 1 / 10) * 1 : ℝ) = 41 / 10 ^ 6 ∧
      sixHazard (6 / 100) (1 / 10) serveFive = 1695 / 10 ^ 7 ∧
      (∀ e : Fin 6 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) → 1695 / 10 ^ 7 + 41 / 10 ^ 6 * e 5 ≤
        sixHazard (6 / 100) (1 / 10) e) ∧
      sixHazard (6 / 100) (1 / 10) (fun p => if p.val < 5 then 1 else 1 / 2) = 1695 / 10 ^ 7 + 205 / 10 ^ 7 ∧
      (205 / 10 ^ 7) / (1695 / 10 ^ 7 : ℝ) ∈ Set.Ico (115 / 1000) (125 / 1000) ∧
      hazard 2 (1 / 1000 * (6 / 100)) recSix serveFive = 1205 / 10 ^ 7 ∧
      hazard 2 (1 / 1000 * (6 / 100)) recSix (fun p => if p.val < 5 then 1 else 1 / 2) = 1655 / 10 ^ 7 := by
  sorry

end PartE

/-! ## Part F. Leftover numbers of Sections 7, 12 and 13 (rebuild tails, majority panel, the move box, delayed review, the hold) -/

section PartF

/-! ## Part F. Binomial and hypergeometric tails of Section 12, computed exactly -/

/-- **The binomial tail.** `P[Bin(n, q) ≥ z]`: the sum over `j` from `z` to `n` of `C(n, j)·q^j·(1 − q)^(n − j)`. -/
noncomputable def binTail (n z : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), if z ≤ j then (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) else 0

/-- (helper) The binomial coefficient through the descending factorial, which the kernel evaluates in linear time. -/
def f_cho (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- (helper) The binomial tail at `q = (A − B)/A`, cleared of its denominator `A^n`. -/
def f_tailN (n z A B : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), if z ≤ j then f_cho n j * (A - B) ^ j * B ^ (n - j) else 0

set_option maxRecDepth 100000 in

/-- **Seats rebuilt before they fail (Section 12, `examples/proactive.py`).** Each of `100` seats is compromised in a
round with chance `p = 10⁻³`, independently, and stays so until it is rebuilt. Without rebuilding, after `1,000`
rounds the chance that `34` or more (the harmful level of a quorum of `67`) are compromised is
`P[Bin(100, 1 − (1 − p)^1000) ≥ 34] ≥ 1 − 10⁻⁹` ("almost surely"). Rebuilt at least every `W` rounds, a seat is
compromised at any time with chance at most `1 − (1 − p)^W`, and the tail `P[Bin(100, 1 − (1 − p)^W) ≥ 34]` lies in
`[1.84, 1.85] × 10⁻¹¹` at `W = 100` and in `[2.62, 2.63] × 10⁻⁴²` at `W = 10`, so the union bound over `1,000` rounds
is in `[1.84, 1.85] × 10⁻⁸` (within the paper's `1.9 × 10⁻⁸`) and in `[2.62, 2.63] × 10⁻³⁹` (the paper's
`2.6 × 10⁻³⁹`, rounded). The binomial law of
the count and the union bound are the paper's model (`Veil.Effects.rebuilt_seat_le` gives the per-seat bound); the
tails are computed here exactly. -/
theorem worked_rebuild_tails :
    (((10 ^ 9 - 1 : ℕ) : ℝ) / (10 ^ 9 : ℕ)) ≤ binTail 100 34 (1 - (999 / 1000 : ℝ) ^ 1000) ∧
      ((184 : ℕ) : ℝ) / (10 ^ 13 : ℕ) ≤ binTail 100 34 (1 - (999 / 1000 : ℝ) ^ 100) ∧
      binTail 100 34 (1 - (999 / 1000 : ℝ) ^ 100) ≤ ((185 : ℕ) : ℝ) / (10 ^ 13 : ℕ) ∧
      ((262 : ℕ) : ℝ) / (10 ^ 44 : ℕ) ≤ binTail 100 34 (1 - (999 / 1000 : ℝ) ^ 10) ∧
      binTail 100 34 (1 - (999 / 1000 : ℝ) ^ 10) ≤ ((263 : ℕ) : ℝ) / (10 ^ 44 : ℕ) := by
  sorry

/-- **The hypergeometric weight of Section 12's pool.** A panel of `k` distinct seats drawn from the `95` eligible
seats, `32` of them the adversary's, holds `a` adversarial seats with chance `C(32, a)·C(63, k − a)/C(95, k)`. -/
noncomputable def poolHyp (k a : ℕ) : ℝ :=
  (Nat.choose 32 a : ℝ) * (Nat.choose 63 (k - a) : ℝ) / (Nat.choose 95 k : ℝ)

/-- **A threshold panel's escape chance in Section 12's pool (`examples/threshold_panels.py`, Part 3).** A panel of
`k` seats drawn without replacement that acts when at most `r` refuse lets an attempt through in a blind round
(chance `s = 1/100`) and otherwise when its adversarial seats (which pass every attempt) and the honest seats that
pass (each with chance `1/10`, independently) number at least `k − r`. -/
noncomputable def poolEscape (k r : ℕ) : ℝ :=
  1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (k + 1), poolHyp k a * binTail (k - a) (k - r - a) (1 / 10)

/-- **A threshold panel's refusal of honest actions in Section 12's pool (`examples/threshold_panels.py`).** The
adversarial seats refuse every honest request and each honest seat refuses one with chance `1/100`, independently;
the panel refuses when more than `r` refuse. -/
noncomputable def poolRefusal (k r : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), poolHyp k a * binTail (k - a) (r + 1 - a) (1 / 100)

/-- (helper) A pool sum cleared of its denominators. -/
def f_poolN (k : ℕ) (z : ℕ → ℕ) (A B : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (k + 1), f_cho 32 a * f_cho 63 (k - a) * f_tailN (k - a) (z a) A B * A ^ a

/-- **The majority panel under the bottleneck's draw (Section 12, after Proposition 12.9; `examples/threshold_panels.py`,
Part 3).** In the pool of `95` seats of which the adversary holds `32`, a panel of `61` drawn without replacement that
acts when `31` pass lets an attempt through with chance in `[0.0271, 0.0272]` (the paper's `0.027`, blind rounds
included); one that acts when `33` pass, with chance in `[0.01249, 0.01250]` (the paper's `0.0125`), and it refuses
an honest action with chance in `[3.56, 3.57] × 10⁻⁴` (the paper's `0.04%`). The independence of honest seats outside
blind rounds is the premise of Proposition 7.5, as the paper says; the chances under it are computed here exactly. -/
theorem worked_majority_draw :
    (271 / 10000 : ℝ) ≤ poolEscape 61 30 ∧ poolEscape 61 30 ≤ 272 / 10000 ∧
      (1249 / 100000 : ℝ) ≤ poolEscape 61 28 ∧ poolEscape 61 28 ≤ 1250 / 100000 ∧
      (356 / 10 ^ 6 : ℝ) ≤ poolRefusal 61 28 ∧ poolRefusal 61 28 ≤ 357 / 10 ^ 6 := by
  sorry

/-- **Proposition 7.3(a)'s bound in Section 12's pool (`examples/threshold_panels.py`, Part 1).** Unanimous panels of
`k` distinct seats from the `95` eligible, `32` of them the adversary's; the bound prices the draw without replacement
from plant moments: `Σ_j C(k, j)·q_k^(k − j)·π_j` with `q_k = 32/(95 − k + 1)` and the moments of `j` distinct honest
seats `π_j = C(63, j)/C(95, j)·(s + (1 − s)·t^j)` (`π_0 = 1`), `s = 1/100`, `t = 1/10`. -/
noncomputable def poolBound73 (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (32 / (95 - k + 1 : ℝ)) ^ (k - j) *
    (if j = 0 then 1 else (Nat.choose 63 j : ℝ) / (Nat.choose 95 j : ℝ) * (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ j))

/-- **Seven authorizers by the bound of Proposition 7.3 (Section 12, after Proposition 12.9).** With the target
`15/1000`, the bound exceeds the target for one to six authorizers and meets it at seven: the least `k` is `7`. -/
theorem worked_seven_by_bound :
    (∀ k ∈ Finset.Icc 1 6, (15 / 1000 : ℝ) < poolBound73 k) ∧ poolBound73 7 ≤ 15 / 1000 := by
  sorry

/-- **The move on a box, composed (Section 13, after Proposition 13.6; `examples/spillover.py`, parts A and D).** A
review moved from the second authorizer of one class to the third of another, where the potency-weighted exposure is
`R` times as large, lowers the certified hazard at a point `(ρ_A, s)` exactly when
`R·(ῑ(2) − ῑ(3)) > ῑ(1) − ῑ(2)` (Proposition 13.6(1)). On the box `ρ_A ∈ [0.12, 0.154]`, `s ∈ [0, 1/100]`:
(1) at the box's corner, where the least-hazard rule evaluates, it does so exactly when `R > 500/77 = 6.49`;
(2) it does so at every point of the box exactly when `R > 25/3 = 8.33`; (3) the lower end of the new saving beats the
upper end of the displaced one exactly when `R` exceeds the ratio of the two ends, `10.39`. -/
theorem move_box_thresholds (R : ℝ) :
    (R * (Effects.escBound (1 / 100) (154 / 1000) 2 - Effects.escBound (1 / 100) (154 / 1000) 3) >
        Effects.escBound (1 / 100) (154 / 1000) 1 - Effects.escBound (1 / 100) (154 / 1000) 2 ↔ 500 / 77 < R) ∧
      ((∀ ρ ∈ Set.Icc (12 / 100 : ℝ) (154 / 1000), ∀ s ∈ Set.Icc (0 : ℝ) (1 / 100),
          R * (Effects.escBound s ρ 2 - Effects.escBound s ρ 3) > Effects.escBound s ρ 1 - Effects.escBound s ρ 2) ↔
        25 / 3 < R) ∧
      (R * ((1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100)) > (1 - 0) * (154 / 1000) * (1 - 154 / 1000) ↔
        (154 / 1000) * (1 - 154 / 1000) / ((1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100)) < R) ∧
      |(154 / 1000 : ℝ) * (1 - 154 / 1000) / ((1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100)) - 1039 / 100| ≤
        5 / 1000 := by
  sorry

/-- **What the gain on the whole class omits (Section 13, after the proposition on added review; the rearranged
identity).** In class `j`, `−(ῑ_j − ῑ'_j)(e − z) + (λ̄_A − ῑ_j)z = −(ῑ_j − ῑ'_j)e + (λ̄_A − ῑ'_j)z`; and for
`ῑ'_j ≤ ῑ_j` the positive part that `H_D` charges a delayed unit, `(λ̄_A − ῑ'_j)⁺` against `(λ̄_A − ῑ_j)⁺`, is more
by at most `ῑ_j − ῑ'_j`, and by exactly that when `λ̄_A ≥ ῑ_j` (only then, when `ῑ'_j < ῑ_j`). -/
theorem delayed_charge_coefficient (ι ι' lam e z : ℝ) (hι : ι' ≤ ι) :
    -(ι - ι') * (e - z) + (lam - ι) * z = -(ι - ι') * e + (lam - ι') * z ∧
      max (lam - ι') 0 - max (lam - ι) 0 ≤ ι - ι' ∧
      (ι ≤ lam → max (lam - ι') 0 - max (lam - ι) 0 = ι - ι') ∧
      (ι' < ι → max (lam - ι') 0 - max (lam - ι) 0 = ι - ι' → ι ≤ lam) := by
  sorry

/-- **At `f_out = 1` the test does not depend on `γ` (Section 13, after the proposition on added review).** With
`u°_p = u_p + γ·f_out` and `f_out = 1`, `u°_p − u_p = γ`; then the gain `γ·G₁`, the delayed term `γ·D₁` and the own
term `(u°_p − u_p)·O₁ = γ·O₁` all carry `γ`, and for every `γ > 0` the review pays (`G > H_D + H_O`) exactly when
`G₁ > D₁ + O₁`. -/
theorem outside_test_free_of_gamma (γ u G₁ D₁ O₁ : ℝ) (hγ : 0 < γ) :
    (u + γ * 1) - u = γ ∧ (γ * G₁ > γ * D₁ + ((u + γ * 1) - u) * O₁ ↔ G₁ > D₁ + O₁) := by
  sorry

/-- **Review paid for by delaying honest work, worked (Section 13, after the proposition on added review;
`examples/spillover.py`, part C).** Section 10's round (`k = 2`, `γ = 1/1000`, `m = 6`, `n = 100`, `a = 9 × 10⁻⁵`,
`U = 1.09 × 10⁻⁴`, common cap `θ = a/(6γῑ(2) + U)`), half of every party's exposure in class `A`, a third authorizer
on class `A`. Writing `v₃ = ῑ(2) − ῑ(3)` and `G₁ = 6θ/2·v₃` (the gain over `γ`): `G = γG₁ = 1.73 × 10⁻⁵`; the review
adds `100θ/2 = 14.5` units of review work. With `λ̄_A = 1` a delayed unit spread evenly costs `(1 − ῑ(2))·6/100`
(over `γ`), so the review pays while the delay of the other class is below `G₁/((1 − ῑ(2))·6/100) = 0.30` units, and of
class `A`'s own work below `G₁/((1 − ῑ(2) + v₃)·6/100) = 0.29`. With `λ̄_A ≤ ῑ` the limits are `G₁/ℓ`, `17.3` and
`1.7` for added leave chances `ℓ = 10⁻³, 10⁻²` (the first more than the class holds), and for class `A`'s own work
`G₁/(ℓ + v₃·6/100)`, `7.9` and `1.5`, and at `ℓ = 0` exactly the `14.5` units the class holds. At `0.295` delayed units
of class `A` with `λ̄_A = 1`, the gain on the whole class exceeds `H_D` by `G₁ − (1 − ῑ(2))·(6/100)·0.295 =
2.0 × 10⁻⁴` (over `γ`), while the certified hazard rises by `−G₁ + (1 − ῑ(3))·(6/100)·0.295 = 1.5 × 10⁻⁴`. -/
theorem worked_delayed_review (i2 i3 θ v3 G1 : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hi3 : i3 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3)
    (hθ : θ = 9 / 10 ^ 5 / (1 / 1000 * i2 * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)))) (hv : v3 = i2 - i3)
    (hG : G1 = 6 * θ / 2 * v3) :
    |1 / 1000 * G1 - 173 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧ |100 * θ / 2 - 145 / 10| ≤ 5 / 100 ∧
      |G1 / ((1 - i2) * (6 / 100)) - 30 / 100| ≤ 5 / 1000 ∧
      |G1 / ((1 - i2 + v3) * (6 / 100)) - 29 / 100| ≤ 5 / 1000 ∧
      |G1 / (1 / 1000) - 173 / 10| ≤ 5 / 100 ∧ |G1 / (1 / 100) - 17 / 10| ≤ 5 / 100 ∧
      |G1 / (1 / 1000 + v3 * (6 / 100)) - 79 / 10| ≤ 5 / 100 ∧
      |G1 / (1 / 100 + v3 * (6 / 100)) - 15 / 10| ≤ 5 / 100 ∧
      G1 / (v3 * (6 / 100)) = 100 * θ / 2 ∧
      |G1 - (1 - i2) * (6 / 100) * (295 / 1000) - 2 / 10 ^ 4| ≤ 5 / 10 ^ 6 ∧
      |-G1 + (1 - i3) * (6 / 100) * (295 / 1000) - 15 / 10 ^ 5| ≤ 5 / 10 ^ 6 := by
  sorry

/-- **The hold's factor at three authorizers (Proposition 7.17; `examples/hold.py`).** With three authorizers, two
seats on each plant's panel and three plants a batch (`k = 3`, `k_P = 2`, `P = 3`) and `q̄ = 6/100`, a round in state
`θ` escapes with chance `(q̄ + (1 − q̄)θ)³·(1 − ((1 − q̄)θ)²)³`. -/
noncomputable def holdFactor3 (θ : ℝ) : ℝ :=
  (6 / 100 + (1 - 6 / 100) * θ) ^ 3 * (1 - ((1 - 6 / 100) * θ) ^ 2) ^ 3

/-- **The hold's own escape bounds (Section 7, after Proposition 7.17, worked example; `examples/hold.py`).** Over
states `θ ∈ [1/10, 1]` the factor `G_P` at `k = 3` lies in `[0.07707, 0.07709]` (at most `0.42558³` everywhere, and at
least its value at `θ = 0.5933`); at `k = 2` it lies in `[0.132922, 0.1329232]` (`worked_hold_floor`). Under any law of
states with chance at most `s = 1/100` above `θ = 1/10`, the hold's escape bound `s·G_P + (1 − s)·ρ_A^k`
(`ρ_A = 77/500`) is then in `[0.00435, 0.00445)` at `k = 3` (the paper's `0.0044`) and in `[0.02475, 0.02485)` at
`k = 2` (the paper's `0.0248`), for every `G_P` in those ranges. The bound `s·G_P + (1 − s)ρ_A^k` for any such law is
the script's (Proposition 7.17's grey states); its values are certified here. -/
theorem worked_hold_escape :
    (∀ θ : ℝ, 1 / 10 ≤ θ → θ ≤ 1 → holdFactor3 θ ≤ (42558 / 100000) ^ 3) ∧
      7707 / 100000 ≤ holdFactor3 (5933 / 10000) ∧ ((42558 : ℝ) / 100000) ^ 3 ≤ 7709 / 100000 ∧
      (∀ G : ℝ, 7707 / 100000 ≤ G → G ≤ 7709 / 100000 →
        435 / 100000 ≤ 1 / 100 * G + (1 - 1 / 100) * (77 / 500) ^ 3 ∧
          1 / 100 * G + (1 - 1 / 100) * (77 / 500) ^ 3 < 445 / 100000) ∧
      (∀ G : ℝ, 132922 / 10 ^ 6 ≤ G → G ≤ 1329232 / 10 ^ 7 →
        2475 / 100000 ≤ 1 / 100 * G + (1 - 1 / 100) * (77 / 500) ^ 2 ∧
          1 / 100 * G + (1 - 1 / 100) * (77 / 500) ^ 2 < 2485 / 100000) := by
  sorry

end PartF

end Veil.Frontier
