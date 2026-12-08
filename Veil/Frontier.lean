/-
veil: W13, the frontier of what the package checks. PROOFS, 5 December 2026.
The definitions and statements are those of statements/Frontier_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a
replay.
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

/-- (helper) A sum over `Fin 100` of a function of the index is a sum over `range 100`, split at `50` and `90`. -/
theorem a_sum_fin100 (g : ℕ → ℝ) :
    ∑ p : Fin 100, g p.val =
      ∑ i ∈ Finset.range 50, g i + ∑ i ∈ Finset.range 40, g (50 + i) + ∑ i ∈ Finset.range 10, g (90 + i) := by
  rw [Fin.sum_univ_eq_sum_range g 100, show (100 : ℕ) = 50 + (40 + 10) by rfl, Finset.sum_range_add,
    Finset.sum_range_add]
  simp only [add_assoc, show ∀ x : ℕ, 50 + (40 + x) = 90 + x from fun x => by omega]

/-- (helper) A sum over `Fin 100` of a step function with steps at `50` and `90`. -/
theorem a_sum3 (A B C : ℝ) :
    ∑ p : Fin 100, (if p.val < 50 then A else if p.val < 90 then B else C) = 50 * A + 40 * B + 10 * C := by
  rw [a_sum_fin100 (fun i => if i < 50 then A else if i < 90 then B else C)]
  have h1 : ∑ i ∈ Finset.range 50, (if i < 50 then A else if i < 90 then B else C) = 50 * A := by
    rw [Finset.sum_congr rfl (g := fun _ => A) (fun i hi => by simp [Finset.mem_range.mp hi])]
    simp
  have h2 : ∑ i ∈ Finset.range 40, (if 50 + i < 50 then A else if 50 + i < 90 then B else C) = 40 * B := by
    rw [Finset.sum_congr rfl (g := fun _ => B) (fun i hi => by
      have := Finset.mem_range.mp hi
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))])]
    simp
  have h3 : ∑ i ∈ Finset.range 10, (if 90 + i < 50 then A else if 90 + i < 90 then B else C) = 10 * C := by
    rw [Finset.sum_congr rfl (g := fun _ => C) (fun i hi => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))])]
    simp
  rw [h1, h2, h3]

/-- (helper) **Top_m is at least every weighted sum with weights in `[0, 1]` that add to `m`** (the dual side of the
linear-programming form of Top_m). -/
theorem a_topSum_ge_weighted {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (v w : ι → ℝ)
    (hm : m ≤ Fintype.card ι) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) (hsum : ∑ p, w p = m) :
    ∑ p, w p * v p ≤ topSum m v := by
  obtain ⟨θ, hθ⟩ := topSum_eq_lp m v hm
  rw [hθ]
  have hpt : ∀ p, w p * v p ≤ w p * θ + max (v p - θ) 0 := by
    intro p
    rcases le_total 0 (v p - θ) with h | h
    · rw [max_eq_left h]; nlinarith [hw1 p]
    · rw [max_eq_right h]; nlinarith [hw0 p]
  calc ∑ p, w p * v p ≤ ∑ p, (w p * θ + max (v p - θ) 0) := Finset.sum_le_sum fun p _ => hpt p
    _ = m * θ + ∑ p, max (v p - θ) 0 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum]

/-- (helper) If `m` parties of a set `A` each hold `c` and no party holds more, Top_m is `m·c`. -/
theorem a_topSum_eq_of_cap {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (v : ι → ℝ) (c : ℝ) (A : Finset ι)
    (hA : A.card = m) (hAc : ∀ p ∈ A, v p = c) (hcap : ∀ p, v p ≤ c) : topSum m v = m * c := by
  have hm : m ≤ Fintype.card ι := hA ▸ Finset.card_le_univ A
  apply le_antisymm (topSum_le_of_cap m v c hm hcap)
  have h := le_topSum m v A hA
  rw [Finset.sum_congr rfl hAc, Finset.sum_const, hA, nsmul_eq_mul] at h
  exact h

/-- (helper) The six parties `50, …, 55`. -/
def a_six : Finset (Fin 100) :=
  (Finset.univ : Finset (Fin 6)).map ⟨fun i => ⟨50 + i.val, by omega⟩, fun i j h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩

/-- (helper) `a_six` has six members. -/
theorem a_six_card : a_six.card = 6 := by simp [a_six]

/-- (helper) Every member of `a_six` is at least `50`. -/
theorem a_six_ge (p : Fin 100) (hp : p ∈ a_six) : ¬ p.val < 50 := by
  simp only [a_six, Finset.mem_map, Finset.mem_univ, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  show ¬ 50 + i.val < 50
  omega

/-! ### The worked round's records -/

/-- Section 10's worked records: ninety parties at `10⁻⁷` and ten at `10⁻⁵`. -/
noncomputable def recW (p : Fin 100) : ℝ := if p.val < 90 then 1 / 10 ^ 7 else 1 / 10 ^ 5

/-- (helper) The records as a step function with steps at `50` and `90`. -/
theorem a_recW_eq (p : Fin 100) :
    recW p = if p.val < 50 then 1 / 10 ^ 7 else if p.val < 90 then 1 / 10 ^ 7 else 1 / 10 ^ 5 := by
  unfold recW; split_ifs <;> first | rfl | omega

/-- (helper) Records are positive. -/
theorem a_recW_pos (p : Fin 100) : 0 < recW p := by unfold recW; split_ifs <;> norm_num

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
  -- the six substitutable parties `50, …, 55`
  set A : Finset (Fin 100) := a_six with hAdef
  have hA : A.card = 6 := a_six_card
  have hAsub : ∀ p ∈ A, ¬ p.val < 50 := a_six_ge
  -- the own term, split into the floor's constant and the slack
  have hown : ∀ e : Fin 100 → ℝ, ∑ p, (recW p * e p + lamSplit p * (recW p + 1 / 1000) * (1 - e p)) =
      (40 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) +
        ∑ p, (if p.val < 50 then recW p * e p else 1 / 1000 * (1 - e p)) := by
    intro e
    have hc : ∑ p : Fin 100, (if p.val < 50 then (0 : ℝ) else recW p) = 40 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5) := by
      rw [Finset.sum_congr rfl (g := fun p : Fin 100 =>
        if p.val < 50 then (0 : ℝ) else if p.val < 90 then 1 / 10 ^ 7 else 1 / 10 ^ 5) (fun p _ => by
          rw [a_recW_eq]; split_ifs <;> rfl), a_sum3]
      ring
    rw [← hc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold lamSplit
    split_ifs <;> ring
  -- the lower bound
  have hlow : ∀ e : Fin 100 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      6 * (1 / 1000) * ib + (40 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) +
          ∑ p, (if p.val < 50 then recW p * e p else 1 / 1000 * (1 - e p)) ≤
        riskHazard 6 (1 / 1000) ib lamSplit recW (fun p => recW p + 1 / 1000) (fun _ => 1) e := by
    intro e he
    unfold riskHazard
    rw [hown e]
    have hT : 6 * (1 / 1000) * ib ≤
        topSum 6 (fun p => 1 / 1000 * (ib * e p + lamSplit p * (1 - e p))) := by
      have h := le_topSum 6 (fun p => 1 / 1000 * (ib * e p + lamSplit p * (1 - e p))) A hA
      have hge : ∀ p ∈ A, 1 / 1000 * ib ≤ 1 / 1000 * (ib * e p + lamSplit p * (1 - e p)) := by
        intro p hp
        have hl : lamSplit p = 1 := by unfold lamSplit; rw [ite_eq_right_of_eq_false _ _ (eq_false (hAsub p hp))]
        rw [hl]
        have h3 : ib * e p + 1 * (1 - e p) = ib + (1 - ib) * (1 - e p) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.2 hib1) (sub_nonneg.2 (he p).2))) (by norm_num)
      have h2 := Finset.sum_le_sum hge
      rw [Finset.sum_const, hA, nsmul_eq_mul] at h2
      push_cast at h2
      linarith
    linarith
  refine ⟨hlow, ?_, ?_⟩
  · unfold riskHazard
    rw [hown serveSubst]
    have hs : ∑ p : Fin 100, (if p.val < 50 then recW p * serveSubst p else 1 / 1000 * (1 - serveSubst p)) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      unfold serveSubst
      split_ifs <;> ring
    have hT : topSum 6 (fun p => 1 / 1000 * (ib * serveSubst p + lamSplit p * (1 - serveSubst p))) =
        6 * (1 / 1000 * ib) := by
      apply a_topSum_eq_of_cap 6 _ _ A hA
      · intro p hp
        simp only [serveSubst, lamSplit, ite_eq_right_of_eq_false _ _ (eq_false (hAsub p hp))]
        ring
      · intro p
        simp only [serveSubst, lamSplit]
        split_ifs
        · have : (0 : ℝ) ≤ 1 / 1000 * ib := by positivity
          linarith
        · linarith
    rw [hs, hT]
    ring
  · intro e he hle
    have h := hlow e he
    have hsl : ∑ p : Fin 100, (if p.val < 50 then recW p * e p else 1 / 1000 * (1 - e p)) ≤ 0 := by linarith
    have hnn : ∀ p : Fin 100, 0 ≤ (if p.val < 50 then recW p * e p else 1 / 1000 * (1 - e p)) := by
      intro p
      split_ifs
      · exact mul_nonneg (a_recW_pos p).le (he p).1
      · exact mul_nonneg (by norm_num) (sub_nonneg.2 (he p).2)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hnn p)).mp
      (le_antisymm hsl (Finset.sum_nonneg fun p _ => hnn p))
    funext p
    have hp := hz p (Finset.mem_univ p)
    unfold serveSubst
    split_ifs at hp ⊢ with h50
    · rcases mul_eq_zero.mp hp with h0 | h0
      · exact absurd h0 (a_recW_pos p).ne'
      · exact h0
    · linarith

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
  have hib0 : 0 ≤ ib := by rw [hib]; norm_num
  have hU : ∑ p : Fin 100, recW p = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5) := by
    rw [Finset.sum_congr rfl (fun p _ => a_recW_eq p), a_sum3]; ring
  have hserve : riskHazard 6 (1 / 1000) ib lamSplit recW (fun p => recW p + 1 / 1000) (fun _ => 1) (fun _ => 1) =
      6 * (1 / 1000 * ib) + 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5) := by
    unfold riskHazard
    have hT : topSum 6 (fun p : Fin 100 => 1 / 1000 * (ib * 1 + lamSplit p * (1 - 1))) = 6 * (1 / 1000 * ib) := by
      simp only [sub_self, mul_zero, add_zero, mul_one]
      rw [topSum_const 6 _ (by simp)]
      push_cast; ring
    rw [hT, Finset.sum_congr rfl (g := recW) (fun p _ => by ring), hU]
    ring
  have hrefuse : riskHazard 6 (1 / 1000) ib lamSplit recW (fun p => recW p + 1 / 1000) (fun _ => 1) (fun _ => 0) =
      6 * (1 / 1000) + (40 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5) + 50 * (1 / 1000)) := by
    unfold riskHazard
    have hT : topSum 6 (fun p : Fin 100 => 1 / 1000 * (ib * 0 + lamSplit p * (1 - 0))) = 6 * (1 / 1000) := by
      rw [a_topSum_eq_of_cap 6 _ (1 / 1000) a_six a_six_card]
      · push_cast; ring
      · intro p hp
        have : ¬ p.val < 50 := a_six_ge p hp
        simp [lamSplit, this]
      · intro p; simp only [lamSplit]; split_ifs <;> norm_num
    have hown : ∑ p : Fin 100, (recW p * 0 + lamSplit p * (recW p + 1 / 1000) * (1 - 0)) =
        ∑ p : Fin 100, (if p.val < 50 then (0 : ℝ) else if p.val < 90 then 1 / 10 ^ 7 + 1 / 1000
          else 1 / 10 ^ 5 + 1 / 1000) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [a_recW_eq p]; simp only [lamSplit]
      split_ifs <;> ring
    rw [hT, hown, a_sum3]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hib]; rw [abs_le]; constructor <;> norm_num
  · rw [hserve, hib]; rw [abs_le]; constructor <;> norm_num
  · rw [hrefuse]; rw [abs_le]; constructor <;> norm_num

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
  rfl

/-- **Section 10, refused honest work run on a lineage that may be misaligned (`examples/displace.py` §9).** With unit
demands, custody (`lamA = 0`), a common honest chance `L`, outside own hazard `u° = u + g·f` (`f = f_out`, the chance
that the outside lineage is the adversary's) and `m ≤ n`, refusing all has the smaller worst case than serving all
exactly when `L·(U + n·g·f) < m·g·ib + U`, `U = Σ u`; when `U + n·g·f > 0` that is `L < (m·g·ib + U)/(U + n·g·f)`. -/
theorem refuse_honest_switch {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib f L : ℝ) (u : ι → ℝ)
    (hm : m ≤ Fintype.card ι) (hden : 0 < ∑ p, u p + Fintype.card ι * g * f) :
    splitHazard m g ib (fun _ => 0) (fun _ => L) u (fun p => u p + g * f) (fun _ => 1) (fun _ => 0) <
        splitHazard m g ib (fun _ => 0) (fun _ => L) u (fun p => u p + g * f) (fun _ => 1) (fun _ => 1) ↔
      L < (m * g * ib + ∑ p, u p) / (∑ p, u p + Fintype.card ι * g * f) := by
  have hR : splitHazard m g ib (fun _ => 0) (fun _ => L) u (fun p => u p + g * f) (fun _ => 1) (fun _ => 0) =
      L * (∑ p, u p + Fintype.card ι * g * f) := by
    unfold splitHazard
    have hT : topSum m (fun _ : ι => g * (ib * 0 + 0 * (1 - 0))) = m * 0 := by
      rw [show (fun _ : ι => g * (ib * 0 + 0 * (1 - 0))) = fun _ => (0 : ℝ) by funext; ring]
      exact topSum_const m 0 hm
    rw [hT]
    have : ∑ p : ι, (u p * 0 + L * (u p + g * f) * (1 - 0)) = ∑ p : ι, (L * u p + L * (g * f)) :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [this, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul]
    ring
  have hS : splitHazard m g ib (fun _ => 0) (fun _ => L) u (fun p => u p + g * f) (fun _ => 1) (fun _ => 1) =
      m * g * ib + ∑ p, u p := by
    unfold splitHazard
    have hT : topSum m (fun _ : ι => g * (ib * 1 + 0 * (1 - 1))) = m * (g * ib) := by
      rw [show (fun _ : ι => g * (ib * 1 + 0 * (1 - 1))) = fun _ => g * ib by funext; ring]
      exact topSum_const m _ hm
    rw [hT]
    have : ∑ p : ι, (u p * 1 + L * (u p + g * f) * (1 - 1)) = ∑ p, u p :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [this]; ring
  rw [hR, hS, lt_div_iff₀ hden]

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
  subst hi2 hi3 hU
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- (helper) `(a/b)^n ≤ 1/c` from the natural-number inequality `c·aⁿ ≤ bⁿ`. -/
theorem a_pow_le_inv (a b c n : ℕ) (hb : 0 < b) (hc : 0 < c) (h : c * a ^ n ≤ b ^ n) :
    ((a : ℝ) / b) ^ n ≤ 1 / c := by
  have hb' : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [div_pow, div_le_div_iff₀ hb' hc']
  have : ((c * a ^ n : ℕ) : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- (helper) `1/c ≤ (a/b)^n` from the natural-number inequality `bⁿ ≤ c·aⁿ`. -/
theorem a_inv_le_pow (a b c n : ℕ) (hb : 0 < b) (hc : 0 < c) (h : b ^ n ≤ c * a ^ n) :
    1 / (c : ℝ) ≤ ((a : ℝ) / b) ^ n := by
  have hb' : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [div_pow, div_le_div_iff₀ hc' hb']
  have : ((b ^ n : ℕ) : ℝ) ≤ ((c * a ^ n : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

set_option exponentiation.threshold 3000 in
/-- **Section 10, the count that certifies the honest switch (`examples/displace.py` §9).** For the `k = 2` switch
`p = (mγῑ + U)/(U + nγ)` of `worked_honest_switch`, `2,807` resolved refusals with none run elsewhere certify
`λ_H < p` at `δ_s = 1/6000` and `2,806` do not: `(1 − p)^2807 ≤ 1/6000 < (1 − p)^2806`. -/
theorem worked_honest_count (i2 U p : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (hp : p = (6 * (1 / 1000) * i2 + U) / (U + 100 * (1 / 1000) * 1)) :
    (1 - p) ^ 2807 ≤ 1 / 6000 ∧ 1 / 6000 < (1 - p) ^ 2806 := by
  have hlo : (30953 : ℝ) / 10 ^ 7 ≤ p := by subst hi2 hU hp; norm_num
  have hhi : p ≤ (30954 : ℝ) / 10 ^ 7 := by subst hi2 hU hp; norm_num
  constructor
  · calc (1 - p) ^ 2807 ≤ (1 - 30953 / 10 ^ 7) ^ 2807 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2807
      _ = ((9969047 : ℕ) / (10000000 : ℕ) : ℝ) ^ 2807 := by
          rw [show (1 : ℝ) - 30953 / 10 ^ 7 = ((9969047 : ℕ) / (10000000 : ℕ) : ℝ) by norm_num]
      _ ≤ 1 / (6000 : ℕ) := a_pow_le_inv 9969047 10000000 6000 2807 (by norm_num) (by norm_num)
            (by decide)
      _ = 1 / 6000 := by norm_num
  · calc (1 : ℝ) / 6000 < 1 / (5999 : ℕ) := by norm_num
      _ ≤ ((9969046 : ℕ) / (10000000 : ℕ) : ℝ) ^ 2806 :=
          a_inv_le_pow 9969046 10000000 5999 2806 (by norm_num) (by norm_num) (by decide)
      _ = (1 - 30954 / 10 ^ 7) ^ 2806 := by
          rw [show (1 : ℝ) - 30954 / 10 ^ 7 = ((9969046 : ℕ) / (10000000 : ℕ) : ℝ) by norm_num]
      _ ≤ (1 - p) ^ 2806 := pow_le_pow_left₀ (by norm_num) (by linarith) 2806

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
  unfold riskHazard
  have hT1 : topSum m (fun p => g * (ib * D p + L * (D p - D p))) = m * (g * ib) := by
    apply a_topSum_eq_of_cap m _ _ A hA
    · intro p hp; rw [hAD p hp]; ring
    · intro p
      have : ib * D p ≤ ib := by nlinarith [hD1 p]
      have := mul_le_mul_of_nonneg_left this hg
      simpa using this
  have hT2 : topSum m (fun p => g * (ib * Function.update D q 0 p + L * (D p - Function.update D q 0 p))) =
      m * (g * ib) := by
    apply a_topSum_eq_of_cap m _ _ A hA
    · intro p hp
      have hpq : p ≠ q := fun h => hqA (h ▸ hp)
      rw [Function.update_of_ne hpq, hAD p hp]; ring
    · intro p
      by_cases hpq : p = q
      · subst hpq
        rw [Function.update_self]
        have : ib * 0 + L * (D p - 0) ≤ ib := by linarith
        exact mul_le_mul_of_nonneg_left this hg
      · rw [Function.update_of_ne hpq]
        have : ib * D p + L * (D p - D p) ≤ ib := by nlinarith [hD1 p]
        exact mul_le_mul_of_nonneg_left this hg
  rw [hT1, hT2]
  have hsum : ∑ p, (u p * Function.update D q 0 p + L * u p * (D p - Function.update D q 0 p)) =
      ∑ p, (u p * D p + L * u p * (D p - D p)) + ∑ p, (if p = q then -(1 - L) * u q * D q else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hpq : p = q
    · subst hpq; rw [Function.update_self, ite_eq_left_of_eq_true _ _ (eq_true rfl)]; ring
    · rw [Function.update_of_ne hpq, ite_eq_right_of_eq_false _ _ (eq_false hpq)]; ring
  rw [hsum, Finset.sum_ite_eq' Finset.univ q, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ q))]
  ring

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
  have h99 : ¬ (99 : Fin 100).val < 99 := by decide
  have h89 : ¬ (99 : Fin 100).val < 89 := by decide
  have h := small_party_refused 6 (1 / 1000) ib L recSmall demSmall 99 a_six a_six_card
    (by intro h
        simp only [a_six, Finset.mem_map, Finset.mem_univ, true_and] at h
        obtain ⟨i, hi⟩ := h
        have h1 : (50 + i.val : ℕ) = 99 := congrArg Fin.val hi
        have hi6 := i.isLt
        omega)
    (by intro p hp
        have hp' : p.val < 99 := by
          simp only [a_six, Finset.mem_map, Finset.mem_univ, true_and] at hp
          obtain ⟨i, rfl⟩ := hp; show 50 + i.val < 99; omega
        simp [demSmall, hp'])
    (by intro p; unfold demSmall; split_ifs <;> norm_num) (by norm_num) (by linarith)
    (by simp only [demSmall, h99, ite_false]; nlinarith)
  have hu : (1 - L) * recSmall 99 * demSmall 99 = (1 - L) * (1 / 10 ^ 7) := by
    simp only [recSmall, demSmall, h99, h89, ite_false]
    ring
  have hE : Function.update demSmall 99 0 = demRef := by
    funext p
    by_cases hp : p = 99
    · subst hp; rw [Function.update_self]; simp only [demRef, h99, ite_false]
    · rw [Function.update_of_ne hp]
      have hp' : p.val < 99 := by
        have := p.isLt
        have hne : p.val ≠ 99 := fun h => hp (Fin.ext h)
        omega
      simp only [demSmall, demRef, hp', ite_true]
  rw [hu, hE] at h
  have h' : smallHazard ib L demRef = smallHazard ib L demSmall - (1 - L) * (1 / 10 ^ 7) := h
  clear h hu hE h99 h89
  refine ⟨h', fun hL => ?_⟩
  rw [h', sub_sub_cancel]
  exact mul_pos (sub_pos.mpr hL) (by norm_num)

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
  have hval : ∀ ib, splitHazard m g ib (fun _ => a) (fun _ => 1) u u (fun _ => 1) (fun _ => 0) = m * (g * a) + ∑ p, u p ∧
      splitHazard m g ib (fun _ => a) (fun _ => 1) u u (fun _ => 1) (fun _ => 1) = m * (g * ib) + ∑ p, u p := by
    intro ib
    unfold splitHazard
    constructor
    · rw [show (fun _ : ι => g * (ib * 0 + a * (1 - 0))) = fun _ => g * a by funext; ring, topSum_const m _ hm]
      congr 1; exact Finset.sum_congr rfl fun p _ => by ring
    · rw [show (fun _ : ι => g * (ib * 1 + a * (1 - 1))) = fun _ => g * ib by funext; ring, topSum_const m _ hm]
      congr 1; exact Finset.sum_congr rfl fun p _ => by ring
  have hmg : (0 : ℝ) < m * g := mul_pos (by exact_mod_cast hm0) hg
  constructor
  · intro h
    have h1 := h ιlo le_rfl hlh
    rw [(hval ιlo).1, (hval ιlo).2] at h1
    by_contra hc
    have hc' : ιlo < a := not_le.mp hc
    have : (m : ℝ) * (g * ιlo) < m * (g * a) := by nlinarith
    linarith
  · intro ha ib hlo _
    rw [(hval ib).1, (hval ib).2]
    have : (m : ℝ) * (g * a) ≤ m * (g * ib) := by nlinarith
    linarith

/-! ### Item 5: the price of the box (`examples/box.py` part D) -/

/-- The worked round's worst-case total hazard (`m = 6`, `γ = 1/1000`, records `recW`, `u° = u`, unit demands) in
the world with escape chance `ib` and a common outside share `lam`, for the plan `e`. -/
noncomputable def boxHazard (ib lam : ℝ) (e : Fin 100 → ℝ) : ℝ :=
  riskHazard 6 (1 / 1000) ib (fun _ => lam) recW recW (fun _ => 1) e

/-- (helper) The records add up to `U = 90·10⁻⁷ + 10·10⁻⁵`. -/
theorem a_recW_sum : ∑ p : Fin 100, recW p = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5) := by
  rw [Finset.sum_congr rfl (fun p _ => a_recW_eq p), a_sum3]; ring

/-- (helper) A plan serving every party the same share `x`. -/
theorem a_boxHazard_uniform (ib lam x : ℝ) :
    boxHazard ib lam (fun _ => x) = 6 * (1 / 1000 * (ib * x + lam * (1 - x))) +
      (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * (x + lam * (1 - x)) := by
  unfold boxHazard riskHazard
  rw [topSum_const 6 _ (by simp)]
  have : ∑ p : Fin 100, (recW p * x + lam * recW p * (1 - x)) = (∑ p : Fin 100, recW p) * (x + lam * (1 - x)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [this, a_recW_sum]; push_cast; ring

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
  set w1 : Fin 100 → ℝ := fun p => if p.val < 90 then a1 else b1
  set w2 : Fin 100 → ℝ := fun p => if p.val < 90 then a2 else b2
  have hsum : ∀ a b : ℝ, 90 * a + 10 * b = 6 → ∑ p : Fin 100, (if p.val < 90 then a else b) = ((6 : ℕ) : ℝ) := by
    intro a b hab
    rw [Finset.sum_congr rfl (g := fun p : Fin 100 => if p.val < 50 then a else if p.val < 90 then a else b)
      (fun p _ => by split_ifs <;> first | rfl | omega), a_sum3]
    push_cast; linarith
  have hlow : ∀ (ib lam : ℝ) (w : Fin 100 → ℝ), (∀ p, 0 ≤ w p) → (∀ p, w p ≤ 1) → ∑ p, w p = ((6 : ℕ) : ℝ) →
      ∑ p, (w p * (1 / 1000 * (ib * e p + lam * (1 - e p))) + (recW p * e p + lam * recW p * (1 - e p))) ≤
        boxHazard ib lam e := by
    intro ib lam w h0 h1 hs
    unfold boxHazard riskHazard
    rw [Finset.sum_add_distrib]
    have := a_topSum_ge_weighted 6 (fun p => 1 / 1000 * (ib * e p + lam * (1 - e p))) w (by simp) h0 h1 hs
    linarith
  have hw1' : ∀ p, 0 ≤ w1 p := fun p => by simp only [w1]; split_ifs <;> linarith
  have hw1'' : ∀ p, w1 p ≤ 1 := fun p => by simp only [w1]; split_ifs <;> linarith
  have hw2' : ∀ p, 0 ≤ w2 p := fun p => by simp only [w2]; split_ifs <;> linarith
  have hw2'' : ∀ p, w2 p ≤ 1 := fun p => by simp only [w2]; split_ifs <;> linarith
  have h1 := hlow i1 l1 w1 hw1' hw1'' (hsum a1 b1 hw1)
  have h2 := hlow i2 l2 w2 hw2' hw2'' (hsum a2 b2 hw2)
  have hcomb : α * ∑ p, (w1 p * (1 / 1000 * (i1 * e p + l1 * (1 - e p))) + (recW p * e p + l1 * recW p * (1 - e p))) +
      (1 - α) * ∑ p, (w2 p * (1 / 1000 * (i2 * e p + l2 * (1 - e p))) + (recW p * e p + l2 * recW p * (1 - e p))) =
      90 * Kg + 10 * Kb := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun p : Fin 100 => if p.val < 50 then Kg else if p.val < 90 then Kg else Kb)
      (fun p _ => by
        by_cases h90 : p.val < 90
        · have hr : (if p.val < 50 then Kg else if p.val < 90 then Kg else Kb) = Kg := by
            split_ifs <;> rfl
          rw [hr]
          simp only [w1, w2, recW, h90, ite_true]
          exact hKg (e p)
        · have hr : (if p.val < 50 then Kg else if p.val < 90 then Kg else Kb) = Kb := by
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false h90)]
          rw [hr]
          simp only [w1, w2, recW, h90, ite_false]
          exact hKb (e p)), a_sum3]
    ring
  have hm1 := le_max_left (boxHazard i1 l1 e) (boxHazard i2 l2 e)
  have hm2 := le_max_right (boxHazard i1 l1 e) (boxHazard i2 l2 e)
  nlinarith [mul_le_mul_of_nonneg_left h1 hα0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hα1),
    mul_le_mul_of_nonneg_left hm1 hα0, mul_le_mul_of_nonneg_left hm2 (sub_nonneg.2 hα1)]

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
  refine ⟨fun e => ?_, by norm_num, ?_, ?_, by rw [abs_le]; constructor <;> norm_num⟩
  · have h := box_dual_bound (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (2 / 100) (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) 1 (73507500 / 75853663 : ℝ) (1611163 / 101091300 : ℝ) (15384771 / 33697100 : ℝ) (1 / 100 : ℝ) (51 / 100 : ℝ)
      (159299918850223 / 255604846747730000000 : ℝ) (8027992674937 / 319506058434662500 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun t => by ring) (fun t => by ring) e
    have hz : (90 : ℝ) * (159299918850223 / 255604846747730000000 : ℝ) + 10 * (8027992674937 / 319506058434662500 : ℝ) = (23313856117 / 75853663000000 : ℝ) := by norm_num
    rw [hz] at h
    exact h
  · rw [a_boxHazard_uniform, a_boxHazard_uniform]
    rw [show (6 : ℝ) * (1 / 1000 * ((1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * (74835250 / 75853663 : ℝ) + (2 / 100) * (1 - (74835250 / 75853663 : ℝ)))) +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * ((74835250 / 75853663 : ℝ) + (2 / 100) * (1 - (74835250 / 75853663 : ℝ))) = (23313856117 / 75853663000000 : ℝ) by norm_num,
      show (6 : ℝ) * (1 / 1000 * ((1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) * (74835250 / 75853663 : ℝ) + 1 * (1 - (74835250 / 75853663 : ℝ)))) +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * ((74835250 / 75853663 : ℝ) + 1 * (1 - (74835250 / 75853663 : ℝ))) = (23313856117 / 75853663000000 : ℝ) by norm_num, max_self]
  · rw [a_boxHazard_uniform, a_boxHazard_uniform, max_eq_left (by norm_num)]
    norm_num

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
  refine ⟨fun e => ?_, by norm_num, ?_, ?_, by rw [abs_le]; constructor <;> norm_num⟩
  · have h := box_dual_bound (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (2 / 100) (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (8 / 100) (3254000 / 5600163 : ℝ) (228534893 / 4386014536 : ℝ) (2873973423 / 21930072680 : ℝ) (1 / 50 : ℝ) (21 / 50 : ℝ)
      (100672267126791 / 78628855261375000000 : ℝ) (12620638351663 / 786288552613750000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun t => by ring) (fun t => by ring) e
    have hz : (90 : ℝ) * (100672267126791 / 78628855261375000000 : ℝ) + 10 * (12620638351663 / 786288552613750000 : ℝ) = (6434127089 / 23334012500000 : ℝ) := by norm_num
    rw [hz] at h
    exact h
  · rw [a_boxHazard_uniform, a_boxHazard_uniform]
    rw [show (6 : ℝ) * (1 / 1000 * ((1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * (1527250 / 1866721 : ℝ) + (2 / 100) * (1 - (1527250 / 1866721 : ℝ)))) +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * ((1527250 / 1866721 : ℝ) + (2 / 100) * (1 - (1527250 / 1866721 : ℝ))) = (6434127089 / 23334012500000 : ℝ) by norm_num,
      show (6 : ℝ) * (1 / 1000 * ((1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) * (1527250 / 1866721 : ℝ) + (8 / 100) * (1 - (1527250 / 1866721 : ℝ)))) +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * ((1527250 / 1866721 : ℝ) + (8 / 100) * (1 - (1527250 / 1866721 : ℝ))) = (6434127089 / 23334012500000 : ℝ) by norm_num, max_self]
  · rw [a_boxHazard_uniform, a_boxHazard_uniform, max_eq_left (by norm_num)]
    norm_num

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
  refine ⟨fun e => ?_, by norm_num, ?_, ?_, by rw [abs_le]; constructor <;> norm_num⟩
  · have h := box_dual_bound (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (4 / 100) (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (6 / 100) (1726750 / 2545663 : ℝ) (52369177 / 7506942020 : ℝ) (4032842619 / 7506942020 : ℝ) (1 / 200 : ℝ) (111 / 200 : ℝ)
      (20088802741827 / 69169482204500000000 : ℝ) (35625802320901 / 1383389644090000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun t => by ring) (fun t => by ring) e
    have hz : (90 : ℝ) * (20088802741827 / 69169482204500000000 : ℝ) + 10 * (35625802320901 / 1383389644090000000 : ℝ) = (36105650051 / 127283150000000 : ℝ) := by norm_num
    rw [hz] at h
    exact h
  · rw [a_boxHazard_uniform, a_boxHazard_uniform]
    rw [show (6 : ℝ) * (1 / 1000 * ((1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * (1527250 / 2545663 : ℝ) + (4 / 100) * (1 - (1527250 / 2545663 : ℝ)))) +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * ((1527250 / 2545663 : ℝ) + (4 / 100) * (1 - (1527250 / 2545663 : ℝ))) = (36105650051 / 127283150000000 : ℝ) by norm_num,
      show (6 : ℝ) * (1 / 1000 * ((1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) * (1527250 / 2545663 : ℝ) + (6 / 100) * (1 - (1527250 / 2545663 : ℝ)))) +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * ((1527250 / 2545663 : ℝ) + (6 / 100) * (1 - (1527250 / 2545663 : ℝ))) = (36105650051 / 127283150000000 : ℝ) by norm_num, max_self]
  · rw [a_boxHazard_uniform, a_boxHazard_uniform, max_eq_left (by norm_num)]
    norm_num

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
  refine ⟨fun e => ?_, by norm_num, ?_, ?_, by rw [abs_le]; constructor <;> norm_num⟩
  · have h := box_dual_bound (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) 0 (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) (1 / 10) (4781250 / 8654663 : ℝ) (252874627 / 17785633750 : ℝ) (8395508607 / 17785633750 : ℝ) (1 / 100 : ℝ) (51 / 100 : ℝ)
      (391214713 / 865466300000000 : ℝ) (50354369 / 2163665750000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun t => by ring) (fun t => by ring) e
    have hz : (90 : ℝ) * (391214713 / 865466300000000 : ℝ) + 10 * (50354369 / 2163665750000 : ℝ) = (23662680017 / 86546630000000 : ℝ) := by norm_num
    rw [hz] at h
    exact h
  · rw [a_boxHazard_uniform, a_boxHazard_uniform]
    rw [show (6 : ℝ) * (1 / 1000 * ((1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * (7636250 / 8654663 : ℝ) + 0 * (1 - (7636250 / 8654663 : ℝ)))) +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * ((7636250 / 8654663 : ℝ) + 0 * (1 - (7636250 / 8654663 : ℝ))) = (23662680017 / 86546630000000 : ℝ) by norm_num,
      show (6 : ℝ) * (1 / 1000 * ((1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 2) * (7636250 / 8654663 : ℝ) + (1 / 10) * (1 - (7636250 / 8654663 : ℝ)))) +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * ((7636250 / 8654663 : ℝ) + (1 / 10) * (1 - (7636250 / 8654663 : ℝ))) = (23662680017 / 86546630000000 : ℝ) by norm_num, max_self]
  · rw [a_boxHazard_uniform, a_boxHazard_uniform, max_eq_left (by norm_num)]
    norm_num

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
  have hrec : ∀ p : Fin 6, recSix p = if p.val < 5 then 1 / 10 ^ 7 else 9 / 10 ^ 5 := fun _ => rfl
  have hcard : (2 : ℕ) ≤ Fintype.card (Fin 6) := by simp
  refine ⟨?_, ?_, ?_, ?_, by rw [abs_le]; constructor <;> norm_num, ?_, by rw [abs_le]; constructor <;> norm_num,
    ?_, ?_, by norm_num, by norm_num⟩
  · -- weights `1/5` on the five, `1` on party `5`
    intro e he
    unfold sixHazard riskHazard
    have hT := a_topSum_ge_weighted 2 (fun p => 1 / 1000 * (6 / 100 * e p + 1 / 10 * (1 - e p)))
      (fun p : Fin 6 => if p.val < 5 then 1 / 5 else 1) hcard
      (fun p => by split_ifs <;> norm_num) (fun p => by split_ifs <;> norm_num)
      (by simp [Fin.sum_univ_six]; norm_num)
    simp only [Fin.sum_univ_six, hrec] at hT ⊢
    norm_num at hT ⊢
    have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3; have h4 := he 4; have h5 := he 5
    nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  · unfold sixHazard riskHazard
    have hT : topSum 2 (fun p => 1 / 1000 * (6 / 100 * serveFive p + 1 / 10 * (1 - serveFive p))) = 16 / 10 ^ 5 := by
      apply le_antisymm
      · have := topSum_le_lp 2 (fun p => 1 / 1000 * (6 / 100 * serveFive p + 1 / 10 * (1 - serveFive p)))
          (6 / 10 ^ 5) hcard
        simp only [Fin.sum_univ_six, serveFive] at this ⊢
        norm_num at this ⊢
        linarith
      · have := le_topSum 2 (fun p => 1 / 1000 * (6 / 100 * serveFive p + 1 / 10 * (1 - serveFive p)))
          ({0, 5} : Finset (Fin 6)) (by decide)
        simp only [serveFive] at this ⊢
        norm_num at this ⊢
        linarith
    rw [hT]
    simp only [Fin.sum_univ_six, hrec, serveFive]
    norm_num
  · unfold sixInside riskHazard
    have hT : topSum 2 (fun p => 1 / 1000 * (6 / 100 * serveFive p + 0 * (1 - serveFive p))) = 12 / 10 ^ 5 := by
      apply le_antisymm
      · have := topSum_le_of_cap 2 (fun p => 1 / 1000 * (6 / 100 * serveFive p + 0 * (1 - serveFive p)))
          (6 / 10 ^ 5) hcard (fun p => by simp only [serveFive]; split_ifs <;> norm_num)
        linarith
      · have := le_topSum 2 (fun p => 1 / 1000 * (6 / 100 * serveFive p + 0 * (1 - serveFive p)))
          ({0, 1} : Finset (Fin 6)) (by decide)
        simp only [serveFive] at this ⊢
        norm_num at this ⊢
        linarith
    rw [hT]
    simp only [Fin.sum_univ_six, hrec, serveFive]
    norm_num
  · unfold sixInside riskHazard
    rw [topSum_const 2 _ hcard]
    simp only [Fin.sum_univ_six, hrec]
    norm_num
  · unfold sixHazard riskHazard
    rw [topSum_const 2 _ hcard]
    simp only [Fin.sum_univ_six, hrec]
    norm_num
  · intro e he
    unfold sixHazard riskHazard
    have hT := le_topSum 2 (fun p => 1 / 1000 * (5 / 100 * e p + 1 * (1 - e p))) ({0, 1} : Finset (Fin 6))
      (by decide)
    simp only [Fin.sum_univ_six, hrec] at hT ⊢
    norm_num at hT ⊢
    have h0 := he 0; have h1 := he 1
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  · unfold sixHazard riskHazard
    rw [topSum_const 2 _ hcard]
    simp only [Fin.sum_univ_six, hrec]
    norm_num

end PartA

/-! ## Part B. Horizon, level and installation numbers (Section 10) -/

section PartB

open Filter Topology
/-- (helper) Bernoulli's inequality for a negative real power, below one: `1 + a·x ≤ (1 − x)^{−a}` for `x < 1`
and `a ≥ 0`. -/
theorem b_bern_sub (x a : ℝ) (hx1 : x < 1) (ha : 0 ≤ a) : 1 + a * x ≤ (1 - x) ^ (-a) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  have h1 := Real.add_one_le_exp (Real.log (1 - x) * -a)
  have h2 : Real.log (1 - x) ≤ -x := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)]
  nlinarith

/-- (helper) `1 − a·x ≤ (1 + x)^{−a}` for `x ≥ 0`, `a ≥ 0`. -/
theorem b_bern_add (x a : ℝ) (hx0 : 0 ≤ x) (ha : 0 ≤ a) : 1 - a * x ≤ (1 + x) ^ (-a) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  have h1 := Real.add_one_le_exp (Real.log (1 + x) * -a)
  have h2 : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith)]
  nlinarith

/-- (helper) The term above its telescoping piece: for `t ≥ 1` and `a > 0`,
`t^{−a} − (t + 1)^{−a} ≤ a·t^{−(1+a)}`. -/
theorem b_term_ge (t a : ℝ) (ht : 1 ≤ t) (ha : 0 < a) :
    t ^ (-a) - (t + 1) ^ (-a) ≤ a * t ^ (-(1 + a)) := by
  have ht0 : 0 < t := by linarith
  have e1 : (t + 1) ^ (-a) = t ^ (-a) * (1 + 1 / t) ^ (-a) := by
    rw [← Real.mul_rpow ht0.le (by positivity)]; congr 1; field_simp
  have e2 : t ^ (-(1 + a)) = t ^ (-a) * (1 / t) := by
    rw [show -(1 + a) = -a + -1 by ring, Real.rpow_add ht0, Real.rpow_neg_one, one_div]
  have hb := b_bern_add (1 / t) a (by positivity) ha.le
  have hp : 0 ≤ t ^ (-a) := Real.rpow_nonneg ht0.le _
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hb hp]

/-- (helper) The term below its telescoping piece: for `t ≥ 2` and `a > 0`,
`a·t^{−(1+a)} ≤ (t − 1)^{−a} − t^{−a}`. -/
theorem b_term_le (t a : ℝ) (ht : 2 ≤ t) (ha : 0 < a) :
    a * t ^ (-(1 + a)) ≤ (t - 1) ^ (-a) - t ^ (-a) := by
  have ht0 : 0 < t := by linarith
  have e1 : (t - 1) ^ (-a) = t ^ (-a) * (1 - 1 / t) ^ (-a) := by
    rw [← Real.mul_rpow ht0.le (by rw [sub_nonneg, div_le_one ht0]; linarith)]; congr 1; field_simp
  have e2 : t ^ (-(1 + a)) = t ^ (-a) * (1 / t) := by
    rw [show -(1 + a) = -a + -1 by ring, Real.rpow_add ht0, Real.rpow_neg_one, one_div]
  have hb := b_bern_sub (1 / t) a (by rw [div_lt_one ht0]; linarith) ha.le
  have hp : 0 ≤ t ^ (-a) := Real.rpow_nonneg ht0.le _
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hb hp]

/-- (helper) Partial sums of `Σ_{t ≥ 1} t^{−(1+a)}` from below: `(1 − (N + 1)^{−a})/a`. -/
theorem b_partial_ge (a : ℝ) (ha : 0 < a) (N : ℕ) :
    (1 - ((N : ℝ) + 1) ^ (-a)) / a ≤ ∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ (-(1 + a)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h := b_term_ge ((N : ℝ) + 1) a (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith) ha
    push_cast
    rw [div_le_iff₀ ha] at ih ⊢
    rw [show ((N : ℝ) + 1 + 1) = (N : ℝ) + 1 + 1 by ring] at h
    nlinarith

/-- (helper) Partial sums of `Σ_{t ≥ 1} t^{−(1+a)}` from above: `1 + (1 − N^{−a})/a` for `N ≥ 1` terms. -/
theorem b_partial_le (a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) ^ (-(1 + a)) ≤ 1 + (1 - ((N : ℝ) + 1) ^ (-a)) / a := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h := b_term_le ((N : ℝ) + 1 + 1) a (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith) ha
    push_cast at ih ⊢
    rw [show ((N : ℝ) + 1 + 1 - 1) = (N : ℝ) + 1 by ring] at h
    have e : (1 - ((N : ℝ) + 1 + 1) ^ (-a)) / a = (1 - ((N : ℝ) + 1) ^ (-a)) / a +
        (((N : ℝ) + 1) ^ (-a) - ((N : ℝ) + 1 + 1) ^ (-a)) / a := by field_simp; ring
    rw [e]
    have h' : ((N : ℝ) + 1 + 1) ^ (-(1 + a)) ≤ (((N : ℝ) + 1) ^ (-a) - ((N : ℝ) + 1 + 1) ^ (-a)) / a := by
      rw [le_div_iff₀ ha]; linarith
    linarith

/-- **The integral test for a floor falling as a power (Section 10, "The bottleneck alone cannot make the lifetime
chance small").** For `p > 1`, the series `Σ_{t ≥ 1} t^{−p}` converges and `1/(p − 1) ≤ Σ_{t ≥ 1} t^{−p} ≤
1 + 1/(p − 1)`. -/
theorem power_sum_bounds (p : ℝ) (hp : 1 < p) :
    Summable (fun t : ℕ => ((t : ℝ) + 1) ^ (-p)) ∧
      1 / (p - 1) ≤ ∑' t : ℕ, ((t : ℝ) + 1) ^ (-p) ∧ ∑' t : ℕ, ((t : ℝ) + 1) ^ (-p) ≤ 1 + 1 / (p - 1) := by
  set a := p - 1 with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hpa : p = 1 + a := by rw [ha_def]; ring
  rw [hpa]
  have hnn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) ^ (-(1 + a)) := fun n => Real.rpow_nonneg (by positivity) _
  have hub : ∀ n, ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ (-(1 + a)) ≤ 1 + 1 / a := by
    intro n
    rcases n with _ | N
    · simp; positivity
    · have h := b_partial_le a ha N
      have : 0 ≤ ((N : ℝ) + 1) ^ (-a) / a := by positivity
      have e : (1 - ((N : ℝ) + 1) ^ (-a)) / a = 1 / a - ((N : ℝ) + 1) ^ (-a) / a := by ring
      linarith
  have hs : Summable (fun t : ℕ => ((t : ℝ) + 1) ^ (-(1 + a))) := summable_of_sum_range_le hnn hub
  refine ⟨hs, ?_, Real.tsum_le_of_sum_range_le hnn hub⟩
  -- the lower bound: the partial bounds tend to `1/a`
  have hlim : Tendsto (fun N : ℕ => (1 - ((N : ℝ) + 1) ^ (-a)) / a) atTop (𝓝 ((1 - 0) / a)) := by
    apply Tendsto.div_const
    apply Tendsto.const_sub
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_neg_atTop ha).comp h1
  rw [sub_zero] at hlim
  exact le_of_tendsto' hlim fun N => (b_partial_ge a ha N).trans (hs.sum_le_tsum _ fun i _ => hnn i)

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
  refine ⟨fun hp => ?_, fun hp hsum => ?_, fun hp hs => ?_, by norm_num, by norm_num, by rw [abs_lt]; constructor <;> norm_num,
    by rw [abs_lt]; constructor <;> norm_num⟩
  · have hp1 : 1 < p := by have : (0 : ℝ) < 1 / 149 := by norm_num
                           linarith
    obtain ⟨-, -, hu⟩ := power_sum_bounds p hp1
    rw [tsum_mul_left]
    have h1 : 1 / (p - 1) ≤ 149 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  · obtain ⟨-, hl, -⟩ := power_sum_bounds p hp
    rw [tsum_mul_left] at hsum
    have h1 : 1 / (p - 1) ≤ 150 := by nlinarith
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  · have h1 : Summable (fun t : ℕ => ((t : ℝ) + 1) ^ (-p)) := by
      have := hs.mul_left (10 ^ 5 / 6)
      refine this.congr fun t => ?_
      field_simp
    have h2 : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) := by
      rw [← summable_nat_add_iff 1]
      exact h1.congr fun t => by push_cast; ring_nf
    rw [Real.summable_nat_rpow] at h2
    linarith


/-- (helper, copied from WP5's `Veil.RoundII.lt_rpow_of_pow_lt`) `c < y^{1/n}` from `c^n < y`. -/
theorem b_lt_rpow_of_pow_lt (c y : ℝ) (n : ℕ) (hn : 0 < n) (hc : 0 ≤ c) (h : c ^ n < y) :
    c < y ^ ((1 : ℝ) / n) := by
  have e := Real.pow_rpow_inv_natCast hc hn.ne'
  rw [one_div]
  calc c = (c ^ n) ^ ((n : ℝ)⁻¹) := e.symm
    _ < y ^ ((n : ℝ)⁻¹) := Real.rpow_lt_rpow (pow_nonneg hc n) h (by positivity)

/-- (helper, copied from WP5's `Veil.RoundII.rpow_lt_of_lt_pow`) `y^{1/n} < c` from `y < c^n`. -/
theorem b_rpow_lt_of_lt_pow (c y : ℝ) (n : ℕ) (hn : 0 < n) (hc : 0 ≤ c) (hy : 0 ≤ y) (h : y < c ^ n) :
    y ^ ((1 : ℝ) / n) < c := by
  have e := Real.pow_rpow_inv_natCast hc hn.ne'
  rw [one_div]
  calc y ^ ((n : ℝ)⁻¹) < (c ^ n) ^ ((n : ℝ)⁻¹) := Real.rpow_lt_rpow hy h (by positivity)
    _ = c := e

/-- (helper) `P(Bin(N + 2, p) ≤ 1) = (1 − p)^{N+1}(1 + (N + 1)p)` does not increase in `p` on `[0, 1]` (its derivative
is `−(N + 1)(N + 2)·p·(1 − p)^N`). -/
theorem b_cdf1_anti (N : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (1 - b) ^ (N + 1) * (1 + (N + 1) * b) ≤ (1 - a) ^ (N + 1) * (1 + (N + 1) * a) := by
  have hd : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
      deriv (fun x : ℝ => (1 - x) ^ (N + 1) * (1 + (N + 1) * x)) x ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (N + 1)) (((N + 1 : ℕ) : ℝ) * (1 - x) ^ N * (-1)) x := by
      have := (hasDerivAt_pow (N + 1) (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
      convert this using 1
      · rfl
      · simp
    have h2 : HasDerivAt (fun x : ℝ => 1 + (N + 1) * x) (N + 1) x := by
      simpa using ((hasDerivAt_id x).const_mul ((N : ℝ) + 1)).const_add 1
    have h3 : HasDerivAt (fun x : ℝ => (1 - x) ^ (N + 1) * (1 + (N + 1) * x))
        (((N + 1 : ℕ) : ℝ) * (1 - x) ^ N * (-1) * (1 + (N + 1) * x) + (1 - x) ^ (N + 1) * (N + 1)) x := h1.mul h2
    rw [h3.deriv]
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    have e : ((N + 1 : ℕ) : ℝ) * (1 - x) ^ N * (-1) * (1 + (N + 1) * x) + (1 - x) ^ (N + 1) * (N + 1) =
        -((N + 1) * (N + 2)) * (x * (1 - x) ^ N) := by push_cast; ring
    rw [e]
    have : 0 ≤ x * (1 - x) ^ N := mul_nonneg hx.1.le (pow_nonneg hx1 _)
    have : (0 : ℝ) ≤ (N + 1) * (N + 2) := by positivity
    nlinarith
  have hmono := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) (by fun_prop) (by intro x _; fun_prop) hd
  exact hmono ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab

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
  have hn : (0 : ℕ) < 866 := by norm_num
  have xl := b_lt_rpow_of_pow_lt (9895450 / 10 ^ 7) (6693 / 10 ^ 7 / 6) 866 hn (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have xu := b_rpow_lt_of_lt_pow (9895465 / 10 ^ 7) (6693 / 10 ^ 7 / 6) 866 hn (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have yl := b_lt_rpow_of_pow_lt (9921830 / 10 ^ 7) (6711 / 10 ^ 6 / 6) 866 hn (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have yu := b_rpow_lt_of_lt_pow (9921840 / 10 ^ 7) (6711 / 10 ^ 6 / 6) 866 hn (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  unfold servedBound
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith
  · nlinarith
  · nlinarith

/-- (helper) `P(Bin(866, 1.335 × 10⁻²) ≤ 1) ≥ 6.693 × 10⁻⁴/6`. -/
theorem b_cdf_1335 : 6693 / 10 ^ 7 / 6 ≤ (1 - 1335 / 10 ^ 5 : ℝ) ^ 865 * (1 + 865 * (1335 / 10 ^ 5)) := by
  set_option exponentiation.threshold 2000 in norm_num

/-- (helper) `P(Bin(866, 1.337 × 10⁻²) ≤ 1) < 6.693 × 10⁻⁴/6`. -/
theorem b_cdf_1337 : (1 - 1337 / 10 ^ 5 : ℝ) ^ 865 * (1 + 865 * (1337 / 10 ^ 5)) < 6693 / 10 ^ 7 / 6 := by
  set_option exponentiation.threshold 2000 in norm_num

/-- (helper) Above `1.337 × 10⁻²` the chance of at most one pass in `866` is below `6.693 × 10⁻⁴/6`. -/
theorem b_cdf_lt (p : ℝ) (hlt : 1337 / 10 ^ 5 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ 865 * (1 + 865 * p) < 6693 / 10 ^ 7 / 6 := by
  have h := b_cdf1_anti 864 (1337 / 10 ^ 5) p (by norm_num) hlt hp1
  have e1 : ∀ x : ℝ, (1 - x) ^ (864 + 1) * (1 + ((864 : ℕ) + 1) * x) = (1 - x) ^ 865 * (1 + 865 * x) := by
    intro x; norm_num
  rw [e1, e1] at h
  set_option maxRecDepth 100000 in exact lt_of_le_of_lt h b_cdf_1337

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
  have hn : (0 : ℕ) < 866 := by norm_num
  have xl := b_lt_rpow_of_pow_lt (9895450 / 10 ^ 7) (6693 / 10 ^ 7 / 6) 866 hn (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have xu := b_rpow_lt_of_lt_pow (9895465 / 10 ^ 7) (6693 / 10 ^ 7 / 6) 866 hn (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  refine ⟨?_, b_cdf_1335, ?_, fun p h1 h2 => ⟨by nlinarith, by nlinarith⟩⟩
  · unfold servedBound; constructor <;> nlinarith
  · intro p hp0 hp1 hF
    by_contra hlt
    push Not at hlt
    set_option maxRecDepth 100000 in exact absurd hF (not_le.mpr (b_cdf_lt p hlt hp1))


/-- (helper) The tangent of a concave power: for `δ ≥ 0`, `δ₀ > 0` and `0 ≤ r ≤ 1`,
`(δ/6)^r ≤ (δ₀/6)^r·(1 + r·(δ/δ₀ − 1))`. -/
theorem b_rpow_tangent (δ δ₀ r : ℝ) (hδ : 0 ≤ δ) (hδ₀ : 0 < δ₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (δ / 6) ^ r ≤ (δ₀ / 6) ^ r * (1 + r * (δ / δ₀ - 1)) := by
  have hmul : (δ / 6) ^ r = (δ₀ / 6) ^ r * (δ / δ₀) ^ r := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have hbern : (δ / δ₀) ^ r ≤ 1 + r * (δ / δ₀ - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := δ / δ₀ - 1) (by
      have : 0 ≤ δ / δ₀ := by positivity
      linarith) hr0 hr1
    simpa using this
  rw [hmul]
  exact mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg (by positivity) _)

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
  -- brackets of the powers
  have h866 : (0 : ℕ) < 866 := by norm_num
  have h150 : (0 : ℕ) < 150 := by norm_num
  have a0u := b_rpow_lt_of_lt_pow (9895458 / 10 ^ 7) (6693 / 10 ^ 7 / 6) 866 h866 (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have a0l := b_lt_rpow_of_pow_lt (9895457 / 10 ^ 7) (6693 / 10 ^ 7 / 6) 866 h866 (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have r0u := b_rpow_lt_of_lt_pow (9411304 / 10 ^ 7) (6693 / 10 ^ 7 / 6) 150 h150 (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have t1u := b_rpow_lt_of_lt_pow (9895470 / 10 ^ 7) (67 / 10 ^ 5 / 6) 866 h866 (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have t2u := b_rpow_lt_of_lt_pow (9522539 / 10 ^ 7) (39 / 10 ^ 4 / 6) 150 h150 (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have l1x := b_lt_rpow_of_pow_lt (9912343 / 10 ^ 7) (293 / 10 ^ 5 / 6) 866 h866 (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have l1y := b_rpow_lt_of_lt_pow (9504402 / 10 ^ 7) (293 / 10 ^ 5 / 6) 150 h150 (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have h1x := b_rpow_lt_of_lt_pow (9912422 / 10 ^ 7) (295 / 10 ^ 5 / 6) 866 h866 (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have h1y := b_lt_rpow_of_pow_lt (9504832 / 10 ^ 7) (295 / 10 ^ 5 / 6) 150 h150 (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  -- the lower bound of each branch, from the tangent at a level just past its least point
  have lbS : ∀ δ : ℝ, 0 ≤ δ → 3191 / 10 ^ 5 ≤ 100 * serveAt δ + δ := by
    intro δ hδ
    have ht := b_rpow_tangent δ (67 / 10 ^ 5) ((1 : ℝ) / (866 : ℕ)) hδ (by norm_num) (by positivity)
      (by rw [div_le_one (by norm_num)]; norm_num)
    have hx0 : 0 ≤ (67 / 10 ^ 5 / 6 : ℝ) ^ ((1 : ℝ) / (866 : ℕ)) := Real.rpow_nonneg (by norm_num) _
    unfold serveAt
    rw [show ((866 : ℕ) : ℝ) = 866 by norm_num] at ht t1u ⊢
    rw [show (1 : ℝ) / 866 = 1 / 866 from rfl] at ht
    nlinarith
  have lbR : ∀ δ : ℝ, 0 ≤ δ → 3191 / 10 ^ 5 ≤ 100 * refuseAt δ + δ := by
    intro δ hδ
    have ht := b_rpow_tangent δ (39 / 10 ^ 4) ((1 : ℝ) / (150 : ℕ)) hδ (by norm_num) (by positivity)
      (by rw [div_le_one (by norm_num)]; norm_num)
    have hx0 : 0 ≤ (39 / 10 ^ 4 / 6 : ℝ) ^ ((1 : ℝ) / (150 : ℕ)) := Real.rpow_nonneg (by norm_num) _
    unfold refuseAt
    rw [show ((150 : ℕ) : ℝ) = 150 by norm_num] at ht t2u ⊢
    nlinarith
  have lbRoute : ∀ δ : ℝ, 0 ≤ δ → 3191 / 10 ^ 5 ≤ routeAt δ := by
    intro δ hδ
    unfold routeAt
    rcases min_choice (serveAt δ) (refuseAt δ) with h | h <;> rw [h]
    · exact lbS δ hδ
    · exact lbR δ hδ
  -- `serveAt` falls as the level rises
  have smono : ∀ δ δ' : ℝ, 0 ≤ δ → δ ≤ δ' → serveAt δ' ≤ serveAt δ := by
    intro δ δ' hδ hle
    have : (δ / 6) ^ ((1 : ℝ) / (866 : ℕ)) ≤ (δ' / 6) ^ ((1 : ℝ) / (866 : ℕ)) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    unfold serveAt; nlinarith
  have flipval : ∀ δ ∈ Set.Icc (293 / 10 ^ 5 : ℝ) (295 / 10 ^ 5),
      331 / 10 ^ 4 ≤ 100 * serveAt δ + δ ∧ 100 * serveAt δ + δ ≤ 333 / 10 ^ 4 := by
    intro δ hδ
    have s1 := smono _ _ (by norm_num) hδ.1
    have s2 := smono _ _ (by linarith [hδ.1]) hδ.2
    have v1 : serveAt (293 / 10 ^ 5) ≤ 3027 / 10 ^ 7 := by
      unfold serveAt; rw [show ((866 : ℕ) : ℝ) = 866 by norm_num] at l1x ⊢; nlinarith
    have v2 : 3025 / 10 ^ 7 ≤ serveAt (295 / 10 ^ 5) := by
      unfold serveAt; rw [show ((866 : ℕ) : ℝ) = 866 by norm_num] at h1x ⊢; nlinarith
    constructor <;> nlinarith [hδ.1, hδ.2]
  have s0 : serveAt (6693 / 10 ^ 7) < refuseAt (6693 / 10 ^ 7) := by
    unfold serveAt refuseAt
    rw [show ((866 : ℕ) : ℝ) = 866 by norm_num, show ((150 : ℕ) : ℝ) = 150 by norm_num] at *
    nlinarith
  have route0 : routeAt (6693 / 10 ^ 7) ≤ 31925 / 10 ^ 6 := by
    unfold routeAt
    rw [min_eq_left s0.le]
    unfold serveAt
    rw [show ((866 : ℕ) : ℝ) = 866 by norm_num] at a0l ⊢
    nlinarith
  have lo : serveAt (293 / 10 ^ 5) < refuseAt (293 / 10 ^ 5) := by
    unfold serveAt refuseAt
    rw [show ((866 : ℕ) : ℝ) = 866 by norm_num, show ((150 : ℕ) : ℝ) = 150 by norm_num] at *
    nlinarith
  have hi : refuseAt (295 / 10 ^ 5) < serveAt (295 / 10 ^ 5) := by
    unfold serveAt refuseAt
    rw [show ((866 : ℕ) : ℝ) = 866 by norm_num, show ((150 : ℕ) : ℝ) = 150 by norm_num] at *
    nlinarith
  refine ⟨⟨s0, route0⟩, lbRoute, ⟨lo, hi, ?_⟩, ?_, ?_, ?_⟩
  · -- the intermediate value theorem on `serve − refuse`
    have hc : ContinuousOn (fun δ : ℝ => serveAt δ - refuseAt δ) (Set.Icc (293 / 10 ^ 5) (295 / 10 ^ 5)) := by
      apply Continuous.continuousOn
      unfold serveAt refuseAt
      have c1 : Continuous fun δ : ℝ => (δ / 6) ^ ((1 : ℝ) / (866 : ℕ)) :=
        (continuous_id.div_const 6).rpow_const fun _ => Or.inr (by positivity)
      have c2 : Continuous fun δ : ℝ => (δ / 6) ^ ((1 : ℝ) / (150 : ℕ)) :=
        (continuous_id.div_const 6).rpow_const fun _ => Or.inr (by positivity)
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (serveAt (293 / 10 ^ 5) - refuseAt (293 / 10 ^ 5))
        (serveAt (295 / 10 ^ 5) - refuseAt (295 / 10 ^ 5)) := ⟨by linarith, by linarith⟩
    obtain ⟨δf, hδf, h0⟩ := intermediate_value_Icc (by norm_num) hc hmem
    exact ⟨δf, hδf, by linarith⟩
  · intro δ hδ hs
    unfold ledgerAt; split_ifs; exact lbS δ hδ
  · intro δ hr
    unfold ledgerAt; split_ifs with h
    · exact absurd h (not_le.mpr hr)
    · ring
  · intro δf hδf heq δs hδs hmin
    have hf : routeAt δf = 100 * serveAt δf + δf := by
      unfold routeAt; rw [min_eq_left heq.le]
    have u := hmin (6693 / 10 ^ 7) (by norm_num)
    have l := lbRoute δs hδs
    obtain ⟨f1, f2⟩ := flipval δf hδf
    rw [hf]
    constructor <;> nlinarith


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
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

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
  refine ⟨by norm_num, fun k => ?_, fun ε hε => ?_, by norm_num⟩
  · have : (0 : ℝ) < (77 / 500) ^ k := by positivity
    nlinarith
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 1 by linarith) (show (77 / 500 : ℝ) < 1 by norm_num)
    refine ⟨k, ?_⟩
    have : (0 : ℝ) ≤ (77 / 500) ^ k := by positivity
    nlinarith

/-- (helper) Weighted AM–GM for the hold's two factors: `x²y³ ≤ ((2x + 3y)/5)^5` for `x, y ≥ 0`. -/
theorem b_amgm23 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 2 * y ^ 3 ≤ ((2 * x + 3 * y) / 5) ^ 5 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 / 5) (w₂ := 3 / 5) (p₁ := x) (p₂ := y)
    (by norm_num) (by norm_num) hx hy (by norm_num)
  have h0 : 0 ≤ x ^ ((2 : ℝ) / 5) * y ^ ((3 : ℝ) / 5) := by positivity
  have h5 := pow_le_pow_left₀ h0 h 5
  have e : (x ^ ((2 : ℝ) / 5) * y ^ ((3 : ℝ) / 5)) ^ 5 = x ^ 2 * y ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ ((2 : ℝ) / 5)), ← Real.rpow_natCast (y ^ ((3 : ℝ) / 5)),
      ← Real.rpow_mul hx, ← Real.rpow_mul hy]
    norm_num
  rw [e] at h5
  calc x ^ 2 * y ^ 3 ≤ (2 / 5 * x + 3 / 5 * y) ^ 5 := h5
    _ = ((2 * x + 3 * y) / 5) ^ 5 := by ring

/-- **The hold's factor (Proposition 7.17; `examples/horizon_labels.py`, part D, `examples/hold.py`).** With two
authorizers, two seats on each plant's panel and three plants a batch (`k = 2`, `k_P = 2`, `P = 3`) and a seat share
`q̄ = 6/100`, a round in state `θ` escapes with chance `(q̄ + (1 − q̄)θ)²·(1 − ((1 − q̄)θ)²)³`. -/
noncomputable def holdFactor (θ : ℝ) : ℝ :=
  (6 / 100 + (1 - 6 / 100) * θ) ^ 2 * (1 - ((1 - 6 / 100) * θ) ^ 2) ^ 3

/-- (helper) `(1 − 7.975 × 10⁻⁶)^{1261} ≤ 0.99`. -/
theorem b_pow_1261 : (1 - 7975 / 10 ^ 9 : ℝ) ^ 1261 ≤ 99 / 100 := by
  set_option exponentiation.threshold 2000 in norm_num

/-- (helper) `0.99 < (1 − 7.976 × 10⁻⁶)^{1260}`. -/
theorem b_pow_1260 : (99 / 100 : ℝ) < (1 - 7976 / 10 ^ 9) ^ 1260 := by
  set_option exponentiation.threshold 2000 in norm_num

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
  refine ⟨fun θ h1 h2 => ?_, by unfold holdFactor; norm_num, fun G hG1 hG2 => ?_⟩
  · -- AM–GM against the values at `θ₀ = 509/1000`
    set u0 : ℝ := 6 / 100 + (1 - 6 / 100) * (509 / 1000) with hu0
    set v0 : ℝ := 1 - ((1 - 6 / 100) * (509 / 1000)) ^ 2 with hv0
    have hu0p : 0 < u0 := by rw [hu0]; norm_num
    have hv0p : 0 < v0 := by rw [hv0]; norm_num
    set u := 6 / 100 + (1 - 6 / 100) * θ with hu
    set v := 1 - ((1 - 6 / 100) * θ) ^ 2 with hv
    have hu_nn : 0 ≤ u := by rw [hu]; nlinarith
    have hv_nn : 0 ≤ v := by rw [hv]; nlinarith
    have hfac : holdFactor θ = u0 ^ 2 * v0 ^ 3 * ((u / u0) ^ 2 * (v / v0) ^ 3) := by
      unfold holdFactor; rw [← hu, ← hv]; field_simp
    have ham := b_amgm23 (u / u0) (v / v0) (by positivity) (by positivity)
    -- the arithmetic mean is a concave quadratic in `θ`, at most its value at the vertex
    have hS : (2 * (u / u0) + 3 * (v / v0)) / 5 ≤ 1000000987 / 10 ^ 9 := by
      rw [hu, hv, hu0, hv0]
      rw [div_le_iff₀ (by norm_num)]
      have : (2 * ((6 / 100 + (1 - 6 / 100) * θ) / (6 / 100 + (1 - 6 / 100) * (509 / 1000))) +
          3 * ((1 - ((1 - 6 / 100) * θ) ^ 2) / (1 - ((1 - 6 / 100) * (509 / 1000)) ^ 2))) =
          (2 / (6 / 100 + (1 - 6 / 100) * (509 / 1000))) * (6 / 100 + (1 - 6 / 100) * θ) +
          (3 / (1 - ((1 - 6 / 100) * (509 / 1000)) ^ 2)) * (1 - ((1 - 6 / 100) * θ) ^ 2) := by ring
      rw [this]
      norm_num
      nlinarith [sq_nonneg (θ - 507802 / 10 ^ 6)]
    have hS0 : 0 ≤ (2 * (u / u0) + 3 * (v / v0)) / 5 := by positivity
    have h5 := pow_le_pow_left₀ hS0 hS 5
    have hg0 : 0 ≤ u0 ^ 2 * v0 ^ 3 := by positivity
    rw [hfac]
    calc u0 ^ 2 * v0 ^ 3 * ((u / u0) ^ 2 * (v / v0) ^ 3)
        ≤ u0 ^ 2 * v0 ^ 3 * (1000000987 / 10 ^ 9) ^ 5 :=
          mul_le_mul_of_nonneg_left (ham.trans h5) hg0
      _ ≤ 1329232 / 10 ^ 7 := by rw [hu0, hv0]; norm_num
  · have hGp : 0 < 6 / 10 ^ 5 * G := by linarith
    have hc : (1128 : ℝ) ≤ 9 / 1000 / (6 / 10 ^ 5 * G) ∧ 9 / 1000 / (6 / 10 ^ 5 * G) < 1129 := by
      constructor
      · rw [le_div_iff₀ hGp]; linarith
      · rw [div_lt_iff₀ hGp]; linarith
    have l1 : 0 ≤ 1 - 6 / 10 ^ 5 * G := by linarith
    have l2 : 1 - 6 / 10 ^ 5 * G ≤ 1 - 7975 / 10 ^ 9 := by linarith
    have l3 : (1 - 7976 / 10 ^ 9 : ℝ) ≤ 1 - 6 / 10 ^ 5 * G := by linarith
    have l4 : (795 / 10 ^ 8 ≤ 6 / 10 ^ 5 * G ∧ 6 / 10 ^ 5 * G < 805 / 10 ^ 8) := ⟨by linarith, by linarith⟩
    have l5 : (0 : ℝ) ≤ 1 - 7976 / 10 ^ 9 := by norm_num
    have m1 : (1 - 6 / 10 ^ 5 * G) ^ 1261 ≤ (1 - 7975 / 10 ^ 9) ^ 1261 := pow_le_pow_left₀ l1 l2 _
    have m2 : (1 - 7976 / 10 ^ 9 : ℝ) ^ 1260 ≤ (1 - 6 / 10 ^ 5 * G) ^ 1260 := pow_le_pow_left₀ l5 l3 _
    set_option maxRecDepth 100000 in
    exact ⟨l4, m1.trans b_pow_1261, b_pow_1260.trans_le m2, hc.1, hc.2⟩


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
  set lam : ι → ℝ := fun p => if p ∈ Uc then 1 else 0 with hlam
  have lower : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      g * ib * (min m Uc.card : ℕ) + ∑ p ∈ Uc, u p ≤ riskHazard m g ib lam u uo (fun _ => 1) e := by
    intro e he
    unfold riskHazard
    set v : ι → ℝ := fun p => g * (ib * e p + lam p * (1 - e p)) with hv
    have hvU : ∀ p ∈ Uc, g * ib ≤ v p := by
      intro p hp
      simp only [hv, hlam, hp, ↓reduceIte, one_mul]
      have := he p
      nlinarith [mul_nonneg (sub_nonneg.mpr hib1) (sub_nonneg.mpr this.2)]
    have hv0 : ∀ p, 0 ≤ v p := by
      intro p
      simp only [hv, hlam]
      have := he p
      split_ifs
      · exact mul_nonneg hg (by nlinarith [mul_nonneg hib0 this.1, this.2])
      · exact mul_nonneg hg (by nlinarith [mul_nonneg hib0 this.1])
    -- the adversarial term
    have hadv : g * ib * (min m Uc.card : ℕ) ≤ topSum m v := by
      rcases le_total m Uc.card with h | h
      · obtain ⟨A, hAU, hA⟩ := Finset.exists_subset_card_eq h
        have h1 := le_topSum m v A hA
        have h2 : ∑ p ∈ A, g * ib ≤ ∑ p ∈ A, v p := Finset.sum_le_sum fun p hp => hvU p (hAU hp)
        rw [Finset.sum_const, hA, nsmul_eq_mul] at h2
        rw [min_eq_left h]
        linarith
      · obtain ⟨A, hUA, hA⟩ := Finset.exists_superset_card_eq h hm
        have h1 := le_topSum m v A hA
        have h2 : ∑ p ∈ Uc, v p ≤ ∑ p ∈ A, v p :=
          Finset.sum_le_sum_of_subset_of_nonneg hUA fun p _ _ => hv0 p
        have h3 : ∑ p ∈ Uc, g * ib ≤ ∑ p ∈ Uc, v p := Finset.sum_le_sum hvU
        rw [Finset.sum_const, nsmul_eq_mul] at h3
        rw [min_eq_right h]
        linarith
    -- the own terms
    have hown : ∑ p ∈ Uc, u p ≤ ∑ p, (u p * e p + lam p * uo p * (1 - e p)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p ∈ Uc)]
      have hf : Finset.univ.filter (fun p => p ∈ Uc) = Uc := by ext; simp
      rw [hf]
      have h1 : ∑ p ∈ Uc, u p ≤ ∑ p ∈ Uc, (u p * e p + lam p * uo p * (1 - e p)) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [hlam, hp, ↓reduceIte, one_mul]
        have := he p
        nlinarith [huo p]
      have h2 : 0 ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ Uc), (u p * e p + lam p * uo p * (1 - e p)) := by
        apply Finset.sum_nonneg
        intro p hp
        simp only [Finset.mem_filter] at hp
        simp only [hlam, hp.2, ↓reduceIte, zero_mul, add_zero]
        exact mul_nonneg (hu p) (he p).1
      linarith
    linarith
  refine ⟨lower, le_antisymm ?_ (lower lam fun p => by by_cases hp : p ∈ Uc <;> simp [hlam, hp])⟩
  -- the plan that serves `Uc`
  unfold riskHazard
  set e : ι → ℝ := fun p => if p ∈ Uc then 1 else 0 with he
  have hv : (fun p => g * (ib * e p + lam p * (1 - e p))) = fun p => if p ∈ Uc then g * ib else 0 := by
    funext p; simp only [he, hlam]; split_ifs <;> ring
  have hown : ∑ p, (u p * e p + lam p * uo p * (1 - e p)) = ∑ p ∈ Uc, u p := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p ∈ Uc)]
    have hf : Finset.univ.filter (fun p => p ∈ Uc) = Uc := by ext; simp
    rw [hf]
    have h1 : ∑ p ∈ Uc, (u p * e p + lam p * uo p * (1 - e p)) = ∑ p ∈ Uc, u p :=
      Finset.sum_congr rfl fun p hp => by simp only [he, hlam, hp, ↓reduceIte]; ring
    have h2 : ∑ p ∈ Finset.univ.filter (fun p => p ∉ Uc), (u p * e p + lam p * uo p * (1 - e p)) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        simp only [Finset.mem_filter] at hp
        simp only [he, hlam, hp.2, ↓reduceIte]; ring
    rw [h1, h2, add_zero]
  rw [hv, hown]
  have hgi : 0 ≤ g * ib := mul_nonneg hg hib0
  rcases le_total m Uc.card with h | h
  · rw [min_eq_left h]
    have := topSum_le_of_cap m (fun p => if p ∈ Uc then g * ib else 0) (g * ib) hm
      (fun p => by by_cases hp : p ∈ Uc <;> simp [hp, hgi])
    linarith
  · rw [min_eq_right h]
    have := topSum_le_lp m (fun p => if p ∈ Uc then g * ib else 0) 0 hm
    have e2 : ∑ p, max ((fun p => if p ∈ Uc then g * ib else 0) p - 0) 0 = ∑ p ∈ Uc, g * ib := by
      calc ∑ p, max ((fun p => if p ∈ Uc then g * ib else 0) p - 0) 0 = ∑ p, (if p ∈ Uc then g * ib else 0) :=
            Finset.sum_congr rfl fun p _ => by by_cases hp : p ∈ Uc <;> simp [hp, hgi]
        _ = ∑ p ∈ Uc, g * ib := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, zero_add] at this e2
    linarith

/-- **The worked round's records (Section 10).** Ninety parties at `10⁻⁷` and ten at `10⁻⁵`. -/
noncomputable def recB (p : Fin 100) : ℝ := if p.val < 90 then 1 / 10 ^ 7 else 1 / 10 ^ 5

/-- (helper) The parties from index `j` on, for `j ≥ 90`, all hold the poor record: their records add up to
`(100 − j)·10⁻⁵`. -/
theorem b_rec_tail (j : ℕ) (hj : 90 ≤ j) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin 100 => j ≤ p.val), recB p =
      ((Finset.univ.filter (fun p : Fin 100 => j ≤ p.val)).card : ℝ) * (1 / 10 ^ 5) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter] at hp
  unfold recB
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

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
  have hib0 : 0 ≤ ib := by rw [hib]; norm_num
  have hib1 : ib ≤ 1 := by rw [hib]; norm_num
  refine ⟨fun j hj1 hj2 => ?_, ?_, ?_, ?_, ?_⟩
  · have hcard : (Finset.univ.filter (fun p : Fin 100 => j ≤ p.val)).card = 100 - j := by
      have : Finset.univ.filter (fun p : Fin 100 => j ≤ p.val) =
          (Finset.Ico j 100).attachFin (fun x hx => (Finset.mem_Ico.mp hx).2) := by
        ext p; simp [Finset.mem_attachFin]
      rw [this, Finset.card_attachFin, Nat.card_Ico]
    have hsum := b_rec_tail j hj1
    rw [hcard] at hsum
    obtain ⟨h1, h2⟩ := partial_cover_least 6 (1 / 1000) ib recB recB
      (Finset.univ.filter (fun p : Fin 100 => j ≤ p.val)) (by simp) (by norm_num) hib0 hib1
      (fun p => by unfold recB; split_ifs <;> norm_num) (fun p => le_rfl)
    rw [hcard, hsum] at h1 h2
    exact ⟨h1, h2⟩
  all_goals subst hib
  · rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num
  · norm_num
  · rw [abs_le]; constructor <;> norm_num

/-- (helper) A dual bound for Proposition 10.6's total hazard: for weights `0 ≤ w ≤ 1` summing to `m` and any plan
`0 ≤ e ≤ D`, the total hazard is at least `Σ_p min(0, c·w_p + u_p − h_p)·D_p + Σ_p h_p·D_p`. -/
theorem b_total_ge_dual {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c : ℝ) (u h D e w : ι → ℝ)
    (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) (hsum : ∑ p, w p = m)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    ∑ p, min 0 (c * w p + u p - h p) * D p + ∑ p, h p * D p ≤ totalHazard m c u h D e := by
  unfold totalHazard hazard
  have h1 := mul_le_mul_of_nonneg_left (a_topSum_ge_weighted m e w hm hw0 hw1 hsum) hc
  have h2 : ∀ p, min 0 (c * w p + u p - h p) * D p ≤ (c * w p + u p - h p) * e p := by
    intro p
    rcases le_total 0 (c * w p + u p - h p) with hk | hk
    · rw [min_eq_left hk, zero_mul]; exact mul_nonneg hk (he0 p)
    · rw [min_eq_right hk]; nlinarith [heD p]
  have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => h2 p
  have E : c * ∑ p, w p * e p + ∑ p, u p * e p + ∑ p, h p * (D p - e p) =
      ∑ p, (c * w p + u p - h p) * e p + ∑ p, h p * D p := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith

/-- (helper) A sum over the worked round's hundred parties splits as ninety good records and ten poor ones. -/
theorem b_sum_split (f : Fin 100 → ℝ) (a b : ℝ) (hf : ∀ p : Fin 100, f p = if p.val < 90 then a else b) :
    ∑ p, f p = 90 * a + 10 * b := by
  rw [Finset.sum_congr rfl fun p _ => hf p, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have c1 : (Finset.univ.filter (fun p : Fin 100 => p.val < 90)).card = 90 := by decide
  have c2 : (Finset.univ.filter (fun p : Fin 100 => ¬ p.val < 90)).card = 10 := by decide
  rw [c1, c2]; norm_num

/-- (helper) `Top_6` of the plan that serves the ninety good records in full is `6`. -/
theorem b_top_good : topSum 6 (fun p : Fin 100 => if p.val < 90 then (1 : ℝ) else 0) = 6 := by
  apply le_antisymm
  · have := topSum_le_lp 6 (fun p : Fin 100 => if p.val < 90 then (1 : ℝ) else 0) 1 (by simp)
    have hz : ∑ p : Fin 100, max ((if p.val < 90 then (1 : ℝ) else 0) - 1) 0 = 0 :=
      Finset.sum_eq_zero fun p _ => by split_ifs <;> norm_num
    rw [hz] at this; push_cast at this; linarith
  · have := a_topSum_ge_weighted 6 (fun p : Fin 100 => if p.val < 90 then (1 : ℝ) else 0)
      (fun p => if p.val < 90 then 1 / 15 else 0) (by simp) (fun p => by split_ifs <;> norm_num)
      (fun p => by split_ifs <;> norm_num)
      (by rw [b_sum_split _ (1 / 15) 0 (fun p => rfl)]; norm_num)
    rw [b_sum_split _ (1 / 15) 0 (fun p => by split_ifs <;> simp [*])] at this
    linarith

/-- (helper) `Top_6` of the zero plan and of the plan that serves all hundred. -/
theorem b_top_const (a : ℝ) : topSum 6 (fun _ : Fin 100 => a) = 6 * a := by
  apply le_antisymm
  · have := topSum_le_lp 6 (fun _ : Fin 100 => a) a (by simp)
    simp only [sub_self, max_self, Finset.sum_const_zero, add_zero] at this
    push_cast at this; linarith
  · have := a_topSum_ge_weighted 6 (fun _ : Fin 100 => a) (fun _ => 6 / 100) (by simp)
      (fun p => by norm_num) (fun p => by norm_num) (by simp; norm_num)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith

/-- (helper) The least total hazard of the worked round with unit demands and a common outside hazard `h`, `0 ≤ h ≤
10⁻⁵`: every plan has total hazard at least `min(0, 90·(c/15 + 10⁻⁷ − h)) + 100·h`. -/
theorem b_worked_lower (c h : ℝ) (hc : 0 ≤ c) (hh : h ≤ 1 / 10 ^ 5) (e : Fin 100 → ℝ)
    (he : ∀ p, 0 ≤ e p ∧ e p ≤ 1) :
    min 0 (90 * (c / 15 + 1 / 10 ^ 7 - h)) + 100 * h ≤ totalHazard 6 c recB (fun _ => h) (fun _ => 1) e := by
  have := b_total_ge_dual 6 c recB (fun _ => h) (fun _ => 1) e (fun p => if p.val < 90 then 1 / 15 else 0) hc
    (by simp) (fun p => by split_ifs <;> norm_num) (fun p => by split_ifs <;> norm_num)
    (by rw [b_sum_split _ (1 / 15) 0 (fun p => rfl)]; norm_num) (fun p => (he p).1) (fun p => (he p).2)
  rw [b_sum_split _ (min 0 (c * (1 / 15) + 1 / 10 ^ 7 - h) * 1) (min 0 (c * 0 + 1 / 10 ^ 5 - h) * 1)
      (fun p => by unfold recB; split_ifs <;> rfl),
    b_sum_split _ (h * 1) (h * 1) (fun p => by split_ifs <;> rfl)] at this
  have e2 : min 0 (c * 0 + 1 / 10 ^ 5 - h) = 0 := min_eq_left (by linarith)
  rw [e2] at this
  have e3 : 90 * (min 0 (c * (1 / 15) + 1 / 10 ^ 7 - h) * 1) = min 0 (90 * (c / 15 + 1 / 10 ^ 7 - h)) := by
    rw [mul_one]
    rcases le_total 0 (c * (1 / 15) + 1 / 10 ^ 7 - h) with hk | hk
    · rw [min_eq_left hk, min_eq_left (by linarith)]; ring
    · rw [min_eq_right hk, min_eq_right (by linarith)]; ring
  linarith

/-- (helper) The total hazards of three plans in the worked round (unit demands, common outside hazard `h`): serving
the ninety good records, `6c + 90·10⁻⁷ + 10h`; serving no one, `100h`; serving all, `6c + U` with
`U = 90·10⁻⁷ + 10·10⁻⁵`. -/
theorem b_worked_plans (c h : ℝ) :
    totalHazard 6 c recB (fun _ => h) (fun _ => 1) (fun p => if p.val < 90 then 1 else 0) =
        6 * c + 90 * (1 / 10 ^ 7) + 10 * h ∧
      totalHazard 6 c recB (fun _ => h) (fun _ => 1) (fun _ => 0) = 100 * h ∧
      totalHazard 6 c recB (fun _ => h) (fun _ => 1) (fun _ => 1) =
        6 * c + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) := by
  unfold totalHazard hazard
  refine ⟨?_, ?_, ?_⟩
  · rw [b_top_good, b_sum_split _ (1 / 10 ^ 7 * 1) (1 / 10 ^ 5 * 0) (fun p => by unfold recB; split_ifs <;> simp [*]),
      b_sum_split _ (h * (1 - 1)) (h * (1 - 0)) (fun p => by split_ifs <;> simp [*])]
    ring
  · rw [b_top_const 0, b_sum_split _ (1 / 10 ^ 7 * 0) (1 / 10 ^ 5 * 0) (fun p => by unfold recB; split_ifs <;> simp [*]),
      b_sum_split _ (h * (1 - 0)) (h * (1 - 0)) (fun p => by split_ifs <;> simp [*])]
    ring
  · rw [b_top_const 1, b_sum_split _ (1 / 10 ^ 7 * 1) (1 / 10 ^ 5 * 1) (fun p => by unfold recB; split_ifs <;> simp [*]),
      b_sum_split _ (h * (1 - 1)) (h * (1 - 1)) (fun p => by split_ifs <;> simp [*])]
    ring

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
  have hc0 : 0 ≤ c := by rw [hc]; norm_num
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_⟩
  · have := b_worked_lower c (5 / 10 ^ 6) hc0 (by norm_num) e he
    have hm : min 0 (90 * (c / 15 + 1 / 10 ^ 7 - 5 / 10 ^ 6)) = 90 * (c / 15 + 1 / 10 ^ 7 - 5 / 10 ^ 6) :=
      min_eq_right (by rw [hc]; norm_num)
    rw [hm] at this; linarith
  · have := b_worked_lower c (3 / 10 ^ 6) hc0 (by norm_num) e he
    have hm : min 0 (90 * (c / 15 + 1 / 10 ^ 7 - 3 / 10 ^ 6)) = 90 * (c / 15 + 1 / 10 ^ 7 - 3 / 10 ^ 6) :=
      min_eq_right (by rw [hc]; norm_num)
    rw [hm] at this; linarith
  · have := b_worked_lower c (2 / 10 ^ 6) hc0 (by norm_num) e he
    have hm : min 0 (90 * (c / 15 + 1 / 10 ^ 7 - 2 / 10 ^ 6)) = 0 := min_eq_left (by rw [hc]; norm_num)
    rw [hm] at this; linarith
  subst hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [abs_le]; constructor <;> norm_num) | norm_num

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
  exact b_worked_plans c h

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
  refine ⟨fun j hj => ?_, fun j hj => ?_, by rw [hc]; norm_num, by norm_num⟩
  · have : Finset.univ.filter (fun p : Fin 90 => (2 * j / 90 : ℝ) < 2 * ((p.val : ℝ) + 1) / 90) =
        (Finset.Ico j 90).attachFin (fun x hx => (Finset.mem_Ico.mp hx).2) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin, Finset.mem_Ico]
      constructor
      · intro h
        have h' : (j : ℝ) < (p.val : ℝ) + 1 := by linarith
        have h'' : j < p.val + 1 := by exact_mod_cast h'
        exact ⟨by omega, p.isLt⟩
      · rintro ⟨h1, _⟩
        have : (j : ℝ) ≤ p.val := by exact_mod_cast h1
        linarith
    rw [this, Finset.card_attachFin, Nat.card_Ico]
  · subst hc
    have hk : ((90 - j : ℕ) : ℝ) = 90 - (j : ℝ) := by push_cast [Nat.cast_sub hj]; ring
    rw [hk]
    constructor
    · intro h
      by_contra hlt
      have : (j : ℝ) ≤ 20 := by exact_mod_cast (by omega : j ≤ 20)
      norm_num at h
      linarith
    · intro h
      have : (21 : ℝ) ≤ j := by exact_mod_cast h
      norm_num
      linarith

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
  intro i hi1 hin
  by_contra hS
  have h := hT i hi1 hin hS
  have hb : lastSettlement S (i - 1) ≤ i - 1 := Nat.findGreatest_le _
  have hmono : f (i - 1) ≤ f (lastSettlement S (i - 1)) := hf hb
  have := hfall i hi1 hin
  linarith

/-- (helper) Under the settlement test with `G = 1` on the floor `c − i` (one point a version), a version `i ≥ 1`
passed by ordinary approval needs the version before it to be a settlement: `S (i − 1)` or `i − 1 = 0`. -/
theorem c_prev_settled (S : ℕ → Prop) [DecidablePred S] (c : ℚ) (n i : ℕ)
    (hT : SettlementTest S 1 (fun i => c - i) n) (hi1 : 1 ≤ i) (hin : i ≤ n) (hS : ¬ S i) :
    i - 1 = 0 ∨ S (i - 1) := by
  have h := hT i hi1 hin hS
  have hb : lastSettlement S (i - 1) ≤ i - 1 := Nat.findGreatest_le _
  simp only at h
  have hge : (i : ℚ) - 1 ≤ (lastSettlement S (i - 1) : ℚ) := by linarith
  have hcast : ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 := by push_cast [Nat.cast_sub hi1]; ring
  have heq : lastSettlement S (i - 1) = i - 1 := by
    have : ((i - 1 : ℕ) : ℚ) ≤ (lastSettlement S (i - 1) : ℚ) := by rw [hcast]; exact hge
    exact le_antisymm hb (by exact_mod_cast this)
  by_cases h0 : i - 1 = 0
  · exact Or.inl h0
  · right
    have := (Nat.findGreatest_eq_iff.1 heq).2.1 h0
    exact this

/-- **Proposition 12.17, the worked example: five explicit approvals are needed, not only enough.** From a floor of
`95`, ten versions of one point each (`f i = 95 − i`) under the settlement test with `G = 1`: whichever versions are
approved explicitly, if the test passes then at least five of the versions `1` to `10` are settlements, since each
pair `(2k − 1, 2k)` holds one. With release 13's `worked_ratchet` (the even versions pass with five), five is the
least number. -/
theorem ratchet_five_needed (S : ℕ → Prop) [DecidablePred S]
    (hT : SettlementTest S 1 (fun i => 95 - i) 10) :
    5 ≤ ((Finset.Icc 1 10).filter S).card := by
  have pair : ∀ k, 1 ≤ k → k ≤ 5 → S (2 * k - 1) ∨ S (2 * k) := by
    intro k hk1 hk5
    by_contra h
    rw [not_or] at h
    have := c_prev_settled S 95 10 (2 * k) hT (by omega) (by omega) h.2
    rcases this with h0 | h1
    · omega
    · exact h.1 (by simpa using h1)
  classical
  set g : ℕ → ℕ := fun k => if S (2 * k - 1) then 2 * k - 1 else 2 * k with hg
  have hgk : ∀ k, 1 ≤ k → k ≤ 5 → (g k = 2 * k - 1 ∧ S (2 * k - 1)) ∨ (g k = 2 * k ∧ S (2 * k)) := by
    intro k hk1 hk5
    by_cases h : S (2 * k - 1)
    · left; simp [hg, h]
    · right; exact ⟨by simp [hg, h], (pair k hk1 hk5).resolve_left h⟩
  have hinj : Set.InjOn g (Finset.Icc 1 5 : Finset ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    rcases hgk a ha.1 ha.2 with ⟨ha', -⟩ | ⟨ha', -⟩ <;> rcases hgk b hb.1 hb.2 with ⟨hb', -⟩ | ⟨hb', -⟩ <;> omega
  have hsub : (Finset.Icc 1 5).image g ⊆ (Finset.Icc 1 10).filter S := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases hgk k hk.1 hk.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> exact ⟨⟨by omega, by omega⟩, h2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at this
  simpa using this

/-- (helper) A floor falling by `a ≥ 0` a version never rises. -/
theorem c_lin_antitone (c a : ℚ) (ha : 0 ≤ a) : Antitone (fun i : ℕ => c - a * i) := by
  intro x y hxy
  have : (x : ℚ) ≤ y := by exact_mod_cast hxy
  show c - a * y ≤ c - a * x
  nlinarith

/-- (helper) A floor falling by `a` a version falls by `a` from version `i − 1` to `i`, more than `G` when `G < a`. -/
theorem c_lin_fall (c a : ℚ) (i : ℕ) (hi1 : 1 ≤ i) (hG : 1 < a) :
    (1 : ℚ) < (fun i : ℕ => c - a * i) (i - 1) - (fun i : ℕ => c - a * i) i := by
  show 1 < c - a * ((i - 1 : ℕ) : ℚ) - (c - a * i)
  push_cast [Nat.cast_sub hi1]
  linarith

/-- **Proposition 12.17, the worked example's other two cases.** Two versions of five points (`95, 90, 85`) need two
explicit approvals, and one version of ten points (`95, 85`) needs one: under the settlement test with `G = 1` every
version is a settlement; and approving every version passes the test. -/
theorem ratchet_two_and_one :
    (∀ (S : ℕ → Prop) [DecidablePred S], SettlementTest S 1 (fun i => 95 - 5 * i) 2 → S 1 ∧ S 2) ∧
      SettlementTest (fun _ => True) 1 (fun i => 95 - 5 * i) 2 ∧
      (∀ (S : ℕ → Prop) [DecidablePred S], SettlementTest S 1 (fun i => 95 - 10 * i) 1 → S 1) ∧
      SettlementTest (fun _ => True) 1 (fun i => 95 - 10 * i) 1 := by
  refine ⟨fun S _ hT => ?_, fun i _ _ h => absurd trivial h, fun S _ hT => ?_, fun i _ _ h => absurd trivial h⟩
  · have hall := every_step_settled S 1 (fun i => 95 - 5 * i) 2 (c_lin_antitone 95 5 (by norm_num))
      (fun i hi1 _ => c_lin_fall 95 5 i hi1 (by norm_num)) hT
    exact ⟨hall 1 le_rfl (by norm_num), hall 2 (by norm_num) le_rfl⟩
  · exact every_step_settled S 1 (fun i => 95 - 10 * i) 1 (c_lin_antitone 95 10 (by norm_num))
      (fun i hi1 _ => c_lin_fall 95 10 i hi1 (by norm_num)) hT 1 le_rfl le_rfl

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

/-- (helper) The box is compact. -/
theorem d_box_compact (D : ι → ℝ) : IsCompact (planBox D) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- (helper) The box is closed. -/
theorem d_box_closed (D : ι → ℝ) : IsClosed (planBox D) := (d_box_compact D).isClosed

/-- (helper) The box is convex. -/
theorem d_box_convex (D : ι → ℝ) : Convex ℝ (planBox D) := convex_pi fun _ _ => convex_Icc _ _

/-- (helper) Membership in the box. -/
theorem d_mem_box {D e : ι → ℝ} : e ∈ planBox D ↔ ∀ p, 0 ≤ e p ∧ e p ≤ D p := by
  simp only [planBox, Set.mem_univ_pi, Set.mem_Icc]

/-- (helper) The set of plans with all entries at least `b` is closed. -/
theorem d_floor_closed (b : ℝ) : IsClosed {e : ι → ℝ | ∀ p, b ≤ e p} := by
  have : {e : ι → ℝ | ∀ p, b ≤ e p} = ⋂ p, {e : ι → ℝ | b ≤ e p} := by ext; simp
  rw [this]
  exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)

/-- (helper) A closed set of plans of the box on which `H` is continuous attains its least, when nonempty. -/
theorem d_attain {H : (ι → ℝ) → ℝ} {D : ι → ℝ} (hHc : ContinuousOn H (planBox D)) {K : Set (ι → ℝ)}
    (hK : K ⊆ planBox D) (hKc : IsClosed K) (hne : K.Nonempty) :
    ∃ e ∈ K, ∀ y ∈ K, H e ≤ H y := by
  have hcpt : IsCompact K := (d_box_compact D).of_isClosed_subset hKc hK
  obtain ⟨e, he, hmin⟩ := hcpt.exists_isMinOn hne (hHc.mono hK)
  exact ⟨e, he, fun y hy => hmin hy⟩

/-- (helper) When `e ∈ K` is least on `K`, `leastOn H K = H e`. -/
theorem d_leastOn_eq {H : (ι → ℝ) → ℝ} {K : Set (ι → ℝ)} {e : ι → ℝ} (he : e ∈ K) (hmin : ∀ y ∈ K, H e ≤ H y) :
    leastOn H K = H e := by
  unfold leastOn
  apply le_antisymm
  · exact csInf_le ⟨H e, by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy⟩ ⟨e, he, rfl⟩
  · exact le_csInf ⟨H e, e, he, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy)

/-- (helper) A limit of near-feasible plans: if for every `k` some plan of the box has `H ≤ c + 1/(k+1)` and every
entry at least `b − 1/(k+1)`, some plan of the box has `H ≤ c` and every entry at least `b`. -/
theorem d_limit {H : (ι → ℝ) → ℝ} {D : ι → ℝ} (hHc : ContinuousOn H (planBox D)) (c b : ℝ)
    (h : ∀ k : ℕ, ∃ e ∈ planBox D, H e ≤ c + 1 / ((k : ℝ) + 1) ∧ ∀ p, b - 1 / ((k : ℝ) + 1) ≤ e p) :
    ∃ e ∈ planBox D, H e ≤ c ∧ ∀ p, b ≤ e p := by
  set t : ℕ → Set (ι → ℝ) := fun k =>
    (planBox D ∩ H ⁻¹' Set.Iic (c + 1 / ((k : ℝ) + 1))) ∩ {e | ∀ p, b - 1 / ((k : ℝ) + 1) ≤ e p} with ht
  have hmono : ∀ k : ℕ, 1 / ((k : ℝ) + 1 + 1) ≤ 1 / ((k : ℝ) + 1) := fun k =>
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsub : ∀ k, t (k + 1) ⊆ t k := by
    intro k e he
    simp only [ht, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Nat.cast_add,
      Nat.cast_one] at he ⊢
    refine ⟨⟨he.1.1, by linarith [hmono k, he.1.2]⟩, fun p => by linarith [hmono k, he.2 p]⟩
  have hcl : ∀ k, IsClosed (t k) := fun k =>
    (hHc.preimage_isClosed_of_isClosed (d_box_closed D) isClosed_Iic).inter (d_floor_closed _)
  have hne : ∀ k, (t k).Nonempty := fun k => by
    obtain ⟨e, he, h1, h2⟩ := h k
    exact ⟨e, ⟨he, h1⟩, h2⟩
  have hcpt : IsCompact (t 0) :=
    (d_box_compact D).of_isClosed_subset (hcl 0) (fun e he => he.1.1)
  obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hsub hne hcpt hcl
  rw [Set.mem_iInter] at he
  refine ⟨e, (he 0).1.1, ?_, fun p => ?_⟩
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have := (he k).1.2
    simp only [Set.mem_preimage, Set.mem_Iic] at this
    linarith
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have := (he k).2 p
    linarith


/-! ### Proposition 10.11 on an abstract convex hazard -/

section Frontier

variable {H : (ι → ℝ) → ℝ} {D es : ι → ℝ}

/-- (helper) The levels of the frontier are bounded above by any one demand. -/
theorem d_frontier_bdd [Nonempty ι] (Hs ξ : ℝ) :
    BddAbove {φ | ∃ e ∈ planBox D, H e ≤ Hs + ξ ∧ ∀ p, φ ≤ e p} := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  refine ⟨D p₀, ?_⟩
  rintro φ ⟨e, he, -, hφ⟩
  exact (hφ p₀).trans ((d_mem_box.mp he) p₀).2

/-- (helper) A least plan reaches the level `0`. -/
theorem d_frontier_zero (hes : es ∈ planBox D) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (0 : ℝ) ∈ {φ | ∃ e ∈ planBox D, H e ≤ H es + ξ ∧ ∀ p, φ ≤ e p} :=
  ⟨es, hes, by linarith, fun p => ((d_mem_box.mp hes) p).1⟩

/-- **Proposition 10.11(a), every feasible level is below the frontier.** A plan of the box within `ξ` of the least
whose entries all reach `φ` has `φ ≤ 𝓕(ξ)`. -/
theorem le_slackFrontier [Nonempty ι] {ξ φ : ℝ} {e : ι → ℝ} (he : e ∈ planBox D) (hH : H e ≤ H es + ξ)
    (hφ : ∀ p, φ ≤ e p) : φ ≤ slackFrontier H D (H es) ξ := by
  exact le_csSup (d_frontier_bdd (H es) ξ) ⟨e, he, hH, hφ⟩

/-- **Proposition 10.11(a), the frontier is attained.** Let `H` be continuous on the box and `es` a plan of the box.
For `ξ ≥ 0` some plan of the box has hazard within `ξ` of `H es` and every entry at least `𝓕(ξ)`: the maximum of the
definition exists. -/
theorem slackFrontier_attained [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D) {ξ : ℝ}
    (hξ : 0 ≤ ξ) :
    ∃ e ∈ planBox D, H e ≤ H es + ξ ∧ ∀ p, slackFrontier H D (H es) ξ ≤ e p := by
  apply d_limit hHc
  intro k
  have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨φ, ⟨e, he, hH, hφ⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨0, d_frontier_zero hes hξ⟩
    (show slackFrontier H D (H es) ξ - 1 / ((k : ℝ) + 1) < slackFrontier H D (H es) ξ by linarith)
  exact ⟨e, he, by linarith, fun p => by linarith [hφ p]⟩

/-- **Proposition 10.11(a), nondecreasing.** For `0 ≤ ξ ≤ ξ'`, `𝓕(ξ) ≤ 𝓕(ξ')`. -/
theorem slackFrontier_mono [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D) {ξ ξ' : ℝ}
    (hξ : 0 ≤ ξ) (hξξ : ξ ≤ ξ') : slackFrontier H D (H es) ξ ≤ slackFrontier H D (H es) ξ' := by
  obtain ⟨e, he, hH, hφ⟩ := slackFrontier_attained hHc hes hξ
  exact le_slackFrontier he (by linarith) hφ

/-- **Proposition 10.11(a), concave.** For `H` convex and continuous on the box, `𝓕` is concave on `[0, ∞)`. -/
theorem slackFrontier_concave [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H)
    (hes : es ∈ planBox D) : ConcaveOn ℝ (Set.Ici 0) (slackFrontier H D (H es)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨e₁, he₁, hH₁, hφ₁⟩ := slackFrontier_attained hHc hes hx
  obtain ⟨e₂, he₂, hH₂, hφ₂⟩ := slackFrontier_attained hHc hes hy
  have hmix : a • e₁ + b • e₂ ∈ planBox D := d_box_convex D he₁ he₂ ha hb hab
  have hHmix : H (a • e₁ + b • e₂) ≤ H es + (a • x + b • y) := by
    have h := hHv.2 he₁ he₂ ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have h3 : a * H e₁ + b * H e₂ ≤ a * (H es + x) + b * (H es + y) :=
      add_le_add (mul_le_mul_of_nonneg_left hH₁ ha) (mul_le_mul_of_nonneg_left hH₂ hb)
    have h4 : a * (H es + x) + b * (H es + y) = (a + b) * H es + (a * x + b * y) := by ring
    rw [hab, one_mul] at h4
    linarith
  simp only [smul_eq_mul]
  refine le_slackFrontier hmix (by simpa [smul_eq_mul] using hHmix) fun p => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [hφ₁ p, hφ₂ p]

/-- **Proposition 10.11(a), bounded by every demand, and reaching `min_p D_p`.** `𝓕(ξ) ≤ D p` for every `p`, and once
`ξ ≥ H D − H es` every common lower bound of the demands is at most `𝓕(ξ)` (so `𝓕(ξ) = min_p D_p`). -/
theorem slackFrontier_le_demand [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D) {ξ : ℝ}
    (hξ : 0 ≤ ξ) :
    (∀ p, slackFrontier H D (H es) ξ ≤ D p) ∧
      (H D - H es ≤ ξ → ∀ φ, (∀ p, φ ≤ D p) → φ ≤ slackFrontier H D (H es) ξ) := by
  obtain ⟨e, he, -, hφ⟩ := slackFrontier_attained hHc hes hξ
  refine ⟨fun p => (hφ p).trans ((d_mem_box.mp he) p).2, fun hD φ hφD => ?_⟩
  have hDbox : D ∈ planBox D := d_mem_box.mpr fun p => ⟨((d_mem_box.mp hes) p).1.trans ((d_mem_box.mp hes) p).2, le_rfl⟩
  exact le_slackFrontier hDbox (by linarith) hφD

/-- **Proposition 10.11(a), continuous on `[0, ∞)`.** For `H` convex and continuous on the box, `𝓕` is continuous on
`[0, ∞)`: on the open half-line as a concave function, and at `0` from the right because plans within slacks falling
to `0` have limit points that are least plans (compactness of the box). -/
theorem slackFrontier_continuous [Fintype ι] [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H)
    (hes : es ∈ planBox D) : ContinuousOn (slackFrontier H D (H es)) (Set.Ici 0) := by
  set F := slackFrontier H D (H es) with hF
  have hconc := slackFrontier_concave hHc hHv hes
  intro x hx
  rcases (Set.mem_Ici.mp hx).lt_or_eq with hpos | h0
  · have hint : ContinuousOn F (interior (Set.Ici (0 : ℝ))) := hconc.continuousOn_interior
    rw [interior_Ici] at hint
    exact (hint.continuousAt (Ioi_mem_nhds hpos)).continuousWithinAt
  · subst h0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    -- some positive slack has a frontier below `F 0 + ε`
    have hex : ∃ δ > 0, F δ < F 0 + ε := by
      by_contra hcon
      push Not at hcon
      obtain ⟨e, he, hH, hφ⟩ := d_limit hHc (H es) (F 0 + ε) (fun k => by
        have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
        obtain ⟨e, he, hH, hφ⟩ := slackFrontier_attained hHc hes hk.le
        exact ⟨e, he, hH, fun p => by linarith [hcon _ hk, hφ p]⟩)
      have := le_slackFrontier he (show H e ≤ H es + 0 by linarith) hφ
      linarith
    obtain ⟨δ, hδ, hFδ⟩ := hex
    refine ⟨δ, hδ, fun y hy hyd => ?_⟩
    have hy0 : 0 ≤ y := hy
    rw [Real.dist_eq, abs_lt] at hyd
    have h1 : F 0 ≤ F y := slackFrontier_mono hHc hes le_rfl hy0
    have h2 : F y ≤ F δ := slackFrontier_mono hHc hes hy0 (by linarith)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **Proposition 10.11(b), the rate does not rise.** For `0 ≤ ξ₁ < ξ₂ < ξ₃`, the floor bought per unit of slack on
`[ξ₂, ξ₃]` is at most that on `[ξ₁, ξ₂]`. -/
theorem slackFrontier_rate_falls [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H)
    (hes : es ∈ planBox D) {ξ₁ ξ₂ ξ₃ : ℝ} (h1 : 0 ≤ ξ₁) (h12 : ξ₁ < ξ₂) (h23 : ξ₂ < ξ₃) :
    (slackFrontier H D (H es) ξ₃ - slackFrontier H D (H es) ξ₂) / (ξ₃ - ξ₂) ≤
      (slackFrontier H D (H es) ξ₂ - slackFrontier H D (H es) ξ₁) / (ξ₂ - ξ₁) := by
  exact (slackFrontier_concave hHc hHv hes).slope_anti_adjacent h1 (show (0 : ℝ) ≤ ξ₃ by linarith) h12 h23

/-- **Proposition 10.11(b), the least-hazard rule is the point `ξ = 0`.** If `es` is a least plan of the box,
`𝓕(0)` is the largest common level among least plans. -/
theorem slackFrontier_zero [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D)
    (hmin : ∀ e ∈ planBox D, H es ≤ H e) :
    IsGreatest {φ | ∃ e ∈ planBox D, (∀ y ∈ planBox D, H e ≤ H y) ∧ ∀ p, φ ≤ e p}
      (slackFrontier H D (H es) 0) := by
  obtain ⟨e, he, hH, hφ⟩ := slackFrontier_attained hHc hes le_rfl
  refine ⟨⟨e, he, fun y hy => by linarith [hmin y hy], hφ⟩, ?_⟩
  rintro φ ⟨e', he', hl, hφ'⟩
  exact le_slackFrontier he' (by linarith [hl es hes]) hφ'

/-- (helper) The floor set `{e ∈ box, φ ≤ e}` is closed, in the box, and holds the constant plan `φ` when
`0 ≤ φ ≤ D`. -/
theorem d_floorSet (φ : ℝ) (h0 : 0 ≤ φ) (hD : ∀ p, φ ≤ D p) :
    {e | e ∈ planBox D ∧ ∀ p, φ ≤ e p} ⊆ planBox D ∧ IsClosed {e | e ∈ planBox D ∧ ∀ p, φ ≤ e p} ∧
      (fun _ => φ) ∈ {e | e ∈ planBox D ∧ ∀ p, φ ≤ e p} := by
  refine ⟨fun e he => he.1, (d_box_closed D).inter (d_floor_closed φ), d_mem_box.mpr fun p => ⟨h0, hD p⟩,
    fun p => le_rfl⟩

/-- (helper) The least over a floor set is attained. -/
theorem d_floor_attain (hHc : ContinuousOn H (planBox D)) (φ : ℝ) (h0 : 0 ≤ φ) (hD : ∀ p, φ ≤ D p) :
    ∃ e, (e ∈ planBox D ∧ ∀ p, φ ≤ e p) ∧ leastOn H {e | e ∈ planBox D ∧ ∀ p, φ ≤ e p} = H e ∧
      ∀ y, (y ∈ planBox D ∧ ∀ p, φ ≤ y p) → H e ≤ H y := by
  obtain ⟨hs, hc, hn⟩ := d_floorSet (D := D) φ h0 hD
  obtain ⟨e, he, hmin⟩ := d_attain hHc hs hc ⟨_, hn⟩
  exact ⟨e, he, d_leastOn_eq he hmin, hmin⟩

/-- (helper) A mix of two numbers lies between their common bounds. -/
theorem d_mix_between {lo hi x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : lo ≤ x ∧ x ≤ hi)
    (hy : lo ≤ y ∧ y ≤ hi) : lo ≤ a * x + b * y ∧ a * x + b * y ≤ hi := by
  have e1 : a * lo + b * lo = lo := by rw [← add_mul, hab, one_mul]
  have e2 : a * hi + b * hi = hi := by rw [← add_mul, hab, one_mul]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]

/-- **Proposition 10.11(a), the price of a common floor.** On `0 ≤ φ ≤ min_p D_p`, `𝓟` is nondecreasing and convex
(for `H` convex and continuous on the box). -/
theorem commonFloorPrice_mono_convex (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H) (Hs : ℝ) :
    (∀ φ φ', 0 ≤ φ → φ ≤ φ' → (∀ p, φ' ≤ D p) → commonFloorPrice H D Hs φ ≤ commonFloorPrice H D Hs φ') ∧
      ConvexOn ℝ {φ | 0 ≤ φ ∧ ∀ p, φ ≤ D p} (commonFloorPrice H D Hs) := by
  refine ⟨fun φ φ' h0 hφφ hD => ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨e, he, hv, hmin⟩ := d_floor_attain hHc φ h0 (fun p => hφφ.trans (hD p))
    obtain ⟨e', he', hv', -⟩ := d_floor_attain hHc φ' (h0.trans hφφ) hD
    unfold commonFloorPrice
    have := hmin e' ⟨he'.1, fun p => hφφ.trans (he'.2 p)⟩
    rw [hv, hv']
    linarith
  · rintro x ⟨hx0, hxD⟩ y ⟨hy0, hyD⟩ a b ha hb hab
    simp only [smul_eq_mul]
    exact ⟨by nlinarith, fun p => (d_mix_between ha hb hab ⟨hx0, hxD p⟩ ⟨hy0, hyD p⟩).2⟩
  · rintro x ⟨hx0, hxD⟩ y ⟨hy0, hyD⟩ a b ha hb hab
    obtain ⟨e₁, he₁, hv₁, -⟩ := d_floor_attain hHc x hx0 hxD
    obtain ⟨e₂, he₂, hv₂, -⟩ := d_floor_attain hHc y hy0 hyD
    have hz0 : 0 ≤ a • x + b • y := by simp only [smul_eq_mul]; nlinarith
    have hzD : ∀ p, a • x + b • y ≤ D p := fun p => by
      simp only [smul_eq_mul]; exact (d_mix_between ha hb hab ⟨hx0, hxD p⟩ ⟨hy0, hyD p⟩).2
    obtain ⟨e, he, hv, hmin⟩ := d_floor_attain hHc (a • x + b • y) hz0 hzD
    have hmix : a • e₁ + b • e₂ ∈ planBox D := d_box_convex D he₁.1 he₂.1 ha hb hab
    have hfl : ∀ p, a • x + b • y ≤ (a • e₁ + b • e₂) p := fun p => by
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      nlinarith [mul_le_mul_of_nonneg_left (he₁.2 p) ha, mul_le_mul_of_nonneg_left (he₂.2 p) hb]
    have h1 := hmin _ ⟨hmix, hfl⟩
    have h2 := hHv.2 he₁.1 he₂.1 ha hb hab
    unfold commonFloorPrice
    rw [hv, hv₁, hv₂]
    simp only [smul_eq_mul] at h2 ⊢
    have e3 : a * (H e₁ - Hs) + b * (H e₂ - Hs) = a * H e₁ + b * H e₂ - (a + b) * Hs := by ring
    rw [hab, one_mul] at e3
    linarith

/-- **Proposition 10.11(a), the frontier read through the price.** For `ξ ≥ 0` and a least plan `es`,
`𝓕(ξ)` is the largest `φ ∈ [0, min_p D_p]` with `𝓟(φ) ≤ ξ`. -/
theorem slackFrontier_eq_price [Nonempty ι] (hHc : ContinuousOn H (planBox D)) (hes : es ∈ planBox D) {ξ : ℝ}
    (hξ : 0 ≤ ξ) :
    IsGreatest {φ | 0 ≤ φ ∧ (∀ p, φ ≤ D p) ∧ commonFloorPrice H D (H es) φ ≤ ξ} (slackFrontier H D (H es) ξ) := by
  obtain ⟨e, he, hH, hφ⟩ := slackFrontier_attained hHc hes hξ
  have hF0 : 0 ≤ slackFrontier H D (H es) ξ :=
    le_slackFrontier hes (by linarith) fun p => ((d_mem_box.mp hes) p).1
  have hFD := (slackFrontier_le_demand hHc hes hξ).1
  refine ⟨⟨hF0, hFD, ?_⟩, ?_⟩
  · obtain ⟨e', he', hv, hmin⟩ := d_floor_attain hHc _ hF0 hFD
    unfold commonFloorPrice
    rw [hv]
    linarith [hmin e ⟨he, hφ⟩]
  · rintro φ ⟨h0, hD, hP⟩
    obtain ⟨e', he', hv, -⟩ := d_floor_attain hHc φ h0 hD
    unfold commonFloorPrice at hP
    rw [hv] at hP
    exact le_slackFrontier he'.1 (by linarith) he'.2

end Frontier

/-! ### Proposition 10.11(c): the floor of Section 10 with unequal demands -/

/-- **Proposition 10.11(c), the two floors agree up to `min_p D_p`.** If `φ ≤ D p` for every `p`, the floor
`e p ≥ min (D p) φ` of Section 10 is the common floor `e p ≥ φ`. -/
theorem capped_floor_eq {D e : ι → ℝ} {φ : ℝ} (hφ : ∀ p, φ ≤ D p) :
    (∀ p, min (D p) φ ≤ e p) ↔ ∀ p, φ ≤ e p := by
  refine forall_congr' fun p => ?_
  rw [min_eq_right (hφ p)]

/-- **Proposition 10.11(c), the instance.** Two parties, `c = 0`, net own hazards `(1, 1)` (so `H(e) = e₀ + e₁` and
`H* = 0`), demands `D = (1, 2)`: the frontier of the floor `e p ≥ min (D p) φ` over `φ ∈ [0, 2]`. -/
noncomputable def cappedFrontier (ξ : ℝ) : ℝ :=
  sSup {φ | 0 ≤ φ ∧ φ ≤ 2 ∧ ∃ e ∈ planBox ![(1 : ℝ), 2], e 0 + e 1 ≤ ξ ∧ ∀ p, min (![(1 : ℝ), 2] p) φ ≤ e p}

/-- **Proposition 10.11(c), the instance's frontier.** For `0 ≤ ξ ≤ 3` the frontier is `ξ/2` up to `ξ = 2` and
`ξ − 1` from `2` to `3` (the floor costs `2φ` up to `1` and `1 + φ` after): slopes `1/2` then `1`. -/
theorem cappedFrontier_eq {ξ : ℝ} (h0 : 0 ≤ ξ) (h3 : ξ ≤ 3) :
    cappedFrontier ξ = if ξ ≤ 2 then ξ / 2 else ξ - 1 := by
  unfold cappedFrontier
  apply IsGreatest.csSup_eq
  constructor
  · split_ifs with h2
    · refine ⟨by linarith, by linarith, ![ξ / 2, ξ / 2], d_mem_box.mpr ?_, by simp, ?_⟩
      · intro p; fin_cases p <;> simp <;> constructor <;> linarith
      · intro p; fin_cases p <;> simp
    · refine ⟨by linarith, by linarith, ![1, ξ - 1], d_mem_box.mpr ?_, by simp, ?_⟩
      · intro p; fin_cases p
        · simp
        · simp; constructor <;> linarith
      · intro p; fin_cases p <;> simp
  · rintro φ ⟨hφ0, hφ2, e, -, hsum, hfl⟩
    have h0' := hfl 0
    have h1' := hfl 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0' h1'
    rw [min_eq_right hφ2] at h1'
    split_ifs with h2
    · rcases le_total φ 1 with h | h
      · rw [min_eq_right h] at h0'; linarith
      · rw [min_eq_left h] at h0'; linarith
    · rcases le_total φ 1 with h | h
      · rw [min_eq_right h] at h0'; linarith
      · rw [min_eq_left h] at h0'; linarith

/-- **Proposition 10.11(c), not concave past `min_p D_p`.** The instance's frontier is not concave on `[0, 3]`:
`𝓕(2) = 1` lies below the chord from `𝓕(0) = 0` to `𝓕(3) = 2`. -/
theorem cappedFrontier_not_concave : ¬ ConcaveOn ℝ (Set.Icc 0 3) cappedFrontier := by
  intro h
  have h2 := h.2 (show (0 : ℝ) ∈ Set.Icc 0 3 by norm_num) (show (3 : ℝ) ∈ Set.Icc 0 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) (show (0 : ℝ) ≤ 2 / 3 by norm_num) (by norm_num)
  rw [cappedFrontier_eq le_rfl (by norm_num), cappedFrontier_eq (by norm_num) le_rfl] at h2
  have e2 : (1 / 3 : ℝ) • (0 : ℝ) + (2 / 3 : ℝ) • (3 : ℝ) = 2 := by norm_num
  rw [e2, cappedFrontier_eq (by norm_num) (by norm_num)] at h2
  norm_num at h2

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

/-- (helper) Every plan of the box has hazard at least `1.695 × 10⁻⁴ + 4.1 × 10⁻⁵·e₆` (the subgradient at the least
plan, with top-`m` weights `1/5` on the first five and `1` on the sixth). -/
theorem d_gov_lower (e : Fin 6 → ℝ) (he : e ∈ planBox (fun _ => (1 : ℝ))) :
    1695 / 10 ^ 7 + 41 / 10 ^ 6 * e 5 ≤ govHazard e := by
  have hb := d_mem_box.mp he
  set w : Fin 6 → ℝ := fun p => if p.val < 5 then 1 / 5 else 1 with hw
  have hT := a_topSum_ge_weighted 2 (fun p => 1 / 1000 * (6 / 100 * e p + 1 / 10 * (1 - e p))) w (by simp)
    (fun p => by simp only [hw]; split_ifs <;> norm_num) (fun p => by simp only [hw]; split_ifs <;> norm_num)
    (by simp [hw, Fin.sum_univ_six]; norm_num)
  unfold govHazard riskHazard
  simp only [hw, govRec, Fin.sum_univ_six] at hT ⊢
  norm_num at hT ⊢
  nlinarith [hb 0, hb 1, hb 2, hb 3, hb 4, hb 5]

/-- (helper) The hazard of `govPlan φ` for `φ ≤ 1` is `1.695 × 10⁻⁴ + 4.1 × 10⁻⁵·φ`. -/
theorem d_gov_plan (φ : ℝ) (h1 : φ ≤ 1) :
    govHazard (govPlan φ) = 1695 / 10 ^ 7 + 41 / 10 ^ 6 * φ := by
  unfold govHazard riskHazard
  have hv : (fun p => 1 / 1000 * (6 / 100 * govPlan φ p + 1 / 10 * (1 - govPlan φ p))) =
      ![6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 1 / 10 ^ 4 - 4 / 10 ^ 5 * φ] := by
    funext p; fin_cases p <;> simp [govPlan] <;> ring
  rw [hv]
  have hup : topSum 2 ![6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 1 / 10 ^ 4 - 4 / 10 ^ 5 * φ] ≤
      16 / 10 ^ 5 - 4 / 10 ^ 5 * φ := by
    have := topSum_le_lp 2 ![6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5,
      1 / 10 ^ 4 - 4 / 10 ^ 5 * φ] (6 / 10 ^ 5) (by simp)
    simp only [Fin.sum_univ_six] at this
    norm_num at this
    rw [max_eq_left (by linarith)] at this
    linarith
  have hlo : 16 / 10 ^ 5 - 4 / 10 ^ 5 * φ ≤
      topSum 2 ![6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 1 / 10 ^ 4 - 4 / 10 ^ 5 * φ] := by
    have := a_topSum_ge_weighted 2 ![6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5, 6 / 10 ^ 5,
      1 / 10 ^ 4 - 4 / 10 ^ 5 * φ] ![1, 0, 0, 0, 0, 1] (by simp)
      (fun p => by fin_cases p <;> simp) (fun p => by fin_cases p <;> simp)
      (by simp [Fin.sum_univ_six]; norm_num)
    simp only [Fin.sum_univ_six] at this
    norm_num at this
    linarith
  simp only [govPlan, govRec, Fin.sum_univ_six]
  norm_num
  linarith

/-- **Proposition 10.11, the worked frontier (`examples/governance_frontier.py` part A).** In the installation the
least plan serves the first five in full and refuses the sixth, `H* = 1.695 × 10⁻⁴`, and for every slack `ξ ≥ 0`
`𝓕(ξ) = min(1, ξ/(4.1 × 10⁻⁵))`: a floor `φ` for the sixth party costs `4.1 × 10⁻⁵·φ`, its own net hazard
`8.1 × 10⁻⁵` less the `4 × 10⁻⁵` by which serving it lowers the adversary's largest entry. -/
theorem worked_gov_frontier :
    govHazard (govPlan 0) = 1695 / 10 ^ 7 ∧
      (∀ e ∈ planBox (fun _ => (1 : ℝ)), govHazard (govPlan 0) ≤ govHazard e) ∧
      ∀ ξ, 0 ≤ ξ → slackFrontier govHazard (fun _ => 1) (govHazard (govPlan 0)) ξ = min 1 (ξ / (41 / 10 ^ 6)) := by
  have hH0 : govHazard (govPlan 0) = 1695 / 10 ^ 7 := by rw [d_gov_plan 0 zero_le_one]; norm_num
  refine ⟨hH0, fun e he => ?_, fun ξ hξ => ?_⟩
  · have := d_gov_lower e he
    have h5 := ((d_mem_box.mp he) 5).1
    rw [hH0]; nlinarith
  · unfold slackFrontier
    apply IsGreatest.csSup_eq
    set φ := min 1 (ξ / (41 / 10 ^ 6)) with hφ
    have hφ0 : 0 ≤ φ := le_min zero_le_one (by positivity)
    have hφ1 : φ ≤ 1 := min_le_left _ _
    have hφξ : 41 / 10 ^ 6 * φ ≤ ξ := by
      have := min_le_right 1 (ξ / (41 / 10 ^ 6))
      rw [← hφ] at this
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 41 / 10 ^ 6 by norm_num)
      rw [mul_div_cancel₀ _ (by norm_num)] at this
      exact this
    constructor
    · refine ⟨govPlan φ, d_mem_box.mpr fun p => ?_, ?_, fun p => ?_⟩
      · simp only [govPlan]; split_ifs <;> constructor <;> linarith
      · rw [d_gov_plan φ hφ1, hH0]; linarith
      · simp only [govPlan]; split_ifs <;> linarith
    · rintro ψ ⟨e, he, hH, hψ⟩
      have hl := d_gov_lower e he
      have h51 := ((d_mem_box.mp he) 5).2
      rw [hH0] at hH
      have hψ5 := hψ 5
      have hψ1 : ψ ≤ 1 := hψ5.trans h51
      have hψξ : ψ ≤ ξ / (41 / 10 ^ 6) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      exact le_min hψ1 hψξ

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
  have htop : ∀ φ : ℝ, 0 ≤ φ → φ ≤ 1 → topSum 2 (govPlan φ) = 2 := by
    intro φ h0 h1
    apply le_antisymm
    · have := topSum_le_of_cap 2 (govPlan φ) 1 (by simp) (fun p => by simp only [govPlan]; split_ifs <;> linarith)
      norm_num at this; exact this
    · have := le_topSum 2 (govPlan φ) {0, 1} (by decide)
      simp [govPlan] at this
      norm_num at this; linarith
  have hc : ∀ φ : ℝ, 0 ≤ φ → φ ≤ 1 →
      hazard 2 (1 / 1000 * (6 / 100)) govRec (govPlan φ) = 1205 / 10 ^ 7 + 9 / 10 ^ 5 * φ := by
    intro φ h0 h1
    unfold hazard
    rw [htop φ h0 h1]
    simp only [govPlan, govRec, Fin.sum_univ_six]
    norm_num
    ring
  rw [hc 0 le_rfl zero_le_one, hc (1 / 2) (by norm_num) (by norm_num), d_gov_plan 0 zero_le_one,
    d_gov_plan (1 / 2) (by norm_num), d_gov_plan 1 le_rfl]
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩ <;>
    rw [abs_le] <;> constructor <;> norm_num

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
  obtain ⟨e, he, hm⟩ := d_attain hHc Set.inter_subset_right (hS.inter (d_box_closed D)) hne
  have hv := d_leastOn_eq he hm
  have hne' : (S' ∩ planBox D).Nonempty := ⟨e, hSS he.1, he.2⟩
  obtain ⟨e', he', hm'⟩ := d_attain hHc Set.inter_subset_right (hS'.inter (d_box_closed D)) hne'
  have hv' := d_leastOn_eq he' hm'
  refine ⟨⟨e, he, hv⟩, by rw [hv]; exact hmin e he.2, ⟨fun h => ⟨e, he, fun y hy => ?_⟩, ?_⟩, ?_⟩
  · rw [← hv, h]; exact hmin y hy
  · rintro ⟨x, hx, hxl⟩
    rw [hv]
    exact le_antisymm (by linarith [hm x hx, hxl es hes]) (hmin e he.2)
  · rw [hv, hv']
    exact hm' e ⟨hSS he.1, he.2⟩

/-- **Proposition 10.14(a), the least under floors.** `V(f)`: the least of `H` over the plans of the box with
`e ≥ f`. -/
noncomputable def floorValue (H : (ι → ℝ) → ℝ) (D f : ι → ℝ) : ℝ := leastOn H {e | e ∈ planBox D ∧ ∀ p, f p ≤ e p}

/-- (helper) The least under floors in the box is attained. -/
theorem d_floorValue_attain (hHc : ContinuousOn H (planBox D)) {f : ι → ℝ} (hf : f ∈ planBox D) :
    ∃ e, (e ∈ planBox D ∧ ∀ p, f p ≤ e p) ∧ floorValue H D f = H e ∧
      ∀ y, (y ∈ planBox D ∧ ∀ p, f p ≤ y p) → H e ≤ H y := by
  have hcl : IsClosed {e | e ∈ planBox D ∧ ∀ p, f p ≤ e p} := by
    have : {e | e ∈ planBox D ∧ ∀ p, f p ≤ e p} = planBox D ∩ ⋂ p, {e : ι → ℝ | f p ≤ e p} := by ext; simp
    rw [this]
    exact (d_box_closed D).inter (isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p))
  obtain ⟨e, he, hm⟩ := d_attain hHc (K := {e | e ∈ planBox D ∧ ∀ p, f p ≤ e p}) (fun e he => he.1) hcl
    ⟨f, hf, fun p => le_rfl⟩
  exact ⟨e, he, d_leastOn_eq he hm, hm⟩

/-- **Proposition 10.14(a), convex in the floors.** For `H` convex and continuous on the box, the least under floors
`V(f)` is convex in the floor vector `f` over the box. -/
theorem floorValue_convex (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H) :
    ConvexOn ℝ (planBox D) (floorValue H D) := by
  refine ⟨d_box_convex D, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨e₁, he₁, hv₁, -⟩ := d_floorValue_attain hHc hx
  obtain ⟨e₂, he₂, hv₂, -⟩ := d_floorValue_attain hHc hy
  obtain ⟨e, he, hv, hm⟩ := d_floorValue_attain hHc (d_box_convex D hx hy ha hb hab)
  have hmix : a • e₁ + b • e₂ ∈ planBox D := d_box_convex D he₁.1 he₂.1 ha hb hab
  have hfl : ∀ p, (a • x + b • y) p ≤ (a • e₁ + b • e₂) p := fun p => by
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    nlinarith [mul_le_mul_of_nonneg_left (he₁.2 p) ha, mul_le_mul_of_nonneg_left (he₂.2 p) hb]
  have h1 := hm _ ⟨hmix, hfl⟩
  have h2 := hHv.2 he₁.1 he₂.1 ha hb hab
  rw [hv, hv₁, hv₂]
  simp only [smul_eq_mul] at h2 ⊢
  linarith

/-- **Proposition 10.14(a), a steady floor is cheapest.** Where the inputs repeat over a term of `T > 0` rounds, the
steady floor at the mean of the floors `s t` costs no more over the term than the floors themselves:
`T·V(mean) ≤ Σ_t V(s t)`. -/
theorem steady_floor_cheapest (hHc : ContinuousOn H (planBox D)) (hHv : ConvexOn ℝ (planBox D) H) {T : ℕ}
    (hT : 0 < T) (s : Fin T → ι → ℝ) (hs : ∀ t, s t ∈ planBox D) :
    (T : ℝ) * floorValue H D (∑ t, (1 / (T : ℝ)) • s t) ≤ ∑ t, floorValue H D (s t) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hJ := (floorValue_convex hHc hHv).map_sum_le (t := Finset.univ) (w := fun _ => 1 / (T : ℝ)) (p := s)
    (fun _ _ => by positivity) (by simp [Finset.card_univ]; field_simp) (fun t _ => hs t)
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum] at hJ
  have := mul_le_mul_of_nonneg_left hJ hTr.le
  rw [← mul_assoc, mul_one_div_cancel hTr.ne', one_mul] at this
  exact this

end Schedule

/-! ### Proposition 10.15: welfare and weights -/

/-- **Proposition 10.15(a), the round's order with welfare placed after the third position.** Keys to be made least
in order (the hazard, then the floor and the work with their signs reversed), followed by `W` (welfare, reversed). -/
def key3 {X : Type} (k₁ k₂ k₃ : X → ℝ) (x : X) : ℝ ×ₗ (ℝ ×ₗ ℝ) := toLex (k₁ x, toLex (k₂ x, k₃ x))

/-- **Proposition 10.15(a), the order with `W` as a fourth key.** -/
def key4 {X : Type} (k₁ k₂ k₃ W : X → ℝ) (x : X) : ℝ ×ₗ (ℝ ×ₗ (ℝ ×ₗ ℝ)) :=
  toLex (k₁ x, toLex (k₂ x, toLex (k₃ x, W x)))

/-- (helper) The fourth key refines the first three. -/
theorem d_key4_le {X : Type} (k₁ k₂ k₃ W : X → ℝ) (x y : X) :
    key4 k₁ k₂ k₃ W x ≤ key4 k₁ k₂ k₃ W y ↔
      key3 k₁ k₂ k₃ x < key3 k₁ k₂ k₃ y ∨ key3 k₁ k₂ k₃ x = key3 k₁ k₂ k₃ y ∧ W x ≤ W y := by
  simp only [key4, key3, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  constructor
  · rintro (h | ⟨h1, h | ⟨h2, h | ⟨h3, h⟩⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h1, Or.inl h⟩)
    · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, h⟩⟩)
    · exact Or.inr ⟨⟨h1, h2, h3⟩, h⟩
  · rintro ((h | ⟨h1, h | ⟨h2, h⟩⟩) | ⟨⟨h1, h2, h3⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h⟩⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, h⟩⟩⟩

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
  have part1 : ∀ x ∈ K, (∀ y ∈ K, key4 k₁ k₂ k₃ W x ≤ key4 k₁ k₂ k₃ W y) →
      ∀ y ∈ K, key3 k₁ k₂ k₃ x ≤ key3 k₁ k₂ k₃ y := by
    intro x _ hx y hy
    rcases (d_key4_le k₁ k₂ k₃ W x y).mp (hx y hy) with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  refine ⟨part1, fun x hx y hy hxm hym => ?_, fun x₀ _ huniq x hx hxm => huniq x hx (part1 x hx hxm)⟩
  have heq : key3 k₁ k₂ k₃ x = key3 k₁ k₂ k₃ y := le_antisymm (hxm y hy) (hym x hx)
  rw [d_key4_le]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd heq h.ne
    · exact h
  · exact fun h => Or.inr ⟨heq, h⟩

section Welfare

variable {H W : (ι → ℝ) → ℝ} {D es : ι → ℝ}

/-- **Proposition 10.15(b), the least hazard under a welfare constraint.** `H*_W(w)`: the least of `H` over the plans of
the box with `W(e) ≥ w`. -/
noncomputable def welfareLeast (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (w : ℝ) : ℝ :=
  leastOn H {e | e ∈ planBox D ∧ w ≤ W e}

/-- (helper) The welfare-constrained least is attained when some plan of the box reaches `w`. -/
theorem d_welfare_attain (hHc : ContinuousOn H (planBox D)) (hWc : ContinuousOn W (planBox D)) {w : ℝ}
    (hw : ∃ e ∈ planBox D, w ≤ W e) :
    ∃ e, (e ∈ planBox D ∧ w ≤ W e) ∧ welfareLeast H W D w = H e ∧
      ∀ y, (y ∈ planBox D ∧ w ≤ W y) → H e ≤ H y := by
  have hcl : IsClosed {e | e ∈ planBox D ∧ w ≤ W e} := by
    have h := hWc.preimage_isClosed_of_isClosed (d_box_closed D) (isClosed_Ici (a := w))
    convert h using 1
    ext e
    simp
  obtain ⟨e₀, he₀, hw₀⟩ := hw
  obtain ⟨e, he, hm⟩ := d_attain hHc (K := {e | e ∈ planBox D ∧ w ≤ W e}) (fun e he => he.1) hcl ⟨e₀, he₀, hw₀⟩
  exact ⟨e, he, d_leastOn_eq he hm, hm⟩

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
  refine ⟨fun w w' hww hw' => ?_, fun hHv hWv => ⟨?_, fun x hx y hy a b ha hb hab => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨e₀, he₀, hw₀⟩ := hw'
    obtain ⟨e, he, hv, hm⟩ := d_welfare_attain hHc hWc ⟨e₀, he₀, hww.trans hw₀⟩
    obtain ⟨e', he', hv', -⟩ := d_welfare_attain hHc hWc ⟨e₀, he₀, hw₀⟩
    rw [hv, hv']
    exact hm e' ⟨he'.1, hww.trans he'.2⟩
  · rintro x ⟨e₁, he₁, hx⟩ y ⟨e₂, he₂, hy⟩ a b ha hb hab
    refine ⟨a • e₁ + b • e₂, d_box_convex D he₁ he₂ ha hb hab, ?_⟩
    have h := hWv.2 he₁ he₂ ha hb hab
    simp only [smul_eq_mul] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · obtain ⟨e₁, he₁, hv₁, -⟩ := d_welfare_attain hHc hWc hx
    obtain ⟨e₂, he₂, hv₂, -⟩ := d_welfare_attain hHc hWc hy
    have hmix : a • e₁ + b • e₂ ∈ planBox D := d_box_convex D he₁.1 he₂.1 ha hb hab
    have hWm : a • x + b • y ≤ W (a • e₁ + b • e₂) := by
      have h := hWv.2 he₁.1 he₂.1 ha hb hab
      simp only [smul_eq_mul] at h ⊢
      nlinarith [mul_le_mul_of_nonneg_left he₁.2 ha, mul_le_mul_of_nonneg_left he₂.2 hb]
    obtain ⟨e, he, hv, hm⟩ := d_welfare_attain hHc hWc ⟨_, hmix, hWm⟩
    have h1 := hm _ ⟨hmix, hWm⟩
    have h2 := hHv.2 he₁.1 he₂.1 ha hb hab
    rw [hv, hv₁, hv₂]
    simp only [smul_eq_mul] at h2 ⊢
    linarith
  · obtain ⟨e, he, hv, hm⟩ := d_welfare_attain hHc hWc hw
    rw [hv]
    constructor
    · intro h
      exact ⟨e, he.1, fun y hy => by rw [h]; exact hmin y hy, he.2⟩
    · rintro ⟨x, hx, hxl, hxw⟩
      exact le_antisymm (by linarith [hm x ⟨hx, hxw⟩, hxl es hes]) (hmin e he.1)

end Welfare

/-! ### Proposition 10.15(c): weights in place of the floor -/

section Weights

variable [Fintype ι] [DecidableEq ι]

/-- (helper) The layer cake with weights: if every nonempty set `T` has `ω(T) ≤ R·hazard(1_T)`, every plan `z ≥ 0`
has `Σ_p ω p·z p ≤ R·hazard z` (the proof of `Veil.layer_cake`, with weights). -/
theorem d_layer_cake_weighted (m : ℕ) (c R : ℝ) (u ω z : ι → ℝ)
    (hT : ∀ T : Finset ι, T.Nonempty → ∑ p, ω p * ind T p ≤ R * hazard m c u (ind T)) (hz : ∀ p, 0 ≤ z p) :
    ∑ p, ω p * z p ≤ R * hazard m c u z := by
  suffices H : ∀ k : ℕ, ∀ z : ι → ℝ, (∀ p, 0 ≤ z p) →
      (Finset.univ.filter (fun p => 0 < z p)).card ≤ k → ∑ p, ω p * z p ≤ R * hazard m c u z from
    H _ z hz le_rfl
  intro k
  induction k with
  | zero =>
    intro z hz hk
    have hz0 : ∀ p, z p = 0 := by
      intro p
      refine le_antisymm ?_ (hz p)
      by_contra hp
      push Not at hp
      have hmem : p ∈ Finset.univ.filter (fun p => 0 < z p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      have := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    have h1 : ∑ p, ω p * z p = 0 := Finset.sum_eq_zero fun p _ => by rw [hz0 p, mul_zero]
    have h2 : hazard m c u z = 0 := by
      rw [show z = fun _ => 0 from funext hz0]
      unfold hazard
      rw [topSum_zero]
      simp
    exact le_of_eq (by rw [h1, h2, mul_zero])
  | succ k ih =>
    intro z hz hk
    obtain ⟨S, hS⟩ : ∃ S, S = Finset.univ.filter (fun p => 0 < z p) := ⟨_, rfl⟩
    rw [← hS] at hk
    have hmemS : ∀ p, p ∈ S ↔ 0 < z p := fun p => by rw [hS]; simp
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · exact ih z hz (by rw [← hS, hS0, Finset.card_empty]; exact Nat.zero_le _)
    · obtain ⟨p₀, hp₀, hp₀e⟩ := Finset.exists_mem_eq_inf' hSne z
      have hpos : 0 < z p₀ := (hmemS p₀).mp hp₀
      have hmin : ∀ p ∈ S, z p₀ ≤ z p := fun p hp => by rw [← hp₀e]; exact Finset.inf'_le z hp
      have hzS0 : ∀ p, p ∉ S → z p = 0 := fun p hp =>
        le_antisymm (not_lt.mp fun h => hp ((hmemS p).mpr h)) (hz p)
      obtain ⟨z', hz'⟩ : ∃ z' : ι → ℝ, ∀ p, z' p = z p - z p₀ * ind S p := ⟨_, fun p => rfl⟩
      have hz'S : ∀ p, p ∈ S → z' p = z p - z p₀ := fun p hp => by
        rw [hz', ind_of_mem hp, mul_one]
      have hz'n : ∀ p, p ∉ S → z' p = 0 := fun p hp => by
        rw [hz', ind_of_not_mem hp, mul_zero, sub_zero, hzS0 p hp]
      have hz'0 : ∀ p, 0 ≤ z' p := by
        intro p
        by_cases hp : p ∈ S
        · rw [hz'S p hp]; linarith [hmin p hp]
        · exact le_of_eq (hz'n p hp).symm
      have hcard : (Finset.univ.filter (fun p => 0 < z' p)).card ≤ k := by
        have hsub : Finset.univ.filter (fun p => 0 < z' p) ⊆ S.erase p₀ := by
          intro p hp
          have hp' : 0 < z' p := (Finset.mem_filter.mp hp).2
          have hpS : p ∈ S := by
            by_contra hn
            rw [hz'n p hn] at hp'
            exact lt_irrefl _ hp'
          refine Finset.mem_erase.mpr ⟨fun hpp => ?_, hpS⟩
          rw [hpp, hz'S p₀ hp₀, sub_self] at hp'
          exact lt_irrefl _ hp'
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hp₀] at h1
        omega
      have hzsplit : ∀ p, z p = z' p + z p₀ * ind S p := fun p => by rw [hz']; ring
      have hmono' : ∀ p q, z q ≤ z p → z' q ≤ z' p := by
        intro p q hqp
        by_cases hq : q ∈ S
        · have hp : p ∈ S := (hmemS p).mpr (lt_of_lt_of_le ((hmemS q).mp hq) hqp)
          rw [hz'S p hp, hz'S q hq]; linarith
        · rw [hz'n q hq]; exact hz'0 p
      have hmonoS : ∀ p q, z q ≤ z p → z p₀ * ind S q ≤ z p₀ * ind S p := by
        intro p q hqp
        by_cases hq : q ∈ S
        · have hp : p ∈ S := (hmemS p).mpr (lt_of_lt_of_le ((hmemS q).mp hq) hqp)
          exact le_of_eq (by rw [ind_of_mem hp, ind_of_mem hq])
        · rw [ind_of_not_mem hq, mul_zero]; exact mul_nonneg hpos.le (ind_nonneg S p)
      have hadd : hazard m c u z = hazard m c u z' + hazard m c u (fun p => z p₀ * ind S p) :=
        hazard_add_of_mono m c u z z' (fun p => z p₀ * ind S p) hzsplit hmono' hmonoS
      rw [hazard_smul m c (z p₀) u (ind S) hpos.le] at hadd
      have hsum : ∑ p, ω p * z p = ∑ p, ω p * z' p + z p₀ * ∑ p, ω p * ind S p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by rw [hzsplit p]; ring
      have ih' := ih z' hz'0 hcard
      have hTS := mul_le_mul_of_nonneg_left (hT S hSne) hpos.le
      have e1 : R * (hazard m c u z' + z p₀ * hazard m c u (ind S)) =
          R * hazard m c u z' + z p₀ * (R * hazard m c u (ind S)) := by ring
      rw [hsum, hadd, e1]
      linarith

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
  have hvpos : ∀ T : Finset ι, T.Nonempty → 0 < c * ((min m T.card : ℕ) : ℝ) + ∑ p ∈ T, u p := by
    intro T hT
    have h1 : (0 : ℝ) < ((min m T.card : ℕ) : ℝ) := by
      exact_mod_cast lt_min hm0 (Finset.card_pos.mpr hT)
    exact add_pos_of_pos_of_nonneg (mul_pos hc h1) (Finset.sum_nonneg fun p _ => hu p)
  have hv₀ := hvpos T₀ hT₀
  set v₀ := c * ((min m T₀.card : ℕ) : ℝ) + ∑ p ∈ T₀, u p with hv₀def
  set R := (∑ p ∈ T₀, ω p) / v₀ with hR
  have hR0 : 0 ≤ R := div_nonneg (Finset.sum_nonneg fun p _ => hω p) hv₀.le
  have hind : ∀ T : Finset ι, hazard m c u (ind T) = c * ((min m T.card : ℕ) : ℝ) + ∑ p ∈ T, u p :=
    fun T => Veil.Program.hazard_ind m c u T hm
  have hsumω : ∀ T : Finset ι, ∑ p, ω p * ind T p = ∑ p ∈ T, ω p := fun T => Veil.Program.sum_mul_ind ω T
  have hfun : (fun p => a / v₀ * ind T₀ p) = fun p => a / v₀ * ind T₀ p := rfl
  refine ⟨fun e he hle => ?_, ?_, ?_⟩
  · have hT : ∀ T : Finset ι, T.Nonempty → ∑ p, ω p * ind T p ≤ R * hazard m c u (ind T) := by
      intro T hTne
      rw [hsumω, hind]
      have := hbest T hTne
      rw [div_le_iff₀ (hvpos T hTne)] at this
      linarith
    have := d_layer_cake_weighted m c R u ω e hT he
    nlinarith [mul_le_mul_of_nonneg_left hle hR0]
  · rw [hazard_smul m c (a / v₀) u (ind T₀) (div_nonneg ha hv₀.le), hind]
    exact div_mul_cancel₀ a hv₀.ne'
  · have : ∑ p, ω p * (a / v₀ * ind T₀ p) = a / v₀ * ∑ p, ω p * ind T₀ p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [this, hsumω, hR]
    field_simp

omit [DecidableEq ι] in
/-- **Proposition 10.15(c), a maximizing set exists.** Among the nonempty sets there is one of largest ratio
`ω(T)/v(T)`. -/
theorem weighted_best_exists [Nonempty ι] (m : ℕ) (c : ℝ) (u ω : ι → ℝ) :
    ∃ T₀ : Finset ι, T₀.Nonempty ∧ ∀ T : Finset ι, T.Nonempty →
      (∑ p ∈ T, ω p) / (c * ((min m T.card : ℕ) : ℝ) + ∑ p ∈ T, u p) ≤
        (∑ p ∈ T₀, ω p) / (c * ((min m T₀.card : ℕ) : ℝ) + ∑ p ∈ T₀, u p) := by
  have hne : (Finset.univ.filter fun T : Finset ι => T.Nonempty).Nonempty :=
    ⟨Finset.univ, by simp⟩
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image _
    (fun T : Finset ι => (∑ p ∈ T, ω p) / (c * ((min m T.card : ℕ) : ℝ) + ∑ p ∈ T, u p)) hne
  exact ⟨T₀, (Finset.mem_filter.mp hT₀).2, fun T hT => hmax T (by simp [hT])⟩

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
  subst hc
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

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

/-- (helper) **The per-party floor identity, lower bound.** For `0 ≤ c`, `0 ≤ θ` and `0 ≤ f ≤ x ≤ D`, a party's part
at `x` is at least its least over `[0, D]` plus `κ⁺·f + (c − κ⁻)⁺·(f − θ)⁺`. -/
theorem e_part_lower (c θ u h D f x : ℝ) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hf : f ≤ x) (hx : x ≤ D) :
    partCost c θ u h (tier c θ u h D) + max (u - h) 0 * f + floorWeight c (u - h) * max (f - θ) 0 ≤
      partCost c θ u h x := by
  unfold partCost tier floorWeight
  split_ifs with h1 h2
  · have e0 : max (0 - θ) 0 = 0 := max_eq_right (by linarith)
    rw [e0, max_eq_left (by linarith : (0 : ℝ) ≤ u - h), max_eq_right (by linarith : -(u - h) ≤ 0),
      show c - 0 = c by ring, max_eq_left hc]
    have hm : max (f - θ) 0 ≤ max (x - θ) 0 := max_le_max (by linarith) le_rfl
    have t1 := mul_le_mul_of_nonneg_left hm hc
    have t2 := mul_le_mul_of_nonneg_left hf (by linarith : (0 : ℝ) ≤ u - h)
    linarith
  · rw [max_eq_right (by linarith : u - h ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ -(u - h)),
      max_eq_right (by linarith : c - -(u - h) ≤ 0)]
    have hm : max (D - θ) 0 ≤ max (x - θ) 0 + (D - x) := by
      rcases le_total (D - θ) 0 with h3 | h3
      · rw [max_eq_right h3]; have := le_max_right (x - θ) 0; linarith
      · rw [max_eq_left h3]; have := le_max_left (x - θ) 0; linarith
    have t1 := mul_le_mul_of_nonneg_left hm hc
    nlinarith
  · push Not at h1 h2
    rw [max_eq_right (by linarith : u - h ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ -(u - h)),
      max_eq_left (by linarith : (0 : ℝ) ≤ c - -(u - h)),
      max_eq_right (by linarith [min_le_right D θ] : min D θ - θ ≤ 0)]
    rcases le_total x θ with hxθ | hxθ
    · rw [max_eq_right (by linarith : x - θ ≤ 0), max_eq_right (by linarith : f - θ ≤ 0)]
      have : x ≤ min D θ := le_min hx hxθ
      nlinarith
    · have hmin : min D θ = θ := min_eq_right (by linarith)
      rw [hmin, max_eq_left (by linarith : (0 : ℝ) ≤ x - θ)]
      have hm : max (f - θ) 0 ≤ x - θ := max_le (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ c - -(u - h))
      nlinarith

/-- (helper) **The per-party floor identity, attained.** For `0 ≤ c`, `0 ≤ θ` and `0 ≤ f ≤ D`, the plan
`e_floorPlan` lies in `[f, D]` and its part equals the least over `[0, D]` plus `κ⁺·f + (c − κ⁻)⁺·(f − θ)⁺`. -/
theorem e_part_attain (c θ u h D f : ℝ) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hfD : f ≤ D) :
    f ≤ e_floorPlan c θ u h D f ∧ e_floorPlan c θ u h D f ≤ D ∧
      partCost c θ u h (e_floorPlan c θ u h D f) =
        partCost c θ u h (tier c θ u h D) + max (u - h) 0 * f + floorWeight c (u - h) * max (f - θ) 0 := by
  unfold e_floorPlan partCost tier floorWeight
  split_ifs with h1 h2
  · refine ⟨le_rfl, hfD, ?_⟩
    have e0 : max (0 - θ) 0 = 0 := max_eq_right (by linarith)
    rw [e0, max_eq_left (by linarith : (0 : ℝ) ≤ u - h), max_eq_right (by linarith : -(u - h) ≤ 0),
      show c - 0 = c by ring, max_eq_left hc]
    ring
  · refine ⟨hfD, le_rfl, ?_⟩
    rw [max_eq_right (by linarith : u - h ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ -(u - h)),
      max_eq_right (by linarith : c - -(u - h) ≤ 0)]
    ring
  · push Not at h1 h2
    refine ⟨le_max_left _ _, max_le hfD (min_le_left _ _), ?_⟩
    rw [max_eq_right (by linarith : u - h ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ -(u - h)),
      max_eq_left (by linarith : (0 : ℝ) ≤ c - -(u - h)),
      max_eq_right (by linarith [min_le_right D θ] : min D θ - θ ≤ 0)]
    rcases le_total f (min D θ) with hf' | hf'
    · rw [max_eq_right hf', max_eq_right (by linarith [min_le_right D θ] : min D θ - θ ≤ 0),
        max_eq_right (by linarith [min_le_right D θ] : f - θ ≤ 0)]
      ring
    · have hθf : θ < f ∨ min D θ = f := by
        rcases lt_or_eq_of_le hf' with h | h
        · left
          rcases le_total D θ with hD | hD
          · rw [min_eq_left hD] at h; linarith
          · rw [min_eq_right hD] at h; exact h
        · right; exact h
      rcases hθf with hθf | hθf
      · have hmin : min D θ = θ := min_eq_right (by linarith)
        rw [max_eq_left hf', max_eq_left (by linarith : (0 : ℝ) ≤ f - θ), hmin]
        ring
      · rw [← hθf, max_self, max_eq_right (by linarith [min_le_right D θ] : min D θ - θ ≤ 0)]
        ring

/-- (helper) For plans `e ≥ 0` and `m ≤ n`, the linear-programming form of Top_m is attained at some `θ ≥ 0`. -/
theorem e_topSum_lp_nonneg (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) (he : ∀ p, 0 ≤ e p) :
    ∃ θ : ℝ, 0 ≤ θ ∧ topSum m e = m * θ + ∑ p, max (e p - θ) 0 := by
  obtain ⟨θ, hθ⟩ := topSum_eq_lp m e hm
  rcases le_total 0 θ with h0 | h0
  · exact ⟨θ, h0, hθ⟩
  · refine ⟨0, le_rfl, le_antisymm (topSum_le_lp m e 0 hm) ?_⟩
    rw [hθ]
    have h1 : ∑ p, max (e p - 0) 0 = ∑ p, e p := Finset.sum_congr rfl fun p _ => by
      rw [sub_zero, max_eq_left (he p)]
    have h2 : ∑ p, max (e p - θ) 0 = ∑ p, e p - Fintype.card ι * θ := by
      rw [Finset.sum_congr rfl fun p _ => max_eq_left (by linarith [he p] : (0 : ℝ) ≤ e p - θ),
        Finset.sum_sub_distrib]
      simp
    rw [h1, h2]
    have : (m : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
    nlinarith

omit [DecidableEq ι] in
/-- (helper) `totalHazard` in the separable form at a level `θ` that attains Top_m. -/
theorem e_total_split (m : ℕ) (c : ℝ) (u h D e : ι → ℝ) (θ : ℝ)
    (hθ : topSum m e = m * θ + ∑ p, max (e p - θ) 0) :
    totalHazard m c u h D e = c * m * θ + ∑ p, partCost c θ (u p) (h p) (e p) + ∑ p, h p * D p := by
  unfold totalHazard hazard partCost
  rw [hθ]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- (helper) `totalHazard` is at most the separable form at every level `θ`, for `0 ≤ c` and `m ≤ n`. -/
theorem e_total_le_split (m : ℕ) (c : ℝ) (u h D e : ι → ℝ) (θ : ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι) :
    totalHazard m c u h D e ≤ c * m * θ + ∑ p, partCost c θ (u p) (h p) (e p) + ∑ p, h p * D p := by
  have h1 := mul_le_mul_of_nonneg_left (topSum_le_lp m e θ hm) hc
  have h2 : c * m * θ + ∑ p, partCost c θ (u p) (h p) (e p) + ∑ p, h p * D p =
      c * (m * θ + ∑ p, max (e p - θ) 0) + ∑ p, u p * e p + ∑ p, h p * (D p - e p) := by
    unfold partCost
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  unfold totalHazard hazard
  rw [h2]
  linarith

/-- (helper) Beyond a party's demand its least part no longer depends on the level: for `0 ≤ D ≤ θ` it is `0` if
the party is not served and `(u − h)·D` otherwise. -/
theorem e_least_part_flat (c θ u h D : ℝ) (hD : 0 ≤ D) (hDθ : D ≤ θ) :
    partCost c θ u h (tier c θ u h D) = if h ≤ u then 0 else (u - h) * D := by
  unfold partCost tier
  split_ifs with h1 h2
  · rw [max_eq_right (by linarith : (0 : ℝ) - θ ≤ 0)]; ring
  · rw [max_eq_right (by linarith : D - θ ≤ 0)]; ring
  · rw [min_eq_left hDθ, max_eq_right (by linarith : D - θ ≤ 0)]; ring

/-- (helper) A party's least part is continuous in the level. -/
theorem e_least_part_cont (c u h D : ℝ) :
    Continuous (fun θ => partCost c θ u h (tier c θ u h D)) := by
  unfold partCost tier
  by_cases h1 : h ≤ u
  · simp only [h1, ↓reduceIte]; fun_prop
  · by_cases h2 : u + c < h
    · simp only [h1, h2, ↓reduceIte]; fun_prop
    · simp only [h1, h2, ↓reduceIte]; fun_prop

omit [DecidableEq ι] in
/-- (helper) `floorObj` is continuous in the level. -/
theorem e_floorObj_cont (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) : Continuous (floorObj m c u h D f) := by
  unfold floorObj benchPhi
  have h1 : Continuous (fun θ => ∑ p, partCost c θ (u p) (h p) (tier c θ (u p) (h p) (D p))) :=
    continuous_finsetSum _ fun p _ => e_least_part_cont c (u p) (h p) (D p)
  have h2 : Continuous (fun θ => ∑ p, floorWeight c (u p - h p) * max (f p - θ) 0) :=
    continuous_finsetSum _ fun p _ => by fun_prop
  exact (by fun_prop : Continuous fun θ : ℝ => c * m * θ).add h1 |>.add h2

omit [DecidableEq ι] in
/-- (helper) **A least level exists.** For `0 ≤ c` and `0 ≤ f ≤ D`, `floorObj` has a least point on `θ ≥ 0`. -/
theorem e_floorObj_min (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (hc : 0 ≤ c) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) :
    ∃ θ₀ : ℝ, 0 ≤ θ₀ ∧ ∀ θ : ℝ, 0 ≤ θ → floorObj m c u h D f θ₀ ≤ floorObj m c u h D f θ := by
  set M : ℝ := ∑ p, D p with hM
  have hD0 : ∀ p, 0 ≤ D p := fun p => (hf p).1.trans (hf p).2
  have hMp : ∀ p, D p ≤ M := fun p =>
    Finset.single_le_sum (fun q _ => hD0 q) (Finset.mem_univ p)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun p _ => hD0 p
  obtain ⟨θ₀, hθ₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_isMinOn
    ⟨0, le_rfl, hM0⟩ (e_floorObj_cont m c u h D f).continuousOn
  refine ⟨θ₀, hθ₀.1, fun θ hθ => ?_⟩
  rcases le_total θ M with hθM | hθM
  · exact hmin ⟨hθ, hθM⟩
  · refine (hmin ⟨hM0, le_rfl⟩).trans ?_
    -- beyond `M` the function is `c·m·θ` plus a constant
    have hflat : ∀ t, M ≤ t → floorObj m c u h D f t =
        c * m * t + ∑ p, (if h p ≤ u p then 0 else (u p - h p) * D p) := by
      intro t ht
      unfold floorObj benchPhi
      rw [Finset.sum_congr rfl fun p _ => e_least_part_flat c t (u p) (h p) (D p) (hD0 p) ((hMp p).trans ht)]
      have : ∑ p, floorWeight c (u p - h p) * max (f p - t) 0 = 0 :=
        Finset.sum_eq_zero fun p _ => by
          rw [max_eq_right (by linarith [(hf p).2, hMp p] : f p - t ≤ 0)]; ring
      rw [this]; ring
    rw [hflat M le_rfl, hflat θ hθM]
    have : (0 : ℝ) ≤ c * m := mul_nonneg hc (Nat.cast_nonneg m)
    nlinarith

/-- **Proposition 10.13(b), the least under floors.** For `0 ≤ c`, `m ≤ n`, floors `0 ≤ f ≤ D` and a least point
`θ₀ ≥ 0` of `floorObj` (one exists: `e_floorObj_min`), the least of Proposition 10.6's total hazard over the plans
`f ≤ e ≤ D` is `Σ_p h p·D p + Σ_p κ_p⁺·f p + Φ(θ₀) + Σ_p (c − κ_p⁻)⁺·(f p − θ₀)⁺`, with `κ = u − h`, and a plan
attains it. -/
theorem floor_least (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) (θ₀ : ℝ) (hθ₀ : 0 ≤ θ₀)
    (hmin : ∀ θ : ℝ, 0 ≤ θ → floorObj m c u h D f θ₀ ≤ floorObj m c u h D f θ) :
    IsLeast (totalHazard m c u h D '' {e | ∀ p, f p ≤ e p ∧ e p ≤ D p})
      (∑ p, h p * D p + ∑ p, max (u p - h p) 0 * f p + floorObj m c u h D f θ₀) := by
  constructor
  · set e : ι → ℝ := fun p => e_floorPlan c θ₀ (u p) (h p) (D p) (f p)
    have hat := fun p => e_part_attain c θ₀ (u p) (h p) (D p) (f p) hc hθ₀ (hf p).2
    refine ⟨e, fun p => ⟨(hat p).1, (hat p).2.1⟩, le_antisymm ?_ ?_⟩
    · refine (e_total_le_split m c u h D e θ₀ hc hm).trans (le_of_eq ?_)
      rw [Finset.sum_congr rfl fun p _ => (hat p).2.2]
      unfold floorObj benchPhi
      simp only [Finset.sum_add_distrib]; ring
    · obtain ⟨θ, hθ0, hθ⟩ := e_topSum_lp_nonneg m e hm fun p => (hf p).1.trans (hat p).1
      rw [e_total_split m c u h D e θ hθ]
      have hlow := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
        e_part_lower c θ (u p) (h p) (D p) (f p) (e p) hc hθ0 (hat p).1 (hat p).2.1
      have := hmin θ hθ0
      unfold floorObj benchPhi at this ⊢
      simp only [Finset.sum_add_distrib] at hlow
      linarith
  · rintro y ⟨e, he, rfl⟩
    obtain ⟨θ, hθ0, hθ⟩ := e_topSum_lp_nonneg m e hm fun p => (hf p).1.trans (he p).1
    rw [e_total_split m c u h D e θ hθ]
    have hlow := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      e_part_lower c θ (u p) (h p) (D p) (f p) (e p) hc hθ0 (he p).1 (he p).2
    have := hmin θ hθ0
    unfold floorObj benchPhi at this ⊢
    simp only [Finset.sum_add_distrib] at hlow
    linarith

omit [DecidableEq ι] in
/-- (helper) With no floor, `floorObj` is `Φ` at every level `θ ≥ 0`. -/
theorem e_obj_zero (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) :
    floorObj m c u h D (fun _ => 0) θ = benchPhi m c u h D θ := by
  unfold floorObj
  rw [Finset.sum_eq_zero fun p _ => by rw [max_eq_right (by linarith : (0 : ℝ) - θ ≤ 0), mul_zero], add_zero]

/-- (helper) **The values behind Proposition 10.13(b).** For `0 ≤ c`, `m ≤ n` and `0 ≤ f ≤ D` there are least points
`θ_f` of `floorObj` and `ν` of `Φ` on `θ ≥ 0`, and with them the least under the floors, the least over the box,
`Φ(ν*)` and `Γ(f)` are as follows. -/
theorem e_values (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) :
    ∃ θf ν : ℝ, 0 ≤ θf ∧ 0 ≤ ν ∧ (∀ θ : ℝ, 0 ≤ θ → floorObj m c u h D f θf ≤ floorObj m c u h D f θ) ∧
      (∀ θ : ℝ, 0 ≤ θ → benchPhi m c u h D ν ≤ benchPhi m c u h D θ) ∧
      floorLeast m c u h D f = ∑ p, h p * D p + ∑ p, max (u p - h p) 0 * f p + floorObj m c u h D f θf ∧
      floorLeast m c u h D (fun _ => 0) = ∑ p, h p * D p + benchPhi m c u h D ν ∧
      benchMin m c u h D = benchPhi m c u h D ν ∧
      floorGamma m c u h D f = floorObj m c u h D f θf - benchPhi m c u h D ν ∧
      IsLeast ((fun θ => benchPhi m c u h D θ - benchMin m c u h D +
        ∑ p, floorWeight c (u p - h p) * max (f p - θ) 0) '' Set.Ici 0) (floorGamma m c u h D f) := by
  have hD0 : ∀ p, 0 ≤ (fun _ => (0 : ℝ)) p ∧ (fun _ => (0 : ℝ)) p ≤ D p := fun p =>
    ⟨le_rfl, (hf p).1.trans (hf p).2⟩
  obtain ⟨θf, hθf, hminf⟩ := e_floorObj_min m c u h D f hc hf
  obtain ⟨ν, hν, hmin0⟩ := e_floorObj_min m c u h D (fun _ => 0) hc hD0
  have hminν : ∀ θ : ℝ, 0 ≤ θ → benchPhi m c u h D ν ≤ benchPhi m c u h D θ := fun θ hθ => by
    have := hmin0 θ hθ
    rwa [e_obj_zero m c u h D ν hν, e_obj_zero m c u h D θ hθ] at this
  have hLf := (floor_least m c u h D f hc hm hf θf hθf hminf).csInf_eq
  have hL0 := (floor_least m c u h D (fun _ => 0) hc hm hD0 ν hν hmin0).csInf_eq
  have hBM : IsLeast (benchPhi m c u h D '' Set.Ici 0) (benchPhi m c u h D ν) :=
    ⟨⟨ν, hν, rfl⟩, by rintro y ⟨θ, hθ, rfl⟩; exact hminν θ hθ⟩
  have hbm : benchMin m c u h D = benchPhi m c u h D ν := hBM.csInf_eq
  have hG : IsLeast ((fun θ => benchPhi m c u h D θ - benchMin m c u h D +
      ∑ p, floorWeight c (u p - h p) * max (f p - θ) 0) '' Set.Ici 0)
      (floorObj m c u h D f θf - benchPhi m c u h D ν) := by
    rw [hbm]
    refine ⟨⟨θf, hθf, by simp only [floorObj]; ring⟩, ?_⟩
    rintro y ⟨θ, hθ, rfl⟩
    have := hminf θ hθ
    simp only [floorObj] at this ⊢
    linarith
  have hg : floorGamma m c u h D f = floorObj m c u h D f θf - benchPhi m c u h D ν := hG.csInf_eq
  refine ⟨θf, ν, hθf, hν, hminf, hminν, ?_, ?_, hbm, hg, hg ▸ hG⟩
  · unfold floorLeast; rw [hLf]
  · unfold floorLeast
    rw [hL0, e_obj_zero m c u h D ν hν]
    simp

/-- (helper) A party's weight in `Γ` is nonnegative. -/
theorem e_weight_nonneg (c κ : ℝ) : 0 ≤ floorWeight c κ := le_max_right _ _

/-- **Proposition 10.13(b), the exact price of floors.** For the total hazard of Proposition 10.6,
`c·Top_m(e) + Σ_p κ_p e_p + Σ_p h_p D_p` with `κ = u − h`, `0 ≤ c`, `m ≤ n` and floors `0 ≤ f ≤ D`:
`𝒫(f) = Σ_p κ_p⁺ f_p + Γ(f)`, `Γ(f) ≥ 0`, and the least over `θ ≥ 0` that defines `Γ(f)` is attained. -/
theorem floor_price_exact (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) :
    floorPrice m c u h D f = ∑ p, max (u p - h p) 0 * f p + floorGamma m c u h D f ∧
      0 ≤ floorGamma m c u h D f ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ floorGamma m c u h D f = benchPhi m c u h D θ - benchMin m c u h D +
        ∑ p, floorWeight c (u p - h p) * max (f p - θ) 0 := by
  obtain ⟨θf, ν, hθf, hν, _, hminν, hLf, hL0, hbm, hg, hG⟩ := e_values m c u h D f hc hm hf
  refine ⟨?_, ?_, ?_⟩
  · unfold floorPrice; rw [hLf, hL0, hg]; ring
  · rw [hg]
    have h1 := hminν θf hθf
    have h2 : 0 ≤ ∑ p, floorWeight c (u p - h p) * max (f p - θf) 0 :=
      Finset.sum_nonneg fun p _ => mul_nonneg (e_weight_nonneg _ _) (le_max_right _ _)
    unfold floorObj; linarith
  · obtain ⟨θ, hθ, hθe⟩ := hG.1
    exact ⟨θ, hθ, hθe.symm⟩

/-- (helper) The weight vanishes where `κ ≤ −c`. -/
theorem e_weight_zero (c κ : ℝ) (hc : 0 ≤ c) (hκ : κ ≤ -c) : floorWeight c κ = 0 := by
  unfold floorWeight
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ -κ)]
  exact max_eq_right (by linarith)

/-- (helper) The weight is positive where `κ > −c`, for `c > 0`. -/
theorem e_weight_pos (c κ : ℝ) (hc : 0 < c) (hκ : -c < κ) : 0 < floorWeight c κ := by
  unfold floorWeight
  rcases le_total 0 κ with h | h
  · rw [max_eq_right (by linarith : -κ ≤ 0)]; exact lt_max_of_lt_left (by linarith)
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -κ)]; exact lt_max_of_lt_left (by linarith)

omit [DecidableEq ι] in
/-- (helper) With `c = 0`, `Φ` does not depend on the level `θ`. -/
theorem e_phi_flat_c0 (m : ℕ) (u h D : ι → ℝ) (θ : ℝ) :
    benchPhi m 0 u h D θ = benchPhi m 0 u h D 0 := by
  unfold benchPhi
  simp only [zero_mul, zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold partCost tier
  split_ifs with h1 h2
  · ring
  · ring
  · exfalso; push Not at h1 h2; linarith

/-- **Proposition 10.13(b), when the floors cost only their linear part.** For `0 ≤ c`, `m ≤ n` and `0 ≤ f ≤ D`,
`Γ(f) = 0` exactly when some least point `θ ≥ 0` of `Φ` is at least every `f p` with `κ_p > −c`. -/
theorem gamma_zero_iff (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) :
    floorGamma m c u h D f = 0 ↔ ∃ θ : ℝ, 0 ≤ θ ∧
      (∀ t : ℝ, 0 ≤ t → benchPhi m c u h D θ ≤ benchPhi m c u h D t) ∧ ∀ p, -c < u p - h p → f p ≤ θ := by
  obtain ⟨θf, ν, hθf, hν, hminf, hminν, _, _, hbm, hg, hG⟩ := e_values m c u h D f hc hm hf
  have hS : ∀ θ, 0 ≤ ∑ p, floorWeight c (u p - h p) * max (f p - θ) 0 := fun θ =>
    Finset.sum_nonneg fun p _ => mul_nonneg (e_weight_nonneg _ _) (le_max_right _ _)
  constructor
  · intro h0
    rcases eq_or_lt_of_le hc with hc0 | hcpos
    · subst hc0
      refine ⟨∑ p, f p, Finset.sum_nonneg fun p _ => (hf p).1, fun t ht => ?_, fun p _ =>
        Finset.single_le_sum (fun q _ => (hf q).1) (Finset.mem_univ p)⟩
      rw [e_phi_flat_c0 m u h D _, e_phi_flat_c0 m u h D t]
    · have hle : floorObj m c u h D f θf = benchPhi m c u h D ν := by linarith
      have h1 := hminν θf hθf
      unfold floorObj at hle
      have hS0 : ∑ p, floorWeight c (u p - h p) * max (f p - θf) 0 = 0 := by linarith [hS θf]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        mul_nonneg (e_weight_nonneg c (u p - h p)) (le_max_right (f p - θf) 0)).mp hS0
      refine ⟨θf, hθf, fun t ht => by linarith [hminν t ht], fun p hp => ?_⟩
      have := hzero p (Finset.mem_univ p)
      rcases mul_eq_zero.mp this with hw | hw
      · exact absurd hw (e_weight_pos c _ hcpos hp).ne'
      · have := le_max_left (f p - θf) 0; linarith
  · rintro ⟨θ, hθ, hmin, hcov⟩
    have hzero : ∑ p, floorWeight c (u p - h p) * max (f p - θ) 0 = 0 :=
      Finset.sum_eq_zero fun p _ => by
        rcases le_or_gt (u p - h p) (-c) with hk | hk
        · rw [e_weight_zero c _ hc hk, zero_mul]
        · rw [max_eq_right (by linarith [hcov p hk] : f p - θ ≤ 0), mul_zero]
    have hup := hG.2 ⟨θ, hθ, rfl⟩
    simp only [hzero, add_zero] at hup
    rw [hbm] at hup
    have h1 := hmin ν hν
    have h2 := hG.1
    obtain ⟨t, ht, hte⟩ := h2
    have h3 : 0 ≤ floorGamma m c u h D f := by
      rw [← hte, hbm]; linarith [hminν t ht, hS t]
    linarith

/-- **Proposition 10.13(b), every party refused.** When every `κ_p ≥ 0` (`h p ≤ u p`), for `0 ≤ c`, `m ≤ n` and
`0 ≤ f ≤ D`, `Γ(f) = c·Top_m(f)`. -/
theorem gamma_all_refused (m : ℕ) (c : ℝ) (u h D f : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ D p) (hall : ∀ p, h p ≤ u p) :
    floorGamma m c u h D f = c * topSum m f := by
  obtain ⟨θf, ν, hθf, hν, hminf, hminν, _, _, _, hg, _⟩ := e_values m c u h D f hc hm hf
  have hphi : ∀ θ, 0 ≤ θ → benchPhi m c u h D θ = c * m * θ := fun θ hθ => by
    unfold benchPhi
    rw [Finset.sum_eq_zero fun p _ => by
      unfold partCost tier; simp only [hall p, ↓reduceIte]; rw [max_eq_right (by linarith : (0 : ℝ) - θ ≤ 0)]; ring]
    ring
  have hw : ∀ p, floorWeight c (u p - h p) = c := fun p => by
    unfold floorWeight
    rw [max_eq_right (by linarith [hall p] : -(u p - h p) ≤ 0), sub_zero, max_eq_left hc]
  have hobj : ∀ θ, 0 ≤ θ → floorObj m c u h D f θ = c * (m * θ + ∑ p, max (f p - θ) 0) := fun θ hθ => by
    unfold floorObj; rw [hphi θ hθ]; simp only [hw, mul_add, Finset.mul_sum]; ring
  have hν0 : benchPhi m c u h D ν = 0 := by
    have := hminν 0 le_rfl
    rw [hphi ν hν, hphi 0 le_rfl] at *
    have : 0 ≤ c * m * ν := by positivity
    linarith
  rw [hg, hν0, sub_zero, hobj θf hθf]
  obtain ⟨θ, hθ, hθe⟩ := e_topSum_lp_nonneg m f hm fun p => (hf p).1
  apply le_antisymm
  · have := hminf θ hθ
    rw [hobj θf hθf, hobj θ hθ, ← hθe] at this
    exact this
  · exact mul_le_mul_of_nonneg_left (topSum_le_lp m f θf hm) hc

/-- (helper) **A party's least part at the level `θ` against its value at `0`.** For `0 ≤ c`, `0 ≤ D` and `0 ≤ θ`,
with the right slope `sl = −c` if `κ ≤ −c`, `κ` if `−c < κ < 0`, `0` otherwise: the part is at least its value at `0`
plus `sl·θ`, with equality for `θ ≤ D`. -/
theorem e_least_part_slope (c θ u h D : ℝ) (hc : 0 ≤ c) (hD : 0 ≤ D) (hθ : 0 ≤ θ) :
    partCost c 0 u h (tier c 0 u h D) +
        ((if u - h ≤ -c then -c else 0) + (if -c < u - h ∧ u - h < 0 then u - h else 0)) * θ ≤
      partCost c θ u h (tier c θ u h D) ∧
    (θ ≤ D → partCost c θ u h (tier c θ u h D) = partCost c 0 u h (tier c 0 u h D) +
        ((if u - h ≤ -c then -c else 0) + (if -c < u - h ∧ u - h < 0 then u - h else 0)) * θ) := by
  set sl := (if u - h ≤ -c then -c else 0) + (if -c < u - h ∧ u - h < 0 then u - h else 0) with hsl_def
  unfold partCost tier
  by_cases h1 : h ≤ u
  · have hsl : sl * θ = 0 := by
      rw [hsl_def]
      by_cases a : u - h ≤ -c
      · have hc0 : c = 0 := by linarith
        have b : ¬(-c < u - h ∧ u - h < 0) := fun b => by linarith [b.2]
        rw [ite_eq_left_of_eq_true _ _ (eq_true a), ite_eq_right_of_eq_false _ _ (eq_false b), hc0]; ring
      · have b : ¬(-c < u - h ∧ u - h < 0) := fun b => by linarith [b.2]
        simp only [a, b, ↓reduceIte]; ring
    simp only [h1, ↓reduceIte]
    rw [max_eq_right (by linarith : (0 : ℝ) - θ ≤ 0), show (0 : ℝ) - 0 = 0 by ring, max_self]
    constructor
    · linarith
    · intro _; linarith
  · by_cases h2 : u + c < h
    · have hsl : sl = -c := by
        rw [hsl_def]
        have a : u - h ≤ -c := by linarith
        have b : ¬(-c < u - h ∧ u - h < 0) := fun b => by linarith [b.1]
        simp only [a, b, ↓reduceIte]; ring
      simp only [h1, h2, ↓reduceIte, hsl]
      rw [show D - 0 = D by ring, max_eq_left hD]
      constructor
      · have := le_max_left (D - θ) 0
        nlinarith
      · intro hθD
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ D - θ)]; ring
    · push Not at h1 h2
      have hsl : sl = u - h := by
        rw [hsl_def]
        by_cases a : u - h ≤ -c
        · have b : ¬(-c < u - h ∧ u - h < 0) := fun b => by linarith [b.1]
          simp only [a, b, ↓reduceIte]; linarith
        · have b : -c < u - h ∧ u - h < 0 := ⟨by linarith, by linarith⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false a), ite_eq_left_of_eq_true _ _ (eq_true b)]; ring
      have hn1 : ¬h ≤ u := by linarith
      have hn2 : ¬u + c < h := by linarith
      simp only [hn1, hn2, ↓reduceIte, hsl]
      rw [min_eq_right hD, show (0 : ℝ) - 0 = 0 by ring, max_self,
        max_eq_right (by linarith [min_le_right D θ] : min D θ - θ ≤ 0)]
      constructor
      · have : min D θ ≤ θ := min_le_right D θ
        nlinarith
      · intro hθD
        rw [min_eq_right hθD]; ring

/-- (helper) The weight in the filter form of Proposition 10.13(c): `(c − κ⁻)⁺ = c − κ⁻` where `κ > −c`, else `0`. -/
theorem e_weight_ite (c κ : ℝ) (hc : 0 ≤ c) :
    floorWeight c κ = if -c < κ then c - max (-κ) 0 else 0 := by
  split_ifs with h
  · unfold floorWeight
    apply max_eq_left
    rcases le_total 0 κ with h' | h'
    · rw [max_eq_right (by linarith : -κ ≤ 0)]; linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -κ)]; linarith
  · exact e_weight_zero c κ hc (by push Not at h; exact h)

/-- **Proposition 10.13(c), a common floor.** For the total hazard of Proposition 10.6 with `0 ≤ c`, `m ≤ n`, and a
common floor `0 ≤ φ ≤ min_p D_p`, the floor costs exactly `φ·(Σ_p κ_p⁺ + min(s₀⁺, Σ_{p: κ_p > −c} (c − κ_p⁻)))`, with
`κ = u − h` and `s₀ = c·m − c·#{p : κ_p ≤ −c} + Σ_{p: −c < κ_p < 0} κ_p`, the slope of `Φ` at `0`. -/
theorem common_floor_price (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (φ : ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hφ : 0 ≤ φ) (hφD : ∀ p, φ ≤ D p) :
    floorPrice m c u h D (fun _ => φ) = φ * (∑ p, max (u p - h p) 0 +
      min (max (c * m - c * ((Finset.univ.filter fun p => u p - h p ≤ -c).card : ℝ) +
          ∑ p ∈ Finset.univ.filter (fun p => -c < u p - h p ∧ u p - h p < 0), (u p - h p)) 0)
        (∑ p ∈ Finset.univ.filter (fun p => -c < u p - h p), (c - max (-(u p - h p)) 0))) := by
  have hf : ∀ p, 0 ≤ (fun _ => φ) p ∧ (fun _ => φ) p ≤ D p := fun p => ⟨hφ, hφD p⟩
  have hD0 : ∀ p, 0 ≤ D p := fun p => hφ.trans (hφD p)
  set s0 := c * m - c * ((Finset.univ.filter fun p => u p - h p ≤ -c).card : ℝ) +
    ∑ p ∈ Finset.univ.filter (fun p => -c < u p - h p ∧ u p - h p < 0), (u p - h p) with hs0
  set S := ∑ p ∈ Finset.univ.filter (fun p => -c < u p - h p), (c - max (-(u p - h p)) 0) with hS
  -- the slope of Φ at 0
  have hslope : c * m + ∑ p, ((if u p - h p ≤ -c then -c else 0) +
      (if -c < u p - h p ∧ u p - h p < 0 then u p - h p else 0)) = s0 := by
    rw [hs0, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hSw : ∑ p, floorWeight c (u p - h p) = S := by
    rw [hS, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => e_weight_ite c _ hc
  have hS0 : 0 ≤ S := hSw ▸ Finset.sum_nonneg fun p _ => e_weight_nonneg _ _
  have hlow : ∀ θ, 0 ≤ θ → benchPhi m c u h D 0 + s0 * θ ≤ benchPhi m c u h D θ := fun θ hθ => by
    have := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      (e_least_part_slope c θ (u p) (h p) (D p) hc (hD0 p) hθ).1
    rw [← hslope]; unfold benchPhi
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at this ⊢
    nlinarith
  have heq : ∀ θ, 0 ≤ θ → θ ≤ φ → benchPhi m c u h D θ = benchPhi m c u h D 0 + s0 * θ := fun θ hθ hθφ => by
    have := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) =>
      (e_least_part_slope c θ (u p) (h p) (D p) hc (hD0 p) hθ).2 (hθφ.trans (hφD p))
    rw [← hslope]; unfold benchPhi
    rw [this]; simp only [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  have hobj : ∀ θ, floorObj m c u h D (fun _ => φ) θ = benchPhi m c u h D θ + S * max (φ - θ) 0 := fun θ => by
    unfold floorObj; rw [← hSw, Finset.sum_mul]
  obtain ⟨θf, ν, hθf, hν, hminf, hminν, _, _, _, hg, _⟩ := e_values m c u h D (fun _ => φ) hc hm hf
  have hp := (floor_price_exact m c u h D (fun _ => φ) hc hm hf)
  rw [hp.1, ← Finset.sum_mul, hg, hobj θf]
  have hΓ0 := hp.2.1
  rw [hg, hobj θf] at hΓ0
  rcases le_total 0 s0 with hs | hs
  · rw [max_eq_left hs]
    have hν0 : benchPhi m c u h D ν = benchPhi m c u h D 0 := by
      have := hminν 0 le_rfl
      have := hlow ν hν
      nlinarith
    rw [hν0]
    have hup1 : benchPhi m c u h D θf + S * max (φ - θf) 0 ≤ benchPhi m c u h D 0 + S * φ := by
      have := hminf 0 le_rfl; rw [hobj, hobj, sub_zero, max_eq_left hφ] at this; exact this
    have hup2 : benchPhi m c u h D θf + S * max (φ - θf) 0 ≤ benchPhi m c u h D 0 + s0 * φ := by
      have := hminf φ hφ; rw [hobj, hobj, sub_self, max_self, heq φ hφ le_rfl] at this; linarith
    have hlo : benchPhi m c u h D 0 + φ * min s0 S ≤ benchPhi m c u h D θf + S * max (φ - θf) 0 := by
      have h1 := hlow θf hθf
      have hm1 := min_le_left s0 S
      have hm2 := min_le_right s0 S
      rcases le_total φ θf with hθφ | hθφ
      · have : S * max (φ - θf) 0 ≥ 0 := mul_nonneg hS0 (le_max_right _ _)
        nlinarith
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ φ - θf)]
        nlinarith
    rcases le_total s0 S with hsS | hsS
    · rw [min_eq_left hsS] at hlo ⊢; linarith
    · rw [min_eq_right hsS] at hlo ⊢; linarith
  · rw [max_eq_right hs, min_eq_left hS0]
    obtain ⟨θs, hθs0, hφθs, hθsν⟩ : ∃ θs : ℝ, 0 ≤ θs ∧ φ ≤ θs ∧
        benchPhi m c u h D θs ≤ benchPhi m c u h D ν := by
      rcases le_total φ ν with hνφ | hνφ
      · exact ⟨ν, hν, hνφ, le_rfl⟩
      · refine ⟨φ, hφ, le_rfl, ?_⟩
        rw [heq ν hν hνφ, heq φ hφ le_rfl]
        nlinarith
    have hup := hminf θs hθs0
    rw [hobj, hobj, max_eq_right (by linarith : φ - θs ≤ 0), mul_zero, add_zero] at hup
    nlinarith

/-! ### Proposition 10.13(a): the subgradient bound and the top-m correction -/

omit [DecidableEq ι] in
/-- (helper) At a point `e*` of the box where `g·(e − e*) ≥ 0` on the box, `e*_p = 0` where `g_p > 0` and
`e*_p = D_p` where `g_p < 0`. -/
theorem e_normal_cone (D es g : ι → ℝ) (hes : ∀ p, 0 ≤ es p ∧ es p ≤ D p)
    (hopt : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → 0 ≤ ∑ p, g p * (e p - es p)) (p : ι) :
    (0 < g p → es p = 0) ∧ (g p < 0 → es p = D p) := by
  classical
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ D p → 0 ≤ g p * (y - es p) := by
    intro y hy0 hyD
    have h := hopt (Function.update es p y) fun q => by
      by_cases hq : q = p
      · subst hq; simp [hy0, hyD]
      · simp [Function.update_of_ne hq, hes q]
    rwa [Finset.sum_eq_single p (fun q _ hq => by simp [Function.update_of_ne hq])
      (fun h => absurd (Finset.mem_univ p) h), Function.update_self] at h
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · have := key 0 le_rfl ((hes p).1.trans (hes p).2)
    nlinarith [(hes p).1]
  · have := key (D p) ((hes p).1.trans (hes p).2) le_rfl
    nlinarith [(hes p).2]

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
  have hpt : ∀ p, max (g p) 0 * f p ≤ g p * (e p - es p) := fun p => by
    have hn := e_normal_cone D es g hes hopt p
    rcases lt_trichotomy (g p) 0 with hg | hg | hg
    · rw [max_eq_right hg.le, zero_mul, hn.2 hg]
      nlinarith [(he p).2]
    · rw [hg]; simp
    · rw [max_eq_left hg.le, hn.1 hg, sub_zero]
      nlinarith [(he p).1]
  have := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpt p
  linarith [hsub e]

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
  have hbox : ∀ p, f p ≤ (if 0 < g p then f p else max (f p) (es p)) ∧
      (if 0 < g p then f p else max (f p) (es p)) ≤ D p := fun p => by
    split_ifs
    · exact ⟨le_rfl, (hf p).2⟩
    · exact ⟨le_max_left _ _, max_le (hf p).2 (hes p).2⟩
  refine ⟨hbox, ?_⟩
  rw [haff _ fun p => ⟨(hf p).1.trans (hbox p).1, (hbox p).2⟩, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hn := e_normal_cone D es g hes hopt p
  split_ifs with hg
  · rw [max_eq_left hg.le, hn.1 hg, sub_zero]
  · push Not at hg
    rcases lt_or_eq_of_le hg with hg | hg
    · rw [hn.2 hg, max_eq_right (hf p).2, sub_self, mul_zero, max_eq_right hg.le, zero_mul]
    · rw [hg]; simp

/-- **Proposition 10.13(a), the subgradients of Top_m.** Let `w ∈ [0, 1]ⁿ` with `Σ w = m ≤ n`, `w_p = 1` where `v_p`
lies above a level `t` and `w_p = 0` where it lies below (for `t` the `m`-th largest entry: the weights the
proposition describes). Then `Top_m(v) = Σ_p w_p v_p` and, for every `x`, `Top_m(x) ≥ Top_m(v) + Σ_p w_p (x_p − v_p)`. -/
theorem topSum_subgrad (m : ℕ) (v w : ι → ℝ) (t : ℝ) (hm : m ≤ Fintype.card ι) (hw0 : ∀ p, 0 ≤ w p)
    (hw1 : ∀ p, w p ≤ 1) (hsum : ∑ p, w p = m) (habove : ∀ p, t < v p → w p = 1)
    (hbelow : ∀ p, v p < t → w p = 0) :
    topSum m v = ∑ p, w p * v p ∧ ∀ x : ι → ℝ, topSum m v + ∑ p, w p * (x p - v p) ≤ topSum m x := by
  have heq : topSum m v = ∑ p, w p * v p := by
    apply le_antisymm _ (a_topSum_ge_weighted m v w hm hw0 hw1 hsum)
    refine (topSum_le_lp m v t hm).trans (le_of_eq ?_)
    have hpt : ∀ p, max (v p - t) 0 = w p * (v p - t) := fun p => by
      rcases lt_trichotomy t (v p) with h | h | h
      · rw [habove p h, max_eq_left (by linarith)]; ring
      · rw [← h]; simp
      · rw [hbelow p h, max_eq_right (by linarith)]; ring
    rw [Finset.sum_congr rfl fun p _ => hpt p, ← hsum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  refine ⟨heq, fun x => ?_⟩
  have := a_topSum_ge_weighted m x w hm hw0 hw1 hsum
  rw [heq, ← Finset.sum_add_distrib]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => by ring)) this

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
  have h := (topSum_subgrad m _ w t hm hw0 hw1 hsum habove hbelow).2
    (fun p => g * (ib * e p + lam p * (D p - e p)))
  unfold riskHazard
  have hs : ∑ p, (u p - lam p * uo p + g * (ib - lam p) * w p) * (e p - es p) =
      ∑ p, w p * (g * (ib * e p + lam p * (D p - e p)) - g * (ib * es p + lam p * (D p - es p))) +
      (∑ p, (u p * e p + lam p * uo p * (D p - e p)) - ∑ p, (u p * es p + lam p * uo p * (D p - es p))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hs]
  linarith

/-! ### Proposition 10.13, the worked numbers -/

/-- (helper) Top_m over all `n` parties is the total. -/
theorem e_topSum_all (v : ι → ℝ) : topSum (Fintype.card ι) v = ∑ p, v p := by
  apply le_antisymm
  · rw [topSum_le_iff _ _ _ le_rfl]
    intro A hA
    rw [Finset.eq_univ_of_card A hA]
  · simpa using le_topSum (Fintype.card ι) v Finset.univ rfl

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
  have htop : ∀ v : Fin 2 → ℝ, topSum 2 v = v 0 + v 1 := fun v => by
    have := e_topSum_all v
    simpa [Fin.sum_univ_two] using this
  have hH : ∀ e : Fin 2 → ℝ, riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] ![0, 0] ![0, 1 / 100] ![1, 1] e =
      111 / 1000 - 2 / 25 * e 0 + 9 / 1000 * e 1 := fun e => by
    unfold riskHazard; rw [htop, Fin.sum_univ_two]; simp; ring
  refine ⟨hH, ⟨⟨![1, 0], fun p => by fin_cases p <;> simp, by rw [hH]; simp; norm_num⟩, ?_⟩,
    ⟨⟨![1, 1 / 2], fun p => by fin_cases p <;> norm_num, by rw [hH]; simp; norm_num⟩, ?_⟩, ?_, ?_⟩
  · rintro y ⟨e, he, rfl⟩
    rw [hH]
    have := he 0; have := he 1; simp at *; linarith
  · rintro y ⟨e, he, rfl⟩
    rw [hH]
    have := he 0; have := he 1; simp at *; linarith
  · unfold hazard; rw [htop, Fin.sum_univ_two]; simp; norm_num
  · unfold hazard; rw [htop, Fin.sum_univ_two]; simp; norm_num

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
  set w : Fin 6 → ℝ := fun p => if p.val < 5 then 1 / 5 else 1 with hw
  have hw0 : ∀ p, 0 ≤ w p := fun p => by simp only [hw]; split_ifs <;> norm_num
  have hw1 : ∀ p, w p ≤ 1 := fun p => by simp only [hw]; split_ifs <;> norm_num
  have hsum : ∑ p, w p = (2 : ℕ) := by simp [hw, Fin.sum_univ_six]; norm_num
  have hm : (2 : ℕ) ≤ Fintype.card (Fin 6) := by simp
  -- the top-2 sums used, by `topSum_subgrad` at the level `6·10⁻⁵`
  have htop : ∀ a : ℝ, 6 / 10 ^ 5 < a → topSum 2 (fun p : Fin 6 => if p.val < 5 then 6 / 10 ^ 5 else a) =
      6 / 10 ^ 5 + a := fun a ha => by
    rw [(topSum_subgrad 2 _ w (6 / 10 ^ 5) hm hw0 hw1 hsum (fun p hp => by
      simp only [hw]; split_ifs with h <;> simp_all) (fun p hp => by
      simp only [hw]; split_ifs with h <;> simp_all; linarith)).1]
    simp [hw, Fin.sum_univ_six]; ring
  have htop1 : ∀ a : ℝ, a < 1 → topSum 2 (fun p : Fin 6 => if p.val < 5 then (1 : ℝ) else a) = 2 := by
    intro a ha
    set w' : Fin 6 → ℝ := fun p => if p.val < 5 then 2 / 5 else 0 with hw'
    rw [(topSum_subgrad 2 _ w' 1 hm (fun p => by simp only [hw']; split_ifs <;> norm_num)
      (fun p => by simp only [hw']; split_ifs <;> norm_num) (by simp [hw', Fin.sum_univ_six]; norm_num)
      (fun p hp => by simp only [hw'] at hp ⊢; split_ifs at hp ⊢ with h <;> norm_num at *; linarith)
      (fun p hp => by simp only [hw'] at hp ⊢; split_ifs at hp ⊢ with h <;> norm_num at *)).1]
    simp [hw', Fin.sum_univ_six]; norm_num
  have hadv : ∀ e : Fin 6 → ℝ, (fun p : Fin 6 => 1 / 1000 * (6 / 100 * e p + (fun _ => (1 / 10 : ℝ)) p * (1 - e p))) =
      fun p => 1 / 1000 * (6 / 100 * e p + 1 / 10 * (1 - e p)) := fun e => rfl
  have hval5 : sixHazard (6 / 100) (1 / 10) serveFive = 1695 / 10 ^ 7 := by
    unfold sixHazard riskHazard
    have : (fun p : Fin 6 => 1 / 1000 * (6 / 100 * serveFive p + (fun _ => (1 / 10 : ℝ)) p * (1 - serveFive p))) =
        fun p : Fin 6 => if p.val < 5 then 6 / 10 ^ 5 else 1 / 10 ^ 4 := by
      funext p; simp only [serveFive]; split_ifs <;> norm_num
    rw [this, htop _ (by norm_num)]
    simp [serveFive, recSix, Fin.sum_univ_six]; norm_num
  refine ⟨by norm_num, by norm_num, hval5, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have hsub := riskHazard_subgrad 2 (1 / 1000) (6 / 100) (fun _ => 1 / 10) recSix recSix (fun _ => 1) serveFive w
      (6 / 10 ^ 5) hm hw0 hw1 hsum (fun p hp => by
        simp only [hw, serveFive] at hp ⊢; split_ifs at hp ⊢ with h <;> norm_num at *)
      (fun p hp => by
        simp only [hw, serveFive] at hp ⊢; split_ifs at hp ⊢ with h <;> norm_num at *) e
    have hs6 : ∀ (p : Fin 6), p.val < 5 → 0 ≤ (recSix p - 1 / 10 * recSix p + 1 / 1000 * (6 / 100 - 1 / 10) * w p) *
        (e p - serveFive p) := fun p hp => by
      simp only [recSix, hw, serveFive, hp, ↓reduceIte]
      have := (he p).2
      nlinarith
    unfold sixHazard
    rw [show riskHazard 2 (1 / 1000) (6 / 100) (fun _ => 1 / 10) recSix recSix (fun _ => 1) serveFive =
      1695 / 10 ^ 7 from hval5] at hsub
    simp only [Fin.sum_univ_six] at hsub
    have := hs6 0 (by decide); have := hs6 1 (by decide); have := hs6 2 (by decide); have := hs6 3 (by decide)
    have := hs6 4 (by decide)
    have h5 : (recSix 5 - 1 / 10 * recSix 5 + 1 / 1000 * (6 / 100 - 1 / 10) * w 5) * (e 5 - serveFive 5) =
        41 / 10 ^ 6 * e 5 := by
      simp only [recSix, hw, serveFive]; norm_num
    simp only [Fin.isValue] at *
    linarith
  · unfold sixHazard riskHazard
    have : (fun p : Fin 6 => 1 / 1000 * (6 / 100 * (fun p : Fin 6 => if p.val < 5 then (1 : ℝ) else 1 / 2) p +
        (fun _ => (1 / 10 : ℝ)) p * (1 - (fun p : Fin 6 => if p.val < 5 then (1 : ℝ) else 1 / 2) p))) =
        fun p : Fin 6 => if p.val < 5 then 6 / 10 ^ 5 else 8 / 10 ^ 5 := by
      funext p; by_cases hp : p.val < 5 <;> simp [hp] <;> norm_num
    rw [this, htop _ (by norm_num)]
    simp [recSix, Fin.sum_univ_six]; norm_num
  · constructor <;> norm_num
  · have h1 := htop1 0 (by norm_num)
    unfold hazard
    rw [show serveFive = (fun p : Fin 6 => if p.val < 5 then (1 : ℝ) else 0) from rfl, h1]
    simp [recSix, Fin.sum_univ_six]; norm_num
  · have h1 := htop1 (1 / 2) (by norm_num)
    unfold hazard
    rw [h1]
    simp [recSix, Fin.sum_univ_six]; norm_num

end PartE

/-! ## Part F. Leftover numbers of Sections 7, 12 and 13 (rebuild tails, majority panel, the move box, delayed review, the hold) -/

section PartF


/-! ## Part F. Binomial and hypergeometric tails of Section 12, computed exactly -/

/-- **The binomial tail.** `P[Bin(n, q) ≥ z]`: the sum over `j` from `z` to `n` of `C(n, j)·q^j·(1 − q)^(n − j)`. -/
noncomputable def binTail (n z : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), if z ≤ j then (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) else 0

/-- (helper) The binomial coefficient through the descending factorial, which the kernel evaluates in linear time. -/
def f_cho (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- (helper) `f_cho` is the binomial coefficient. -/
theorem f_cho_eq (n k : ℕ) : f_cho n k = n.choose k := by
  unfold f_cho
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_div_cancel_left _ (Nat.factorial_pos k)

/-- (helper) The binomial tail at `q = (A − B)/A`, cleared of its denominator `A^n`. -/
def f_tailN (n z A B : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), if z ≤ j then f_cho n j * (A - B) ^ j * B ^ (n - j) else 0

/-- (helper) The binomial tail at `q = (A − B)/A` is `f_tailN n z A B / A^n`. -/
theorem f_binTail_cast (n z A B : ℕ) (hA : 0 < A) (hBA : B ≤ A) :
    binTail n z (((A - B : ℕ) : ℝ) / A) = (f_tailN n z A B : ℝ) / (A : ℝ) ^ n := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have h1q : 1 - ((A - B : ℕ) : ℝ) / A = (B : ℝ) / A := by
    rw [Nat.cast_sub hBA]; field_simp; ring
  unfold binTail f_tailN
  rw [h1q, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  split_ifs
  · rw [div_pow, div_pow, f_cho_eq]
    have hpow : (A : ℝ) ^ n = (A : ℝ) ^ j * (A : ℝ) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjn]
    rw [hpow]; push_cast; field_simp
  · simp

/-- (helper) `q = 1 − (999/1000)^W` written as `(A − B)/A`. -/
theorem f_rebuild_q (W : ℕ) :
    1 - (999 / 1000 : ℝ) ^ W = (((1000 ^ W - 999 ^ W : ℕ) : ℝ)) / ((1000 ^ W : ℕ) : ℝ) := by
  rw [Nat.cast_sub (Nat.pow_le_pow_left (by norm_num) W)]
  push_cast
  rw [div_pow]; field_simp

/-- (helper) A lower bound on a quotient of naturals from one inequality of naturals. -/
theorem f_le_ratio (a b N D : ℕ) (hb : 0 < b) (hD : 0 < D) (h : a * D ≤ b * N) :
    (a : ℝ) / b ≤ (N : ℝ) / D := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hD)]
  rw [mul_comm (N : ℝ)]; exact_mod_cast h

/-- (helper) An upper bound on a quotient of naturals from one inequality of naturals. -/
theorem f_ratio_le (a b N D : ℕ) (hb : 0 < b) (hD : 0 < D) (h : b * N ≤ a * D) :
    (N : ℝ) / D ≤ (a : ℝ) / b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hD) (by exact_mod_cast hb)]
  rw [mul_comm (N : ℝ)]; exact_mod_cast h

/-- (helper) The rebuilt-seat tail as a quotient of naturals. -/
theorem f_rebuild_tail (W : ℕ) :
    binTail 100 34 (1 - (999 / 1000 : ℝ) ^ W) =
      (f_tailN 100 34 (1000 ^ W) (999 ^ W) : ℝ) / ((1000 ^ W) ^ 100 : ℕ) := by
  rw [f_rebuild_q, f_binTail_cast _ _ _ _ (by positivity) (Nat.pow_le_pow_left (by norm_num) _)]
  push_cast; rfl

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1000 in
/-- (helper) The five tail inequalities of `worked_rebuild_tails`, in naturals, evaluated by the kernel. -/
theorem f_rebuild_nat :
    (10 ^ 9 - 1) * (1000 ^ 1000) ^ 100 ≤ 10 ^ 9 * f_tailN 100 34 (1000 ^ 1000) (999 ^ 1000) ∧
    184 * (1000 ^ 100) ^ 100 ≤ (10 ^ 13) * f_tailN 100 34 (1000 ^ 100) (999 ^ 100) ∧
    (10 ^ 13) * f_tailN 100 34 (1000 ^ 100) (999 ^ 100) ≤ 185 * (1000 ^ 100) ^ 100 ∧
    262 * (1000 ^ 10) ^ 100 ≤ (10 ^ 44) * f_tailN 100 34 (1000 ^ 10) (999 ^ 10) ∧
    (10 ^ 44) * f_tailN 100 34 (1000 ^ 10) (999 ^ 10) ≤ 263 * (1000 ^ 10) ^ 100 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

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
  obtain ⟨k1, k2, k3, k4, k5⟩ := f_rebuild_nat
  simp only [f_rebuild_tail]
  exact ⟨f_le_ratio _ _ _ _ (by positivity) (by positivity) k1, f_le_ratio _ _ _ _ (by norm_num) (by positivity) k2,
    f_ratio_le _ _ _ _ (by norm_num) (by positivity) k3, f_le_ratio _ _ _ _ (by norm_num) (by positivity) k4,
    f_ratio_le _ _ _ _ (by norm_num) (by positivity) k5⟩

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

/-- (helper) A pool sum is `f_poolN / (C(95, k)·A^k)`. -/
theorem f_pool_cast (k : ℕ) (z : ℕ → ℕ) (A B : ℕ) (hA : 0 < A) (hBA : B ≤ A) :
    ∑ a ∈ Finset.range (k + 1), poolHyp k a * binTail (k - a) (z a) (((A - B : ℕ) : ℝ) / A) =
      (f_poolN k z A B : ℝ) / ((Nat.choose 95 k : ℕ) * (A : ℝ) ^ k) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hC : (0 : ℝ) < (Nat.choose 95 k : ℕ) ∨ (Nat.choose 95 k : ℝ) = 0 := by
    rcases Nat.eq_zero_or_pos (Nat.choose 95 k) with h | h
    · right; simp [h]
    · left; exact_mod_cast h
  unfold f_poolN poolHyp
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [f_binTail_cast _ _ _ _ hA hBA, f_cho_eq, f_cho_eq]
  have hpow : (A : ℝ) ^ k = (A : ℝ) ^ (k - a) * (A : ℝ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hak]
  rw [hpow]
  rcases hC with hC | hC
  · push_cast; field_simp
  · push_cast at hC ⊢; simp [hC]

/-- (helper) `1/10` and `1/100` as `(A − B)/A`. -/
theorem f_tenth : (1 / 10 : ℝ) = (((10 - 9 : ℕ) : ℝ)) / ((10 : ℕ) : ℝ) := by norm_num

/-- (helper) `1/100` as `(A − B)/A`. -/
theorem f_hundredth : (1 / 100 : ℝ) = (((100 - 99 : ℕ) : ℝ)) / ((100 : ℕ) : ℝ) := by norm_num

set_option maxRecDepth 100000 in
/-- (helper) The panel inequalities in naturals, evaluated by the kernel. -/
theorem f_panel_nat :
    171 * (f_cho 95 61 * 10 ^ 61) ≤ 9900 * f_poolN 61 (fun a => 61 - 30 - a) 10 9 ∧
    9900 * f_poolN 61 (fun a => 61 - 30 - a) 10 9 ≤ 172 * (f_cho 95 61 * 10 ^ 61) ∧
    249 * (f_cho 95 61 * 10 ^ 61) ≤ 99000 * f_poolN 61 (fun a => 61 - 28 - a) 10 9 ∧
    99000 * f_poolN 61 (fun a => 61 - 28 - a) 10 9 ≤ 250 * (f_cho 95 61 * 10 ^ 61) ∧
    356 * (f_cho 95 61 * 100 ^ 61) ≤ 10 ^ 6 * f_poolN 61 (fun a => 28 + 1 - a) 100 99 ∧
    10 ^ 6 * f_poolN 61 (fun a => 28 + 1 - a) 100 99 ≤ 357 * (f_cho 95 61 * 100 ^ 61) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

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
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := f_panel_nat
  have e1 := f_pool_cast 61 (fun a => 61 - 30 - a) 10 9 (by norm_num) (by norm_num)
  have e2 := f_pool_cast 61 (fun a => 61 - 28 - a) 10 9 (by norm_num) (by norm_num)
  have e3 := f_pool_cast 61 (fun a => 28 + 1 - a) 100 99 (by norm_num) (by norm_num)
  rw [← f_tenth] at e1 e2
  rw [← f_hundredth] at e3
  simp only [← f_cho_eq] at e1 e2 e3
  unfold poolEscape poolRefusal
  rw [e1, e2, e3]
  have l1 := f_le_ratio 171 9900 _ _ (by norm_num) (by decide) k1
  have l2 := f_ratio_le 172 9900 _ _ (by norm_num) (by decide) k2
  have l3 := f_le_ratio 249 99000 _ _ (by norm_num) (by decide) k3
  have l4 := f_ratio_le 250 99000 _ _ (by norm_num) (by decide) k4
  have l5 := f_le_ratio 356 (10 ^ 6) _ _ (by norm_num) (by decide) k5
  have l6 := f_ratio_le 357 (10 ^ 6) _ _ (by norm_num) (by decide) k6
  push_cast at l1 l2 l3 l4 l5 l6 ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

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
  refine ⟨fun k hk => ?_, ?_⟩
  · simp only [Finset.mem_Icc] at hk
    obtain ⟨h1, h6⟩ := hk
    interval_cases k <;>
      simp only [poolBound73, ← f_cho_eq, Finset.sum_range_succ, Finset.sum_range_zero] <;>
      norm_num [f_cho, Nat.descFactorial, Nat.factorial]
  · simp only [poolBound73, ← f_cho_eq, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [f_cho, Nat.descFactorial, Nat.factorial]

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
  have key : ∀ s ρ : ℝ, s < 1 → 0 < ρ → ρ < 1 →
      (R * (Effects.escBound s ρ 2 - Effects.escBound s ρ 3) > Effects.escBound s ρ 1 - Effects.escBound s ρ 2 ↔
        1 < R * ρ) := by
    intro s ρ hs h0 h1
    have hd : Effects.escBound s ρ 1 - Effects.escBound s ρ 2 = (1 - s) * ρ * (1 - ρ) := by
      unfold Effects.escBound; ring
    have hpos : 0 < (1 - s) * ρ * (1 - ρ) := by
      have : 0 < 1 - s := by linarith
      have : 0 < 1 - ρ := by linarith
      positivity
    rw [Effects.escape_step_ratio s ρ 1, hd]
    constructor
    · intro h; by_contra hc; rw [not_lt] at hc; nlinarith
    · intro h; nlinarith
  refine ⟨?_, ?_, ?_, by rw [abs_le]; constructor <;> norm_num⟩
  · rw [key _ _ (by norm_num) (by norm_num) (by norm_num)]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have := (key _ _ (by norm_num) (by norm_num) (by norm_num)).mp
        (h (12 / 100) ⟨le_rfl, by norm_num⟩ 0 ⟨le_rfl, by norm_num⟩)
      linarith
    · intro h ρ hρ s hs
      rw [key s ρ (by linarith [hs.2]) (by linarith [hρ.1]) (by linarith [hρ.2])]
      have hR : 0 < R := by linarith
      nlinarith [hρ.1]
  · rw [gt_iff_lt, div_lt_iff₀ (by norm_num)]
    constructor <;> intro h <;> linarith

/-- **What the gain on the whole class omits (Section 13, after the proposition on added review; the rearranged
identity).** In class `j`, `−(ῑ_j − ῑ'_j)(e − z) + (λ̄_A − ῑ_j)z = −(ῑ_j − ῑ'_j)e + (λ̄_A − ῑ'_j)z`; and for
`ῑ'_j ≤ ῑ_j` the positive part that `H_D` charges a delayed unit, `(λ̄_A − ῑ'_j)⁺` against `(λ̄_A − ῑ_j)⁺`, is more
by at most `ῑ_j − ῑ'_j`, and by exactly that when `λ̄_A ≥ ῑ_j` (only then, when `ῑ'_j < ῑ_j`). -/
theorem delayed_charge_coefficient (ι ι' lam e z : ℝ) (hι : ι' ≤ ι) :
    -(ι - ι') * (e - z) + (lam - ι) * z = -(ι - ι') * e + (lam - ι') * z ∧
      max (lam - ι') 0 - max (lam - ι) 0 ≤ ι - ι' ∧
      (ι ≤ lam → max (lam - ι') 0 - max (lam - ι) 0 = ι - ι') ∧
      (ι' < ι → max (lam - ι') 0 - max (lam - ι) 0 = ι - ι' → ι ≤ lam) := by
  refine ⟨by ring, ?_, fun h => ?_, fun hlt heq => ?_⟩
  · rcases le_total lam ι with h | h
    · rw [max_eq_right (by linarith : lam - ι ≤ 0)]
      rcases le_total (lam - ι') 0 with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ lam - ι), max_eq_left (by linarith : (0 : ℝ) ≤ lam - ι')]; linarith
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ lam - ι), max_eq_left (by linarith : (0 : ℝ) ≤ lam - ι')]; ring
  · by_contra hc
    rw [not_le] at hc
    rw [max_eq_right (by linarith : lam - ι ≤ 0)] at heq
    rcases le_total (lam - ι') 0 with h' | h'
    · rw [max_eq_right h'] at heq; linarith
    · rw [max_eq_left h'] at heq; linarith

/-- **At `f_out = 1` the test does not depend on `γ` (Section 13, after the proposition on added review).** With
`u°_p = u_p + γ·f_out` and `f_out = 1`, `u°_p − u_p = γ`; then the gain `γ·G₁`, the delayed term `γ·D₁` and the own
term `(u°_p − u_p)·O₁ = γ·O₁` all carry `γ`, and for every `γ > 0` the review pays (`G > H_D + H_O`) exactly when
`G₁ > D₁ + O₁`. -/
theorem outside_test_free_of_gamma (γ u G₁ D₁ O₁ : ℝ) (hγ : 0 < γ) :
    (u + γ * 1) - u = γ ∧ (γ * G₁ > γ * D₁ + ((u + γ * 1) - u) * O₁ ↔ G₁ > D₁ + O₁) := by
  refine ⟨by ring, ?_⟩
  have h : (u + γ * 1) - u = γ := by ring
  rw [h, gt_iff_lt, gt_iff_lt, ← mul_add]
  constructor
  · intro hh; by_contra hc; rw [not_lt] at hc; nlinarith
  · intro hh; nlinarith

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
  subst hi2 hi3
  subst hv
  subst hθ
  subst hG
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [abs_le]; constructor <;> norm_num)
    | field_simp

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
  refine ⟨fun θ h1 h2 => ?_, by unfold holdFactor3; norm_num, by norm_num,
    fun G h1 h2 => ⟨by norm_num; linarith, by norm_num; linarith⟩,
    fun G h1 h2 => ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  have hu : 0 ≤ 6 / 100 + (1 - 6 / 100) * θ := by nlinarith
  have hv : 0 ≤ 1 - ((1 - 6 / 100) * θ) ^ 2 := by nlinarith
  have hprod : (6 / 100 + (1 - 6 / 100) * θ) * (1 - ((1 - 6 / 100) * θ) ^ 2) ≤ 42558 / 100000 := by
    nlinarith [mul_nonneg (sq_nonneg (θ - 5933 / 10000)) (by linarith : (0 : ℝ) ≤ θ - 1 / 10),
      sq_nonneg (θ - 5933 / 10000)]
  unfold holdFactor3
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hu hv) hprod 3

end PartF

end Veil.Frontier
