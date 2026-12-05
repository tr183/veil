/-
veil: W25, the propositions of the tenth review (Sections 8, 10, 13 and 14). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Review10.lean` repeats every statement word for word. This file was
made from the proof file by replacing each proof with `sorry`.
Part A: Proposition 13.16(5), when the least over all rules is the admission charge. Part B: Section 8, positive work
in every round at a constant floor. Part C: Proposition 8.3(a) holds on the clean record. Part D: the box of inputs at
no price, and an equality of the own terms alone that is no tie (Proposition 10.7(c)). Part E: Proposition 14.6 at
equality. Part F: Proposition 10.17(2), a spend at least the level. Part G: Proposition 10.17(5b) at the boundary
`h + q̄ = x`.
-/
import Veil.Panels4
import Veil.Guarantee3
import Veil.Frontier
import Veil.Defenses

open scoped BigOperators
open Filter Topology

namespace Veil.Review10

open Veil

noncomputable section

/-! ## A. Proposition 13.16(5): when the least over all rules is the admission charge -/

section Admission

open Veil.Panels4 Finset

variable {ι κ σ β ρ : Type*} [Fintype ι] [Fintype κ]

/-- The worst charge of joint rules (Proposition 13.16(4)): `Σ_i c_i + max_{s ∈ S} Σ_i v_{i ρ_i(B_i(s))}(s)`. -/
def jointWorst [Fintype σ] [Nonempty σ] {ι' : Type*} [Fintype ι'] (c : ι' → ℝ) (obs : ι' → σ → β)
    (v : ι' → ρ → σ → ℝ) (rules : ι' → β → ρ) : ℝ :=
  ∑ i, c i + univ.sup' univ_nonempty (fun s => ∑ i, v i (rules i (obs i s)) s)

omit [Fintype ι] [Fintype κ] in
/-- (helper) Rules that keep the committed rules are `Sum.elim` of the committed rules and their own newcomers'
part. -/
theorem elim_of_inl (rules : ι ⊕ κ → β → ρ) (rO : ι → β → ρ) (h : ∀ i, rules (Sum.inl i) = rO i) :
    rules = Sum.elim rO (fun k => rules (Sum.inr k)) := by
  sorry

/-- **Proposition 13.16(5), when the least over all rules is the admission charge.** Obligations `ι` hold the reserve
under rules `rO` they have committed to; obligations `κ` are admitted. With finitely many outages, classes and routes,
if some rules for the newcomers make the joint choice eligible in every outage, the least worst charge `R₀` over the
newcomers' rules with the committed rules kept and the least `R*` over all eligible rules both exist, and `R₀ = R*`
exactly when some eligible rules least over all keep the committed rules. -/
theorem joint_admit_eq_free_iff [Fintype σ] [Nonempty σ] [Fintype β] [Fintype ρ] (c : ι ⊕ κ → ℝ)
    (obs : ι ⊕ κ → σ → β) (eligJ : (ι ⊕ κ → ρ) → σ → Prop) (v : ι ⊕ κ → ρ → σ → ℝ) (rO : ι → β → ρ)
    (helig : ∃ rN : κ → β → ρ, ∀ s, eligJ (fun i => Sum.elim rO rN i (obs i s)) s) :
    ∃ R₀ Rs : ℝ,
      IsLeast {w | ∃ rN : κ → β → ρ, (∀ s, eligJ (fun i => Sum.elim rO rN i (obs i s)) s) ∧
        w = jointWorst c obs v (Sum.elim rO rN)} R₀ ∧
      IsLeast {w | ∃ rules : ι ⊕ κ → β → ρ, (∀ s, eligJ (fun i => rules i (obs i s)) s) ∧
        w = jointWorst c obs v rules} Rs ∧
      (R₀ = Rs ↔ ∃ rules : ι ⊕ κ → β → ρ, (∀ s, eligJ (fun i => rules i (obs i s)) s) ∧
        jointWorst c obs v rules = Rs ∧ ∀ i, rules (Sum.inl i) = rO i) := by
  sorry

/-- The charges of the committed obligation's routes in the example of Proposition 13.16(5) where the two leasts agree:
route `0` charges `(1, 0)` in the two outages, route `1` charges `(0, 2)`. -/
def exOld (j s : Fin 2) : ℝ := if j = 0 then (if s = 0 then 1 else 0) else (if s = 0 then 0 else 2)

/-- The charges of the example's joint routes: the committed obligation's routes `exOld`; the newcomer's one route
charges `(0, 1)` (its rule's value is not read). -/
def exAgreeV : Unit ⊕ Unit → Fin 2 → Fin 2 → ℝ := Sum.elim (fun _ => exOld) (fun _ _ s => if s = 0 then 0 else 1)

/-- The joint eligibility of the example: the newcomer has route `0` only. -/
def exAgreeElig (ch : Unit ⊕ Unit → Fin 2) (_s : Fin 2) : Prop := ch (Sum.inr ()) = 0

/-- **Proposition 13.16(5), the example where the least over all rules is the admission charge.** One obligation
committed to the route charging `(1, 0)` in two outages, where the route charging `(0, 2)` was open to it, and a
newcomer whose only route charges `(0, 1)`, with no fixed charges: the least worst charge with the commitment kept and
the least over all rules are both `1`. -/
theorem committed_route_free_optimal :
    IsLeast {w | ∃ rN : Unit → Unit → Fin 2, (∀ s, exAgreeElig
        (fun i => Sum.elim (fun _ _ => (0 : Fin 2)) rN i ((fun _ (_ : Fin 2) => ()) i s)) s) ∧
        w = jointWorst (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exAgreeV
          (Sum.elim (fun _ _ => (0 : Fin 2)) rN)} 1 ∧
    IsLeast {w | ∃ rules : Unit ⊕ Unit → Unit → Fin 2, (∀ s, exAgreeElig
        (fun i => rules i ((fun _ (_ : Fin 2) => ()) i s)) s) ∧
        w = jointWorst (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exAgreeV rules} 1 := by
  sorry

/-- **Proposition 13.16(5), the charge includes the new obligation's own fixed charge.** On a reserve that holds nothing
(no obligations: the least worst charge is `0`), a single new obligation with fixed charge `c = 1`, no variable
charge and one route has least worst charge `1`: it is charged `1 + 0 − 0 = 1`. -/
theorem admit_charge_includes_c :
    jointWorst (σ := Unit) (β := Unit) (ρ := Unit) (fun _ : Empty => (0 : ℝ)) (fun _ _ => ()) (fun _ _ _ => 0)
        (fun _ _ => ()) = 0 ∧
    IsLeast {w | ∃ rN : Unit → Unit → Unit, (∀ s : Unit, (fun (_ : Empty ⊕ Unit → Unit) (_ : Unit) => True)
        (fun i => Sum.elim (fun (e : Empty) _ => e.elim) rN i ((fun _ _ => ()) i s)) s) ∧
        w = jointWorst (fun _ : Empty ⊕ Unit => (1 : ℝ)) (fun _ (_ : Unit) => ()) (fun _ _ _ => (0 : ℝ))
          (Sum.elim (fun (e : Empty) _ => e.elim) rN)} 1 := by
  sorry

end Admission

/-! ## B. Section 8: positive work in every round at a constant floor -/

/-- **Positive work in every round from one allowance at a constant floor (Section 8).** For every allowance `L > 0`
there are a floor per unit of work `φ_t = 1` in every round and work `w_t > 0` in every round (`w_t = L/2^(t+1)`) whose
charges `Σ_t φ_t w_t` stay within `L` through every round, although the floors do not fall summably: work that stays
positive but shrinks does not need a summable floor; a fixed positive amount of work does. -/
theorem positive_work_constant_floor (L : ℝ) (hL : 0 < L) :
    ∃ φ w : ℕ → ℝ, (∀ t, φ t = 1) ∧ (∀ t, 0 < w t) ∧ (∀ T, ∑ t ∈ Finset.range T, φ t * w t ≤ L) ∧
      ¬ Summable φ := by
  sorry

/-! ## C. Proposition 8.3(a) holds on the clean record -/

section OffRecord

open Veil.Guarantee3

/-- The fixed record of Section 8's example: six events, then seven clean draws (and clean after). -/
def recSixSeven : ℕ → Bool := fun i => decide (i < 6)

open Classical in
/-- **The sequence of Section 8's example.** `1` until the first `13` draws are the fixed record `recSixSeven`, and
`0` from then on. -/
def offRecordSeq : ℕ → (ℕ → Bool) → ℝ :=
  fun n r => if 13 ≤ n ∧ ∀ i < 13, r i = recSixSeven i then 0 else 1

/-- (helper) The fixed record has six events among its first `13` draws. -/
theorem recSixSeven_count : evCount recSixSeven 13 = 6 := by
  sorry

/-- (helper) Weighted AM-GM for two terms with natural exponents `6` and `7`: `p^6 (1 − p)^7` is largest at
`p = 6/13`. -/
theorem six_seven_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 6 * (1 - p) ^ 7 ≤ (6 / 13 : ℝ) ^ 6 * (7 / 13) ^ 7 := by
  sorry

/-- **The fixed record is rare at every rate (Section 8).** Its chance at any rate `p ∈ [0, 1]`, `p^6 (1 − p)^7`, is at
most `(6/13)^6 (7/13)^7`, which is below `1/6000`. -/
theorem off_record_chance (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 6 * (1 - p) ^ 7 ≤ (6 / 13 : ℝ) ^ 6 * (7 / 13) ^ 7 ∧ (6 / 13 : ℝ) ^ 6 * (7 / 13) ^ 7 < 1 / 6000 := by
  sorry

/-- **The sequence of the example reads the record through its first `n` draws.** -/
theorem offRecord_adapted : Adapted offRecordSeq := by
  sorry

/-- **Proposition 8.3(a) holds on the clean record: the example is valid (Section 8).** The sequence that reports `1`
until the first `13` draws are six events followed by seven clean draws, and `0` from then on, is valid for every `n`
at once at `δ = 1/6000`, and reports `0` on that record. -/
theorem offRecord_valid : AnytimeValid (1 / 6000) offRecordSeq ∧ offRecordSeq 13 recSixSeven = 0 := by
  sorry

/-- **Proposition 8.3(a), on the clean record (Section 8).** For `0 < δ < 1` and `n ≥ 1`, every adapted sequence
valid for every `n` at once at level `δ` reports at least `1 − δ^(1/n)` after `n` clean draws. -/
theorem clean_value_ge (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hV : AnytimeValid δ U) {n : ℕ} (hn : 0 < n) : 1 - δ ^ ((n : ℝ)⁻¹) ≤ U n (fun _ => false) := by
  sorry

/-- **The worked clean-record value (Section 8).** At `δ = 1/6000`, `1 − δ^(1/13)` lies between `0.4878` and
`0.4879`; so every valid sequence reports more than `0.4878` after `13` clean draws. -/
theorem worked_clean_value :
    (4878 / 10000 : ℝ) < 1 - (1 / 6000 : ℝ) ^ ((13 : ℝ)⁻¹) ∧ 1 - (1 / 6000 : ℝ) ^ ((13 : ℝ)⁻¹) < 4879 / 10000 := by
  sorry

end OffRecord

/-! ## D. Proposition 10.7(c) and the box of inputs -/

section Box

/-- (helper) The worst-case total hazard of one party with unit demand, `m = 1`, `γ = 1` and no own hazard: `ι̅ e +
λ (1 − e)`. -/
theorem one_party_hazard (ib lam : ℝ) (e : Fin 1 → ℝ) :
    riskHazard 1 1 ib (fun _ => lam) (fun _ => 0) (fun _ => 0) (fun _ => 1) e = ib * e 0 + lam * (1 - e 0) := by
  sorry

/-- **The box of inputs at no price (Section 10, "The box is a choice").** One party, unit demand, `m = 1`, `γ = 1`
and no own hazard. With the escape chance and the outside share `(1/2, 1/5)` or `(3/5, 1/10)`, and at their corner
`(3/5, 1/5)`, refusing (`e = 0`) is the unique least plan, in each world, at the corner and in the worst case over the
two worlds; the least worst case over the two is `1/5`, as is the corner's least: the box costs nothing here although a
high value of one input comes with a low value of the other. -/
theorem box_price_zero :
    (∀ e : Fin 1 → ℝ, 0 ≤ e 0 → e 0 ≤ 1 → 0 < e 0 →
      riskHazard 1 1 (1 / 2) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 0) <
          riskHazard 1 1 (1 / 2) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) e ∧
      riskHazard 1 1 (3 / 5) (fun _ => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 0) <
          riskHazard 1 1 (3 / 5) (fun _ => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) e ∧
      riskHazard 1 1 (3 / 5) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 0) <
          riskHazard 1 1 (3 / 5) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) e ∧
      max (riskHazard 1 1 (1 / 2) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 0))
          (riskHazard 1 1 (3 / 5) (fun _ => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 0)) <
        max (riskHazard 1 1 (1 / 2) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) e)
          (riskHazard 1 1 (3 / 5) (fun _ => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) e)) ∧
    max (riskHazard 1 1 (1 / 2) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 0))
        (riskHazard 1 1 (3 / 5) (fun _ => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 0)) = 1 / 5 ∧
    riskHazard 1 1 (3 / 5) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 0) = 1 / 5 := by
  sorry

/-- **An equality of the own terms alone is not a tie (Proposition 10.7(c)).** One party, unit demand, `m = 1`,
`γ = 1`, `ι̅ = 1/5`, `λ = 1/10` and no own hazard (`u = u° = 0`, so `u = λ u°`): serving gives the worst-case total
hazard `1/5` and refusing `1/10`. -/
theorem own_tie_not_tie :
    (0 : ℝ) = 1 / 10 * 0 ∧
    riskHazard 1 1 (1 / 5) (fun _ => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 1) = 1 / 5 ∧
    riskHazard 1 1 (1 / 5) (fun _ => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 0) = 1 / 10 := by
  sorry

end Box

/-! ## E. Proposition 14.6 at equality -/

/-- **Proposition 14.6 at equality: a tie.** For `r < 1`, `g, y ≥ 0` and `y < L`, at the share of plants
`p = (g + y)/((g + y) + (1 − r)(L − y))` the wrong decision on a case the judge does not recognize as planted is worth
`(1 − ϖ) g − ϖ L = −y`, what the correct decision is worth (`ϖ` the posterior that the case is planted). -/
theorem plants_tie (r g y L : ℝ) (hr1 : r < 1) (hg : 0 ≤ g) (hy : 0 ≤ y) (hyL : y < L) :
    (1 - plantPosterior ((g + y) / ((g + y) + (1 - r) * (L - y))) r) * g -
      plantPosterior ((g + y) / ((g + y) + (1 - r) * (L - y))) r * L = -y := by
  sorry

/-- **The worked tie (Proposition 14.6).** At `p = 1/101`, `r = 0`, `g = 1`, `L = 100` and `y = 0`, the share of plants
is the threshold and both decisions are worth `0`. -/
theorem worked_plants_tie :
    ((1 : ℝ) + 0) / ((1 + 0) + (1 - 0) * (100 - 0)) = 1 / 101 ∧
    (1 - plantPosterior (1 / 101) 0) * 1 - plantPosterior (1 / 101) 0 * 100 = 0 := by
  sorry

/-! ## F. Proposition 10.17(2): a spend at least the level -/

section Spend

open Veil.Guarantee3

/-- **Proposition 10.17(2), no count of clean draws recovers when the record spends the level.** Let `U` be adapted and
valid for every `n` at once at level `δ`, `0 < x < 1`, and let a record `h` of `m` draws, with `k` events, spend at
least the level: `δ ≤ x^k (1 − x)^(m − k)`. Then for every `N`, `f_N(x) = (1 − x)^N + x^k (1 − x)^(m − k) ≥ δ`, and,
when the record's first event comes before draw `N + 1`, `U` does not lie below `x` both after `N` clean draws and
after that record. -/
theorem recovery_never_of_spend_ge (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hV : AnytimeValid δ U) (m : ℕ) (h : ℕ → Bool)
    (hspend : δ ≤ x ^ evCount h m * (1 - x) ^ (m - evCount h m)) (N : ℕ) :
    δ ≤ (1 - x) ^ N + x ^ evCount h m * (1 - x) ^ (m - evCount h m) ∧
      ((∃ i < N, i < m ∧ h i = true) → ¬ (U N (fun _ => false) < x ∧ U m h < x)) := by
  sorry

/-- **The worked spend (Proposition 10.17(2)).** At `x = 1/2` and `δ = 1/10`, after an event and a clean draw, the
spend is `1/4 ≥ 1/10`, and no sequence valid for every `n` at once lies below `1/2` both after `N ≥ 1` clean draws and
after that record. -/
theorem worked_spend_never (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (hV : AnytimeValid (1 / 10) U) (N : ℕ)
    (hN : 1 ≤ N) :
    (1 / 2 : ℝ) ^ evCount (fun i => decide (i = 0)) 2 * (1 - 1 / 2) ^ (2 - evCount (fun i => decide (i = 0)) 2) =
      1 / 4 ∧
      ¬ (U N (fun _ => false) < 1 / 2 ∧ U 2 (fun i => decide (i = 0)) < 1 / 2) := by
  sorry

end Spend

/-! ## G. Proposition 10.17(5b) at the boundary `h + q̄ = x` -/

section Boundary

open Veil.Final

/-- **Proposition 10.17(5b) at the boundary.** Let a plan grade at most `n` plants, `n` fixed in advance, and certify
a bound at or below `x < 1` validly (chance at most `δc` at every rate in `(x, 1]`). If the honest planning value `h`
and the adversary's share `q̄` have `h + q̄ = x`, the pass chance `b = min(1, h + q̄)` the adversary can
bring about is `x`, at which the plan certifies with chance at most `δc`: for any promised chance `β > δc`, the
promise fails. -/
theorem promise_fails_at_boundary (n : ℕ) (cert : (Fin n → Bool) → ℝ) (h qbar x δc β : ℝ) (hx : x < 1)
    (hhq : h + qbar = x) (hβ : δc < β) (hvalid : ∀ v, x < v → v ≤ 1 → planChance n cert v ≤ δc) :
    min 1 (h + qbar) = x ∧ planChance n cert (min 1 (h + qbar)) ≤ δc ∧ planChance n cert (min 1 (h + qbar)) < β := by
  sorry

/-- **The worked boundary (Proposition 10.17(5b)).** At `n = 50`, `x = 1/10` and `δc = 1/20`, the count rule renewing
on at most `1` pass is valid at every pass chance `v ∈ [1/10, 1]` and one more pass allowed is not; when every plant
passes with chance `b = h + q̄ = 1/20 + 1/20 = 1/10`, it renews with chance `P(Bin(50, 1/10) ≤ 1)`, which lies in
`[0.0337, 0.0338]`, at most `1/20`. -/
theorem worked_boundary :
    (∀ v : ℝ, 1 / 10 ≤ v → v ≤ 1 → binCdf 50 1 v ≤ 1 / 20) ∧ 1 / 20 < binCdf 50 2 (1 / 10) ∧
    Veil.Guarantee3.renewChance (fun _ => (1 / 20 : ℝ) + 1 / 20) 50 1 [] = binCdf 50 1 (1 / 10) ∧
    337 / 10 ^ 4 ≤ binCdf 50 1 (1 / 10) ∧ binCdf 50 1 (1 / 10) ≤ 338 / 10 ^ 4 := by
  sorry

end Boundary

end

end Veil.Review10
