/-
veil: W25, the propositions of the tenth review (Sections 8, 10, 13 and 14). PROOFS, 5 December 2026.
The statements are those of statements/Review10_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Part A: Proposition 13.16(5), the least over all rules equals the least with the commitments kept exactly when some
rule least over all keeps them, with the paper's example and the charge of a new obligation's own fixed charge
(`Veil.Panels4`'s joint rules). Part B: Section 8, positive work in every round from one allowance at a constant floor.
Part C: Proposition 8.3(a) holds on the clean record: a sequence valid for every `n` at once (`Veil.Guarantee3`'s
records and validity) can report `0` on another record of `13` draws, at `δ = 1/6000`, while on the clean record every
valid sequence reports at least `1 − δ^(1/13) > 0.4878`. Part D: the box of inputs at no price, and an equality of
the own terms alone that is no tie (Proposition 10.7(c); `Veil.riskHazard`). Part E: Proposition 14.6 at equality
(`Veil.plantPosterior`). Part F: Proposition 10.17(2), no count of clean draws recovers when the record alone spends
at least the level. Part G: Proposition 10.17(5b) at the boundary `h + q̄ = x` (`Veil.Final`'s plans with a plant
count fixed in advance), with the worked count rule at `n = 50`.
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
  funext i
  cases i with
  | inl i => exact h i
  | inr k => rfl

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
  classical
  set ElN := (univ : Finset (κ → β → ρ)).filter fun rN => ∀ s, eligJ (fun i => Sum.elim rO rN i (obs i s)) s
  set El := (univ : Finset (ι ⊕ κ → β → ρ)).filter fun rules => ∀ s, eligJ (fun i => rules i (obs i s)) s
  obtain ⟨r₁, hr₁⟩ := helig
  have hneN : ElN.Nonempty := ⟨r₁, Finset.mem_filter.mpr ⟨mem_univ _, hr₁⟩⟩
  have hne : El.Nonempty := ⟨Sum.elim rO r₁, Finset.mem_filter.mpr ⟨mem_univ _, hr₁⟩⟩
  obtain ⟨n₀, hn₀, hminN⟩ := ElN.exists_min_image (fun rN => jointWorst c obs v (Sum.elim rO rN)) hneN
  obtain ⟨f₀, hf₀, hmin⟩ := El.exists_min_image (fun rules => jointWorst c obs v rules) hne
  have hn₀e := (Finset.mem_filter.mp hn₀).2
  have hf₀e := (Finset.mem_filter.mp hf₀).2
  have hL0 : IsLeast {w | ∃ rN : κ → β → ρ, (∀ s, eligJ (fun i => Sum.elim rO rN i (obs i s)) s) ∧
      w = jointWorst c obs v (Sum.elim rO rN)} (jointWorst c obs v (Sum.elim rO n₀)) := by
    refine ⟨⟨n₀, hn₀e, rfl⟩, ?_⟩
    rintro w ⟨rN, hrN, rfl⟩
    exact hminN rN (Finset.mem_filter.mpr ⟨mem_univ _, hrN⟩)
  have hLs : IsLeast {w | ∃ rules : ι ⊕ κ → β → ρ, (∀ s, eligJ (fun i => rules i (obs i s)) s) ∧
      w = jointWorst c obs v rules} (jointWorst c obs v f₀) := by
    refine ⟨⟨f₀, hf₀e, rfl⟩, ?_⟩
    rintro w ⟨rules, hr, rfl⟩
    exact hmin rules (Finset.mem_filter.mpr ⟨mem_univ _, hr⟩)
  refine ⟨_, _, hL0, hLs, ⟨fun h => ⟨Sum.elim rO n₀, hn₀e, h, fun i => rfl⟩, ?_⟩⟩
  rintro ⟨rules, hr, hw, hkeep⟩
  have he := elim_of_inl rules rO hkeep
  apply le_antisymm
  · have : jointWorst c obs v rules ∈ {w | ∃ rN : κ → β → ρ, (∀ s, eligJ (fun i => Sum.elim rO rN i (obs i s)) s) ∧
        w = jointWorst c obs v (Sum.elim rO rN)} := by
      refine ⟨fun k => rules (Sum.inr k), ?_, ?_⟩
      · rw [← he]; exact hr
      · rw [← he]
    rw [← hw]
    exact hL0.2 this
  · exact hLs.2 ⟨Sum.elim rO n₀, hn₀e, rfl⟩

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
  have hlow : ∀ rules : Unit ⊕ Unit → Unit → Fin 2, rules (Sum.inr ()) () = 0 →
      1 ≤ jointWorst (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exAgreeV rules := by
    intro rules hr
    unfold jointWorst
    rw [Finset.sum_const_zero, zero_add]
    have hj : rules (Sum.inl ()) () = 0 ∨ rules (Sum.inl ()) () = 1 := by
      generalize rules (Sum.inl ()) () = j
      fin_cases j <;> simp
    rcases hj with hj | hj
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
      simp [Fintype.sum_sum_type, exAgreeV, exOld, hj, hr]
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2)))
      simp [Fintype.sum_sum_type, exAgreeV, exOld, hj, hr]
  have hval : jointWorst (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exAgreeV
      (Sum.elim (fun _ _ => (0 : Fin 2)) (fun _ _ => 0)) = 1 := by
    unfold jointWorst
    rw [Finset.sum_const_zero, zero_add]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun s _ => by fin_cases s <;> simp [Fintype.sum_sum_type, exAgreeV, exOld]
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
      simp [Fintype.sum_sum_type, exAgreeV, exOld]
  refine ⟨⟨⟨fun _ _ => 0, fun _ => rfl, hval.symm⟩, ?_⟩,
    ⟨⟨Sum.elim (fun _ _ => 0) (fun _ _ => 0), fun _ => rfl, hval.symm⟩, ?_⟩⟩
  · rintro w ⟨rN, hrN, rfl⟩
    exact hlow _ (hrN 0)
  · rintro w ⟨rules, hr, rfl⟩
    exact hlow _ (hr 0)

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
  have hv : ∀ rN : Unit → Unit → Unit, jointWorst (fun _ : Empty ⊕ Unit => (1 : ℝ)) (fun _ (_ : Unit) => ())
      (fun _ _ _ => (0 : ℝ)) (Sum.elim (fun (e : Empty) _ => e.elim) rN) = 1 := by
    intro rN
    simp [jointWorst]
  refine ⟨by simp [jointWorst], ⟨⟨fun _ _ => (), fun _ => trivial, (hv _).symm⟩, ?_⟩⟩
  rintro w ⟨rN, -, rfl⟩
  rw [hv]

end Admission

/-! ## B. Section 8: positive work in every round at a constant floor -/

/-- **Positive work in every round from one allowance at a constant floor (Section 8).** For every allowance `L > 0`
there are a floor per unit of work `φ_t = 1` in every round and work `w_t > 0` in every round (`w_t = L/2^(t+1)`) whose
charges `Σ_t φ_t w_t` stay within `L` through every round, although the floors do not fall summably: work that stays
positive but shrinks does not need a summable floor; a fixed positive amount of work does. -/
theorem positive_work_constant_floor (L : ℝ) (hL : 0 < L) :
    ∃ φ w : ℕ → ℝ, (∀ t, φ t = 1) ∧ (∀ t, 0 < w t) ∧ (∀ T, ∑ t ∈ Finset.range T, φ t * w t ≤ L) ∧
      ¬ Summable φ := by
  refine ⟨fun _ => 1, fun t => L / 2 ^ (t + 1), fun _ => rfl, fun t => by positivity, fun T => ?_, ?_⟩
  · have e : ∑ t ∈ Finset.range T, (fun _ => (1 : ℝ)) t * (L / 2 ^ (t + 1)) =
        L / 2 * ∑ t ∈ Finset.range T, (1 / 2 : ℝ) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [one_div_pow, pow_succ]
      field_simp
    rw [e]
    have := sum_geometric_two_le T
    nlinarith
  · intro hs
    have h1 := hs.tendsto_atTop_zero
    have h2 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h2 h1)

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
theorem recSixSeven_count : evCount recSixSeven 13 = 6 := by decide

/-- (helper) Weighted AM-GM for two terms with natural exponents `6` and `7`: `p^6 (1 − p)^7` is largest at
`p = 6/13`. -/
theorem six_seven_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 6 * (1 - p) ^ 7 ≤ (6 / 13 : ℝ) ^ 6 * (7 / 13) ^ 7 := by
  have ha : 0 ≤ 13 * p / 6 := by positivity
  have hb : 0 ≤ 13 * (1 - p) / 7 := div_nonneg (by linarith) (by norm_num)
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 6 / 13) (w₂ := 7 / 13) (by norm_num) (by norm_num) ha hb
    (by norm_num)
  have hr : 6 / 13 * (13 * p / 6) + 7 / 13 * (13 * (1 - p) / 7) = 1 := by ring
  rw [hr] at h
  have h0 : 0 ≤ (13 * p / 6) ^ (6 / 13 : ℝ) * (13 * (1 - p) / 7) ^ (7 / 13 : ℝ) := by positivity
  have h13 := pow_le_pow_left₀ h0 h 13
  rw [one_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((13 * (1 - p) / 7) ^ (7 / 13 : ℝ)),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb] at h13
  norm_num at h13
  have e3 : (13 * p / 6) ^ 6 * (13 * (1 - p) / 7) ^ 7 =
      (p ^ 6 * (1 - p) ^ 7) / ((6 / 13 : ℝ) ^ 6 * (7 / 13) ^ 7) := by
    field_simp
  rw [e3, div_le_one (by positivity)] at h13
  exact h13

/-- **The fixed record is rare at every rate (Section 8).** Its chance at any rate `p ∈ [0, 1]`, `p^6 (1 − p)^7`, is at
most `(6/13)^6 (7/13)^7`, which is below `1/6000`. -/
theorem off_record_chance (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 6 * (1 - p) ^ 7 ≤ (6 / 13 : ℝ) ^ 6 * (7 / 13) ^ 7 ∧ (6 / 13 : ℝ) ^ 6 * (7 / 13) ^ 7 < 1 / 6000 := by
  exact ⟨six_seven_le p hp0 hp1, by norm_num⟩

/-- **The sequence of the example reads the record through its first `n` draws.** -/
theorem offRecord_adapted : Adapted offRecordSeq := by
  intro n r r' hr
  simp only [offRecordSeq]
  by_cases hn : 13 ≤ n
  · have : (∀ i < 13, r i = recSixSeven i) ↔ (∀ i < 13, r' i = recSixSeven i) :=
      ⟨fun h i hi => (hr i (by omega)) ▸ h i hi, fun h i hi => (hr i (by omega)).symm ▸ h i hi⟩
    simp only [hn, true_and, this]
  · simp [hn]

/-- **Proposition 8.3(a) holds on the clean record: the example is valid (Section 8).** The sequence that reports `1`
until the first `13` draws are six events followed by seven clean draws, and `0` from then on, is valid for every `n`
at once at `δ = 1/6000`, and reports `0` on that record. -/
theorem offRecord_valid : AnytimeValid (1 / 6000) offRecordSeq ∧ offRecordSeq 13 recSixSeven = 0 := by
  refine ⟨fun H x hx0 hx1 => ?_, by simp [offRecordSeq]⟩
  classical
  by_cases hH : 13 ≤ H
  · have hiff : ∀ r : Fin H → Bool,
        (∃ n ≤ H, offRecordSeq n (ext r) < x) ↔ (∀ i < 13, ext r i = recSixSeven i) := by
      intro r
      constructor
      · rintro ⟨n, -, hlt⟩
        simp only [offRecordSeq] at hlt
        split_ifs at hlt with hc
        · exact hc.2
        · linarith
      · intro hc
        exact ⟨13, hH, by simp only [offRecordSeq, le_refl, true_and, if_pos hc]; exact hx0⟩
    rw [Finset.sum_congr rfl fun r _ => by rw [if_congr (hiff r) rfl rfl], cyl_record hH recSixSeven x,
      recSixSeven_count]
    have h1 := (off_record_chance x hx0.le hx1.le).1
    have h2 := (off_record_chance x hx0.le hx1.le).2
    have e : (13 - 6 : ℕ) = 7 := rfl
    rw [e]
    linarith
  · have hz : ∀ r : Fin H → Bool, ¬ ∃ n ≤ H, offRecordSeq n (ext r) < x := by
      rintro r ⟨n, hn, hlt⟩
      simp only [offRecordSeq] at hlt
      split_ifs at hlt with hc
      · omega
      · linarith
    rw [Finset.sum_congr rfl fun r _ => if_neg (hz r)]
    norm_num

/-- **Proposition 8.3(a), on the clean record (Section 8).** For `0 < δ < 1` and `n ≥ 1`, every adapted sequence
valid for every `n` at once at level `δ` reports at least `1 − δ^(1/n)` after `n` clean draws. -/
theorem clean_value_ge (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hV : AnytimeValid δ U) {n : ℕ} (hn : 0 < n) : 1 - δ ^ ((n : ℝ)⁻¹) ≤ U n (fun _ => false) := by
  classical
  by_contra hlt
  push Not at hlt
  set b := 1 - δ ^ ((n : ℝ)⁻¹)
  set v := U n (fun _ => false)
  have hy0 : 0 < δ ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos hδ0 _
  have hy1 : δ ^ ((n : ℝ)⁻¹) < 1 := Real.rpow_lt_one hδ0.le hδ1 (by positivity)
  set x := (max v 0 + b) / 2
  have hb0 : 0 < b := by simp only [b]; linarith
  have hxv : v < x := by simp only [x]; have := le_max_left v 0; linarith
  have hx0 : 0 < x := by simp only [x]; have := le_max_right v 0; linarith
  have hxb : x < b := by
    simp only [x]
    rcases le_total v 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hx1 : x < 1 := by simp only [b] at hxb; linarith
  have hpt : ∀ r : Fin n → Bool,
      (if ∀ i < n, ext r i = false then recProb x r else 0) ≤
        (if ∃ m ≤ n, U m (ext r) < x then recProb x r else 0) := by
    intro r
    by_cases hA : ∀ i < n, ext r i = false
    · have hc : ∃ m ≤ n, U m (ext r) < x := ⟨n, le_rfl, by rw [hU n (ext r) (fun _ => false) hA]; exact hxv⟩
      rw [if_pos hA, if_pos hc]
    · rw [if_neg hA]
      split_ifs
      · exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
      · exact le_rfl
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
  rw [cyl_clean le_rfl x] at hsum
  have hval := hV n x hx0 hx1
  have hlt2 : δ ^ ((n : ℝ)⁻¹) < 1 - x := by simp only [b] at hxb; linarith
  have := pow_lt_pow_left₀ hlt2 hy0.le (Nat.pos_iff_ne_zero.mp hn)
  rw [Real.rpow_inv_natCast_pow hδ0.le (Nat.pos_iff_ne_zero.mp hn)] at this
  linarith

/-- **The worked clean-record value (Section 8).** At `δ = 1/6000`, `1 − δ^(1/13)` lies between `0.4878` and
`0.4879`; so every valid sequence reports more than `0.4878` after `13` clean draws. -/
theorem worked_clean_value :
    (4878 / 10000 : ℝ) < 1 - (1 / 6000 : ℝ) ^ ((13 : ℝ)⁻¹) ∧ 1 - (1 / 6000 : ℝ) ^ ((13 : ℝ)⁻¹) < 4879 / 10000 := by
  have hδ : (0 : ℝ) ≤ 1 / 6000 := by norm_num
  have e : ((1 / 6000 : ℝ) ^ (((13 : ℕ) : ℝ)⁻¹)) ^ (13 : ℕ) = 1 / 6000 := Real.rpow_inv_natCast_pow hδ (by norm_num)
  have hy0 : 0 ≤ (1 / 6000 : ℝ) ^ (((13 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hδ _
  push_cast at e hy0
  constructor
  · by_contra h
    push Not at h
    have h1 : (5122 / 10000 : ℝ) ≤ (1 / 6000 : ℝ) ^ ((13 : ℝ)⁻¹) := by linarith
    have := pow_le_pow_left₀ (by norm_num) h1 13
    rw [e] at this
    norm_num at this
  · by_contra h
    push Not at h
    have h1 : (1 / 6000 : ℝ) ^ ((13 : ℝ)⁻¹) ≤ 5121 / 10000 := by linarith
    have := pow_le_pow_left₀ hy0 h1 13
    rw [e] at this
    norm_num at this

end OffRecord

/-! ## D. Proposition 10.7(c) and the box of inputs -/

section Box

/-- (helper) The worst-case total hazard of one party with unit demand, `m = 1`, `γ = 1` and no own hazard: `ι̅ e +
λ (1 − e)`. -/
theorem one_party_hazard (ib lam : ℝ) (e : Fin 1 → ℝ) :
    riskHazard 1 1 ib (fun _ => lam) (fun _ => 0) (fun _ => 0) (fun _ => 1) e = ib * e 0 + lam * (1 - e 0) := by
  unfold riskHazard
  have h := Veil.Frontier.e_topSum_all (fun p : Fin 1 => 1 * (ib * e p + lam * (1 - e p)))
  simp only [Fintype.card_fin] at h
  rw [h]
  simp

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
  simp only [one_party_hazard]
  refine ⟨fun e _ he1 hpos => ⟨by linarith, by linarith, by linarith, ?_⟩, by norm_num, by norm_num⟩
  norm_num
  left
  linarith

/-- **An equality of the own terms alone is not a tie (Proposition 10.7(c)).** One party, unit demand, `m = 1`,
`γ = 1`, `ι̅ = 1/5`, `λ = 1/10` and no own hazard (`u = u° = 0`, so `u = λ u°`): serving gives the worst-case total
hazard `1/5` and refusing `1/10`. -/
theorem own_tie_not_tie :
    (0 : ℝ) = 1 / 10 * 0 ∧
    riskHazard 1 1 (1 / 5) (fun _ => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 1) = 1 / 5 ∧
    riskHazard 1 1 (1 / 5) (fun _ => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ : Fin 1 => 0) = 1 / 10 := by
  simp only [one_party_hazard]
  norm_num

end Box

/-! ## E. Proposition 14.6 at equality -/

/-- **Proposition 14.6 at equality: a tie.** For `r < 1`, `g, y ≥ 0` and `y < L`, at the share of plants
`p = (g + y)/((g + y) + (1 − r)(L − y))` the wrong decision on a case the judge does not recognize as planted is worth
`(1 − ϖ) g − ϖ L = −y`, what the correct decision is worth (`ϖ` the posterior that the case is planted). -/
theorem plants_tie (r g y L : ℝ) (hr1 : r < 1) (hg : 0 ≤ g) (hy : 0 ≤ y) (hyL : y < L) :
    (1 - plantPosterior ((g + y) / ((g + y) + (1 - r) * (L - y))) r) * g -
      plantPosterior ((g + y) / ((g + y) + (1 - r) * (L - y))) r * L = -y := by
  have hK : 0 < (g + y) + (1 - r) * (L - y) := by
    have := mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hyL)
    linarith
  have hK0 := hK.ne'
  have hgL : 0 < g + L := by linarith
  have hgL0 := hgL.ne'
  have hr0' : (1 - r) ≠ 0 := (sub_pos.mpr hr1).ne'
  have hD : (g + y) / ((g + y) + (1 - r) * (L - y)) * (1 - r) + (1 - (g + y) / ((g + y) + (1 - r) * (L - y))) =
      (1 - r) * (g + L) / ((g + y) + (1 - r) * (L - y)) := by
    field_simp
    ring
  have hϖ : plantPosterior ((g + y) / ((g + y) + (1 - r) * (L - y))) r = (g + y) / (g + L) := by
    unfold plantPosterior
    rw [hD]
    field_simp
  rw [hϖ]
  field_simp
  ring

/-- **The worked tie (Proposition 14.6).** At `p = 1/101`, `r = 0`, `g = 1`, `L = 100` and `y = 0`, the share of plants
is the threshold and both decisions are worth `0`. -/
theorem worked_plants_tie :
    ((1 : ℝ) + 0) / ((1 + 0) + (1 - 0) * (100 - 0)) = 1 / 101 ∧
    (1 - plantPosterior (1 / 101) 0) * 1 - plantPosterior (1 / 101) 0 * 100 = 0 := by
  refine ⟨by norm_num, ?_⟩
  unfold plantPosterior
  norm_num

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
  have hpos : 0 < (1 - x) ^ N := pow_pos (by linarith) N
  refine ⟨by linarith, fun hfirst ⟨hc, hr⟩ => ?_⟩
  have := (recovery_price U hU δ x hx0 hx1 hV N m h hc hr hfirst).2
  linarith

/-- **The worked spend (Proposition 10.17(2)).** At `x = 1/2` and `δ = 1/10`, after an event and a clean draw, the
spend is `1/4 ≥ 1/10`, and no sequence valid for every `n` at once lies below `1/2` both after `N ≥ 1` clean draws and
after that record. -/
theorem worked_spend_never (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (hV : AnytimeValid (1 / 10) U) (N : ℕ)
    (hN : 1 ≤ N) :
    (1 / 2 : ℝ) ^ evCount (fun i => decide (i = 0)) 2 * (1 - 1 / 2) ^ (2 - evCount (fun i => decide (i = 0)) 2) =
      1 / 4 ∧
      ¬ (U N (fun _ => false) < 1 / 2 ∧ U 2 (fun i => decide (i = 0)) < 1 / 2) := by
  have hk : evCount (fun i => decide (i = 0)) 2 = 1 := by decide
  refine ⟨by rw [hk]; norm_num, ?_⟩
  exact (recovery_never_of_spend_ge U hU (1 / 10) (1 / 2) (by norm_num) (by norm_num) hV 2 _
    (by rw [hk]; norm_num) N).2 ⟨0, by omega, by norm_num, rfl⟩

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
  have hb : min 1 (h + qbar) = x := by rw [hhq]; exact min_eq_right hx.le
  have h1 := (bounded_plan_not_uniform n cert x δc β hx hβ hvalid).1
  rw [hb]
  exact ⟨rfl, h1, lt_of_le_of_lt h1 hβ⟩

/-- **The worked boundary (Proposition 10.17(5b)).** At `n = 50`, `x = 1/10` and `δc = 1/20`, the count rule renewing
on at most `1` pass is valid at every pass chance `v ∈ [1/10, 1]` and one more pass allowed is not; when every plant
passes with chance `b = h + q̄ = 1/20 + 1/20 = 1/10`, it renews with chance `P(Bin(50, 1/10) ≤ 1)`, which lies in
`[0.0337, 0.0338]`, at most `1/20`. -/
theorem worked_boundary :
    (∀ v : ℝ, 1 / 10 ≤ v → v ≤ 1 → binCdf 50 1 v ≤ 1 / 20) ∧ 1 / 20 < binCdf 50 2 (1 / 10) ∧
    Veil.Guarantee3.renewChance (fun _ => (1 / 20 : ℝ) + 1 / 20) 50 1 [] = binCdf 50 1 (1 / 10) ∧
    337 / 10 ^ 4 ≤ binCdf 50 1 (1 / 10) ∧ binCdf 50 1 (1 / 10) ≤ 338 / 10 ^ 4 := by
  have h1 : binCdf 50 1 (1 / 10) ≤ 1 / 20 :=
    binCdf_le_of_nat 50 1 1 9 1 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have e : ∀ n k v, binCdf n k v =
      ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j) := fun n k v => by
    unfold binCdf; rfl
  refine ⟨fun v hv hv1 => ?_, ?_, ?_, ?_, ?_⟩
  · rw [e] at h1 ⊢
    exact le_trans (binom_cdf_antitoneOn 50 1 ⟨by norm_num, by norm_num⟩ ⟨by linarith, hv1⟩ hv) h1
  · exact binCdf_gt_of_nat 50 2 1 9 1 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · have := (Veil.Guarantee3.renew_ge_binom (fun _ => 1 / 20) (fun _ => 1 / 20) (1 / 20) (1 / 20)
      (fun _ => ⟨by norm_num, le_rfl⟩) (fun _ => ⟨by norm_num, le_rfl⟩) (by norm_num) 50 1).2
    rw [this]
    norm_num
  · exact binCdf_ge_of_nat 50 1 1 9 337 (10 ^ 4) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 50 1 1 9 338 (10 ^ 4) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

end Boundary

end

end Veil.Review10
