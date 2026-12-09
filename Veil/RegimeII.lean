/-
veil: release 47, the recommended regime in Lean (Section 10). PROOFS, 9 December 2026.
The statements are those of statements/RegimeII_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Claims of Section 10 of the paper, the recommended regime, that no earlier release states, in the round's model of
`Veil.Round` and `Veil.Program` (`Veil.hazard`, `Veil.riskHazard`, `Veil.topSum`). Step 1 of the round: after a breached
outside share the least plans within the allotment form a segment, all at `1/50`, and the round's order picks
`(10/11, 10/11)` from it (`breach_least_segment`). Step 5: under reservations one common level need not be
leximin-optimal (`reservations_level_not_leximin`). Proposition 10.5, item 1, when `θ_R` is below the second term:
the removal-backed parties are held at `θ_R` and the unique leximin allocation serves the other positions at a common
level above it (`removal_round_held`). The worked numbers: `θ_R = 37.5` for five removals
(`worked_removal_five_removals`); `2,986` resolved refusals when the cohort pools all parties (`worked_pooled_count`);
plants held fixed over an unbounded use leave the level at `1` (`fixed_plants_level`); the price of fixing the plan,
`0.06` against `0.02` (`worked_price_of_fixing`); either first-round choice misses the least over two rounds by at
least `0.009` in one of two worlds (`two_worlds_gap`); and recovery by draw `2,000` needs no more than `7,050` clean
draws (`worked_recovery_by_two_thousand`). Results that released theorems already state are not repeated.
-/
import Veil.Rule
import Veil.Frontier
import Veil.Review7

open scoped BigOperators

namespace Veil.RegimeII

open Veil

/-! ## Step 1 of the round: a breached outside share (Section 10, "The round", step 1) -/

/-- (helper) The worst case of step 1's example after the breach, in closed form: `m = 1`, `γ = ῑ = 1/10`, records
`0` and `1/1000`, outside hazards `0` and `1/100`, unit demands, shares `1/2` and `1` (the breached one at `1`):
`H_λ(e) = max(1/20 − e₀/25, 1/10 − 9e₁/100) + 1/100 − 9e₁/1000`. -/
theorem breach_H (e : Fin 2 → ℝ) :
    riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) e =
      max (1 / 20 - e 0 / 25) (1 / 10 - 9 * e 1 / 100) + (1 / 100 - 9 * e 1 / 1000) := by
  rw [Rule.riskHazard_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  · congr 1 <;> ring
  · ring

/-- (helper) The inside charge of step 1's example: `(1/100)·max(e₀, e₁) + e₁/1000`. -/
theorem breach_charge (e : Fin 2 → ℝ) :
    (1 / 10 : ℝ) * (1 / 10) * topSum 1 e + ∑ p, ![0, 1 / 1000] p * e p =
      1 / 100 * max (e 0) (e 1) + e 1 / 1000 := by
  rw [Rule.topSum_one_fin2, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **After a breached outside share, the least plans form a segment (Section 10, "The round", step 1;
`examples/guarantee_routes.py`, part 6).** In the worked case of step 1 (`m = 1`, `γ = ῑ = 1/10`, records `0` and
`1/1000`, outside hazards `0` and `1/100`, unit demands, the second share taken at `1` after its bound fails), among the
plans `0 ≤ e ≤ 1` whose inside charge is within the allotment `1/100` already fixed: (a) every one has `H_λ ≥ 1/50`;
(b) `H_λ = 1/50` exactly on the segment `e₁ = 10/11`, `35/44 ≤ e₀ ≤ 10/11`, every point of which is within the
allotment; so the least plans are not unique; (c) among them `(10/11, 10/11)` alone has the largest floor, `10/11`,
so the round's order (the largest floor first) serves both parties at `10/11`. -/
theorem breach_least_segment :
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      (1 / 10 : ℝ) * (1 / 10) * topSum 1 e + ∑ p, ![0, 1 / 1000] p * e p ≤ 1 / 100 →
      1 / 50 ≤ riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) e) ∧
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      (1 / 10 : ℝ) * (1 / 10) * topSum 1 e + ∑ p, ![0, 1 / 1000] p * e p ≤ 1 / 100 →
      (riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) e = 1 / 50 ↔
        e 1 = 10 / 11 ∧ 35 / 44 ≤ e 0 ∧ e 0 ≤ 10 / 11)) ∧
    (∀ x : ℝ, 35 / 44 ≤ x → x ≤ 10 / 11 →
      (1 / 10 : ℝ) * (1 / 10) * topSum 1 ![x, 10 / 11] + ∑ p, ![0, 1 / 1000] p * ![x, 10 / 11] p ≤ 1 / 100 ∧
      riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) ![x, 10 / 11] = 1 / 50) ∧
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      (1 / 10 : ℝ) * (1 / 10) * topSum 1 e + ∑ p, ![0, 1 / 1000] p * e p ≤ 1 / 100 →
      riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) e = 1 / 50 →
      min (e 0) (e 1) ≤ 10 / 11 ∧ (min (e 0) (e 1) = 10 / 11 → e = fun _ => 10 / 11)) := by
  have hlow : ∀ e : Fin 2 → ℝ, (1 / 10 : ℝ) * (1 / 10) * topSum 1 e + ∑ p, ![0, 1 / 1000] p * e p ≤ 1 / 100 →
      e 1 ≤ 10 / 11 ∧ e 0 / 100 + e 1 / 1000 ≤ 1 / 100 := by
    intro e hc
    rw [breach_charge] at hc
    have h1 := le_max_right (e 0) (e 1)
    have h0 := le_max_left (e 0) (e 1)
    constructor <;> nlinarith
  refine ⟨fun e _ hc => ?_, fun e _ hc => ?_, fun x hx0 hx1 => ?_, fun e _ hc hH => ?_⟩
  · obtain ⟨h1, -⟩ := hlow e hc
    rw [breach_H]
    have := le_max_right (1 / 20 - e 0 / 25) (1 / 10 - 9 * e 1 / 100)
    linarith
  · obtain ⟨h1, h2⟩ := hlow e hc
    rw [breach_H]
    constructor
    · intro hH
      have hm1 := le_max_right (1 / 20 - e 0 / 25) (1 / 10 - 9 * e 1 / 100)
      have hm0 := le_max_left (1 / 20 - e 0 / 25) (1 / 10 - 9 * e 1 / 100)
      have he1 : e 1 = 10 / 11 := by linarith
      refine ⟨he1, ?_, ?_⟩
      · rw [he1] at hm0 hH; linarith
      · rw [he1] at h2; linarith
    · rintro ⟨he1, he0, he0'⟩
      rw [he1, max_eq_right (show (1 : ℝ) / 20 - e 0 / 25 ≤ 1 / 10 - 9 * (10 / 11) / 100 by linarith)]
      norm_num
  · have h0 : (![x, 10 / 11] : Fin 2 → ℝ) 0 = x := rfl
    have h1 : (![x, 10 / 11] : Fin 2 → ℝ) 1 = 10 / 11 := rfl
    refine ⟨?_, ?_⟩
    · rw [breach_charge, h0, h1, max_eq_right hx1]
      norm_num
    · rw [breach_H, h0, h1, max_eq_right (show (1 : ℝ) / 20 - x / 25 ≤ 1 / 10 - 9 * (10 / 11) / 100 by linarith)]
      norm_num
  · obtain ⟨h1, h2⟩ := hlow e hc
    rw [breach_H] at hH
    have hm1 := le_max_right (1 / 20 - e 0 / 25) (1 / 10 - 9 * e 1 / 100)
    have he1 : e 1 = 10 / 11 := by linarith
    have hmin := min_le_right (e 0) (e 1)
    refine ⟨by linarith, fun hmeq => ?_⟩
    have hm0 := min_le_left (e 0) (e 1)
    have he0 : e 0 = 10 / 11 := by
      rw [he1] at h2
      linarith
    funext p
    fin_cases p <;> simp [he0, he1]

/-! ## Step 5 of the round: reservations (Section 10, "The round", step 5) -/

/-- (helper) `Top_1` over three parties is the largest entry. -/
theorem topSum_one_fin3 (v : Fin 3 → ℝ) : topSum 1 v = max (v 0) (max (v 1) (v 2)) := by
  apply le_antisymm
  · have := topSum_le_of_cap 1 v (max (v 0) (max (v 1) (v 2))) (by simp)
      (fun p => by
        fin_cases p
        exacts [le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)])
    simpa using this
  · have h0 := le_topSum 1 v {0} (by simp)
    have h1 := le_topSum 1 v {1} (by simp)
    have h2 := le_topSum 1 v {2} (by simp)
    simp only [Finset.sum_singleton] at h0 h1 h2
    exact max_le h0 (max_le h1 h2)

/-- (helper) The certified hazard of the reservation example: `m = 1`, `c = 1`, own hazards `(0, 0, 1)`:
`C(f) = Top_1(f) + f₂`. -/
theorem reservation_hazard (f : Fin 3 → ℝ) : hazard 1 1 ![0, 0, 1] f = topSum 1 f + f 2 := by
  unfold hazard
  rw [Fin.sum_univ_three]
  simp

/-- **Under reservations one common level need not be leximin-optimal (Section 10, "The round", step 5;
`examples/reservations.py`).** With `m = 1`, `c = 1`, own hazards `u = (0, 0, 1)`, unit demands, committed exposure
`e'' = (1, 0, 0)` and allotment `a_t = 1/2`, the joint constraint is `C(e'' + e') ≤ a_t + C(e'') = 3/2`. Every common
level `ℓ ≤ 1` whose totals `max(e''_p, ℓ)` are within it has `ℓ ≤ 1/2`, and `ℓ = 1/2` is within it, with totals
`(1, 1/2, 1/2)`; the totals `(1, 1, 1/2)` cost the same `3/2`, serve the second party fully, and are leximin-better:
sorted from the least up, the common level's totals are lexicographically below them. -/
theorem reservations_level_not_leximin :
    hazard 1 1 ![0, 0, 1] ![1, 0, 0] = 1 ∧
    (∀ ℓ : ℝ, ℓ ≤ 1 → hazard 1 1 ![0, 0, 1] (fun p => max (![1, 0, 0] p) ℓ) ≤ 1 / 2 + 1 → ℓ ≤ 1 / 2) ∧
    hazard 1 1 ![0, 0, 1] (fun p => max (![1, 0, 0] p) (1 / 2)) = 3 / 2 ∧
    hazard 1 1 ![0, 0, 1] ![1, 1, 1 / 2] = 3 / 2 ∧
    List.Lex (· < ·) (Program.sortedValues (fun p => max ((![1, 0, 0] : Fin 3 → ℝ) p) (1 / 2)))
      (Program.sortedValues (![1, 1, 1 / 2] : Fin 3 → ℝ)) := by
  refine ⟨?_, fun ℓ hℓ h => ?_, ?_, ?_, ?_⟩
  · rw [reservation_hazard, topSum_one_fin3]
    norm_num [max_def]
  · set f : Fin 3 → ℝ := fun p => max ((![1, 0, 0] : Fin 3 → ℝ) p) ℓ with hf
    rw [reservation_hazard] at h
    have h0 := le_topSum 1 f {0} (by simp)
    rw [Finset.sum_singleton] at h0
    have e0 : f 0 = max 1 ℓ := rfl
    have e2 : f 2 = max 0 ℓ := rfl
    rw [e0] at h0
    rw [e2] at h
    have := le_max_left (1 : ℝ) ℓ
    have := le_max_right (0 : ℝ) ℓ
    linarith
  · rw [reservation_hazard, topSum_one_fin3]
    norm_num [max_def]
  · rw [reservation_hazard, topSum_one_fin3]
    norm_num [max_def]
  · unfold Program.sortedValues
    apply Program.lex_on _ _ _ Finset.univ rfl
    · refine ⟨1, Finset.mem_univ _, ?_⟩
      show max (0 : ℝ) (1 / 2) < 1
      norm_num
    · intro p _ hp
      exfalso
      fin_cases p
      · have : (1 : ℝ) < max 1 (1 / 2) := hp
        norm_num at this
      · have : (1 : ℝ) < max 0 (1 / 2) := hp
        norm_num at this
      · have : (1 / 2 : ℝ) < max 0 (1 / 2) := hp
        norm_num at this

/-! ## Proposition 10.5, item 1: the removal-backed parties held at `θ_R` -/

section Removal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The certified hazard of a round with removal (Proposition 10.5), over the positions present: the parties
`Sum.inl p` and `N` newcomers `Sum.inr j`. The parties of `Fs` (past their trial caps, and the unit of unlinked names)
are charged every round through `c·Top_{min(m, |Fs|)}` of their exposures; every party adds its own hazard `u p` per
unit; each unit of the room costs `c + u₀`. The parties outside `Fs` (the removal-backed class) are charged once,
outside the round. With every newcomer at `x` it is the round's hazard of `Veil.Program.removal_round_level`. -/
noncomputable def removalHazard {N : ℕ} (m : ℕ) (c u₀ : ℝ) (u : ι → ℝ) (Fs : Finset ι) (y : ι ⊕ Fin N → ℝ) : ℝ :=
  c * topSum (min m Fs.card) (fun p => if p ∈ Fs then y (Sum.inl p) else 0) + ∑ p, u p * y (Sum.inl p) +
    (c + u₀) * ∑ j, y (Sum.inr j)

/-- The level of the positions charged every round when the removal-backed parties are held at `θR`: what the
allotment `a` leaves after their own hazards `θR·Σ_{p ∉ Fs} u p`, over the per-round charge of one unit of a common
level, `c·min(m, |Fs|) + Σ_{p ∈ Fs} u p + N·(c + u₀)`. -/
noncomputable def heldLevel (m N : ℕ) (c u₀ a θR : ℝ) (u : ι → ℝ) (Fs : Finset ι) : ℝ :=
  (a - θR * ∑ p ∈ Finset.univ \ Fs, u p) / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p ∈ Fs, u p + N * (c + u₀))

/-- The allocation of Proposition 10.5, item 1, when `θR` is below the second term: the removal-backed parties (those
outside `Fs`) at `θR`, every other party and every newcomer at `heldLevel`. -/
noncomputable def heldAlloc (m N : ℕ) (c u₀ a θR : ℝ) (u : ι → ℝ) (Fs : Finset ι) : ι ⊕ Fin N → ℝ
  | Sum.inl p => if p ∈ Fs then heldLevel m N c u₀ a θR u Fs else θR
  | Sum.inr _ => heldLevel m N c u₀ a θR u Fs

/-- **The round with removal when `θ_R` is below the second term (Proposition 10.5, item 1).** Let `c > 0`, every
`u p > 0`, `u₀ ≥ 0` and `θR ≥ 0`, and let some position be charged every round (`Fs` nonempty, or `N > 0`
newcomers). If `θR` is below the second term `a/(c·min(m, |Fs|) + U + N·(c + u₀))`, then (a) the common level `ℓ'`
of the other positions, with the removal-backed parties (those outside `Fs`) held at `θR`, is above `θR`; (b) the
allocation with the removal-backed parties at `θR` and every other position at `ℓ'` uses the whole allotment; (c)
every other allocation within the allotment that keeps the removal-backed parties within `θR` is leximin-worse: its
levels, sorted from the least up, are lexicographically below. So the unique leximin allocation holds the
removal-backed parties at `θR` and serves the other positions above it. -/
theorem removal_round_held (m N : ℕ) (c u₀ a θR : ℝ) (u : ι → ℝ) (Fs : Finset ι) (hc : 0 < c)
    (hu : ∀ p, 0 < u p) (hu₀ : 0 ≤ u₀) (hθR : 0 ≤ θR) (hpos : Fs.Nonempty ∨ 0 < N)
    (hbelow : θR < a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀))) :
    θR < heldLevel m N c u₀ a θR u Fs ∧
      removalHazard m c u₀ u Fs (heldAlloc m N c u₀ a θR u Fs) = a ∧
      ∀ y : ι ⊕ Fin N → ℝ, (∀ p, p ∉ Fs → y (Sum.inl p) ≤ θR) → removalHazard m c u₀ u Fs y ≤ a →
        y ≠ heldAlloc m N c u₀ a θR u Fs →
        List.Lex (· < ·) (Program.sortedValues y) (Program.sortedValues (heldAlloc m N c u₀ a θR u Fs)) := by
  have hsplit : ∑ p, u p = ∑ p ∈ Finset.univ \ Fs, u p + ∑ p ∈ Fs, u p :=
    (Finset.sum_sdiff (Finset.subset_univ Fs)).symm
  obtain ⟨UB, hUB⟩ : ∃ x, x = ∑ p ∈ Finset.univ \ Fs, u p := ⟨_, rfl⟩
  obtain ⟨UF, hUF⟩ : ∃ x, x = ∑ p ∈ Fs, u p := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ x : ℕ, x = min m Fs.card := ⟨_, rfl⟩
  rw [← hUB, ← hUF] at hsplit
  rw [← hk, hsplit] at hbelow
  have hUF0 : 0 ≤ UF := by rw [hUF]; exact Finset.sum_nonneg fun p _ => (hu p).le
  have hUB0 : 0 ≤ UB := by rw [hUB]; exact Finset.sum_nonneg fun p _ => (hu p).le
  have hcu : 0 < c + u₀ := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hK' : 0 < c * (k : ℝ) + UF + N * (c + u₀) := by
    have h1 := mul_nonneg hc.le hk0
    rcases hpos with hF | hN
    · have : 0 < UF := by rw [hUF]; exact Finset.sum_pos (fun p _ => hu p) hF
      have := mul_nonneg hN0 hcu.le
      linarith
    · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have := mul_pos hN' hcu
      linarith
  have hK2 : 0 < c * (k : ℝ) + (UB + UF) + N * (c + u₀) := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ x, x = heldLevel m N c u₀ a θR u Fs := ⟨_, rfl⟩
  have hℓdef : ℓ = (a - θR * UB) / (c * (k : ℝ) + UF + N * (c + u₀)) := by
    rw [hℓ, heldLevel, ← hUB, ← hUF, ← hk]
  have hℓK : (c * (k : ℝ) + UF + N * (c + u₀)) * ℓ = a - θR * UB := by
    rw [hℓdef]
    exact mul_div_cancel₀ _ hK'.ne'
  have hθa : θR * (c * (k : ℝ) + (UB + UF) + N * (c + u₀)) < a := by
    rwa [lt_div_iff₀ hK2] at hbelow
  have hlt : θR < ℓ := by
    by_contra hge
    push Not at hge
    have := mul_le_mul_of_nonneg_left hge hK'.le
    nlinarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hA_inl : ∀ p, heldAlloc m N c u₀ a θR u Fs (Sum.inl p) = if p ∈ Fs then ℓ else θR := fun p => by
    rw [hℓ]; rfl
  have hA_inr : ∀ j, heldAlloc m N c u₀ a θR u Fs (Sum.inr j) = ℓ := fun j => by
    rw [hℓ]; rfl
  have hkn : k ≤ Fintype.card ι := by
    rw [hk]; exact (min_le_right _ _).trans (Finset.card_le_univ Fs)
  obtain ⟨A, hAFs, hAc⟩ := Finset.exists_subset_card_eq (s := Fs) (n := k) (by rw [hk]; exact min_le_right _ _)
  -- the deliberate term is at least `k·ℓ` whenever every party of `Fs` is served at least `ℓ`
  have hTopGe : ∀ y : ι ⊕ Fin N → ℝ, (∀ p ∈ Fs, ℓ ≤ y (Sum.inl p)) →
      (k : ℝ) * ℓ ≤ topSum k (fun p => if p ∈ Fs then y (Sum.inl p) else 0) := by
    intro y hy
    have h1 := le_topSum k (fun p => if p ∈ Fs then y (Sum.inl p) else 0) A hAc
    have h2 : ∑ p ∈ A, (if p ∈ Fs then y (Sum.inl p) else 0) = ∑ p ∈ A, y (Sum.inl p) :=
      Finset.sum_congr rfl fun p hp => ite_eq_left (hAFs hp)
    have h3 : ∑ p ∈ A, ℓ ≤ ∑ p ∈ A, y (Sum.inl p) := Finset.sum_le_sum fun p hp => hy p (hAFs hp)
    rw [Finset.sum_const, hAc, nsmul_eq_mul] at h3
    linarith
  -- the parties' own hazards under the held allocation
  have hown : ∑ p, u p * heldAlloc m N c u₀ a θR u Fs (Sum.inl p) = UB * θR + UF * ℓ := by
    rw [← Finset.sum_sdiff (Finset.subset_univ Fs)]
    have e1 : ∑ p ∈ Finset.univ \ Fs, u p * heldAlloc m N c u₀ a θR u Fs (Sum.inl p) =
        ∑ p ∈ Finset.univ \ Fs, u p * θR := Finset.sum_congr rfl fun p hp => by
      rw [hA_inl, ite_eq_right (Finset.mem_sdiff.mp hp).2]
    have e2 : ∑ p ∈ Fs, u p * heldAlloc m N c u₀ a θR u Fs (Sum.inl p) = ∑ p ∈ Fs, u p * ℓ :=
      Finset.sum_congr rfl fun p hp => by rw [hA_inl, ite_eq_left hp]
    rw [e1, e2, ← Finset.sum_mul, ← Finset.sum_mul, ← hUB, ← hUF]
  have hroom : ∑ j : Fin N, heldAlloc m N c u₀ a θR u Fs (Sum.inr j) = N * ℓ := by
    simp only [hA_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htop : topSum k (fun p => if p ∈ Fs then heldAlloc m N c u₀ a θR u Fs (Sum.inl p) else 0) = (k : ℝ) * ℓ := by
    apply le_antisymm
    · have := topSum_le_of_cap k (fun p => if p ∈ Fs then heldAlloc m N c u₀ a θR u Fs (Sum.inl p) else 0) ℓ hkn
        (fun p => by
          by_cases hp : p ∈ Fs
          · rw [ite_eq_left hp, hA_inl, ite_eq_left hp]
          · rw [ite_eq_right hp]; exact hℓ0)
      linarith
    · exact hTopGe _ fun p hp => by rw [hA_inl, ite_eq_left hp]
  have hH : removalHazard m c u₀ u Fs (heldAlloc m N c u₀ a θR u Fs) = a := by
    unfold removalHazard
    rw [← hk, htop, hown, hroom]
    linarith [hℓK]
  refine ⟨by rw [← hℓ]; exact hlt, hH, fun y hyB hy hne => ?_⟩
  unfold Program.sortedValues
  apply Program.lex_on _ _ _ Finset.univ rfl
  · by_contra hno
    push Not at hno
    apply hne
    have hge : ∀ q, heldAlloc m N c u₀ a θR u Fs q ≤ y q := fun q => hno q (Finset.mem_univ q)
    -- the budget leaves no room above the held allocation
    have hT := hTopGe y fun p hp => by have := hge (Sum.inl p); rwa [hA_inl, ite_eq_left hp] at this
    have hD1 : ∑ p, u p * y (Sum.inl p) =
        ∑ p, u p * heldAlloc m N c u₀ a θR u Fs (Sum.inl p) +
          ∑ p, u p * (y (Sum.inl p) - heldAlloc m N c u₀ a θR u Fs (Sum.inl p)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have hD2 : ∑ j, y (Sum.inr j) = ∑ j : Fin N, heldAlloc m N c u₀ a θR u Fs (Sum.inr j) +
        ∑ j, (y (Sum.inr j) - heldAlloc m N c u₀ a θR u Fs (Sum.inr j)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hP1 : ∀ p, 0 ≤ u p * (y (Sum.inl p) - heldAlloc m N c u₀ a θR u Fs (Sum.inl p)) := fun p =>
      mul_nonneg (hu p).le (sub_nonneg.mpr (hge _))
    have hP2 : ∀ j, 0 ≤ y (Sum.inr j) - heldAlloc m N c u₀ a θR u Fs (Sum.inr j) := fun j =>
      sub_nonneg.mpr (hge _)
    obtain ⟨S1, hS1⟩ : ∃ x, x = ∑ p, u p * (y (Sum.inl p) - heldAlloc m N c u₀ a θR u Fs (Sum.inl p)) :=
      ⟨_, rfl⟩
    obtain ⟨S2, hS2⟩ : ∃ x, x = ∑ j, (y (Sum.inr j) - heldAlloc m N c u₀ a θR u Fs (Sum.inr j)) := ⟨_, rfl⟩
    have hS10 : 0 ≤ S1 := by rw [hS1]; exact Finset.sum_nonneg fun p _ => hP1 p
    have hS20 : 0 ≤ S2 := by rw [hS2]; exact Finset.sum_nonneg fun j _ => hP2 j
    have hyH : removalHazard m c u₀ u Fs y =
        c * topSum k (fun p => if p ∈ Fs then y (Sum.inl p) else 0) + (UB * θR + UF * ℓ + S1) +
          (c + u₀) * (N * ℓ + S2) := by
      unfold removalHazard
      rw [← hk, hD1, hD2, hown, hroom, ← hS1, ← hS2]
    rw [hyH] at hy
    have hcT := mul_le_mul_of_nonneg_left hT hc.le
    have key : S1 + (c + u₀) * S2 ≤ 0 := by nlinarith
    have hS1z : S1 ≤ 0 := by nlinarith [mul_nonneg hcu.le hS20]
    have hS2z : S2 ≤ 0 := by
      by_contra hpos2
      push Not at hpos2
      have := mul_pos hcu hpos2
      linarith
    funext q
    refine le_antisymm ?_ (hge q)
    rcases q with p | j
    · have h1 : u p * (y (Sum.inl p) - heldAlloc m N c u₀ a θR u Fs (Sum.inl p)) ≤ S1 := by
        rw [hS1]
        exact Finset.single_le_sum (f := fun p => u p * (y (Sum.inl p) - heldAlloc m N c u₀ a θR u Fs (Sum.inl p)))
          (fun p _ => hP1 p) (Finset.mem_univ p)
      by_contra hgt
      push Not at hgt
      have := mul_pos (hu p) (sub_pos.mpr hgt)
      linarith
    · have h1 : y (Sum.inr j) - heldAlloc m N c u₀ a θR u Fs (Sum.inr j) ≤ S2 := by
        rw [hS2]
        exact Finset.single_le_sum (f := fun j => y (Sum.inr j) - heldAlloc m N c u₀ a θR u Fs (Sum.inr j))
          (fun j _ => hP2 j) (Finset.mem_univ j)
      linarith
  · intro q _ hq r _
    have htopq : heldAlloc m N c u₀ a θR u Fs q = ℓ := by
      rcases q with p | j
      · by_cases hp : p ∈ Fs
        · rw [hA_inl, ite_eq_left hp]
        · exfalso
          have h1 := hyB p hp
          rw [hA_inl, ite_eq_right hp] at hq
          linarith
      · exact hA_inr j
    rw [htopq]
    rcases r with p | j
    · rw [hA_inl]
      split_ifs
      · exact le_rfl
      · exact hlt.le
    · rw [hA_inr]

end Removal

/-! ## The worked removal: five removals (Proposition 10.5, worked example) -/

/-- **Five removals (Proposition 10.5, worked example; `examples/scope_checks.py`, part B).** At the inputs of
`Veil.RoundII.worked_removal_levels`, where `M` bounds only the removals (Proposition 7.20, part 2), the whole
allowance `L_R = 9/1000` buys `θ_R = L_R·κ/(c·M) = 37.5` for `M = 5` removals (within `1/20`; it is `37.51`), the
count that holds when the fronts exit and come back. -/
theorem worked_removal_five_removals (i2 c g κ : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hc : c = 1 / 1000 * i2)
    (hg : g = (1 - 1 / 10 ^ 4) * ((Nat.choose 12 10 : ℝ) * (423 / 500) ^ 10 * (77 / 500) ^ 2 +
      (Nat.choose 12 11 : ℝ) * (423 / 500) ^ 11 * (77 / 500) + (423 / 500) ^ 12))
    (hκ : κ = (1 - i2) * g) :
    |9 / 1000 * κ / (c * 5) - 375 / 10| ≤ 1 / 20 := by
  have h1210 : (Nat.choose 12 10 : ℝ) = 66 := by norm_num [Nat.choose]
  have h1211 : (Nat.choose 12 11 : ℝ) = 12 := by norm_num [Nat.choose]
  rw [h1210, h1211] at hg
  subst hi2 hc hg hκ
  rw [abs_le]
  constructor <;> norm_num

/-! ## Who runs refused work: the pooled cohort (Section 10, "Who runs refused work, and on what") -/

set_option exponentiation.threshold 3000 in
/-- **The count when the cohort pools all parties (Section 10, "Who runs refused work, and on what"; Proposition
11.9(d); `examples/service_attacks.py`).** For the `k = 2` switch `p` of `Veil.Frontier.worked_honest_count`, with
the adversary's parties holding `m/n = 3/50` of the pooled cohort the pooled bound must be at most
`p' = (1 − 3/50)·p`, and `2,986` resolved refusals with none run elsewhere certify it at `δ_s = 1/6000` while `2,985`
do not: `(1 − p')^2986 ≤ 1/6000 < (1 − p')^2985`. -/
theorem worked_pooled_count (i2 U p : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (hp : p = (6 * (1 / 1000) * i2 + U) / (U + 100 * (1 / 1000) * 1)) :
    (1 - (1 - 3 / 50) * p) ^ 2986 ≤ 1 / 6000 ∧ 1 / 6000 < (1 - (1 - 3 / 50) * p) ^ 2985 := by
  have hlo : (2909635 : ℝ) / 10 ^ 9 ≤ (1 - 3 / 50) * p := by subst hi2 hU hp; norm_num
  have hhi : (1 - 3 / 50) * p ≤ (2909636 : ℝ) / 10 ^ 9 := by subst hi2 hU hp; norm_num
  constructor
  · calc (1 - (1 - 3 / 50) * p) ^ 2986 ≤ (1 - 2909635 / 10 ^ 9) ^ 2986 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2986
      _ = ((997090365 : ℕ) / (1000000000 : ℕ) : ℝ) ^ 2986 := by
          rw [show (1 : ℝ) - 2909635 / 10 ^ 9 = ((997090365 : ℕ) / (1000000000 : ℕ) : ℝ) by norm_num]
      _ ≤ 1 / (6000 : ℕ) := Frontier.a_pow_le_inv 997090365 1000000000 6000 2986 (by norm_num) (by norm_num)
            (by decide)
      _ = 1 / 6000 := by norm_num
  · calc (1 : ℝ) / 6000 < 1 / (5999 : ℕ) := by norm_num
      _ ≤ ((997090364 : ℕ) / (1000000000 : ℕ) : ℝ) ^ 2985 :=
          Frontier.a_inv_le_pow 997090364 1000000000 5999 2985 (by norm_num) (by norm_num) (by decide)
      _ = (1 - 2909636 / 10 ^ 9) ^ 2985 := by
          rw [show (1 : ℝ) - 2909636 / 10 ^ 9 = ((997090364 : ℕ) / (1000000000 : ℕ) : ℝ) by norm_num]
      _ ≤ (1 - (1 - 3 / 50) * p) ^ 2985 := pow_le_pow_left₀ (by norm_num) (by linarith) 2985

/-! ## The confidence level over an unbounded use (Section 10, "The confidence level") -/

/-- **Plants held fixed over an unbounded use: the least point is `1` (Section 10, "The confidence level";
`examples/level_existence.py`, part B).** Let round `t`'s least hazard be `H t δ = K t + g t·(1 − (δ/6)^{1/n})`:
terms `K t` the level does not move, plus the round's potency-weighted adversarial exposure `g t ≥ g₀ > 0` times the
zero-pass bound on the blind-round chance with `n > 0` plants, `n` held fixed (at `866` in the text) in every round.
Then the excess `E δ = Σ_t (H t δ − H t 1) + δ` of `Veil.Guarantee2.level_exists` is infinite at every level
`δ ∈ [0, 1)`, `E 1 = 1`, and `1`, a certificate that claims nothing, is the only least point on `[0, 1]`. -/
theorem fixed_plants_level (H : ℕ → ℝ → ℝ) (K g : ℕ → ℝ) (g₀ : ℝ) (n : ℕ) (hg₀ : 0 < g₀) (hg : ∀ t, g₀ ≤ g t)
    (hn : 0 < n) (hH : ∀ t δ, H t δ = K t + g t * (1 - (δ / 6) ^ ((1 : ℝ) / n))) :
    (∀ δ ∈ Set.Ico (0 : ℝ) 1, (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ = ⊤) ∧
      (∑' t, ENNReal.ofReal (H t 1 - H t 1)) + ENNReal.ofReal 1 = 1 ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) 1, (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ ≤
        (∑' t, ENNReal.ofReal (H t 1 - H t 1)) + ENNReal.ofReal 1 → δ = 1 := by
  have hn' : (0 : ℝ) < 1 / n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have htop : ∀ δ ∈ Set.Ico (0 : ℝ) 1, (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ = ⊤ := by
    rintro δ ⟨hδ0, hδ1⟩
    set d := (1 / 6 : ℝ) ^ ((1 : ℝ) / n) - (δ / 6) ^ ((1 : ℝ) / n) with hd
    have hdpos : 0 < d := by
      have := Real.rpow_lt_rpow (by linarith : (0 : ℝ) ≤ δ / 6) (by linarith : δ / 6 < 1 / 6) hn'
      linarith
    have hterm : ∀ t, ENNReal.ofReal (g₀ * d) ≤ ENNReal.ofReal (H t δ - H t 1) := by
      intro t
      apply ENNReal.ofReal_le_ofReal
      have e : H t δ - H t 1 = g t * d := by
        rw [hH, hH, hd]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (hg t) hdpos.le
    have hne : ENNReal.ofReal (g₀ * d) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos hg₀ hdpos
    have hsum : (∑' t : ℕ, ENNReal.ofReal (H t δ - H t 1)) = ⊤ := by
      apply top_le_iff.mp
      calc (⊤ : ENNReal) = ∑' _t : ℕ, ENNReal.ofReal (g₀ * d) := (ENNReal.tsum_const_eq_top_of_ne_zero hne).symm
        _ ≤ ∑' t : ℕ, ENNReal.ofReal (H t δ - H t 1) := tsum_le_tsum hterm
    rw [hsum, top_add]
  have hone : (∑' t, ENNReal.ofReal (H t 1 - H t 1)) + ENNReal.ofReal 1 = 1 := by simp
  refine ⟨htop, hone, fun δ ⟨hδ0, hδ1⟩ hle => ?_⟩
  by_contra hne
  have hlt : δ < 1 := lt_of_le_of_ne hδ1 hne
  rw [htop δ ⟨hδ0, hlt⟩, hone] at hle
  simp at hle

/-! ## The least-hazard rule: the price of fixing the plan (Section 10, "The price") -/

/-- **The price of fixing the plan (Section 10, the least-hazard rule, "The price"; `examples/guarantee_routes.py`,
part 9).** Two parties, `m = 1`, `γ = ῑ = 1/10`, `λ = 1/2` for both, no own hazards. On the projection `(1, 1)` the plan
`(1, 1)` is least, with worst case `1/100` and inside charge `1/100`, the allotment fixed. If the statements are
`(0, 2)`, the plan `(0, 1)` has inside charge `1/100` and worst case `3/50 = 0.06` over every route, no plan within the
allotment does better, and serving `(0, 2)` gives `1/50 = 0.02` at an inside charge of `1/50`. -/
theorem worked_price_of_fixing :
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 1)
          (fun _ : Fin 2 => (1 : ℝ)) ≤
        riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 1) e) ∧
    riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ : Fin 2 => (1 : ℝ)) = 1 / 100 ∧
    (1 / 10 : ℝ) * (1 / 10) * topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 / 100 ∧
    riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) ![0, 2] ![0, 1] = 3 / 50 ∧
    (1 / 10 : ℝ) * (1 / 10) * topSum 1 ![0, 1] = 1 / 100 ∧
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ ![0, 2] p) → (1 / 10 : ℝ) * (1 / 10) * topSum 1 e ≤ 1 / 100 →
      3 / 50 ≤ riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) ![0, 2] e) ∧
    riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) ![0, 2] ![0, 2] = 1 / 50 ∧
    (1 / 10 : ℝ) * (1 / 10) * topSum 1 ![0, 2] = 1 / 50 := by
  have hR1 : ∀ e : Fin 2 → ℝ,
      riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 1) e =
        max (1 / 20 - e 0 / 25) (1 / 20 - e 1 / 25) := by
    intro e
    rw [Rule.riskHazard_fin2]
    simp only [zero_mul, mul_zero, add_zero]
    congr 1 <;> ring
  have hR2 : ∀ e : Fin 2 → ℝ,
      riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) ![0, 2] e =
        max (-e 0 / 25) (1 / 10 - e 1 / 25) := by
    intro e
    rw [Rule.riskHazard_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero]
    congr 1 <;> ring
  have hval : riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ : Fin 2 => (1 : ℝ)) = 1 / 100 := by
    rw [hR1]; norm_num
  refine ⟨fun e he => ?_, hval, ?_, ?_, ?_, fun e he hc => ?_, ?_, ?_⟩
  · rw [hval, hR1]
    linarith [le_max_left (1 / 20 - e 0 / 25) (1 / 20 - e 1 / 25), (he 0).2]
  · rw [Rule.topSum_one_fin2]; norm_num
  · rw [hR2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num [max_def]
  · rw [Rule.topSum_one_fin2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num [max_def]
  · rw [Rule.topSum_one_fin2] at hc
    rw [hR2]
    linarith [le_max_right (e 0) (e 1), le_max_right (-e 0 / 25) (1 / 10 - e 1 / 25)]
  · rw [hR2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num [max_def]
  · rw [Rule.topSum_one_fin2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num [max_def]

/-! ## Round by round, and ever: two worlds (Section 10, "Round by round, and ever") -/

/-- **Either first-round choice misses the least over two rounds by at least `0.009` in one of two worlds (Section 10,
"Round by round, and ever"; `examples/limits_more.py`, part D).** Round one is the same in both worlds (one party, unit
demand, `m = 1`, `γ = 1/10`, `ῑ = 1/10`, refused work running nowhere): `Veil.Rule.rndHazard (1/10) 0`. In the repair
world (`Veil.Rule.greedy_not_least`) round two is at `ῑ = 1/100` after serving and `1/5` after refusing, with
`λ = 1/5`: serving gives `1099/100000` over the two rounds, refusing `1/50`. In the inert world round two is at
`ῑ = λ = 1/5` either way, where every plan has `1/50`: serving gives `149/5000 = 0.0298`, refusing `1/50`. So serving
first exceeds the inert world's least by `49/5000 ≥ 9/1000`, and refusing first exceeds the repair world's least by
`901/100000 ≥ 9/1000`. The same holds for the sums of the two rounds' hazards. -/
theorem two_worlds_gap :
    (∀ e : Fin 1 → ℝ, Rule.rndHazard (1 / 5) (1 / 5) e = 1 / 50) ∧
    Rule.rndHazard (1 / 10) 0 (fun _ => 1) +
        (1 - Rule.rndHazard (1 / 10) 0 (fun _ => 1)) * Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 1) = 149 / 5000 ∧
    Rule.rndHazard (1 / 10) 0 (fun _ => 0) +
        (1 - Rule.rndHazard (1 / 10) 0 (fun _ => 0)) * Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 0) = 1 / 50 ∧
    (9 / 1000 : ℝ) ≤ 149 / 5000 - min (149 / 5000) (1 / 50) ∧
    (9 / 1000 : ℝ) ≤ 1 / 50 - min (1099 / 100000) (1 / 50) ∧
    (9 / 1000 : ℝ) ≤ (Rule.rndHazard (1 / 10) 0 (fun _ => 1) + Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 1)) -
      min (Rule.rndHazard (1 / 10) 0 (fun _ => 1) + Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 1))
        (Rule.rndHazard (1 / 10) 0 (fun _ => 0) + Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 0)) ∧
    (9 / 1000 : ℝ) ≤ (Rule.rndHazard (1 / 10) 0 (fun _ => 0) + Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 0)) -
      min (Rule.rndHazard (1 / 10) 0 (fun _ => 1) + Rule.rndHazard (1 / 100) (1 / 5) (fun _ => 1))
        (Rule.rndHazard (1 / 10) 0 (fun _ => 0) + Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 0)) := by
  have hr : ∀ ib l : ℝ, ∀ e : Fin 1 → ℝ, Rule.rndHazard ib l e = 1 / 10 * (ib * e 0 + l * (1 - e 0)) := by
    intro ib l e
    unfold Rule.rndHazard
    rw [Rule.riskHazard_fin1]
    ring
  refine ⟨fun e => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]; ring
  all_goals (try simp only [hr])
  all_goals norm_num [min_def]

/-! ## Recovery after an event (Section 10, after Proposition 10.17) -/

set_option maxRecDepth 200000 in
/-- **Recovery by draw `2,000` needs no more than `7,050` clean draws (Section 10, after Proposition 10.17;
`examples/recovery_slack.py`, part E).** At `x = δ = 1/1000`, `(999/1000)^7050 + (1/1000)(999/1000)^1999 < 1/1000`, so
some sequence valid for every `n` at once lies below `1/1000` after `7,050` clean draws and, after an event at the first
draw, by draw `2,000`. With `Veil.Guarantee3.recovery_counts`, which shows that every such sequence needs at least
`7,050`, the count is exact. -/
theorem worked_recovery_by_two_thousand :
    (999 / 1000 : ℝ) ^ 7050 + 1 / 1000 * (999 / 1000) ^ 1999 < 1 / 1000 ∧
    ∃ U : ℕ → (ℕ → Bool) → ℝ, Guarantee3.Adapted U ∧ Guarantee3.AnytimeValid (1 / 1000) U ∧
      U 7050 (fun _ => false) < 1 / 1000 ∧
      ∀ r : ℕ → Bool, (∀ i < 2000, r i = decide (i = 0)) → U 2000 r < 1 / 1000 := by
  have e : (999 / 1000 : ℝ) = 1 - 1 / 1000 := by norm_num
  have h1 := Review7.rec_lt_of_nat 7050 1999 (by decide +kernel)
  have hs : (999 / 1000 : ℝ) ^ 7050 + 1 / 1000 * (999 / 1000) ^ 1999 < 1 / 1000 := by
    rw [e]; generalize (1 - (1 : ℝ) / 1000) = y at h1 ⊢; linarith
  have hev : Guarantee3.evCount (fun i => decide (i = 0)) 2000 = 1 := by
    unfold Guarantee3.evCount
    rw [show (Finset.range 2000).filter (fun i => decide (i = 0) = true) = {0} by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.mem_singleton]; omega]
    rfl
  refine ⟨hs, Review7.recovery_converse (1 / 1000) (1 / 1000) (by norm_num) (by norm_num) 7050 2000 _
    ⟨0, by norm_num, by norm_num, rfl⟩ (by rw [hev]; norm_num) ?_⟩
  rw [hev, show 2000 - 1 = 1999 from rfl, show (1 : ℝ) - 1 / 1000 = 999 / 1000 by norm_num]
  simpa using hs

end Veil.RegimeII
