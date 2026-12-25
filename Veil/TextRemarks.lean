/-
veil: release 57, short statements that the text proves and marks as not Lean-checked (after Propositions 7.3, 7.8, 8.2,
8.7, and 9.10; Section 9.1; Section 11; after Proposition 13.4; Section 14.8; Section D.8). PROOFS, 23 December 2026.
The statements are those of statements/TextRemarks_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Panels
import Veil.Panels3
import Veil.LevelsII
import Veil.Risk
import Veil.TopSum
import Veil.Rest
import Veil.Spillover
import Veil.CaptureHorizon
import Veil.SharesApart

/-!
# Veil.TextRemarks: remarks of the text that follow from its propositions in a few steps

1. **States that are blind in part (after Proposition 7.3):** `blind_in_part`.
2. **A seat that can tell in part (after Proposition 7.8):** `seat_tells_in_part` and `seat_tells_in_part_bound`.
3. **Who may raise a total (after Proposition 8.7):** `worth`, `raise_when_open`, `raise_once_closed`,
   `raise_not_kept`, and `closing_pays_iff`, which is all of them; `least_rule_service` for the rule with no total.
4. **Two parties that decide apart (after Proposition 9.10):** `reporting_dominates`, `two_equilibria`.
5. **Section 11, the entry.** On a probability space with the lasting facts `𝓕` and what the bottleneck has observed
   before round `t`, `𝓞 t`. The three ways to enter an uncertain potency: `entered_anew`, `entered_once`,
   `entered_at_the_mean`,
   `entered_once_sum_capped`, `sum_capped_lt_two`. The two rules for evidence that lowers an entry: `reserve_first` (any
   number of tests), `reserve_first_one_level`, `mean_with_prior`, `enter_the_mean`, `bayes_odds`, `certain_stays`,
   `reserve_the_chance`, `worked_one_in_a_hundred`.
6. **Only ratios matter where hazards are linear (Section 11):** `linear_scales`, `risk_scales`, `ratios_only`.
7. **A regime and its strongest rival (Section 14.8):** `four_part_bound`, `four_part_bound_capture`,
   `regime_better_iff`, `hidden_use`, `worked_rival`.
8. **The least escape bound is least at every plan (Section D.8):** `least_bound_everywhere`.
9. **From the supplement:** a margin in place of a lump sum (`margin_caps_exposure`), optimistic projections (after
   Proposition 8.2, `optimistic_projections`), and the honest work that an added review refuses (after Proposition 13.4,
   `own_refused_eq`, `review_change_with_refusals`, `review_bound_with_refusals`, `review_whole_class_with_refusals`).
-/

open Finset MeasureTheory ProbabilityTheory

namespace Veil.TextRemarks

/-! ### 1. After Proposition 7.3: states blind with chance at least `c` -/

/-- (helper) A plant passes a panel drawn without replacement, in a state whose honest seats pass it with chance at
least `c`, with chance at least `c (1 − q̄_k)^k`. -/
theorem plant_passes_ge (N A k : ℕ) (Q : (Fin N → Bool) → ℝ) (Adv : Finset (Fin N)) (hQ : ∀ σ, 0 ≤ Q σ)
    (hA : Adv.card ≤ A) (hk : k ≤ N) (hq : Panels.qbarK N A k < 1) (c : ℝ) (hc : 0 ≤ c)
    (hblind : c * ((univ \ Adv).card.choose k : ℝ) ≤ ∑ S ∈ (univ \ Adv).powersetCard k, Panels.plantPass Q S) :
    c * (1 - Panels.qbarK N A k) ^ k ≤
      (∑ S ∈ (univ : Finset (Fin N)).powersetCard k, Panels.plantPass Q S) / (N.choose k : ℝ) := by
  have hcpos : (0 : ℝ) < (N : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ N := by exact_mod_cast hk
    linarith
  have hcN : ((N : ℝ) - k + 1) = ((N - k + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
  have hAc : A < N - k + 1 := by
    have h1 : (A : ℝ) < (N : ℝ) - k + 1 := by
      unfold Panels.qbarK at hq
      rwa [div_lt_one hcpos] at hq
    rw [hcN] at h1
    exact_mod_cast h1
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hkc : k + (N - k + 1) ≤ N + 1 := by omega
  have hqc : 1 - Panels.qbarK N A k = (((N - k + 1 : ℕ) : ℝ) - A) / ((N - k + 1 : ℕ) : ℝ) := by
    have hc0 : ((N - k + 1 : ℕ) : ℝ) ≠ 0 := by rw [← hcN]; exact hcpos.ne'
    unfold Panels.qbarK
    rw [hcN, sub_div, div_self hc0]
  have hcp' : (0 : ℝ) < ((N - k + 1 : ℕ) : ℝ) := by rw [← hcN]; exact hcpos
  generalize N - k + 1 = b at hAc hkc hqc hcp'
  have hd := Panels.desc_lower N Adv.card A b hA hAc k hkc
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hd
  push_cast at hd
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hd' : ((b : ℝ) - A) ^ k * (N.choose k : ℝ) ≤ ((N - Adv.card).choose k : ℝ) * (b : ℝ) ^ k := by
    refine le_of_mul_le_mul_left ?_ hf
    linarith
  have hcard : (univ \ Adv).card = N - Adv.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have h2 : (1 - Panels.qbarK N A k) ^ k ≤ ((N - Adv.card).choose k : ℝ) / (N.choose k : ℝ) := by
    rw [hqc, div_pow, div_le_div_iff₀ (pow_pos hcp' k) hCk]
    exact hd'
  have h3 : ∑ S ∈ (univ \ Adv).powersetCard k, Panels.plantPass Q S ≤
      ∑ S ∈ (univ : Finset (Fin N)).powersetCard k, Panels.plantPass Q S :=
    sum_le_sum_of_subset_of_nonneg (powersetCard_mono (subset_univ _)) fun S _ _ =>
      sum_nonneg fun σ _ => mul_nonneg (hQ σ) (by split_ifs <;> norm_num)
  calc c * (1 - Panels.qbarK N A k) ^ k ≤ c * (((N - Adv.card).choose k : ℝ) / (N.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hc
    _ = c * ((univ \ Adv).card.choose k : ℝ) / (N.choose k : ℝ) := by rw [hcard]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (hblind.trans h3) hCk.le

/-- **States that are blind in part (after Proposition 7.3).** Under the premises of Proposition 7.3 let a state count
as blind at `c`, `0 < c`, if `k` distinct honest seats all pass a plant in it with chance at least `c`: on average over
the sets of `k` honest seats, which holds if it does for each set. If `q̄_k < 1`, those states have chance at most
`π_k/(c (1 − q̄_k)^k)`. At `c = 1` this is Proposition 7.3(b). -/
theorem blind_in_part {Ω : Type*} [Fintype Ω] (N A k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hA : ∀ ω, (Adv ω).card ≤ A) (hk : k ≤ N)
    (hq : Panels.qbarK N A k < 1) (c : ℝ) (hc : 0 < c) (blind : Ω → Bool)
    (hblind : ∀ ω, blind ω = true → c * ((univ \ Adv ω).card.choose k : ℝ) ≤
      ∑ S ∈ (univ \ Adv ω).powersetCard k, Panels.plantPass (Q ω) S) :
    (∑ ω, if blind ω = true then w ω else 0) ≤
      Panels.plantMoment N k w Q / (c * (1 - Panels.qbarK N A k) ^ k) := by
  have hpow : 0 < c * (1 - Panels.qbarK N A k) ^ k := mul_pos hc (pow_pos (by linarith) k)
  unfold Panels.plantMoment
  rw [sum_div]
  refine sum_le_sum fun ω _ => ?_
  by_cases hb : blind ω = true
  · rw [ite_eq_left hb, mul_div_assoc]
    exact le_mul_of_one_le_right (hw ω) ((one_le_div hpow).2
      (plant_passes_ge N A k (Q ω) (Adv ω) (hQ ω) (hA ω) hk hq c hc.le (hblind ω hb)))
  · rw [ite_eq_right hb]
    exact div_nonneg (mul_nonneg (hw ω) (div_nonneg (sum_nonneg fun S _ => sum_nonneg fun σ _ =>
      mul_nonneg (hQ ω σ) (by split_ifs <;> norm_num)) (Nat.cast_nonneg _))) hpow.le

/-- **The premise of `blind_in_part`, set by set:** it holds in a state in which any `k` distinct honest seats all pass
a plant with chance at least `c`. -/
theorem blind_set_by_set (N k : ℕ) (Q : (Fin N → Bool) → ℝ) (Adv : Finset (Fin N)) (c : ℝ)
    (h : ∀ S ⊆ univ \ Adv, S.card = k → c ≤ Panels.plantPass Q S) :
    c * ((univ \ Adv).card.choose k : ℝ) ≤ ∑ S ∈ (univ \ Adv).powersetCard k, Panels.plantPass Q S := by
  have h1 := card_nsmul_le_sum ((univ \ Adv).powersetCard k) (Panels.plantPass Q) c fun S hS =>
    h S (mem_powersetCard.1 hS).1 (mem_powersetCard.1 hS).2
  rwa [card_powersetCard, nsmul_eq_mul, mul_comm] at h1

/-! ### 2. After Proposition 7.8: a seat that can tell in part -/

section Seat

open Panels3

variable {β : Type} [Fintype β]

/-- (helper) A quantity that does not rise in expectation at any history is, when the seat stops being counted, at most
its first value in expectation. -/
theorem seatTerm_super {α : Type} [Fintype α] (P : Process α) (stop : List α → Bool) (F : List α → ℝ)
    (hF : ∀ h, ∑ x, P.law h x * F (x :: h) ≤ F h) : ∀ n h, seatTerm P stop F n h ≤ F h := by
  intro n
  induction n with
  | zero => intro h; exact le_rfl
  | succ n ih =>
    intro h
    simp only [seatTerm]
    split_ifs
    · exact le_rfl
    · exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih (x :: h)) (P.nonneg h x)).trans (hF h)

/-- (helper) Two laws at total variation distance at most `a` give any event chances at most `a` apart. -/
theorem event_le_of_tv (x y : β → ℝ) (a : ℝ) (hx : ∑ o, x o = 1) (hy : ∑ o, y o = 1) (h : ∑ o, |x o - y o| ≤ 2 * a)
    (B : β → Bool) : ∑ o, x o * (if B o then 1 else 0) ≤ ∑ o, y o * (if B o then 1 else 0) + a := by
  have h1 : ∀ o, x o * (if B o then (1 : ℝ) else 0) - y o * (if B o then 1 else 0) ≤ (|x o - y o| + (x o - y o)) / 2 :=
    by
    intro o
    have h2 := le_abs_self (x o - y o)
    have h3 := neg_abs_le (x o - y o)
    split_ifs <;> linarith
  have h2 := sum_le_sum fun o (_ : o ∈ univ) => h1 o
  rw [sum_sub_distrib, ← sum_div, sum_add_distrib, sum_sub_distrib, hx, hy] at h2
  linarith

/-- (helper) One request: given the past, the seat refuses an honest request with chance at most `a` more than a plant.
-/
theorem seat_step (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ a : ℝ) (hψ0 : 0 < ψ) (hψ1 : ψ < 1)
    (h : List (Bool × β)) (hplant : ∑ o, P.law h (true, o) = ψ)
    (htv : ∑ o, |P.law h (false, o) / (1 - ψ) - P.law h (true, o) / ψ| ≤ 2 * a) :
    ∑ o, P.law h (false, o) * (if W h o then 1 else 0) ≤
      (1 - ψ) / ψ * ∑ o, P.law h (true, o) * (if W h o then 1 else 0) + a * (1 - ψ) := by
  have h1ψ : 0 < 1 - ψ := by linarith
  have htot := P.total h
  rw [Fintype.sum_prod_type, Fintype.sum_bool, hplant] at htot
  have h1 := event_le_of_tv (fun o => P.law h (false, o) / (1 - ψ)) (fun o => P.law h (true, o) / ψ) a
    (by rw [← sum_div, div_eq_one_iff_eq h1ψ.ne']; linarith) (by rw [← sum_div, hplant, div_self hψ0.ne']) htv (W h)
  simp only [div_mul_eq_mul_div, ← sum_div] at h1
  rw [div_le_iff₀ h1ψ] at h1
  calc _ ≤ _ := h1
    _ = _ := by ring

/-- **A seat that can tell a plant from an honest request in part (after Proposition 7.8).** Let each request be a plant
with chance `ψ ∈ (0, 1)` given the past, and let what the seat observes of an honest and of a planted request differ by
at most `a` in total variation given every past (half the sum of the absolute differences of the two laws). The seat
decides on the past and on what it observes. Up to any time `T_S` fixed by what has happened, within a horizon of `n`
requests, the expected number of honest requests it refuses is at most `(1 − ψ)/ψ` times the expected number of plants
it refuses, plus `a` times the expected number of honest requests it sees. At `a = 0` this is the ratio of Proposition
7.8(c), as an upper bound. -/
theorem seat_tells_in_part (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ a : ℝ) (hψ0 : 0 < ψ)
    (hψ1 : ψ < 1)
    (hplant : ∀ h, ∑ o, P.law h (true, o) = ψ)
    (htv : ∀ h, ∑ o, |P.law h (false, o) / (1 - ψ) - P.law h (true, o) / ψ| ≤ 2 * a) (stop : List (Bool × β) → Bool)
    (n : ℕ) :
    seatTerm P stop (fun h => (seatRefused (reqRefuse W) h : ℝ) - seatPlantsRefused reqPlant (reqRefuse W) h) n [] ≤
      (1 - ψ) / ψ * seatTerm P stop (fun h => (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n [] +
        a * seatTerm P stop (fun h => (h.length : ℝ) - seatPlants reqPlant h) n [] := by
  have h1 := seatTerm_super P stop (fun h => 1 * ((seatRefused (reqRefuse W) h : ℝ) -
      seatPlantsRefused reqPlant (reqRefuse W) h) + (-1) *
        ((1 - ψ) / ψ * (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ) +
      a * ((h.length : ℝ) - seatPlants reqPlant h))) (fun h => ?_) n []
  · rw [seatTerm_lin P stop (fun h => (seatRefused (reqRefuse W) h : ℝ) - seatPlantsRefused reqPlant (reqRefuse W) h)
      (fun h => (1 - ψ) / ψ * (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ) +
        a * ((h.length : ℝ) - seatPlants reqPlant h)),
      seatTerm_lin P stop (fun h => (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ))
        (fun h => (h.length : ℝ) - seatPlants reqPlant h)] at h1
    simp only [seatRefused, seatPlantsRefused, seatPlants, List.length_nil, Nat.cast_zero, sub_zero, mul_zero, add_zero]
      at h1
    linarith
  · set c := (1 - ψ) / ψ with hc
    set D := 1 * ((seatRefused (reqRefuse W) h : ℝ) - seatPlantsRefused reqPlant (reqRefuse W) h) +
      (-1) * (c * (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ) + a * ((h.length : ℝ) - seatPlants reqPlant h)) with
        hD
    have h2 := seat_step P W ψ a hψ0 hψ1 h (hplant h) (htv h)
    have htot := P.total h
    rw [Fintype.sum_prod_type, Fintype.sum_bool, hplant] at htot
    have h3 : ∑ o, P.law h (false, o) = 1 - ψ := by linarith
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have h4 : ∀ o, P.law h (true, o) * (1 * ((seatRefused (reqRefuse W) ((true, o) :: h) : ℝ) -
        seatPlantsRefused reqPlant (reqRefuse W) ((true, o) :: h)) + (-1) * (c *
        (seatPlantsRefused reqPlant (reqRefuse W) ((true, o) :: h) : ℝ) + a * ((((true, o) :: h).length : ℝ) -
        seatPlants reqPlant ((true, o) :: h)))) =
        P.law h (true, o) * D - c * (P.law h (true, o) * (if W h o then 1 else 0)) := by
      intro o
      simp only [seatRefused, seatPlantsRefused, seatPlants, reqPlant, reqRefuse, List.length_cons, hD]
      by_cases hw : W h o = true <;>
        simp only [hw, Bool.and_false, Bool.true_and, ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> ring
    have h5 : ∀ o, P.law h (false, o) * (1 * ((seatRefused (reqRefuse W) ((false, o) :: h) : ℝ) -
        seatPlantsRefused reqPlant (reqRefuse W) ((false, o) :: h)) + (-1) * (c *
        (seatPlantsRefused reqPlant (reqRefuse W) ((false, o) :: h) : ℝ) + a * ((((false, o) :: h).length : ℝ) -
        seatPlants reqPlant ((false, o) :: h)))) =
        P.law h (false, o) * D + P.law h (false, o) * (if W h o then 1 else 0) - a * P.law h (false, o) := by
      intro o
      simp only [seatRefused, seatPlantsRefused, seatPlants, reqPlant, reqRefuse, List.length_cons, hD]
      by_cases hw : W h o = true <;> simp [hw] <;> ring
    simp only [h4, h5, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hplant, h3]
    linarith

/-- **What the test still bounds (after Proposition 7.8).** Under the premises of `seat_tells_in_part`, with `λ > 0`, `0
≤ f̄`, `λ f̄ < 1`, `0 < ε_S ≤ 1`, and `a ≥ 0`, let the count stop no later than the seat's failure. Within a horizon of
`n` requests the expected number of honest requests the seat refuses is at most `(1 − ψ)(ℓ₀/ℓ₁ + a) n + ((1 − ψ)/ψ)(1 +
ln(1/ε_S)/ℓ₁)`: the long-run share `ℓ₀/ℓ₁` of the honest requests becomes `ℓ₀/ℓ₁ + a`, which is how the text's `2.9%`
becomes `12.9%` at `a = 1/10`. -/
theorem seat_tells_in_part_bound (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ a lam fbar eps : ℝ)
    (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (ha : 0 ≤ a) (hlam : 0 < lam) (hf0 : 0 ≤ fbar) (hlf : lam * fbar < 1) (heps0 : 0 < eps)
    (heps1 : eps ≤ 1) (hplant : ∀ h, ∑ o, P.law h (true, o) = ψ)
    (htv : ∀ h, ∑ o, |P.law h (false, o) / (1 - ψ) - P.law h (true, o) / ψ| ≤ 2 * a) (stop : List (Bool × β) → Bool)
    (hstop : ∀ h, 1 / eps ≤ seatM lam fbar reqPlant (reqRefuse W) h → stop h = true) (n : ℕ) :
    seatTerm P stop (fun h => (seatRefused (reqRefuse W) h : ℝ) - seatPlantsRefused reqPlant (reqRefuse W) h) n [] ≤
      (1 - ψ) * (seatL0 lam fbar / seatL1 lam fbar + a) * n +
        (1 - ψ) / ψ * (1 + Real.log (1 / eps) / seatL1 lam fbar) := by
  have h0 := seat_tells_in_part P W ψ a hψ0 hψ1 hplant htv stop n
  set L := Real.log (1 / eps)
  set l0 := seatL0 lam fbar with hl0d
  set l1 := seatL1 lam fbar with hl1d
  have hb : 0 < 1 - lam * fbar := by linarith
  have hl1 : 0 < l1 := Real.log_pos ((one_lt_div hb).2 (by nlinarith))
  have hl0 : 0 ≤ l0 := by
    rw [hl0d]; unfold seatL0
    have : Real.log (1 - lam * fbar) ≤ 0 := Real.log_nonpos hb.le (by nlinarith)
    linarith
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ heps0]; linarith)
  let I : List (Bool × β) → Prop := fun h =>
    h = [] ∨ ∃ x h', h = x :: h' ∧ seatM lam fbar reqPlant (reqRefuse W) h' < 1 / eps
  have hI : ∀ h x, I h → stop h = false → I (x :: h) := by
    intro h x _ hs
    refine Or.inr ⟨x, h, rfl, ?_⟩
    by_contra hc
    have := hstop h (not_lt.1 hc)
    rw [hs] at this
    exact Bool.false_ne_true this
  have hFG : ∀ h, I h → (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ) ≤
      (1 + L / l1) * 1 + l0 / l1 * (seatPlants (α := Bool × β) reqPlant h : ℝ) := by
    intro h hh
    rcases hh with rfl | ⟨x, h', rfl, hM⟩
    · simp only [seatPlantsRefused, seatPlants, Nat.cast_zero, mul_zero, add_zero, mul_one]
      have : 0 ≤ L / l1 := div_nonneg hL hl1.le
      linarith
    · have hb' := seat_unfailed_le reqPlant (reqRefuse W) lam fbar eps hlam hlf h' hM
      have hstepR : (seatPlantsRefused reqPlant (reqRefuse W) (x :: h') : ℝ) ≤
          seatPlantsRefused reqPlant (reqRefuse W) h' + 1 := by
        simp only [seatPlantsRefused]; push_cast; split_ifs <;> linarith
      have hstepP : (seatPlants (α := Bool × β) reqPlant h' : ℝ) ≤ seatPlants reqPlant (x :: h') := by
        simp only [seatPlants]; push_cast; split_ifs <;> linarith
      have h1 := mul_le_mul_of_nonneg_left hstepP (div_nonneg hl0 hl1.le)
      have h2 : (L + (seatPlants (α := Bool × β) reqPlant h' : ℝ) * l0) / l1 =
          L / l1 + l0 / l1 * (seatPlants (α := Bool × β) reqPlant h' : ℝ) := by ring
      rw [h2] at hb'
      linarith
  have hmono := seatTerm_mono P stop _ _ I hI hFG n [] (Or.inl rfl)
  rw [seatTerm_lin, seatTerm_const] at hmono
  have hpl := seatTerm_mart P stop (fun h => 1 * (seatPlants (α := Bool × β) reqPlant h : ℝ) +
    (-ψ) * (h.length : ℝ)) (fun h => by
      have htot := P.total h
      rw [Fintype.sum_prod_type, Fintype.sum_bool, hplant] at htot
      have h3 : ∑ o, P.law h (false, o) = 1 - ψ := by linarith
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [seatPlants, reqPlant, List.length_cons, ite_true, Bool.false_eq_true, ite_false, add_zero]
      rw [← sum_mul, ← sum_mul, hplant, h3]
      push_cast; ring) n []
  rw [seatTerm_lin] at hpl
  simp only [seatPlants, List.length_nil, Nat.cast_zero, mul_zero, add_zero] at hpl
  have hlen := seatTerm_length_le P stop n []
  simp only [List.length_nil, Nat.cast_zero, zero_add] at hlen
  set Pl := seatTerm P stop (fun h => (seatPlants (α := Bool × β) reqPlant h : ℝ)) n [] with hPl
  set Le := seatTerm P stop (fun h : List (Bool × β) => (h.length : ℝ)) n [] with hLe
  have hPl' : Pl = ψ * Le := by linarith
  have hhon : seatTerm P stop (fun h => (h.length : ℝ) - seatPlants reqPlant h) n [] = (1 - ψ) * Le := by
    have h1 := seatTerm_lin P stop (fun h : List (Bool × β) => (h.length : ℝ))
      (fun h => (seatPlants reqPlant h : ℝ)) 1 (-1) n []
    have h2 : (fun h : List (Bool × β) => 1 * (h.length : ℝ) + -1 * (seatPlants reqPlant h : ℝ)) =
        fun h => (h.length : ℝ) - seatPlants reqPlant h := by funext h; ring
    rw [h2] at h1
    rw [h1, ← hPl, ← hLe, hPl']; ring
  rw [hhon] at h0
  have hc : 0 ≤ (1 - ψ) / ψ := div_nonneg (by linarith) hψ0.le
  have hr : 0 ≤ l0 / l1 := div_nonneg hl0 hl1.le
  have h1 : (1 - ψ) / ψ * seatTerm P stop (fun h => (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n [] ≤
      (1 - ψ) / ψ * ((1 + L / l1) * 1 + l0 / l1 * (ψ * n)) := by
    refine mul_le_mul_of_nonneg_left (hmono.trans ?_) hc
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen hψ0.le) hr
    rw [hPl']; linarith
  have h2 : a * ((1 - ψ) * Le) ≤ a * ((1 - ψ) * n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen (by linarith)) ha
  have h3 : (1 - ψ) / ψ * ((1 + L / l1) * 1 + l0 / l1 * (ψ * n)) + a * ((1 - ψ) * n) =
      (1 - ψ) * (l0 / l1 + a) * n + (1 - ψ) / ψ * (1 + L / l1) := by
    field_simp; ring
  linarith

end Seat

/-! ### 3. After Proposition 8.7: who may raise a total -/

/-- (definition) What a choice is worth to those who can close the routes outside: service after the date is worth `v`,
closing the routes costs `k`, and `service c` says whether there is service after the date when the routes are closed
(`c = true`) or open (`c = false`). -/
def worth (v k : ℝ) (service : Bool → Bool) (c : Bool) : ℝ := (if service c then v else 0) - (if c then k else 0)

/-- **What decides (after Proposition 8.7).** Whatever the rule, closing is worth more than leaving the routes open
exactly when what it adds to the service exceeds its cost: `v` if there is service only once they are closed, nothing if
there is the same service in both cases, and `−v` if there is service only while they are open. -/
theorem closing_pays_iff (v k : ℝ) (service : Bool → Bool) :
    worth v k service false < worth v k service true ↔
      k < (if service true then v else 0) - (if service false then v else 0) := by
  unfold worth
  constructor <;> intro h <;> simp only [ite_true, Bool.false_eq_true, ite_false] at h ⊢ <;> linarith

/-- **A total raised exactly when the routes are still open (after Proposition 8.7).** Leaving them open is worth `v >
0` and closing them `−k`, so for every cost `k ≥ 0` they stay open. The same rule describes service under the
least-hazard rule alone, with no total, where service lasts while the routes are open and ends once they are closed. -/
theorem raise_when_open (v k : ℝ) (hv : 0 < v) (hk : 0 ≤ k) (service : Bool → Bool) (hopen : service false = true)
    (hclosed : service true = false) :
    worth v k service false = v ∧ worth v k service true = -k ∧ worth v k service true < worth v k service false := by
  have h1 : worth v k service false = v := by simp [worth, hopen]
  have h2 : worth v k service true = -k := by simp [worth, hclosed]
  exact ⟨h1, h2, by rw [h1, h2]; linarith⟩

/-- **A total raised only once the routes are closed (after Proposition 8.7).** Closing is worth `v − k` and leaving
them open nothing, so closing is worth more exactly when `v > k`. -/
theorem raise_once_closed (v k : ℝ) (service : Bool → Bool) (hopen : service false = false)
    (hclosed : service true = true) :
    worth v k service true = v - k ∧ worth v k service false = 0 ∧
      (worth v k service false < worth v k service true ↔ k < v) := by
  have h1 : worth v k service true = v - k := by simp [worth, hclosed]
  have h2 : worth v k service false = 0 := by simp [worth, hopen]
  exact ⟨h1, h2, by rw [h1, h2]; exact sub_pos⟩

/-- **A raise that would not be kept (after Proposition 8.7).** If a body would refuse the raise on the day, whatever
was done, closing is worth `−k` and leaving the routes open nothing: they stay open at every cost `k > 0`, and at `k =
0` the two are worth the same. -/
theorem raise_not_kept (v k : ℝ) (service : Bool → Bool) (hno : ∀ c, service c = false) :
    worth v k service true = -k ∧ worth v k service false = 0 ∧
      (worth v k service true < worth v k service false ↔ 0 < k) := by
  have h1 : worth v k service true = -k := by simp [worth, hno]
  have h2 : worth v k service false = 0 := by simp [worth, hno]
  exact ⟨h1, h2, by rw [h1, h2]; exact neg_lt_zero⟩

/-- **With no total (after Proposition 8.7).** Under the least-hazard rule alone, let party `q`'s work be more dangerous
elsewhere than served, `0 < u_q < u°_q`, and the checks refuse less than all of it. While the routes outside are open,
every refused unit running there, every least plan serves `q` in full; once they are closed every least plan refuses it.
So service follows the rule of `raise_when_open`: whoever gains from it loses by closing them. -/
theorem least_rule_service {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv : ℝ)
    (u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hfv : 0 ≤ fv) (hfv1 : fv < 1) (hu : 0 < u q)
    (huo : u q < uo q) :
    (SharesApart.LeastPlan m g ib fv (fun _ => 1) u uo D e → e q = D q) ∧
      (SharesApart.LeastPlan m g ib fv (fun _ => 0) u uo D e → e q = 0) := by
  refine ⟨fun h => SharesApart.least_plan_serves m hm g ib fv _ u uo D e q hg hib hfv le_rfl ?_ h, fun h =>
    SharesApart.least_plan_refuses m hm g ib fv _ u uo D e q hg hib hfv zero_le_one (by simpa using hu) h⟩
  have h1 := mul_pos (sub_pos.2 hfv1) (sub_pos.2 huo)
  unfold AssumedAdversary.ownHazard
  simp only [one_mul, sub_self, mul_zero, max_eq_left (sub_pos.2 huo).le]
  linarith

/-! ### 4. After Proposition 9.10: two parties that decide apart -/

/-- (definition) The expected loss of one of two parties answerable for a defect, by its own report (first argument) and
the other's: a defect that neither reports is found with chance `pv` and then costs each `S`; a report costs the
reporter `r`; a party that is silent while the other reports loses `S`; if both report, each pays `r` where each may
join, and where only the first is spared each is first with chance one half and the second loses `S`. -/
noncomputable def reportLoss (S r pv : ℝ) (joins : Bool) : Bool → Bool → ℝ
  | false, false => pv * S + (1 - pv) * 0
  | true, false => r
  | false, true => S
  | true, true => if joins then r else 1 / 2 * r + 1 / 2 * S

/-- (definition) No party gains by changing its own report alone. -/
def Equilibrium (loss : Bool → Bool → ℝ) (a b : Bool) : Prop := (∀ a', loss a b ≤ loss a' b) ∧ ∀ b', loss b a ≤ loss b'
    a

/-- **Each does better to report, whatever the other does (after Proposition 9.10),** when `r < p_v S`, with `S ≥ 0` and
`p_v ≤ 1`, whether each may join or only the first is spared. So both reporting is then the only equilibrium. -/
theorem reporting_dominates (S r pv : ℝ) (joins : Bool) (hS : 0 ≤ S) (hpv : pv ≤ 1) (hr : r < pv * S) :
    (∀ other, reportLoss S r pv joins true other < reportLoss S r pv joins false other) ∧
      ∀ a b, Equilibrium (reportLoss S r pv joins) a b ↔ a = true ∧ b = true := by
  have hrS : r < S := hr.trans_le (mul_le_of_le_one_left hS hpv)
  have h1 : ∀ other, reportLoss S r pv joins true other < reportLoss S r pv joins false other := by
    intro other
    cases other
    · simp only [reportLoss]; linarith
    · cases joins <;> simp only [reportLoss, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  refine ⟨h1, fun a b => ⟨fun h => ⟨?_, ?_⟩, ?_⟩⟩
  · cases a
    · exact absurd (h.1 true) (not_le.2 (h1 b))
    · rfl
  · cases b
    · exact absurd (h.2 true) (not_le.2 (h1 a))
    · rfl
  · rintro ⟨rfl, rfl⟩
    have h2 : ∀ a', reportLoss S r pv joins true true ≤ reportLoss S r pv joins a' true := by
      intro a'; cases a'
      · exact (h1 true).le
      · exact le_rfl
    exact ⟨h2, h2⟩

/-- **Two equilibria (after Proposition 9.10).** Whether each may join or only the first is spared: both concealing is
an equilibrium exactly when `p_v S ≤ r`, and both reporting exactly when `r ≤ S`. So when `p_v S ≤ r < S` both are, and
then one reporting while the other conceals is not. -/
theorem two_equilibria (S r pv : ℝ) (joins : Bool) :
    (Equilibrium (reportLoss S r pv joins) false false ↔ pv * S ≤ r) ∧
      (Equilibrium (reportLoss S r pv joins) true true ↔ r ≤ S) ∧
      (r < S → ¬ Equilibrium (reportLoss S r pv joins) true false ∧
        ¬ Equilibrium (reportLoss S r pv joins) false true) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun hrS => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := h.1 true
    simp only [reportLoss] at h1; linarith
  · have h2 : ∀ a', reportLoss S r pv joins false false ≤ reportLoss S r pv joins a' false := by
      intro a'; cases a' <;> simp only [reportLoss] <;> linarith
    exact ⟨h2, h2⟩
  · have h1 := h.1 false
    cases joins <;> simp only [reportLoss, Bool.false_eq_true, ite_false, ite_true] at h1 <;> linarith
  · have h2 : ∀ a', reportLoss S r pv joins true true ≤ reportLoss S r pv joins a' true := by
      intro a'; cases a' <;> cases joins <;> simp only [reportLoss, Bool.false_eq_true, ite_false, ite_true] <;>
        linarith
    exact ⟨h2, h2⟩
  · have h1 := h.2 true
    cases joins <;> simp only [reportLoss, Bool.false_eq_true, ite_false, ite_true] at h1 <;> linarith
  · have h1 := h.1 true
    cases joins <;> simp only [reportLoss, Bool.false_eq_true, ite_false, ite_true] at h1 <;> linarith

/-! ### 5. Section 11: the entry of an uncertain potency -/

section Entry

/-- (helper) The set on which one measurable function is at most another. -/
theorem measurable_le_set {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | f ω ≤ g ω} := by
  exact measurableSet_le hf hg

/-- (helper) An entry of one value on a measurable set and another off it. -/
theorem measurable_two_values {Ω : Type*} [MeasurableSpace Ω] {N : Set Ω} [DecidablePred (· ∈ N)]
    (hN : MeasurableSet N) (a b : ℝ) : Measurable fun ω => if ω ∈ N then a else b := by
  exact Measurable.ite hN measurable_const measurable_const

variable {Ω : Type*} {m 𝓕 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) An event whose chance given `m` is at most `c` on the event `A` of `m` has, on `A`, a chance of at most the
mean of `c` there. -/
theorem chance_le_charge [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {E A : Set Ω}
    (hE : MeasurableSet E) (hA : MeasurableSet[m] A) (c : Ω → ℝ) (h : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦E|m⟧) ω ≤ c ω) :
    μ (E ∩ A) ≤ ∫⁻ ω in A, ENNReal.ofReal (c ω) ∂μ := by
  have hint : Integrable (E.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hE
  have h1 : ∫ ω in A, (μ⟦E|m⟧) ω ∂μ = μ.real (E ∩ A) := by
    rw [setIntegral_condExp hm hint hA, integral_indicator_const _ hE, measureReal_restrict_apply hE, smul_eq_mul,
      mul_one]
  have h2 : 0 ≤ᵐ[μ] μ⟦E|m⟧ := condExp_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  rw [← ofReal_measureReal, ← h1,
    ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn (ae_restrict_of_ae h2)]
  refine lintegral_mono_ae ((ae_restrict_iff' (hm A hA)).2 (h.mono fun ω hω hωA => ?_))
  exact ENNReal.ofReal_le_ofReal (hω hωA)

/-- (helper) Charges that never pass `φ` in the sum over the rounds, as extended reals. -/
theorem tsum_charge_le (c : ℕ → ℝ) (φ : ℝ) (hc : ∀ t, 0 ≤ c t) (h : ∀ T, ∑ t ∈ range T, c t ≤ φ) :
    ∑' t, ENNReal.ofReal (c t) ≤ ENNReal.ofReal φ := by
  refine ENNReal.tsum_le_of_sum_range_le fun T => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hc t]
  exact ENNReal.ofReal_le_ofReal (h T)

omit mΩ in
/-- (helper) A harm in some round comes while the certificates hold, or they fail in some round. -/
theorem harm_split (S G : ℕ → Set Ω) :
    ⋃ t, S (t + 1) ⊆ (⋃ t, S (t + 1) ∩ G t) ∪ ⋃ t, (G t)ᶜ := by
  intro ω hω
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω
  by_cases hg : ω ∈ G t
  · exact Or.inl (Set.mem_iUnion.2 ⟨t, ht, hg⟩)
  · exact Or.inr (Set.mem_iUnion.2 ⟨t, hg⟩)

/-- (helper) From a bound in extended reals to one in reals, with the chance `δ` that the certificates fail. -/
theorem real_le_of_split [IsProbabilityMeasure μ] {H B C : Set Ω} (hHBC : H ⊆ B ∪ C) (b δ : ℝ) (hb : 0 ≤ b)
    (hB : μ B ≤ ENNReal.ofReal b) (hC : μ.real C ≤ δ) : μ.real H ≤ b + δ := by
  exact (measureReal_mono hHBC).trans ((measureReal_union_le B C).trans
    (add_le_add (ENNReal.toReal_le_of_le_ofReal hb hB) hC))

/-- (definition) Premise (H) at the potency `Γ`, fixed by the lasting facts `𝓕` (Section 11, "What the entry must be"):
in every round `t`, given those facts and what the bottleneck has observed (`𝓞 t`), a severe harm comes in the round
(`S (t + 1)`) while the certificates hold (`G t`) with chance at most `Γ x_t + w_t`. Here `x_t` is what the round's work
gives an attempt, per unit of potency (`ῑ_t Top_m(e_t)`), and `w_t` its charge for own errors. -/
def PremiseH (μ : Measure Ω) (𝓕 : MeasurableSpace Ω) (𝓞 : ℕ → MeasurableSpace Ω) (S G : ℕ → Set Ω) (Γ : Ω → ℝ)
    (x w : ℕ → Ω → ℝ) : Prop :=
  ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|𝓕 ⊔ 𝓞 t⟧) ω ≤ Γ ω * x t ω + w t ω

/-- (helper) A chance at most one, averaged over the facts: if on every path the true hazards of the rounds sum to at
most `φ`, a function of the facts, a harm comes while the certificates hold with chance at most the mean of `min(1, φ)`.
-/
theorem chance_le_mean_min [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w : ℕ → Ω → ℝ} (hΓm : Measurable Γ) (hxm : ∀ t, Measurable (x t)) (hwm : ∀ t, Measurable (w t))
    (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω) (hH : PremiseH μ 𝓕 𝓞 S G Γ x w) (φ : Ω → ℝ)
    (hφm : Measurable[𝓕] φ) (hφ : ∀ᵐ ω ∂μ, 0 ≤ φ ω)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, (Γ ω * x t ω + w t ω) ≤ φ ω) :
    μ (⋃ t, S (t + 1) ∩ G t) ≤ ENNReal.ofReal (∫ ω, min 1 (φ ω) ∂μ) := by
  set A : Set Ω := {ω | φ ω < 1} with hAd
  have hA𝓕 : MeasurableSet[𝓕] A := hφm measurableSet_Iio
  have hA : MeasurableSet A := h𝓕 A hA𝓕
  have hφm' : Measurable φ := hφm.mono h𝓕 le_rfl
  have hmin0 : ∀ᵐ ω ∂μ, 0 ≤ min 1 (φ ω) := hφ.mono fun ω h => le_min zero_le_one h
  have hint : Integrable (fun ω => min 1 (φ ω)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_const.min hφm').aestronglyMeasurable (hmin0.mono fun ω h => ?_)
    rw [Real.norm_of_nonneg h]; exact min_le_left _ _
  rw [ofReal_integral_eq_lintegral_ofReal hint hmin0, ← lintegral_add_compl _ hA]
  refine (measure_le_inter_add_sdiff μ _ A).trans (add_le_add ?_ ?_)
  · rw [Set.iUnion_inter]
    calc μ (⋃ t, S (t + 1) ∩ G t ∩ A) ≤ ∑' t, μ (S (t + 1) ∩ G t ∩ A) := measure_iUnion_le _
      _ ≤ ∑' t, ∫⁻ ω in A, ENNReal.ofReal (Γ ω * x t ω + w t ω) ∂μ :=
          tsum_le_tsum fun t => chance_le_charge (sup_le h𝓕 (h𝓞 t)) ((hS _).inter (hG t))
            (le_sup_left (a := 𝓕) (b := 𝓞 t) A hA𝓕) _ ((hH t).mono fun ω h _ => h)
      _ = ∫⁻ ω in A, ∑' t, ENNReal.ofReal (Γ ω * x t ω + w t ω) ∂μ :=
          (lintegral_tsum fun t => (((hΓm.mul (hxm t)).add (hwm t)).ennreal_ofReal).aemeasurable).symm
      _ ≤ ∫⁻ ω in A, ENNReal.ofReal (min 1 (φ ω)) ∂μ := by
          refine lintegral_mono_ae ((ae_restrict_iff' hA).2 (hcap.mono fun ω h hωA => ?_))
          rw [min_eq_right (le_of_lt hωA)]
          exact tsum_charge_le _ _ (fun t => add_nonneg (mul_nonneg (hΓ ω) (hx t ω)) (hw t ω)) h
  · calc μ ((⋃ t, S (t + 1) ∩ G t) \ A) ≤ μ Aᶜ := measure_mono fun ω h => h.2
      _ = ∫⁻ _ in Aᶜ, 1 ∂μ := by rw [lintegral_one, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ω in Aᶜ, ENNReal.ofReal (min 1 (φ ω)) ∂μ := by
          refine lintegral_mono_ae ((ae_restrict_iff' hA.compl).2 (ae_of_all _ fun ω h => ?_))
          rw [min_eq_left (not_lt.1 h), ENNReal.ofReal_one]

/-- **Entered once, with the charge for attempts set aside (Section 11).** Let (H) hold at the potency `Γ ≥ 0`, a
function of the lasting facts; let the entry stay at `γ > 0`, and let every path charge at most `L_att` for attempts, `∑
γ x_t ≤ L_att`, and at most `L_own` for own errors, `∑ w_t ≤ L_own`; and let the certificates ever fail with chance at
most `δ`. Then the chance of a severe harm, ever, is at most `E[min(1, (Γ/γ) L_att + L_own)] + δ`, and, `Γ` having a
mean, at most `(E[Γ]/γ) L_att + L_own + δ`. The charges may follow whatever was observed. -/
theorem entered_once [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w : ℕ → Ω → ℝ} (hΓm : Measurable[𝓕] Γ) (hxm : ∀ t, Measurable (x t)) (hwm : ∀ t, Measurable (w t))
    (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω) (hH : PremiseH μ 𝓕 𝓞 S G Γ x w)
    (γ Latt Lown δ : ℝ) (hγ : 0 < γ) (hatt : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, γ * x t ω ≤ Latt)
    (hown : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, w t ω ≤ Lown) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ ∫ ω, min 1 (Γ ω / γ * Latt + Lown) ∂μ + δ ∧
      (Integrable Γ μ → ∫ ω, min 1 (Γ ω / γ * Latt + Lown) ∂μ + δ ≤ (∫ ω, Γ ω ∂μ) / γ * Latt + Lown + δ) := by
  have hA0 : 0 ≤ Latt := by
    obtain ⟨ω, h⟩ := hatt.exists
    simpa using h 0
  have hO0 : 0 ≤ Lown := by
    obtain ⟨ω, h⟩ := hown.exists
    simpa using h 0
  have hφ0 : ∀ ω, 0 ≤ Γ ω / γ * Latt + Lown := fun ω =>
    add_nonneg (mul_nonneg (div_nonneg (hΓ ω) hγ.le) hA0) hO0
  have hφm : Measurable[𝓕] fun ω => Γ ω / γ * Latt + Lown :=
    ((hΓm.div_const γ).mul_const Latt).add_const Lown
  have h1 := chance_le_mean_min h𝓕 h𝓞 hS hG (hΓm.mono h𝓕 le_rfl) hxm hwm hΓ hx hw hH
    (fun ω => Γ ω / γ * Latt + Lown) hφm (ae_of_all _ hφ0) (by
      filter_upwards [hatt, hown] with ω ha ho T
      have h2 : ∑ t ∈ range T, (Γ ω * x t ω + w t ω) =
          Γ ω / γ * ∑ t ∈ range T, γ * x t ω + ∑ t ∈ range T, w t ω := by
        rw [sum_add_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun t _ => by field_simp
      rw [h2]
      exact add_le_add (mul_le_mul_of_nonneg_left (ha T) (div_nonneg (hΓ ω) hγ.le)) (ho T))
  refine ⟨real_le_of_split (harm_split S G) _ _ (integral_nonneg fun ω => le_min zero_le_one (hφ0 ω)) h1 hδ,
    fun hint => ?_⟩
  have hi : Integrable (fun ω => Γ ω / γ * Latt + Lown) μ :=
    ((hint.div_const γ).mul_const Latt).add (integrable_const Lown)
  have hi' : Integrable (fun ω => min 1 (Γ ω / γ * Latt + Lown)) μ := (integrable_const (1 : ℝ)).inf hi
  have h3 := integral_mono hi' hi fun ω => min_le_right _ _
  have h4 : ∫ ω, (Γ ω / γ * Latt + Lown) ∂μ = (∫ ω, Γ ω ∂μ) / γ * Latt + Lown := by
    rw [integral_add ((hint.div_const γ).mul_const Latt) (integrable_const Lown), integral_mul_const,
      integral_div, integral_const, probReal_univ, one_smul]
  linarith

/-- **An entry fixed at the mean is enough where attempts have a part of the allowance of their own (Section 11).**
Under the premises of `entered_once`, with an entry of at least the mean, `E[Γ] ≤ γ`, the chance of a severe harm, ever,
is at most `L_att + L_own + δ`. -/
theorem entered_at_the_mean [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w : ℕ → Ω → ℝ} (hΓm : Measurable[𝓕] Γ) (hxm : ∀ t, Measurable (x t)) (hwm : ∀ t, Measurable (w t))
    (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω) (hH : PremiseH μ 𝓕 𝓞 S G Γ x w)
    (γ Latt Lown δ : ℝ) (hγ : 0 < γ) (hatt : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, γ * x t ω ≤ Latt)
    (hown : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, w t ω ≤ Lown) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) (hint : Integrable Γ μ)
    (hmean : ∫ ω, Γ ω ∂μ ≤ γ) : μ.real (⋃ t, S (t + 1)) ≤ Latt + Lown + δ := by
  have h1 := entered_once h𝓕 h𝓞 hS hG hΓm hxm hwm hΓ hx hw hH γ Latt Lown δ hγ hatt hown hδ
  have hA0 : 0 ≤ Latt := by
    obtain ⟨ω, h⟩ := hatt.exists
    simpa using h 0
  have h2 := mul_le_mul_of_nonneg_right ((div_le_one hγ).2 hmean) hA0
  linarith [h1.1, h1.2 hint]

/-- **Entered once, with a cap on the sum alone (Section 11),** as in Section 5's ledger: under the premises of
`entered_once`, but with one cap, `∑ (γ x_t + w_t) ≤ L₀` on every path, the chance of a severe harm, ever, is at most
`E[min(1, max(1, Γ/γ) L₀)] + δ`, and, `Γ` having a mean, at most `E[max(1, Γ/γ)] L₀ + δ`. -/
theorem entered_once_sum_capped [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω}
    (h𝓕 : 𝓕 ≤ mΩ) (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t))
    (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ} {x w : ℕ → Ω → ℝ} (hΓm : Measurable[𝓕] Γ) (hxm : ∀ t, Measurable (x t))
    (hwm : ∀ t, Measurable (w t)) (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω)
    (hH : PremiseH μ 𝓕 𝓞 S G Γ x w) (γ L₀ δ : ℝ) (hγ : 0 < γ)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, (γ * x t ω + w t ω) ≤ L₀) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ ∫ ω, min 1 (max 1 (Γ ω / γ) * L₀) ∂μ + δ ∧
      (Integrable Γ μ → ∫ ω, min 1 (max 1 (Γ ω / γ) * L₀) ∂μ + δ ≤ (∫ ω, max 1 (Γ ω / γ) ∂μ) * L₀ + δ) := by
  have hL0 : 0 ≤ L₀ := by
    obtain ⟨ω, h⟩ := hcap.exists
    simpa using h 0
  have hφ0 : ∀ ω, 0 ≤ max 1 (Γ ω / γ) * L₀ := fun ω => mul_nonneg (zero_le_one.trans (le_max_left _ _)) hL0
  have hφm : Measurable[𝓕] fun ω => max 1 (Γ ω / γ) * L₀ :=
    (measurable_const.max (hΓm.div_const γ)).mul_const L₀
  have h1 := chance_le_mean_min h𝓕 h𝓞 hS hG (hΓm.mono h𝓕 le_rfl) hxm hwm hΓ hx hw hH
    (fun ω => max 1 (Γ ω / γ) * L₀) hφm (ae_of_all _ hφ0) (by
      filter_upwards [hcap] with ω h T
      calc ∑ t ∈ range T, (Γ ω * x t ω + w t ω)
          ≤ ∑ t ∈ range T, max 1 (Γ ω / γ) * (γ * x t ω + w t ω) := by
            refine sum_le_sum fun t _ => ?_
            have h2 : Γ ω * x t ω = Γ ω / γ * (γ * x t ω) := by field_simp
            have h3 := mul_le_mul_of_nonneg_right (le_max_right 1 (Γ ω / γ)) (mul_nonneg hγ.le (hx t ω))
            have h4 := mul_le_mul_of_nonneg_right (le_max_left 1 (Γ ω / γ)) (hw t ω)
            rw [h2, mul_add]; linarith
        _ = max 1 (Γ ω / γ) * ∑ t ∈ range T, (γ * x t ω + w t ω) := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h T) (zero_le_one.trans (le_max_left _ _)))
  refine ⟨real_le_of_split (harm_split S G) _ _ (integral_nonneg fun ω => le_min zero_le_one (hφ0 ω)) h1 hδ,
    fun hint => ?_⟩
  have hi : Integrable (fun ω => max 1 (Γ ω / γ) * L₀) μ :=
    ((integrable_const (1 : ℝ)).sup (hint.div_const γ)).mul_const L₀
  have hi' : Integrable (fun ω => min 1 (max 1 (Γ ω / γ) * L₀)) μ := (integrable_const (1 : ℝ)).inf hi
  have h3 := integral_mono hi' hi fun ω => min_le_right _ _
  rw [integral_mul_const] at h3
  linarith

/-- **For an entry at the mean the factor is below two (Section 11).** If `Γ ≥ 0` and `E[Γ] ≤ γ`, `γ > 0`, then
`E[max(1, Γ/γ)] < 2`: the bound of `entered_once_sum_capped` is below `2 L₀ + δ` for `L₀ > 0`. -/
theorem sum_capped_lt_two [IsProbabilityMeasure μ] (Γ : Ω → ℝ) (hΓ : ∀ ω, 0 ≤ Γ ω) (hint : Integrable Γ μ) (γ : ℝ)
    (hγ : 0 < γ) (hmean : ∫ ω, Γ ω ∂μ ≤ γ) : ∫ ω, max 1 (Γ ω / γ) ∂μ < 2 := by
  have hy : Integrable (fun ω => Γ ω / γ) μ := hint.div_const γ
  have h1 : ∫ ω, max 1 (Γ ω / γ) ∂μ + ∫ ω, min 1 (Γ ω / γ) ∂μ = 1 + (∫ ω, Γ ω ∂μ) / γ := by
    rw [← integral_add (f := fun ω => max 1 (Γ ω / γ)) (g := fun ω => min 1 (Γ ω / γ))
      ((integrable_const (1 : ℝ)).sup hy) ((integrable_const (1 : ℝ)).inf hy)]
    have h2 : ∀ ω, max 1 (Γ ω / γ) + min 1 (Γ ω / γ) = 1 + Γ ω / γ := fun ω => max_add_min _ _
    simp only [h2]
    rw [integral_add (integrable_const _) hy, integral_div, integral_const, probReal_univ, one_smul]
  have h3 : (∫ ω, Γ ω ∂μ) / γ ≤ 1 := (div_le_one hγ).2 hmean
  have h4 : ∀ ω, 0 ≤ min 1 (Γ ω / γ) := fun ω => le_min zero_le_one (div_nonneg (hΓ ω) hγ.le)
  rcases (integral_nonneg h4 : 0 ≤ ∫ ω, min 1 (Γ ω / γ) ∂μ).lt_or_eq with h5 | h5
  · linarith
  · have h6 := (integral_eq_zero_iff_of_nonneg h4 ((integrable_const (1 : ℝ)).inf hy)).1 h5.symm
    have h7 : ∫ ω, max 1 (Γ ω / γ) ∂μ = 1 := by
      have h8 : (fun ω => max 1 (Γ ω / γ)) =ᵐ[μ] fun _ => (1 : ℝ) := by
        filter_upwards [h6] with ω h
        have h9 : min 1 (Γ ω / γ) = 0 := h
        rcases min_choice 1 (Γ ω / γ) with h10 | h10
        · rw [h9] at h10; exact absurd h10 zero_ne_one
        · rw [← h10, h9]; exact max_eq_left zero_le_one
      rw [integral_congr_ae h8, integral_const, probReal_univ, one_smul]
    rw [h7]; norm_num

/-- (helper) Averaging against a factor that `m` knows, the potency may be replaced by its mean given `m`. -/
theorem lintegral_mul_mean [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (f : Ω → ENNReal)
    (hf : Measurable[m] f) (Γ : Ω → ℝ) (hΓm : Measurable Γ) (hΓ : ∀ ω, 0 ≤ Γ ω) (hint : Integrable Γ μ) :
    ∫⁻ ω, ENNReal.ofReal (Γ ω) * f ω ∂μ = ∫⁻ ω, ENNReal.ofReal ((μ[Γ|m]) ω) * f ω ∂μ := by
  have hc0 : 0 ≤ᵐ[μ] μ[Γ|m] := condExp_nonneg (ae_of_all _ hΓ)
  have hcm : Measurable (μ[Γ|m]) := (stronglyMeasurable_condExp.mono hm).measurable
  have h1 : (μ.withDensity fun ω => ENNReal.ofReal (Γ ω)).trim hm =
      (μ.withDensity fun ω => ENNReal.ofReal ((μ[Γ|m]) ω)).trim hm := by
    refine @Measure.ext _ m _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, withDensity_apply _ (hm s hs),
      withDensity_apply _ (hm s hs), ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ hΓ),
      ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn (ae_restrict_of_ae hc0),
      setIntegral_condExp hm hint hs]
  have h2 : ∀ g : Ω → ℝ, Measurable g → ∫⁻ ω, ENNReal.ofReal (g ω) * f ω ∂μ =
      ∫⁻ ω, f ω ∂((μ.withDensity fun ω => ENNReal.ofReal (g ω)).trim hm) := by
    intro g hg
    rw [lintegral_trim hm hf, lintegral_withDensity_eq_lintegral_mul _ hg.ennreal_ofReal (hf.mono hm le_rfl)]
    rfl
  rw [h2 Γ hΓm, h2 _ hcm, h1]

/-- **Entered anew each round (Section 11).** Let (H) hold at the potency `Γ ≥ 0`, which has a mean, given the lasting
facts and what the bottleneck has observed, and let each round's exposure `x_t` be set from what has been observed, as
the ledger sets it (Section 5). If each round's entry `γ_t` is at least the mean of `Γ` given that, the round charges
`γ_t x_t + w_t`, the charges sum to at most `L₀` on every path, and the certificates ever fail with chance at most `δ`,
then the chance of a severe harm, ever, is at most `L₀ + δ`. -/
theorem entered_anew [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w γt : ℕ → Ω → ℝ} (hΓm : Measurable Γ) (hxm : ∀ t, Measurable[𝓞 t] (x t)) (hwm : ∀ t, Measurable (w t))
    (hγm : ∀ t, Measurable (γt t)) (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω)
    (hint : Integrable Γ μ) (hH : PremiseH μ 𝓕 𝓞 S G Γ x w) (hentry : ∀ t, ∀ᵐ ω ∂μ, (μ[Γ|𝓞 t]) ω ≤ γt t ω) (L₀ δ : ℝ)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, (γt t ω * x t ω + w t ω) ≤ L₀) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ L₀ + δ := by
  have hL0 : 0 ≤ L₀ := by
    obtain ⟨ω, h⟩ := hcap.exists
    simpa using h 0
  have hxm' : ∀ t, Measurable (x t) := fun t => (hxm t).mono (h𝓞 t) le_rfl
  have hγ0 : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ γt t ω := by
    refine ae_all_iff.2 fun t => ?_
    filter_upwards [hentry t, (condExp_nonneg (ae_of_all _ hΓ) : 0 ≤ᵐ[μ] μ[Γ|𝓞 t])] with ω h1 h2
    exact le_trans h2 h1
  have h1 : ∀ t, μ (S (t + 1) ∩ G t) ≤ ∫⁻ ω, ENNReal.ofReal (γt t ω * x t ω + w t ω) ∂μ := by
    intro t
    have h2 := chance_le_charge (sup_le h𝓕 (h𝓞 t)) ((hS (t + 1)).inter (hG t)) MeasurableSet.univ
      (fun ω => Γ ω * x t ω + w t ω) ((hH t).mono fun ω h _ => h)
    rw [Set.inter_univ, Measure.restrict_univ] at h2
    refine h2.trans ?_
    have h3 : ∀ ω, ENNReal.ofReal (Γ ω * x t ω + w t ω) =
        ENNReal.ofReal (Γ ω) * ENNReal.ofReal (x t ω) + ENNReal.ofReal (w t ω) := fun ω => by
      rw [ENNReal.ofReal_add (mul_nonneg (hΓ ω) (hx t ω)) (hw t ω), ENNReal.ofReal_mul (hΓ ω)]
    simp only [h3]
    rw [lintegral_add_right _ (hwm t).ennreal_ofReal,
      lintegral_mul_mean (h𝓞 t) (fun ω => ENNReal.ofReal (x t ω)) (hxm t).ennreal_ofReal Γ hΓm hΓ hint,
      ← lintegral_add_right _ (hwm t).ennreal_ofReal]
    refine lintegral_mono_ae ?_
    filter_upwards [hentry t, hγ0] with ω h4 h5
    rw [ENNReal.ofReal_add (mul_nonneg (h5 t) (hx t ω)) (hw t ω), ENNReal.ofReal_mul (h5 t)]
    gcongr
  refine real_le_of_split (harm_split S G) L₀ δ hL0 ?_ hδ
  calc μ (⋃ t, S (t + 1) ∩ G t) ≤ ∑' t, μ (S (t + 1) ∩ G t) := measure_iUnion_le _
    _ ≤ ∑' t, ∫⁻ ω, ENNReal.ofReal (γt t ω * x t ω + w t ω) ∂μ := tsum_le_tsum h1
    _ = ∫⁻ ω, ∑' t, ENNReal.ofReal (γt t ω * x t ω + w t ω) ∂μ :=
        (lintegral_tsum fun t => (((hγm t).mul (hxm' t)).add (hwm t)).ennreal_ofReal.aemeasurable).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal L₀ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hcap, hγ0] with ω h h0
        exact tsum_charge_le _ _ (fun t => add_nonneg (mul_nonneg (h0 t) (hx t ω)) (hw t ω)) h
    _ = ENNReal.ofReal L₀ := by rw [lintegral_const, measure_univ, mul_one]

/-! ### 5b. Section 11: evidence that lowers an entry -/

/-- **Without a prior, any number of tests (Section 11).** Let the runs of tests be indexed by a countable `ι`, a repeat
on the same level included: `Has i` says that the level tested in run `i` has the capability (a lasting fact, which
nobody need know or judge), and `Nothing i` that the run shows nothing. Each run misses a capability that is there with
chance at most `x_i`, and the reserves `x_i` have a finite sum. In round `t` the potency is at most `Γ_t`, given the
facts and what has been observed (`m t`), and the entry is `e_t`; the premise on the entries is that one is too low,
`Γ_t > e_t`, only where some run has missed. The rounds charge at most `L` on every path, own errors included, and the
certificates ever fail with chance at most `δ`. Then the chance of a severe harm, ever, is at most `L + ∑ x_i + δ`. -/
theorem reserve_first [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] {m : ℕ → MeasurableSpace Ω}
    (hm : ∀ t, m t ≤ mΩ)
    {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ e x w : ℕ → Ω → ℝ}
    (hΓm : ∀ t, Measurable[m t] (Γ t)) (hem : ∀ t, Measurable[m t] (e t)) (hxm : ∀ t, Measurable (x t))
    (hwm : ∀ t, Measurable (w t)) (he : ∀ t ω, 0 ≤ e t ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω)
    (hH : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|m t⟧) ω ≤ Γ t ω * x t ω + w t ω) (Has Nothing : ι → Set Ω) (xm : ι → ℝ)
    (hxm0 : ∀ i, 0 ≤ xm i) (hsum : Summable xm) (hmiss : ∀ i, μ (Nothing i ∩ Has i) ≤ ENNReal.ofReal (xm i) * μ (Has i))
    (hentry : ∀ᵐ ω ∂μ, (∀ i, ω ∉ Nothing i ∩ Has i) → ∀ t, Γ t ω ≤ e t ω) (L δ : ℝ)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, (e t ω * x t ω + w t ω) ≤ L) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ L + ∑' i, xm i + δ := by
  have hL0 : 0 ≤ L := by
    obtain ⟨ω, h⟩ := hcap.exists
    simpa using h 0
  let A : ℕ → Set Ω := fun t => {ω | Γ t ω ≤ e t ω}
  have hA : ∀ t, MeasurableSet[m t] (A t) := fun t => @measurable_le_set Ω (m t) _ _ (hΓm t) (hem t)
  have h1 : μ (⋃ t, S (t + 1) ∩ G t ∩ A t) ≤ ENNReal.ofReal L := by
    calc μ (⋃ t, S (t + 1) ∩ G t ∩ A t) ≤ ∑' t, μ (S (t + 1) ∩ G t ∩ A t) := measure_iUnion_le _
      _ ≤ ∑' t, ∫⁻ ω, ENNReal.ofReal (e t ω * x t ω + w t ω) ∂μ := by
          refine tsum_le_tsum fun t => ?_
          refine (chance_le_charge (hm t) ((hS _).inter (hG t)) (hA t) (fun ω => e t ω * x t ω + w t ω)
            ((hH t).mono fun ω h hωA => h.trans ?_)).trans (setLIntegral_le_lintegral _ _)
          have h2 : Γ t ω * x t ω ≤ e t ω * x t ω := mul_le_mul_of_nonneg_right hωA (hx t ω)
          linarith
      _ = ∫⁻ ω, ∑' t, ENNReal.ofReal (e t ω * x t ω + w t ω) ∂μ :=
          (lintegral_tsum fun t =>
            ((((hem t).mono (hm t) le_rfl).mul (hxm t)).add (hwm t)).ennreal_ofReal.aemeasurable).symm
      _ ≤ ∫⁻ _, ENNReal.ofReal L ∂μ := by
          refine lintegral_mono_ae (hcap.mono fun ω h => ?_)
          exact tsum_charge_le _ _ (fun t => add_nonneg (mul_nonneg (he t ω) (hx t ω)) (hw t ω)) h
      _ = ENNReal.ofReal L := by rw [lintegral_const, measure_univ, mul_one]
  have h2 : μ (⋃ i, Nothing i ∩ Has i) ≤ ENNReal.ofReal (∑' i, xm i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hxm0 hsum]
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun i => (hmiss i).trans ?_)
    exact mul_le_of_le_one_right' prob_le_one
  have h3 : (⋃ t, S (t + 1) : Set Ω) ≤ᵐ[μ]
      ((⋃ t, S (t + 1) ∩ G t ∩ A t) ∪ ⋃ i, Nothing i ∩ Has i) ∪ ⋃ t, (G t)ᶜ := by
    filter_upwards [hentry] with ω h hω
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω
    by_cases hg : ω ∈ G t
    · by_cases hmis : ∃ i, ω ∈ Nothing i ∩ Has i
      · exact Or.inl (Or.inr (Set.mem_iUnion.2 hmis))
      · push Not at hmis
        exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨t, ⟨ht, hg⟩, h hmis t⟩))
    · exact Or.inr (Set.mem_iUnion.2 ⟨t, hg⟩)
  have h4 : 0 ≤ ∑' i, xm i := tsum_nonneg hxm0
  have h5 : μ.real (⋃ t, S (t + 1)) ≤
      μ.real (((⋃ t, S (t + 1) ∩ G t ∩ A t) ∪ ⋃ i, Nothing i ∩ Has i) ∪ ⋃ t, (G t)ᶜ) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h3)
  have h6 := measureReal_union_le (μ := μ) ((⋃ t, S (t + 1) ∩ G t ∩ A t) ∪ ⋃ i, Nothing i ∩ Has i) (⋃ t, (G t)ᶜ)
  have h7 := measureReal_union_le (μ := μ) (⋃ t, S (t + 1) ∩ G t ∩ A t) (⋃ i, Nothing i ∩ Has i)
  have h8 := ENNReal.toReal_le_of_le_ofReal hL0 h1
  have h9 := ENNReal.toReal_le_of_le_ofReal h4 h2
  simp only [measureReal_def] at h5 h6 h7 hδ ⊢
  linarith

/-- **Without a prior, one level (Section 11).** A level is tested before it works. With the capability its potency is
at most `γ₀`, without it at most `γ₁`, given the facts and what has been observed. The test misses a capability that is
there with chance at most `x_miss`. The level enters at `γ₁` if the test shows nothing and at `γ₀` otherwise, and the
rounds charge at most `L` on every path. Then whatever the level can do (`Has`, a fact on which no judgment is taken)
the chance of a severe harm, ever, is at most `L + x_miss + δ`: the allowance less the reserve. -/
theorem reserve_first_one_level [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω} (hm : ∀ t, m t ≤ mΩ)
    {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ} {x w : ℕ → Ω → ℝ}
    (hΓm : ∀ t, Measurable[m t] Γ) (hxm : ∀ t, Measurable (x t)) (hwm : ∀ t, Measurable (w t))
    (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω)
    (hH : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|m t⟧) ω ≤ Γ ω * x t ω + w t ω) (Has Nothing : Set Ω)
    [DecidablePred (· ∈ Nothing)]
    (hNm : ∀ t, MeasurableSet[m t] Nothing) (γ₀ γ₁ xmiss : ℝ) (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁)
    (hΓ₀ : ∀ ω, Γ ω ≤ γ₀) (hΓ₁ : ∀ ω, ω ∉ Has → Γ ω ≤ γ₁) (hx0 : 0 ≤ xmiss)
    (hmiss : μ (Nothing ∩ Has) ≤ ENNReal.ofReal xmiss * μ Has) (L δ : ℝ)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, ((if ω ∈ Nothing then γ₁ else γ₀) * x t ω + w t ω) ≤ L)
    (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) : μ.real (⋃ t, S (t + 1)) ≤ L + xmiss + δ := by
  have h := reserve_first (ι := Unit) (μ := μ) hm hS hG (Γ := fun _ => Γ)
    (e := fun _ ω => if ω ∈ Nothing then γ₁ else γ₀) (x := x) (w := w) hΓm
    (fun t => @measurable_two_values Ω (m t) _ _ (hNm t) γ₁ γ₀) hxm hwm
    (fun t ω => by split_ifs <;> assumption) hx hw hH (fun _ => Has) (fun _ => Nothing) (fun _ => xmiss)
    (fun _ => hx0) (Summable.of_finite) (fun _ => hmiss) (ae_of_all _ fun ω hω _ => by
      split_ifs with h1
      · exact hΓ₁ ω fun h2 => hω () ⟨h1, h2⟩
      · exact hΓ₀ ω) L δ hcap hδ
  simpa using h

/-- **With a prior, the mean (Section 11).** Let the potency be at most `γ₀` if the level has the capability and at most
`γ₁` if not. Given anything observed, `m`, its mean is at most `π γ₀ + (1 − π) γ₁`, with `π` the chance, given that,
that the level has the capability. -/
theorem mean_with_prior [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (Γ : Ω → ℝ) (hint : Integrable Γ μ)
    (Has : Set Ω) (hHas : MeasurableSet Has) (γ₀ γ₁ : ℝ) (h₀ : ∀ ω ∈ Has, Γ ω ≤ γ₀) (h₁ : ∀ ω, ω ∉ Has → Γ ω ≤ γ₁) :
    ∀ᵐ ω ∂μ, (μ[Γ|m]) ω ≤ (μ⟦Has|m⟧) ω * γ₀ + (1 - (μ⟦Has|m⟧) ω) * γ₁ := by
  have hi : Integrable (Has.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hHas
  have h2 : Γ ≤ᵐ[μ] (fun _ => γ₁) + (γ₀ - γ₁) • Has.indicator fun _ => (1 : ℝ) := by
    refine ae_of_all _ fun ω => ?_
    by_cases h : ω ∈ Has
    · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_mem h, smul_eq_mul]
      linarith [h₀ ω h]
    · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_notMem h, smul_eq_mul]
      linarith [h₁ ω h]
  filter_upwards [condExp_mono (m := m) hint ((integrable_const γ₁).add (hi.smul (γ₀ - γ₁))) h2,
    condExp_add (integrable_const γ₁) (hi.smul (γ₀ - γ₁)) m,
    condExp_smul (μ := μ) (γ₀ - γ₁) (Has.indicator fun _ => (1 : ℝ)) m] with ω h3 h4 h5
  rw [h4, Pi.add_apply, h5, condExp_const hm, Pi.smul_apply, smul_eq_mul] at h3
  linarith

/-- **Entering that mean each round is enough (Section 11),** in the first of the three ways: with `π_t` the chance,
given what has been observed before round `t`, that the level has the capability, an entry of `π_t γ₀ + (1 − π_t) γ₁` in
every round, and charges of at most `L₀` on every path, the chance of a severe harm, ever, is at most `L₀ + δ`. -/
theorem enter_the_mean [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w : ℕ → Ω → ℝ} (hΓm : Measurable Γ) (hxm : ∀ t, Measurable[𝓞 t] (x t)) (hwm : ∀ t, Measurable (w t))
    (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω) (hint : Integrable Γ μ)
    (hH : PremiseH μ 𝓕 𝓞 S G Γ x w) (Has : Set Ω) (hHas : MeasurableSet Has) (γ₀ γ₁ : ℝ) (h₀ : ∀ ω ∈ Has, Γ ω ≤ γ₀)
    (h₁ : ∀ ω, ω ∉ Has → Γ ω ≤ γ₁) (L₀ δ : ℝ)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T,
      (((μ⟦Has|𝓞 t⟧) ω * γ₀ + (1 - (μ⟦Has|𝓞 t⟧) ω) * γ₁) * x t ω + w t ω) ≤ L₀) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ L₀ + δ := by
  have hπ : ∀ t, Measurable (μ⟦Has|𝓞 t⟧) := fun t => (stronglyMeasurable_condExp.mono (h𝓞 t)).measurable
  exact entered_anew h𝓕 h𝓞 hS hG hΓm hxm hwm
    (fun t => ((hπ t).mul_const γ₀).add ((measurable_const.sub (hπ t)).mul_const γ₁)) hΓ hx hw hint hH
    (fun t => mean_with_prior (h𝓞 t) Γ hint Has hHas γ₀ γ₁ h₀ h₁) L₀ δ hcap hδ

/-- **What the test does to the odds (Section 11, by Bayes' rule).** Let the test show nothing with chance at most
`x_miss` where the capability is there, and show one that is not there with chance at most `x_false < 1`. If the prior
chance `p` of the capability is below one, the chance `π` after a test that showed nothing has odds `π/(1 − π)` of at
most `(p/(1 − p)) · x_miss/(1 − x_false)`. -/
theorem bayes_odds [IsProbabilityMeasure μ] (Has Nothing : Set Ω) (hHas : MeasurableSet Has)
    (hN : MeasurableSet Nothing)
    (xmiss xfalse : ℝ) (hxf : xfalse < 1) (hp : μ.real Has < 1) (hmiss : μ.real (Nothing ∩ Has) ≤ xmiss * μ.real Has)
    (hfalse : μ.real (Nothingᶜ ∩ Hasᶜ) ≤ xfalse * μ.real Hasᶜ) :
    (μ[|Nothing]).real Has / (1 - (μ[|Nothing]).real Has) ≤
      μ.real Has / (1 - μ.real Has) * (xmiss / (1 - xfalse)) := by
  have h1 : μ.real Hasᶜ = 1 - μ.real Has := probReal_compl_eq_one_sub hHas
  have h2 : μ.real (Nothing ∩ Hasᶜ) + μ.real (Nothingᶜ ∩ Hasᶜ) = μ.real Hasᶜ := by
    rw [Set.inter_comm Nothing, Set.inter_comm Nothingᶜ, ← Set.sdiff_eq]
    exact measureReal_inter_add_sdiff hN
  have h3 : (1 - xfalse) * (1 - μ.real Has) ≤ μ.real (Nothing ∩ Hasᶜ) := by rw [← h1]; linarith
  have h4 : 0 < (1 - xfalse) * (1 - μ.real Has) := mul_pos (by linarith) (by linarith)
  have h5 : μ.real (Nothing ∩ Has) + μ.real (Nothing ∩ Hasᶜ) = μ.real Nothing := by
    rw [← Set.sdiff_eq]; exact measureReal_inter_add_sdiff hHas
  have h6 : 0 ≤ μ.real (Nothing ∩ Has) := measureReal_nonneg
  have h7 : 0 < μ.real Nothing := by linarith
  have h8 : (μ[|Nothing]).real Has = μ.real (Nothing ∩ Has) / μ.real Nothing := by
    rw [measureReal_def, cond_apply hN, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]; rfl
  have h9 : (μ[|Nothing]).real Has / (1 - (μ[|Nothing]).real Has) = μ.real (Nothing ∩ Has) / μ.real (Nothing ∩ Hasᶜ) :=
    by
    have h10 : μ.real (Nothing ∩ Hasᶜ) ≠ 0 := by linarith
    have h11 : 1 - μ.real (Nothing ∩ Has) / μ.real Nothing = μ.real (Nothing ∩ Hasᶜ) / μ.real Nothing := by
      rw [eq_div_iff h7.ne', sub_mul, div_mul_cancel₀ _ h7.ne']; linarith
    rw [h8, h11]
    field_simp
  rw [h9, div_mul_div_comm]
  calc μ.real (Nothing ∩ Has) / μ.real (Nothing ∩ Hasᶜ) ≤ μ.real (Nothing ∩ Has) / ((1 - xfalse) * (1 - μ.real Has)) :=
        div_le_div_of_nonneg_left h6 h4 h3
    _ ≤ μ.real Has * xmiss / ((1 - μ.real Has) * (1 - xfalse)) := by
        rw [mul_comm (1 - xfalse), mul_comm (μ.real Has)]
        exact div_le_div_of_nonneg_right hmiss (by linarith)

/-- **A level that starts at one stays there (Section 11).** If the capability is held certain before the test, no
result of positive chance moves it. -/
theorem certain_stays [IsProbabilityMeasure μ] (Has Nothing : Set Ω) (hHas : MeasurableSet Has)
    (hN : MeasurableSet Nothing)
    (hp : μ.real Has = 1) (hpos : μ Nothing ≠ 0) : (μ[|Nothing]).real Has = 1 := by
  have h1 : μ Hasᶜ = 0 := by
    have h2 : μ.real Hasᶜ = 0 := by rw [probReal_compl_eq_one_sub hHas, hp, sub_self]
    exact (measureReal_eq_zero_iff).1 h2
  have h3 : μ (Nothing ∩ Has) = μ Nothing := by
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    calc μ Nothing ≤ μ (Nothing ∩ Has) + μ (Nothing \ Has) := measure_le_inter_add_sdiff μ _ _
      _ ≤ μ (Nothing ∩ Has) + μ Hasᶜ := by gcongr; exact fun ω h => h.2
      _ = _ := by rw [h1, add_zero]
  rw [measureReal_def, cond_apply hN, h3, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), ENNReal.toReal_one]

/-- **If a level without the capability cannot do the harm (Section 11).** Let `γ₁ = 0`, so that the potency is `0`
unless the level has the capability, a lasting fact of chance `π_can` under the law `μ` that holds after the test. A
reserve of `π_can`, entered whole, covers the level's attempts at any volume of work: the exposures `x_t` have no cap,
and the chance of a severe harm, ever, is at most `π_can + L_own + δ`, with `L_own` the most that a path charges for own
errors. -/
theorem reserve_the_chance [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w : ℕ → Ω → ℝ} (hwm : ∀ t, Measurable (w t)) (hw : ∀ t ω, 0 ≤ w t ω) (hH : PremiseH μ 𝓕 𝓞 S G Γ x w)
    (Has : Set Ω)
    (hHas : MeasurableSet[𝓕] Has) (h₁ : ∀ ω, ω ∉ Has → Γ ω = 0) (Lown δ : ℝ)
    (hown : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, w t ω ≤ Lown) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ μ.real Has + Lown + δ := by
  have hO0 : 0 ≤ Lown := by
    obtain ⟨ω, h⟩ := hown.exists
    simpa using h 0
  refine real_le_of_split (harm_split S G) _ _ (add_nonneg measureReal_nonneg hO0) ?_ hδ
  rw [ENNReal.ofReal_add measureReal_nonneg hO0, ofReal_measureReal, add_comm]
  refine (measure_le_inter_add_sdiff μ _ Hasᶜ).trans (add_le_add ?_ (measure_mono fun ω h => not_not.1 h.2))
  rw [Set.iUnion_inter]
  calc μ (⋃ t, S (t + 1) ∩ G t ∩ Hasᶜ) ≤ ∑' t, μ (S (t + 1) ∩ G t ∩ Hasᶜ) := measure_iUnion_le _
    _ ≤ ∑' t, ∫⁻ ω, ENNReal.ofReal (w t ω) ∂μ := by
        refine tsum_le_tsum fun t => (chance_le_charge (sup_le h𝓕 (h𝓞 t)) ((hS _).inter (hG t))
          (le_sup_left (a := 𝓕) (b := 𝓞 t) _ hHas.compl) (w t) ((hH t).mono fun ω h hωA => ?_)).trans
            (setLIntegral_le_lintegral _ _)
        rw [h₁ ω hωA, zero_mul, zero_add] at h
        exact h
    _ = ∫⁻ ω, ∑' t, ENNReal.ofReal (w t ω) ∂μ := (lintegral_tsum fun t => (hwm t).ennreal_ofReal.aemeasurable).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal Lown ∂μ := lintegral_mono_ae (hown.mono fun ω h => tsum_charge_le _ _ (fun t => hw t ω) h)
    _ = ENNReal.ofReal Lown := by rw [lintegral_const, measure_univ, mul_one]

/-- **One chance in a hundred (Section S5.11).** Read `10⁻⁷` a call as one chance in `100` that the level can do the
harm, and then `10⁻⁵` a call. After `900000` escaped calls the charges by the call reach `9/100`, and the chance itself,
`1/100` times that of a harm in as many independent calls, is below `1/100`. -/
theorem worked_one_in_a_hundred :
    (1 / 100 : ℝ) * (1 / 10 ^ 5) = 1 / 10 ^ 7 ∧ (900000 : ℝ) * (1 / 10 ^ 7) = 9 / 100 ∧
      (1 / 100 : ℝ) * (1 - (1 - 1 / 10 ^ 5) ^ 900000) < 1 / 100 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h : ∀ n : ℕ, (1 / 100 : ℝ) * (1 - (1 - 1 / 10 ^ 5) ^ n) < 1 / 100 := by
    intro n
    have h1 : (0 : ℝ) < (1 - 1 / 10 ^ 5) ^ n := pow_pos (by norm_num) n
    linarith
  exact h _

end Entry

/-! ### 6. Section 11: only ratios matter where hazards are linear -/

/-- **Linear hazards scale (Section 11).** Let the hazard of a choice `x` be a sum of terms each linear in one
parameter, the potency or an own hazard: `∑ c x k · p k`, with coefficients (escape bounds, shares, demands, exposures)
held fixed. Multiplying every parameter by `r` multiplies every hazard by `r`. -/
theorem linear_scales {X K : Type*} [Fintype K] (c : X → K → ℝ) (p : K → ℝ) (r : ℝ) (x : X) :
    ∑ k, c x k * (r * p k) = r * ∑ k, c x k * p k := by
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- **The hazard of Section 10 scales too (Section 11).** `H_λ`, with the worst `m` parties counted, is multiplied by
`r ≥ 0` when the potency and every own hazard, inside and outside, are. -/
theorem risk_scales {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib r : ℝ) (hr : 0 ≤ r) (lam u uo D e : ι → ℝ) :
    Veil.riskHazard m (r * g) ib lam (fun p => r * u p) (fun p => r * uo p) D e =
      r * Veil.riskHazard m g ib lam u uo D e := by
  unfold Veil.riskHazard
  rw [mul_add, ← Veil.topSum_smul m _ r hr, mul_sum]
  congr 1
  · congr 1
    funext p; ring
  · exact sum_congr rfl fun p _ => by ring

/-- **Only ratios matter where hazards are linear (Section 11).** Let every hazard compared, and the allowance or
allotment `h`, be multiplied by one `r > 0` (`linear_scales` and `risk_scales` give this for the hazards when the
potency and every own hazard are). Then nothing that the regime reads off them changes: which plans of a set are least;
the largest common cap that meets the allotment; the least number of authorizers and the least deposit that do; and the
number of rounds that the allowance pays for. The text's premise that every chance stays at most one is what makes the
scaled numbers hazards; the proof does not use it. -/
theorem ratios_only {X : Type*} (H H' : X → ℝ) (r h : ℝ) (hr : 0 < r) (hH : ∀ x, H' x = r * H x) :
    (∀ (P : Set X) (x : X), (x ∈ P ∧ ∀ y ∈ P, H' x ≤ H' y) ↔ (x ∈ P ∧ ∀ y ∈ P, H x ≤ H y)) ∧
      (∀ (plan : ℝ → X) (θ : ℝ), IsGreatest {θ | H' (plan θ) ≤ r * h} θ ↔ IsGreatest {θ | H (plan θ) ≤ h} θ) ∧
      (∀ (plan : ℕ → X) (k : ℕ), IsLeast {k | H' (plan k) ≤ r * h} k ↔ IsLeast {k | H (plan k) ≤ h} k) ∧
      (∀ (plan : ℝ → X) (b : ℝ), IsLeast {b | H' (plan b) ≤ r * h} b ↔ IsLeast {b | H (plan b) ≤ h} b) ∧
      ∀ (plan : ℕ → X) (T : ℕ), IsGreatest {T | ∑ t ∈ range T, H' (plan t) ≤ r * h} T ↔
        IsGreatest {T | ∑ t ∈ range T, H (plan t) ≤ h} T := by
  have h1 : ∀ x y, H' x ≤ H' y ↔ H x ≤ H y := fun x y => by rw [hH, hH, mul_le_mul_iff_right₀ hr]
  have h2 : ∀ x, H' x ≤ r * h ↔ H x ≤ h := fun x => by rw [hH, mul_le_mul_iff_right₀ hr]
  have h3 : ∀ (plan : ℕ → X) T, ∑ t ∈ range T, H' (plan t) ≤ r * h ↔ ∑ t ∈ range T, H (plan t) ≤ h := by
    intro plan T
    simp only [hH]
    rw [← mul_sum, mul_le_mul_iff_right₀ hr]
  refine ⟨fun P x => ?_, fun plan θ => ?_, fun plan k => ?_, fun plan b => ?_, fun plan T => ?_⟩
  · simp only [h1]
  · simp only [h2]
  · simp only [h2]
  · simp only [h2]
  · simp only [h3]

/-! ### 7. Section 14.8: a regime and its strongest rival -/

section Rival

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **What a regime bounds (Section 14.8).** Count each severe harm in one place. *Entered work:* in round `t`, given
what has been observed, a harm comes while the entries hold (`G t`) with chance at most the entry `a_t`; the entries sum
to at most `W` on every path; and one is ever too low with chance at most `δ`. *Escaped work:* decision `j`, entered
nowhere or taken past the ceiling, brings the harm `E j`, whose chance given the past `𝓗 j` is a function on the space,
and `h_esc` is at least the expected sum of those chances. *A captured gate:* the gate is captured and a severe harm
follows (`C`) with chance at most `h_cap`. Then the chance of a severe harm, ever, is at most `δ + W + h_esc + h_cap`.
-/
theorem four_part_bound [IsProbabilityMeasure μ] {𝓞 𝓗 : ℕ → MeasurableSpace Ω} (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) (h𝓗 : ∀ j, 𝓗 j ≤ mΩ)
    {S G E : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) (hE : ∀ j, MeasurableSet (E j))
    (C : Set Ω) (a : ℕ → Ω → ℝ) (ham : ∀ t, Measurable (a t)) (ha : ∀ t ω, 0 ≤ a t ω) (δ W hesc hcap : ℝ)
    (hcov : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|𝓞 t⟧) ω ≤ a t ω) (hW : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, a t ω ≤ W)
    (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) (hesc0 : 0 ≤ hesc)
    (hE' : ∫⁻ ω, ∑' j, ENNReal.ofReal ((μ⟦E j|𝓗 j⟧) ω) ∂μ ≤ ENNReal.ofReal hesc) (hC : μ.real C ≤ hcap) :
    μ.real ((⋃ t, S (t + 1)) ∪ (⋃ j, E j) ∪ C) ≤ δ + W + hesc + hcap := by
  have hW0 : 0 ≤ W := by
    obtain ⟨ω, h⟩ := hW.exists
    simpa using h 0
  have h1 : μ (⋃ t, S (t + 1) ∩ G t) ≤ ENNReal.ofReal W := by
    calc μ (⋃ t, S (t + 1) ∩ G t) ≤ ∑' t, μ (S (t + 1) ∩ G t) := measure_iUnion_le _
      _ ≤ ∑' t, ∫⁻ ω, ENNReal.ofReal (a t ω) ∂μ := by
          refine tsum_le_tsum fun t => ?_
          have h2 := chance_le_charge (h𝓞 t) ((hS (t + 1)).inter (hG t)) MeasurableSet.univ (a t)
            ((hcov t).mono fun ω h _ => h)
          rwa [Set.inter_univ, Measure.restrict_univ] at h2
      _ = ∫⁻ ω, ∑' t, ENNReal.ofReal (a t ω) ∂μ := (lintegral_tsum fun t => (ham t).ennreal_ofReal.aemeasurable).symm
      _ ≤ ∫⁻ _, ENNReal.ofReal W ∂μ := lintegral_mono_ae (hW.mono fun ω h => tsum_charge_le _ _ (fun t => ha t ω) h)
      _ = ENNReal.ofReal W := by rw [lintegral_const, measure_univ, mul_one]
  have h2 : μ (⋃ j, E j) ≤ ENNReal.ofReal hesc := by
    refine (measure_iUnion_le _).trans (le_trans ?_ hE')
    rw [lintegral_tsum fun j => ((stronglyMeasurable_condExp.mono (h𝓗 j)).measurable.ennreal_ofReal).aemeasurable]
    refine tsum_le_tsum fun j => ?_
    have h3 := chance_le_charge (μ := μ) (h𝓗 j) (hE j) MeasurableSet.univ (μ⟦E j|𝓗 j⟧) (ae_of_all _ fun ω _ => le_rfl)
    rwa [Set.inter_univ, Measure.restrict_univ] at h3
  have h3 := real_le_of_split (harm_split S G) W δ hW0 h1 hδ
  have h4 := measureReal_union_le (μ := μ) ((⋃ t, S (t + 1)) ∪ ⋃ j, E j) C
  have h5 := measureReal_union_le (μ := μ) (⋃ t, S (t + 1)) (⋃ j, E j)
  have h6 := ENNReal.toReal_le_of_le_ofReal hesc0 h2
  rw [← measureReal_def] at h6
  linarith

/-- **What a regime bounds, with the capture charge of Proposition 10.24(a) (Section 14.8).** In `four_part_bound` let
function `f` of the gate be captured, ever, with chance at most `π_f`, and let it cause a severe harm after its capture
with chance at most `h_f`, given every history at the capture. Then `h_cap = ∑ π_f h_f`. -/
theorem four_part_bound_capture [IsProbabilityMeasure μ] {𝓞 𝓗 : ℕ → MeasurableSpace Ω} (h𝓞 : ∀ t, 𝓞 t ≤ mΩ)
    (h𝓗 : ∀ j, 𝓗 j ≤ mΩ) {S G E : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t))
    (hE : ∀ j, MeasurableSet (E j)) (a : ℕ → Ω → ℝ) (ham : ∀ t, Measurable (a t)) (ha : ∀ t ω, 0 ≤ a t ω)
    (δ W hesc : ℝ) (hcov : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|𝓞 t⟧) ω ≤ a t ω)
    (hW : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, a t ω ≤ W) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) (hesc0 : 0 ≤ hesc)
    (hE' : ∫⁻ ω, ∑' j, ENNReal.ofReal ((μ⟦E j|𝓗 j⟧) ω) ∂μ ≤ ENNReal.ofReal hesc)
    {ι : Type*} (Fn : Finset ι) (F : Filtration ℕ mΩ) (σ : ι → Ω → WithTop ℕ) (hσ : ∀ f, IsStoppingTime F (σ f))
    (H : ι → Set Ω) (hH : ∀ f, MeasurableSet (H f)) (hcap : ∀ f, ∀ ω ∈ H f, σ f ω ≠ ⊤) (h π : ι → ℝ)
    (h0 : ∀ f ∈ Fn, 0 ≤ h f) (hπ0 : ∀ f ∈ Fn, 0 ≤ π f)
    (hharm : ∀ f, ∀ᵐ ω ∂μ, σ f ω ≠ ⊤ → (μ⟦H f|(hσ f).measurableSpace⟧) ω ≤ h f)
    (hπ : ∀ f ∈ Fn, μ {ω | σ f ω < ⊤} ≤ ENNReal.ofReal (π f)) :
    μ.real ((⋃ t, S (t + 1)) ∪ (⋃ j, E j) ∪ ⋃ f ∈ Fn, H f) ≤ δ + W + hesc + ∑ f ∈ Fn, π f * h f := by
  refine four_part_bound h𝓞 h𝓗 hS hG hE _ a ham ha δ W hesc _ hcov hW hδ hesc0 hE' ?_
  exact ENNReal.toReal_le_of_le_ofReal (sum_nonneg fun f hf => mul_nonneg (hπ0 f hf) (h0 f hf))
    (CaptureHorizon.capture_charge Fn F σ hσ H hH hcap h π h0 hπ0 hharm hπ)

/-- **Which bound is smaller (Section 14.8).** For the same entered work `W` and the same `δ`, the regime, with escaped
work `h` and a capture charge `h_cap`, has the smaller bound than its rival, with escaped work `h'` and no gate that
others hold, exactly when its escaped work is lower by more than `h_cap`. The regime draws `h_cap` from the total: where
the rival fills the ceiling, `W = L`, the regime's entries stop at `L − h_cap`, and its bound is then `δ + L + h`. -/
theorem regime_better_iff (δ W L h h' hcap : ℝ) :
    (δ + W + h + hcap < δ + W + h' ↔ hcap < h' - h) ∧ δ + (L - hcap) + h + hcap = δ + L + h := by
  refine ⟨⟨fun h1 => by linarith, fun h1 => by linarith⟩, by ring⟩

/-- **A hidden use (Section 14.8).** A use runs outside the list in the rounds `A t`, with `A (t + 1) ⊆ A t`. In a round
in which it runs it brings a severe harm (`H t`) with chance at most `h` given the past, and it is found and stopped in
each round with chance at least `q > 0` whatever came before. It still runs in round `t` with chance at most `(1 −
q)^t`, so it adds at most `∑ h (1 − q)^t = h/q` in all, and that bounds the chance that it ever does the harm. -/
theorem hidden_use [IsProbabilityMeasure μ] {𝓗 : ℕ → MeasurableSpace Ω} (h𝓗 : ∀ t, 𝓗 t ≤ mΩ) {A H : ℕ → Set Ω}
    (hA : ∀ t, MeasurableSet[𝓗 t] (A t)) (hH : ∀ t, MeasurableSet (H t)) (hmono : ∀ t, A (t + 1) ⊆ A t)
    (hHA : ∀ t, H t ⊆ A t) (h q : ℝ) (hh : 0 ≤ h) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, ω ∈ A t → (μ⟦H t|𝓗 t⟧) ω ≤ h)
    (hstop : ∀ t, ∀ᵐ ω ∂μ, ω ∈ A t → (μ⟦A (t + 1)|𝓗 t⟧) ω ≤ 1 - q) :
    (∀ t, μ.real (A t) ≤ (1 - q) ^ t) ∧ ∑' t : ℕ, h * (1 - q) ^ t = h / q ∧ μ.real (⋃ t, H t) ≤ h / q := by
  have hq : 0 ≤ 1 - q := by linarith
  have hstep : ∀ (B : Set Ω) (t : ℕ) (c : ℝ), 0 ≤ c → MeasurableSet B → B ⊆ A t →
      (∀ᵐ ω ∂μ, ω ∈ A t → (μ⟦B|𝓗 t⟧) ω ≤ c) → μ.real B ≤ c * μ.real (A t) := by
    intro B t c hc hB hBA hc'
    have h1 := chance_le_charge (h𝓗 t) hB (hA t) (fun _ => c) hc'
    rw [Set.inter_eq_left.2 hBA, setLIntegral_const] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2
  have hrun : ∀ t, μ.real (A t) ≤ (1 - q) ^ t := by
    intro t
    induction t with
    | zero => rw [pow_zero]; exact measureReal_le_one
    | succ t ih =>
      have h1 := hstep (A (t + 1)) t (1 - q) hq (h𝓗 _ _ (hA (t + 1))) (hmono t) (hstop t)
      rw [pow_succ, mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_left ih hq)
  have hgeo : HasSum (fun t : ℕ => h * (1 - q) ^ t) (h / q) := by
    have h1 := (hasSum_geometric_of_lt_one hq (by linarith : 1 - q < 1)).mul_left h
    rwa [sub_sub_cancel, ← div_eq_mul_inv] at h1
  refine ⟨hrun, hgeo.tsum_eq, ?_⟩
  have h1 : μ (⋃ t, H t) ≤ ENNReal.ofReal (h / q) := by
    refine (measure_iUnion_le _).trans ?_
    rw [← hgeo.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg hh (pow_nonneg hq t)) hgeo.summable]
    refine tsum_le_tsum fun t => ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((hstep (H t) t h hh (hH t) (hHA t) (hharm t)).trans
      (mul_le_mul_of_nonneg_left (hrun t) hh))
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hh hq0.le) h1

end Rival

/-- **The worked comparison (Section 14.8).** `300` releases of `3 × 10⁻⁵` fill `L = 9/1000`; with `h_cap = 1/2000` the
regime admits `283`, and the rival `17` more. `17` such releases outside the list pass `h_cap`, and `16` do not; one at
`1/1000` does. -/
theorem worked_rival :
    (300 : ℚ) * (3 / 100000) = 9 / 1000 ∧ ⌊((9 : ℚ) / 1000 - 1 / 2000) / (3 / 100000)⌋₊ = 283 ∧ 300 - 283 = 17 ∧
      (1 : ℚ) / 2000 < 17 * (3 / 100000) ∧ (16 : ℚ) * (3 / 100000) < 1 / 2000 ∧ (1 : ℚ) / 2000 < 1 / 1000 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [Nat.floor_eq_iff (by norm_num)]
  constructor <;> norm_num

/-! ### 8. Section D.8: the least escape bound is least at every plan -/

/-- **The configuration with the least escape bound is least at every plan (Section D.8).** Configurations `c` move one
number, `φ c`: the escape bound times the factor that the templates put on the potency. The hazard of a plan is `H_λ` of
Proposition 10.7, with any `m`, own hazards, demands, and shares outside, which none of them moves. Let `φ c₀` be least.
1. At every plan `e ≥ 0`, `c₀` has the least hazard.
2. The same holds when each runs its own least plan: `c₀` at a least plan `e₀` has at most the hazard of `c` at any
plan.
3. Where a least plan of `c₀` serves nobody, all configurations tie at their least plans. -/
theorem least_bound_everywhere {ι C : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g : ℝ) (hg : 0 ≤ g)
    (lam u uo D : ι → ℝ) (φ : C → ℝ) (c₀ : C) (hφ : ∀ c, φ c₀ ≤ φ c) :
    (∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → ∀ c,
        Veil.riskHazard m g (φ c₀) lam u uo D e ≤ Veil.riskHazard m g (φ c) lam u uo D e) ∧
      (∀ e₀ ∈ Set.Icc 0 D, (∀ e' ∈ Set.Icc 0 D, Veil.riskHazard m g (φ c₀) lam u uo D e₀ ≤
          Veil.riskHazard m g (φ c₀) lam u uo D e') → ∀ c, ∀ e ∈ Set.Icc 0 D,
        Veil.riskHazard m g (φ c₀) lam u uo D e₀ ≤ Veil.riskHazard m g (φ c) lam u uo D e) ∧
      ((0 : ι → ℝ) ∈ Set.Icc 0 D → (∀ e' ∈ Set.Icc 0 D, Veil.riskHazard m g (φ c₀) lam u uo D 0 ≤
          Veil.riskHazard m g (φ c₀) lam u uo D e') → ∀ c, ∀ e ∈ Set.Icc 0 D,
        (∀ e' ∈ Set.Icc 0 D, Veil.riskHazard m g (φ c) lam u uo D e ≤ Veil.riskHazard m g (φ c) lam u uo D e') →
        Veil.riskHazard m g (φ c) lam u uo D e = Veil.riskHazard m g (φ c₀) lam u uo D 0) := by
  have h1 : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → ∀ c,
      Veil.riskHazard m g (φ c₀) lam u uo D e ≤ Veil.riskHazard m g (φ c) lam u uo D e := by
    intro e he c
    unfold Veil.riskHazard
    refine add_le_add (Veil.topSum_mono m _ _ fun p => ?_) le_rfl
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (hφ c) (he p)) le_rfl) hg
  have h2 : ∀ e₀ ∈ Set.Icc 0 D, (∀ e' ∈ Set.Icc 0 D, Veil.riskHazard m g (φ c₀) lam u uo D e₀ ≤
      Veil.riskHazard m g (φ c₀) lam u uo D e') → ∀ c, ∀ e ∈ Set.Icc 0 D,
      Veil.riskHazard m g (φ c₀) lam u uo D e₀ ≤ Veil.riskHazard m g (φ c) lam u uo D e :=
    fun e₀ _ hleast c e he => (hleast e he).trans (h1 e (fun p => he.1 p) c)
  refine ⟨h1, h2, fun h0 hleast c e he hc => le_antisymm ?_ (h2 0 h0 hleast c e he)⟩
  refine (hc 0 h0).trans (le_of_eq ?_)
  unfold Veil.riskHazard
  simp only [Pi.zero_apply, mul_zero]

/-! ### 9. From the supplement -/

/-- **A margin in place of a lump sum (after "When the premise fails", Section 9.1).** Let a deposit of at least `r > 0`
be posted for each unit of exposure held, under each of any number of names, and let the deposits come from the
adversary's own funds, at most `β` in all. The exposure it holds is at most `β/r`, over all its names; and with any
number `n ≥ 1` of names it can hold exactly that, in any division `s` of it. -/
theorem margin_caps_exposure (r β : ℝ) (hr : 0 < r) (hβ : 0 ≤ β) :
    (∀ (n : ℕ) (e dep : Fin n → ℝ), (∀ i, r * e i ≤ dep i) → ∑ i, dep i ≤ β → ∑ i, e i ≤ β / r) ∧
      ∀ (n : ℕ) (s : Fin n → ℝ), (∀ i, 0 ≤ s i) → ∑ i, s i = 1 → ∃ e dep : Fin n → ℝ, (∀ i, 0 ≤ e i) ∧
        (∀ i, e i = s i * (β / r)) ∧ (∀ i, r * e i ≤ dep i) ∧ ∑ i, dep i = β ∧ ∑ i, e i = β / r := by
  refine ⟨fun n e dep h1 h2 => ?_, fun n s hs hs1 => ⟨fun i => s i * (β / r), fun i => s i * β, fun i =>
    mul_nonneg (hs i) (div_nonneg hβ hr.le), fun i => rfl, fun i => ?_, ?_, ?_⟩⟩
  · rw [le_div_iff₀ hr, mul_comm, mul_sum]
    exact (sum_le_sum fun i _ => h1 i).trans h2
  · refine le_of_eq ?_
    field_simp
  · rw [← sum_mul, hs1, one_mul]
  · rw [← sum_mul, hs1, one_mul]

/-- **Optimistic projections (after Proposition 8.2).** Let every round project that later charges fall by the factor
`ζ̂ ∈ (0, 1)` a round from the charge `χ > 0` that it meets, while the charge stays at `χ`. Under the rule of
Proposition 8.2 the balance before round `t` is `L₀ ζ̂^t`, and round `t` is served `L₀ (1 − ζ̂) ζ̂^t / χ`. -/
theorem optimistic_projections (L₀ χ ζ : ℝ) (hχ : 0 < χ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (κ : ℕ → ℕ → ℝ)
    (hκ : ∀ t j, κ t (t + j) = χ * ζ ^ j) (t : ℕ) :
    Levels.remaining L₀ κ t = L₀ * ζ ^ t ∧ Levels.allot L₀ κ t / χ = L₀ * (1 - ζ) * ζ ^ t / χ := by
  have h1 : ∀ t, κ t t / ∑' j, κ t (t + j) = 1 - ζ := by
    intro t
    have h2 : κ t t = χ := by have := hκ t 0; simpa using this
    simp only [hκ, h2]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hζ0.le hζ1]
    have h3 : 1 - ζ ≠ 0 := by linarith
    field_simp
  have h2 : ∀ t, Levels.remaining L₀ κ t = L₀ * ζ ^ t := by
    intro t
    induction t with
    | zero => simp [Levels.remaining]
    | succ t ih => rw [Levels.remaining, h1, ih, pow_succ]; ring
  refine ⟨h2 t, ?_⟩
  unfold Levels.allot
  rw [h1, h2]; ring

/-- **A projected halving that never comes (after Proposition 8.2)** spends half of the allowance in the first round. -/
theorem halving_that_never_comes (L₀ χ : ℝ) (hχ : 0 < χ) (κ : ℕ → ℕ → ℝ) (hκ : ∀ t j, κ t (t + j) = χ * (1 / 2) ^ j) :
    Levels.allot L₀ κ 0 = L₀ / 2 := by
  have h1 := (optimistic_projections L₀ χ (1 / 2) hχ (by norm_num) (by norm_num) κ hκ 0).2
  rw [div_left_inj₀ hχ.ne'] at h1
  rw [h1]; ring

section Review

variable {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]

omit [DecidableEq ι] in
/-- **The honest work that an added review refuses (after Proposition 13.4).** Of party `p`'s work of the reviewed class
that still runs, `y p`, the share `f p` stays refused before the review and `f p + df p` after it; refused work runs
elsewhere with chance `λ p` at `u° p`, and served work at `u p`. The own hazards change by exactly `∑ df_p (λ_p u°_p −
u_p) y_p`, and by at most `Δf̄ ∑ (λ_p u°_p − u_p)⁺ y_p` when `0 ≤ df_p ≤ Δf̄`; the two are equal when every `df_p = Δf̄`
and every `λ_p u°_p ≥ u_p`. -/
theorem own_refused_eq (f df lam u uo y : ι → ℝ) (dfb : ℝ) (hy : ∀ p, 0 ≤ y p) (hdf0 : ∀ p, 0 ≤ df p)
    (hdf : ∀ p, df p ≤ dfb) :
    ∑ p, ((1 - (f p + df p)) * u p + (f p + df p) * (lam p * uo p)) * y p -
        ∑ p, ((1 - f p) * u p + f p * (lam p * uo p)) * y p = ∑ p, df p * (lam p * uo p - u p) * y p ∧
      ∑ p, df p * (lam p * uo p - u p) * y p ≤ dfb * ∑ p, max (lam p * uo p - u p) 0 * y p ∧
      ((∀ p, df p = dfb) → (∀ p, u p ≤ lam p * uo p) →
        ∑ p, df p * (lam p * uo p - u p) * y p = dfb * ∑ p, max (lam p * uo p - u p) 0 * y p) := by
  refine ⟨?_, ?_, fun h1 h2 => ?_⟩
  · rw [← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  · rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    have h1 : df p * (lam p * uo p - u p) ≤ dfb * max (lam p * uo p - u p) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hdf0 p)).trans
        (mul_le_mul_of_nonneg_right (hdf p) (le_max_right _ _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (hy p)
  · rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [h1 p, max_eq_left (sub_nonneg.2 (h2 p))]; ring

/-- (definition) The round's hazard after an added review, with the reach of the longer backlog: the adversarial term at
the new escape bounds and with the delayed work `z` refused for the round, the own hazards `O` of before, the own hazard
of delayed honest work, and that of the honest work which the review refuses, a share `df p` more of the work of class
`j` that still runs. -/
noncomputable def hazardAfter (m : ℕ) (g : ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam : ℝ) (e z : C → ι → ℝ)
    (r u uo dl df lH : ι → ℝ) (O reach : ℝ) : ℝ :=
  Veil.topSum m (Spillover.advVec g (Spillover.newBound j ij' i2) lam (fun i q => e i q - z i q)
      (fun q => r q + ∑ i, z i q)) +
    (O + ∑ p, (uo p - u p) * dl p * ∑ i, z i p + ∑ p, df p * (lH p * uo p - u p) * (e j p - z j p)) + reach

omit [DecidableEq ι] in
/-- **The change in (a) of Proposition 13.4, with the honest work that the review refuses (after Proposition 13.4).**
Under the premises of part (a), with the share of class `j`'s honest work that stays refused rising by at most `Δf̄`,
the change of the round's hazard with the reach is at most that of part (a) plus `Δf̄ ∑ (λ_p u°_p − u_p)⁺ (e^{(j)}_p −
z^{(j)}_p)`. -/
theorem review_change_with_refusals (m : ℕ) (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam : ℝ)
    (e z : C → ι → ℝ) (r u uo dl dlbar df lH : ι → ℝ) (O reach dfb : ℝ) (hz : ∀ i p, 0 ≤ z i p)
    (hze : ∀ p, z j p ≤ e j p) (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p) (hdf0 : ∀ p, 0 ≤ df p)
    (hdf : ∀ p, df p ≤ dfb) :
    hazardAfter m g j ij' i2 lam e z r u uo dl df lH O reach - (Veil.topSum m (Spillover.advVec g io lam e r) + O) ≤
      Veil.topSum m (fun p => Spillover.advVec g io lam e r p + Spillover.reviewDelta g io j ij' i2 lam e z p) -
        Veil.topSum m (Spillover.advVec g io lam e r) + ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p + reach +
        dfb * ∑ p, max (lH p * uo p - u p) 0 * (e j p - z j p) := by
  have h1 := (Rest.reach_review_change m g io j ij' i2 lam e z r u uo dl dlbar O reach hz hdl0 hdl).1
  have h2 := (own_refused_eq (fun _ => 0) df lH u uo (fun p => e j p - z j p) dfb (fun p => sub_nonneg.2 (hze p)) hdf0
    hdf).2.1
  unfold hazardAfter
  linarith

/-- **The bound of (b) of Proposition 13.4, with the honest work that the review refuses (after Proposition 13.4):**
`Δf̄ ∑ (λ_p u°_p − u_p)⁺ (e^{(j)}_p − z^{(j)}_p)` is added to `H_D`, and the review lowers the certified hazard whenever
`G` exceeds the new `H_D + H_O`. -/
theorem review_bound_with_refusals (m : ℕ) (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ)
    (e z : C → ι → ℝ) (r u uo dl dlbar df lH : ι → ℝ) (O reach dfb : ℝ) (hg : 0 ≤ g) (hz : ∀ i p, 0 ≤ z i p)
    (hze : ∀ p, z j p ≤ e j p) (hload : ∀ i, i ≠ j → io i ≤ i2 i) (hiz : ∀ i p, 0 < z i p → iz ≤ io i)
    (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p) (hdf0 : ∀ p, 0 ≤ df p) (hdf : ∀ p, df p ≤ dfb) :
    let G := Veil.topSum m (Spillover.advVec g io lam e r) -
      Veil.topSum m (fun p => Spillover.advVec g io lam e r p - g * (io j - ij') * (e j p - z j p))
    let HD := g * max (lam - iz) 0 * Veil.topSum m (fun p => ∑ i, z i p) +
      ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p + dfb * ∑ p, max (lH p * uo p - u p) 0 * (e j p - z j p)
    let HO := g * Veil.topSum m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p) + reach
    let before := Veil.topSum m (Spillover.advVec g io lam e r) + O
    hazardAfter m g j ij' i2 lam e z r u uo dl df lH O reach - before ≤ HD + HO - G ∧
      (HD + HO < G → hazardAfter m g j ij' i2 lam e z r u uo dl df lH O reach < before) := by
  intro G HD HO before
  have h1 := (Rest.reach_review_le m g io j ij' i2 lam iz e z r u uo dl dlbar O reach hg hz hload hiz hdl0 hdl).1
  have h2 := (own_refused_eq (fun _ => 0) df lH u uo (fun p => e j p - z j p) dfb (fun p => sub_nonneg.2 (hze p)) hdf0
    hdf).2.1
  have h3 : hazardAfter m g j ij' i2 lam e z r u uo dl df lH O reach - before ≤ HD + HO - G := by
    simp only [hazardAfter, before, HD, HO, G]
    linarith
  exact ⟨h3, fun h => by linarith⟩

/-- **The bound of (c) of Proposition 13.4, with the honest work that the review refuses (after Proposition 13.4):**
with the gain `G°` on the whole class, and the delayed work of class `j` priced from its new bound, the same term is
added to `H_D°`. -/
theorem review_whole_class_with_refusals (m : ℕ) (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ)
    (e z : C → ι → ℝ) (r u uo dl dlbar df lH : ι → ℝ) (O reach dfb : ℝ) (hg : 0 ≤ g) (hz : ∀ i p, 0 ≤ z i p)
    (hze : ∀ p, z j p ≤ e j p) (hload : ∀ i, i ≠ j → io i ≤ i2 i) (hizj : ∀ p, 0 < z j p → iz ≤ ij')
    (hiz : ∀ i p, i ≠ j → 0 < z i p → iz ≤ io i) (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p)
    (hdf0 : ∀ p, 0 ≤ df p) (hdf : ∀ p, df p ≤ dfb) :
    let G₀ := Veil.topSum m (Spillover.advVec g io lam e r) -
      Veil.topSum m (fun p => Spillover.advVec g io lam e r p - g * (io j - ij') * e j p)
    let HD₀ := g * max (lam - iz) 0 * Veil.topSum m (fun p => ∑ i, z i p) +
      ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p + dfb * ∑ p, max (lH p * uo p - u p) 0 * (e j p - z j p)
    let HO := g * Veil.topSum m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p) + reach
    hazardAfter m g j ij' i2 lam e z r u uo dl df lH O reach - (Veil.topSum m (Spillover.advVec g io lam e r) + O) ≤
      HD₀ + HO - G₀ := by
  intro G₀ HD₀ HO
  have h1 := Spillover.whole_class_review_le m g io j ij' i2 lam iz e z r hg hz hload hizj hiz
  have h2 := (own_refused_eq (fun _ => 0) df lH u uo (fun p => e j p - z j p) dfb (fun p => sub_nonneg.2 (hze p)) hdf0
    hdf).2.1
  have h3 := Spillover.own_delay_le u uo dl dlbar (fun p => ∑ i, z i p) (fun p => sum_nonneg fun i _ => hz i p) hdl0 hdl
  simp only [hazardAfter, HD₀, HO, G₀]
  unfold Spillover.wholeClassBound at h1
  linarith

end Review

end Veil.TextRemarks
