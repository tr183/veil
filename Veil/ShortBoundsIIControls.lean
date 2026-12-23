/-
veil: release 57, negative controls for Veil.ShortBoundsII (Section S9.13). PROOFS, 23 December 2026.
The statements are those of statements/ShortBoundsIIControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.BlindRace
import Veil.Stock
import Veil.WearOutControls

/-!
# Veil.ShortBoundsIIControls: what the premises of `Veil.ShortBoundsII` are for

- (2) `no_margin_no_bound`: with no margin any uncounted exposure passes the threshold. `margin_attained`: the bound
  by failed rounds is attained. `count_at_nu_fails`: a gate that counts `ν̄` a unit, and not `g ν̄`, lets the stock
  pass.
- (3) `places_must_count`: the places kept for newcomers must be among the positions.
- (5) `number_fixed_first`: a claim that is picked after the evidence can fail for certain.
- (6) `start_above_its_share`: a part that starts above its share lets the stock pass, with every other premise met;
  `worked_start_above`: to `5/4` of the threshold at a recovery of `1/4`.
- (7) `free_exit_no_bound`: if an exit costs nothing, one deposit holds any number of identities, one after another.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.ShortBoundsIIControls

/-- **Control: the margin (Section S9.13(2)).** The gate holds its upper stock at most at the threshold `x`, with no
margin, and nothing recovers. Any uncounted exposure `z > 0`, once, passes `x`. -/
theorem no_margin_no_bound (ν z x : ℝ) (hν : 0 < ν) (hz : 0 < z) : ∃ X U : ℕ → ℝ, X 0 = U 0 ∧ (∀ t, U t ≤ x) ∧
    (∀ t, U (t + 1) = (1 - 0) * U t + ν * 0) ∧ (∀ t, X (t + 1) = (1 - 0) * X t + ν * (0 + if t = 0 then z else 0)) ∧
      x < X 1 := by
  refine ⟨fun t => if t = 0 then x else x + ν * z, fun _ => x, rfl, fun _ => le_rfl, fun t => by ring, fun t => ?_, ?_⟩
  · by_cases ht : t = 0
    · simp [ht]
    · simp [ht]
  · simp only [one_ne_zero, ite_false]; nlinarith [mul_pos hν hz]

/-- **Control: the bound by failed rounds is attained (Section S9.13(2)).** The upper stock is held at `0`, the
threshold is `1`, and each of two rounds fails for certain and adds `1`. After one the stock is at the threshold, and
after two above it, with chance one, which is what the bound gives. -/
theorem margin_attained : ∃ X : ℕ → ℝ, X 0 = 0 ∧ (∀ t, X (t + 1) = (1 - 0) * X t + if t < 2 then 1 else 0) ∧
    X 1 ≤ 1 ∧ 1 < X 2 ∧ ((1 : ℝ) + 1) / (⌊(1 : ℝ) / 1⌋₊ + 1 : ℕ) = 1 := by
  refine ⟨fun t => min t 2, by norm_num, fun t => ?_, by norm_num, by norm_num, by norm_num⟩
  rcases lt_or_ge t 2 with h | h
  · have h1 : (t : ℝ) + 1 ≤ 2 := by exact_mod_cast h
    simp only [h, ite_true]; push_cast
    rw [min_eq_left h1, min_eq_left (by linarith)]; ring
  · have h1 : (2 : ℝ) ≤ t := by exact_mod_cast h
    simp only [not_lt.2 h, ite_false]; push_cast
    rw [min_eq_right (by linarith), min_eq_right h1]; ring

/-- **Control: the ceiling must be counted (Section S9.13(2)).** The threshold is `1`, the potency `1`, and `g = 2`. A
gate that counts `1` a unit admits a request of `1`; as much again runs uncounted; and the stock is `2`. -/
theorem count_at_nu_fails : ∃ X : ℕ → ℝ, X 0 = 0 ∧
    X 1 = (1 - 0) * X 0 + 1 * (Stock.gateAdm 0 1 1 0 (fun _ => 1) 0 + (2 - 1) * Stock.gateAdm 0 1 1 0 (fun _ => 1) 0) ∧
      1 < X 1 := by
  have h1 : Stock.gateAdm 0 1 1 0 (fun _ => 1) 0 = 1 := by simp [Stock.gateAdm, Stock.gateU]
  refine ⟨fun t => if t = 0 then 0 else 2, by simp, ?_, by norm_num⟩
  rw [h1]; norm_num

/-- **Control: the places kept for newcomers (Section S9.13(3)).** Two positions, each with the demand `1` and the
record `u₀ = 1`, share the allotment `1`, and there is no deliberate charge. The common cap is `1/2`. Counting one
position the floor would be `1`. -/
theorem places_must_count : IsGreatest {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧ ∑ _p : Fin 2, 1 * min (1 : ℝ) θ ≤ 1} (1 / 2) ∧
    (1 : ℝ) / 2 < min 1 (1 / (1 * 1)) := by
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num⟩, fun θ hθ => ?_⟩, by norm_num⟩
  obtain ⟨h1, h2, h3⟩ := hθ
  rw [min_eq_right h2] at h3
  simp at h3; linarith

/-- **Control: every part must start within its share (Section S9.13(6)).** Two parties have half of a threshold of
`1` each, and recovery is `ϱ < 1/2`. The first one's part is the whole stock, `1`, at the start, and the other's is
`0`. The parts sum to the stock, the stock is at the threshold, and the gate admits a request only while its party's
part is then at most its share. The second is admitted `1/2`, and the stock is `3/2 − ϱ`, above the threshold. -/
theorem start_above_its_share (ϱ : ℝ) (h1 : ϱ < 1 / 2) : ∃ (X : ℕ → ℝ) (c₀ s : Fin 2 → ℝ),
    (∑ p, s p = 1) ∧ X 0 = ∑ p, c₀ p ∧ X 0 = 1 ∧
      (∀ t, X (t + 1) = (1 - ϱ) * X t + ∑ p, 1 * Stock.gateAdm ϱ 1 (s p * 1) (c₀ p) (fun _ => 1 / 2) t) ∧
        X 1 = 3 / 2 - ϱ ∧ 1 < X 1 := by
  have h2 : ¬ (1 - ϱ + 1 / 2 ≤ 1 / 2) := by linarith
  refine ⟨fun t => Nat.rec 1 (fun t y => (1 - ϱ) * y + ∑ p : Fin 2,
      1 * Stock.gateAdm ϱ 1 (1 / 2 * 1) (if p = 0 then 1 else 0) (fun _ => 1 / 2) t) t,
    fun p => if p = 0 then 1 else 0, fun _ => 1 / 2, by simp, by simp, rfl, fun t => rfl, ?_⟩
  have h3 : (1 - ϱ) * 1 + ∑ p : Fin 2,
      1 * Stock.gateAdm ϱ 1 (1 / 2 * 1) (if p = 0 then 1 else 0) (fun _ => 1 / 2) 0 = 3 / 2 - ϱ := by
    rw [Fin.sum_univ_two]
    simp only [Stock.gateAdm, Stock.gateU, ite_true, one_ne_zero, ite_false, mul_one, one_mul, mul_zero, zero_add,
      h2, le_refl]
    ring
  exact ⟨h3, by change 1 < (1 - ϱ) * 1 + _; rw [h3]; linarith⟩

/-- **The same at a recovery of `1/4` (Section S9.13(6)).** The stock reaches `5/4` of the threshold. -/
theorem worked_start_above : ∃ (X : ℕ → ℝ) (c₀ s : Fin 2 → ℝ), (∑ p, s p = 1) ∧ X 0 = ∑ p, c₀ p ∧ X 0 = 1 ∧
    (∀ t, X (t + 1) = (1 - 1 / 4) * X t + ∑ p, 1 * Stock.gateAdm (1 / 4) 1 (s p * 1) (c₀ p) (fun _ => 1 / 2) t) ∧
      X 1 = 5 / 4 := by
  obtain ⟨X, c₀, s, h1, h2, h3, h4, h5, -⟩ := start_above_its_share (1 / 4) (by norm_num)
  exact ⟨X, c₀, s, h1, h2, h3, h4, by rw [h5]; norm_num⟩

/-- **Control: an exit must cost (Section S9.13(7)).** At `s = 0` a holder with one deposit's worth enters one
identity in every round and ends it in the same round, forever. -/
theorem free_exit_no_bound : ∃ (free refund : ℕ → ℝ), free 0 = 1 ∧ (∀ t, 0 ≤ free t) ∧
    (∀ t, free (t + 1) = free t + 0 - 1 * (1 : ℕ) + refund t) ∧ (∀ t, refund t ≤ (1 - 0) * 1 * (1 : ℕ)) ∧
      ∀ N : ℕ, ∃ T, N < ∑ _t ∈ range T, 1 := by
  exact ⟨fun _ => 1, fun _ => 1, rfl, fun _ => zero_le_one, fun _ => by norm_num, fun _ => by norm_num,
    fun N => ⟨N + 1, by simp⟩⟩

/-- **Control: the claims are fixed before the evidence (Section S9.13(5)).** Each of two claims is wrong with chance
`1/2`. A round that takes one, picked after the evidence, can take the wrong one for certain. -/
theorem number_fixed_first : ∃ wrong : Bool → Set Bool,
    (∀ i, (BlindRace.coin WearOutControls.half).real (wrong i) = 1 / 2) ∧
      ∃ pick : Bool → Bool, (BlindRace.coin WearOutControls.half).real {ω | ω ∈ wrong (pick ω)} = 1 := by
  refine ⟨fun i => {i}, fun i => ?_, id, ?_⟩
  · have h2 : (0 : ℝ) ≤ 1 - WearOutControls.half := by linarith [WearOutControls.half.2.2]
    cases i
    · rw [measureReal_def, BlindRace.coin_false, ENNReal.toReal_ofReal h2]
      change (1 : ℝ) - 1 / 2 = 1 / 2; norm_num
    · rw [measureReal_def, BlindRace.coin_true, ENNReal.toReal_ofReal WearOutControls.half.2.1]; rfl
  · have h1 : {ω : Bool | ω ∈ ({id ω} : Set Bool)} = Set.univ := by ext ω; simp
    rw [h1, probReal_univ]
end Veil.ShortBoundsIIControls
