/-
veil: release 56, what bounds the choice of a tolerance (Section 10, after Proposition 10.15). PROOFS, 23 December 2026.
The statements are those of statements/Tolerance_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.TopSum
import Veil.Round

/-!
# Veil.Tolerance: how large a tolerance may be

A generation is worth `v` without the work, `v + b` with it, and nothing once a catastrophe has come. `S g` is the
chance that none has come by the end of generation `g` if the work is refused, and `S g * q g` if it is done, with `q`
falling to `1 − P`: `P` is the chance that the work ever brings a catastrophe in a world that nothing else ends.
Generations are counted from `0`. The chooser adds up the worths of the first `N` generations (`refused`, `worked`;
`expected_worth` says that these sums are the expected worth).

1. Fact (i), `total_enough`: with `P ≤ b / (v + b)` the work is worth at least as much for every `N`, whatever `S` is.
2. Fact (ii), `refusal_worth_more`: with `P > b / (v + b)` and the sum of the `S g` infinite, as where refusing leaves a
   chance of lasting for good (`lasting_sum_infinite`), refusing is worth more from some `N` on, and the lead grows
   without bound.
3. Fact (iii), `whole_future`: with the sum of the `S g` finite, the work is worth at least as much over the whole
   future exactly when `∑ S g (1 − q g) ≤ b / (v + b) ∑ S g`; it is then worth at least as much for every `N` too
   (`whole_future_every`). A hazard that comes late enough is accepted (`late_hazard_accepted`). So the sum of the
   `S g` is the dividing line, exactly (`one_total_iff`).
4. Fixed hazards: `fixed_hazard` (`h ≤ b r / (v + b r)`), `fixed_hazard_certain` (`P = 1` all the same),
   `no_outside_hazard`, and generations that grow, `growing_worth` and `growing_worth_refused`.
5. The total is chosen once: `renewed_survival` (`(v / (v + b)) ^ k`) and `renewed_refused`.
6. Gains that fall to zero: `fading_gains`, every `P > 0` is refused where the sum is infinite. A tolerance with a
   finite sum, the outside sealed, buys service that fades: `slack_serves`, `service_fades`.
7. A bounded worth of the whole: `bounded_worth`, every `P > 0` is refused in the long run.
8. Every role: `role_accepts`, `all_roles_accept`, `lottery_accepts`.
9. The worked figures.
-/

open MeasureTheory Filter Finset
open scoped Topology

namespace Veil.Tolerance

/-! ### The two sums -/

/-- (definition) The worth of the first `N` generations if the work is refused. -/
def refused (v : ℝ) (S : ℕ → ℝ) (N : ℕ) : ℝ := ∑ g ∈ range N, S g * v

/-- (definition) The worth of the first `N` generations if the work is done, with gain `b g` in generation `g`. -/
def worked (v : ℝ) (b S q : ℕ → ℝ) (N : ℕ) : ℝ := ∑ g ∈ range N, S g * q g * (v + b g)

/-- **What the sums are.** Let `A g` be the event that no catastrophe has come by the end of generation `g`, on any
probability space. If generation `g` is worth `w g` on `A g` and nothing off it, the expected worth of the first `N` is
the sum of `Pr (A g) * w g`. -/
theorem expected_worth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ℕ → Set Ω)
    (hA : ∀ g, MeasurableSet (A g)) (w : ℕ → ℝ) (N : ℕ) :
    ∫ ω, ∑ g ∈ range N, (A g).indicator (fun _ => w g) ω ∂μ = ∑ g ∈ range N, μ.real (A g) * w g := by
  rw [integral_finsetSum _ fun g _ => (integrable_const (w g)).indicator (hA g)]
  refine sum_congr rfl fun g _ => ?_
  rw [integral_indicator (hA g), setIntegral_const, smul_eq_mul]

/-- (helper) The lead of the work, generation by generation. -/
theorem lead_eq (v : ℝ) (b S q : ℕ → ℝ) (N : ℕ) :
    worked v b S q N - refused v S N = ∑ g ∈ range N, S g * ((v + b g) * q g - v) := by
  rw [worked, refused, ← sum_sub_distrib]
  exact sum_congr rfl fun g _ => by ring

/-! ### 1. A total within the limit is always enough -/

/-- **Fact (i).** If `P ≤ b / (v + b)`, the work is worth at least as much as refusing over the first `N` generations,
for every `N`, whatever else threatens the world. -/
theorem total_enough (v b P : ℝ) (hvb : 0 < v + b) (S q : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hq : Antitone q)
    (hlim : Tendsto q atTop (𝓝 (1 - P))) (hP : P ≤ b / (v + b)) (N : ℕ) :
    refused v S N ≤ worked v (fun _ => b) S q N := by
  rw [← sub_nonneg, lead_eq]
  refine sum_nonneg fun g _ => mul_nonneg (hS g) ?_
  have h1 : 1 - P ≤ q g := hq.le_of_tendsto hlim g
  have h2 := mul_le_mul_of_nonneg_left h1 hvb.le
  rw [le_div_iff₀ hvb] at hP
  linarith

/-! ### 2. Past the limit, where the expected number of generations is infinite -/

/-- (helper) Weights with an infinite sum, times terms that tend to a negative number, sum to minus infinity. -/
theorem weighted_sum_atBot (S d : ℕ → ℝ) (c : ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S) (hc : c < 0)
    (hd : Tendsto d atTop (𝓝 c)) : Tendsto (fun N => ∑ g ∈ range N, S g * d g) atTop atBot := by
  have h1 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hS).1 hsum
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hd.eventually (eventually_le_nhds (show c < c / 2 by linarith)))
  have h2 : Tendsto (fun N => c / 2 * ∑ g ∈ range N, S g + (∑ g ∈ range M, S g * d g - c / 2 * ∑ g ∈ range M, S g))
      atTop atBot := tendsto_atBot_add_const_right _ _ (h1.const_mul_atTop_of_neg (by linarith))
  refine tendsto_atBot_mono' _ ?_ h2
  filter_upwards [eventually_ge_atTop M] with N hN
  rw [← sum_range_add_sum_Ico _ hN, ← sum_range_add_sum_Ico _ hN]
  have h3 : ∑ g ∈ Ico M N, S g * d g ≤ c / 2 * ∑ g ∈ Ico M N, S g := by
    rw [mul_sum]
    refine sum_le_sum fun g hg => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hM g (mem_Ico.1 hg).1) (hS g)
  linarith

/-- (helper) Fact (ii) for gains that change from generation to generation and tend to `β`. -/
theorem refusal_worth_more_gains (v β P : ℝ) (b S q : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (hb : Tendsto b atTop (𝓝 β)) (hlim : Tendsto q atTop (𝓝 (1 - P))) (hP : (v + β) * (1 - P) < v) :
    Tendsto (fun N => worked v b S q N - refused v S N) atTop atBot ∧
      ∀ᶠ N in atTop, worked v b S q N < refused v S N := by
  have h1 : Tendsto (fun N => worked v b S q N - refused v S N) atTop atBot := by
    simp only [lead_eq]
    exact weighted_sum_atBot S _ ((v + β) * (1 - P) - v) hS hsum (by linarith)
      (((tendsto_const_nhds.add hb).mul hlim).sub_const v)
  refine ⟨h1, ?_⟩
  filter_upwards [h1.eventually (eventually_lt_atBot 0)] with N hN
  linarith

/-- **Fact (ii).** If `P > b / (v + b)` and the expected number of generations under refusal, the sum of the `S g`, is
infinite, refusing is worth more from some `N` on, and its lead grows without bound. -/
theorem refusal_worth_more (v b P : ℝ) (hvb : 0 < v + b) (S q : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (hlim : Tendsto q atTop (𝓝 (1 - P))) (hP : b / (v + b) < P) :
    Tendsto (fun N => worked v (fun _ => b) S q N - refused v S N) atTop atBot ∧
      ∀ᶠ N in atTop, worked v (fun _ => b) S q N < refused v S N := by
  refine refusal_worth_more_gains v b P _ S q hS hsum tendsto_const_nhds hlim ?_
  rw [div_lt_iff₀ hvb] at hP
  linarith

/-- **A chance of lasting for good is enough for (ii).** If `S g` stays above a positive number, the sum of the `S g` is
infinite. -/
theorem lasting_sum_infinite (S : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h : ∀ g, c ≤ S g) : ¬ Summable S := by
  intro hS
  exact absurd (ge_of_tendsto hS.tendsto_atTop_zero (Eventually.of_forall h)) (not_le.2 hc)

/-! ### 3. Where the expected number of generations is finite -/

/-- (helper) With a finite sum of the `S g`, the worth of the work over the whole future is finite. -/
theorem summable_worked (S q : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : Summable S) (hq : ∀ g, 0 ≤ q g ∧ q g ≤ 1) :
    Summable fun g => S g * q g := by
  exact hsum.of_nonneg_of_le (fun g => mul_nonneg (hS g) (hq g).1) fun g => mul_le_of_le_one_right (hS g) (hq g).2

/-- **Fact (iii).** If the sum of the `S g` is finite, the work is worth at least as much over the whole future exactly
when `∑ S g (1 − q g) ≤ b / (v + b) ∑ S g`. -/
theorem whole_future (v b : ℝ) (hvb : 0 < v + b) (S q : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : Summable S)
    (hq : ∀ g, 0 ≤ q g ∧ q g ≤ 1) :
    ∑' g, S g * v ≤ ∑' g, S g * q g * (v + b) ↔ ∑' g, S g * (1 - q g) ≤ b / (v + b) * ∑' g, S g := by
  have h1 := summable_worked S q hS hsum hq
  have h2 : ∑' g, S g * (1 - q g) = ∑' g, S g - ∑' g, S g * q g := by
    rw [← hsum.tsum_sub h1]
    exact tsum_congr fun g => by ring
  rw [tsum_mul_right, tsum_mul_right, h2, div_mul_eq_mul_div, le_div_iff₀ hvb]
  constructor <;> intro h <;> linarith

/-- **Every `N`, not only the whole future.** With `q` falling, the work is worth at least as much over the whole future
exactly when it is worth at least as much over the first `N` generations for every `N`. So a chooser who ranks by the
sums of the first `N` generations for every large `N` decides (iii) in the same way. -/
theorem whole_future_every (v b : ℝ) (hvb : 0 < v + b) (S q : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : Summable S)
    (hq : ∀ g, 0 ≤ q g ∧ q g ≤ 1) (hq' : Antitone q) :
    ∑' g, S g * v ≤ ∑' g, S g * q g * (v + b) ↔ ∀ N, refused v S N ≤ worked v (fun _ => b) S q N := by
  have h1 : Summable fun g => S g * v := hsum.mul_right v
  have h2 : Summable fun g => S g * q g * (v + b) := (summable_worked S q hS hsum hq).mul_right _
  constructor
  · intro h N
    have h3 : Summable fun g => S g * ((v + b) * q g - v) := by
      convert h2.sub h1 using 2 with g
      ring
    have h4 : 0 ≤ ∑' g, S g * ((v + b) * q g - v) := by
      rw [← sub_nonneg, ← h2.tsum_sub h1] at h
      convert h using 3 with g
      ring
    rw [← sub_nonneg, lead_eq]
    rcases le_or_gt 0 ((v + b) * q N - v) with h5 | h5
    · refine sum_nonneg fun g hg => mul_nonneg (hS g) ?_
      linarith [mul_le_mul_of_nonneg_left (hq' (mem_range.1 hg).le) hvb.le]
    · rw [← h3.sum_add_tsum_nat_add N] at h4
      have h6 : ∑' g, S (g + N) * ((v + b) * q (g + N) - v) ≤ 0 := by
        refine tsum_nonpos fun g => mul_nonpos_of_nonneg_of_nonpos (hS _) ?_
        linarith [mul_le_mul_of_nonneg_left (hq' (Nat.le_add_left N g)) hvb.le]
      linarith
  · intro h
    exact le_of_tendsto_of_tendsto' h1.hasSum.tendsto_sum_nat h2.hasSum.tendsto_sum_nat h

/-- **A hazard that comes late enough is accepted whatever `P` is.** If the sum of the `S g` is finite, there is a
generation `M` such that the work is worth at least as much over the whole future if it brings no hazard before `M`,
even if it then ends the world for certain. -/
theorem late_hazard_accepted (v b : ℝ) (hvb : 0 < v + b) (hb : 0 < b) (S : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g)
    (hsum : Summable S) : ∃ M : ℕ, ∀ q : ℕ → ℝ, (∀ g, 0 ≤ q g ∧ q g ≤ 1) → (∀ g < M, q g = 1) →
      ∑' g, S g * v ≤ ∑' g, S g * q g * (v + b) := by
  have h0 : 0 ≤ ∑' g, S g := tsum_nonneg hS
  -- what is left of the sum after generation `M`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∑' g, S (g + M) ≤ b / (v + b) * ∑' g, S g := by
    rcases h0.eq_or_lt with h1 | h1
    · refine ⟨0, ?_⟩
      rw [← h1, mul_zero]
      simp [← h1]
    · have h2 : 0 < b / (v + b) * ∑' g, S g := mul_pos (div_pos hb hvb) h1
      exact ((tendsto_sum_nat_add S).eventually (eventually_le_nhds h2)).exists
  refine ⟨M, fun q hq hq1 => ?_⟩
  rw [whole_future v b hvb S q hS hsum hq]
  have h3 : Summable fun g => S g * (1 - q g) :=
    hsum.of_nonneg_of_le (fun g => mul_nonneg (hS g) (sub_nonneg.2 (hq g).2)) fun g =>
      mul_le_of_le_one_right (hS g) (by linarith [(hq g).1])
  refine le_trans ?_ hM
  rw [← h3.sum_add_tsum_nat_add M, sum_eq_zero fun g hg => by rw [hq1 g (mem_range.1 hg)]; ring, zero_add]
  exact ((summable_nat_add_iff M).2 h3).tsum_le_tsum
    (fun g => mul_le_of_le_one_right (hS _) (by linarith [(hq (g + M)).1])) ((summable_nat_add_iff M).2 hsum)

/-- **The dividing line.** That refusing is worth more from some `N` on, for every work whose total `P` passes
`b / (v + b)`, holds exactly when the sum of the `S g` is infinite. A chance of lasting for good is enough for that and
not needed (`Veil.ToleranceControls.lasting_not_needed`). -/
theorem one_total_iff (v b : ℝ) (hv : 0 < v) (hb : 0 < b) (S : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) :
    (∀ (P : ℝ) (q : ℕ → ℝ), (∀ g, 0 ≤ q g ∧ q g ≤ 1) → Antitone q → Tendsto q atTop (𝓝 (1 - P)) → b / (v + b) < P →
      ∀ᶠ N in atTop, worked v (fun _ => b) S q N < refused v S N) ↔ ¬ Summable S := by
  have hvb : 0 < v + b := by linarith
  refine ⟨fun h hsum => ?_, fun hsum P q _ _ hlim hP => (refusal_worth_more v b P hvb S q hS hsum hlim hP).2⟩
  obtain ⟨M, hM⟩ := late_hazard_accepted v b hvb hb S hS hsum
  have h1 : ∀ g, (0 : ℝ) ≤ (if g < M then 1 else 0) ∧ (if g < M then (1 : ℝ) else 0) ≤ 1 := fun g => by
    split_ifs <;> norm_num
  have h2 : Antitone fun g : ℕ => if g < M then (1 : ℝ) else 0 := fun g g' hg => by
    dsimp only
    split_ifs <;> first | omega | norm_num
  have h3 : Tendsto (fun g : ℕ => if g < M then (1 : ℝ) else 0) atTop (𝓝 (1 - 1)) := by
    rw [sub_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with g hg
    rw [ite_eq_right (not_lt.2 hg)]
  have h4 := h 1 _ h1 h2 h3 ((div_lt_one hvb).2 (by linarith))
  obtain ⟨N, hN⟩ := h4.exists
  have h5 := (whole_future_every v b hvb S _ hS hsum h1 h2).1 (hM _ h1 fun g hg => ite_eq_left hg) N
  linarith

/-! ### 4. Fixed hazards -/

/-- (helper) Fixed hazards, with the chance `ρ` that the world outside lets a generation pass. -/
theorem fixed_hazard_base (v b ρ h : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) : ∑' g : ℕ, ρ ^ (g + 1) * v ≤ ∑' g : ℕ, ρ ^ (g + 1) * (1 - h) ^ (g + 1) * (v + b) ↔
      h ≤ b * (1 - ρ) / (v + b * (1 - ρ)) := by
  have h1 : 0 ≤ ρ * (1 - h) := mul_nonneg hρ0.le (by linarith)
  have h2 : ρ * (1 - h) < 1 := by nlinarith
  have h3 : ∑' g : ℕ, ρ ^ (g + 1) = ρ / (1 - ρ) := by
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0.le hρ1]
    field_simp
  have h4 : ∑' g : ℕ, ρ ^ (g + 1) * (1 - h) ^ (g + 1) = ρ * (1 - h) / (1 - ρ * (1 - h)) := by
    simp only [← mul_pow, pow_succ (ρ * (1 - h))]
    rw [tsum_mul_right, tsum_geometric_of_lt_one h1 h2]
    field_simp
  have h5 : 0 < 1 - ρ := by linarith
  have h6 : 0 < 1 - ρ * (1 - h) := by linarith
  have h7 : 0 < v + b * (1 - ρ) := by positivity
  rw [tsum_mul_right, tsum_mul_right, h3, h4, le_div_iff₀ h7, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ h5 h6]
  have h8 : ρ * (1 - h) * (v + b) * (1 - ρ) - ρ * v * (1 - ρ * (1 - h)) =
      ρ * (b * (1 - ρ) - h * (v + b * (1 - ρ))) := by ring
  constructor
  · intro h9
    have h10 : 0 ≤ ρ * (b * (1 - ρ) - h * (v + b * (1 - ρ))) := by linarith
    linarith [nonneg_of_mul_nonneg_right h10 hρ0]
  · intro h9
    linarith [mul_nonneg hρ0.le (sub_nonneg.2 h9)]

/-- **Fact (iii), fixed hazards.** With a fixed hazard `r` from elsewhere and `h` from the work in each generation, a
generation counted if the world lasts to its end, the work is worth at least as much over the whole future exactly up to
`h = b r / (v + b r)`. -/
theorem fixed_hazard (v b r h : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (hr0 : 0 < r) (hr1 : r < 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ∑' g : ℕ, (1 - r) ^ (g + 1) * v ≤ ∑' g : ℕ, (1 - r) ^ (g + 1) * (1 - h) ^ (g + 1) * (v + b) ↔
      h ≤ b * r / (v + b * r) := by
  have h1 := fixed_hazard_base v b (1 - r) h hv hb (by linarith) (by linarith) hh0 hh1
  rwa [sub_sub_cancel] at h1

/-- **Accepted for good although `P = 1`.** A fixed hazard `h > 0` ends a world that nothing else ends for certain:
`(1 − h) ^ (g + 1)` falls to `1 − 1`. Up to `b r / (v + b r)` the work is all the same worth at least as much for every
`N`. -/
theorem fixed_hazard_certain (v b r h : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (hr0 : 0 < r) (hr1 : r < 1) (hh0 : 0 < h)
    (hh1 : h ≤ 1) : Tendsto (fun g : ℕ => (1 - h) ^ (g + 1)) atTop (𝓝 (1 - 1)) ∧ (h ≤ b * r / (v + b * r) →
      ∀ N, refused v (fun g => (1 - r) ^ (g + 1)) N ≤
        worked v (fun _ => b) (fun g => (1 - r) ^ (g + 1)) (fun g => (1 - h) ^ (g + 1)) N) := by
  have h0 : 0 ≤ 1 - h := by linarith
  constructor
  · rw [sub_self]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 (by linarith)).comp (tendsto_add_atTop_nat 1)
  · intro h1
    refine (whole_future_every v b (by linarith) _ _ (fun g => pow_nonneg (by linarith) _) ?_
      (fun g => ⟨pow_nonneg h0 _, pow_le_one₀ h0 (by linarith)⟩) ?_).1
      ((fixed_hazard v b r h hv hb hr0 hr1 hh0.le hh1).2 h1)
    · exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by linarith) (by linarith))
    · exact fun g g' hg => pow_le_pow_of_le_one h0 (by linarith) (Nat.add_le_add_right hg 1)

/-- **No fixed hazard from elsewhere.** Where nothing else ends the world, no fixed hazard `h > 0` of the work is
accepted for good: refusing is worth more from some `N` on. -/
theorem no_outside_hazard (v b h : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ∀ᶠ N in atTop, worked v (fun _ => b) (fun _ => 1) (fun g => (1 - h) ^ (g + 1)) N < refused v (fun _ => 1) N := by
  have hvb : 0 < v + b := by linarith
  refine (refusal_worth_more v b 1 hvb _ _ (fun _ => zero_le_one) (lasting_sum_infinite _ 1 one_pos fun _ => le_rfl)
    ?_ ((div_lt_one hvb).2 (by linarith))).2
  rw [sub_self]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp (tendsto_add_atTop_nat 1)

/-- **Generations that grow.** Let each generation be worth `G` times the one before, with `b / v` unchanged. While
`(1 − r) G < 1`, the limit is that of `fixed_hazard` with `1 − (1 − r) G` in place of `r`. -/
theorem growing_worth (v b r h G : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (hr1 : r < 1) (hG : 0 < G) (hG1 : (1 - r) * G < 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ∑' g : ℕ, (1 - r) ^ (g + 1) * (G ^ g * v) ≤ ∑' g : ℕ, (1 - r) ^ (g + 1) * (1 - h) ^ (g + 1) * (G ^ g * (v + b)) ↔
      h ≤ b * (1 - (1 - r) * G) / (v + b * (1 - (1 - r) * G)) := by
  rw [← fixed_hazard_base v b ((1 - r) * G) h hv hb (mul_pos (by linarith) hG) hG1 hh0 hh1]
  have h1 : ∀ g : ℕ, ((1 - r) * G) ^ (g + 1) * v = G * ((1 - r) ^ (g + 1) * (G ^ g * v)) := fun g => by
    rw [mul_pow, pow_succ G]; ring
  have h2 : ∀ g : ℕ, ((1 - r) * G) ^ (g + 1) * (1 - h) ^ (g + 1) * (v + b) =
      G * ((1 - r) ^ (g + 1) * (1 - h) ^ (g + 1) * (G ^ g * (v + b))) := fun g => by
    rw [mul_pow, pow_succ G]; ring
  simp only [h1, h2, tsum_mul_left]
  exact (mul_le_mul_iff_right₀ hG).symm

/-- **Once `(1 − r) G ≥ 1`, no fixed hazard is accepted for good.** -/
theorem growing_worth_refused (v b r h G : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (hG1 : 1 ≤ (1 - r) * G)
    (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ∀ᶠ N in atTop, worked v (fun _ => b) (fun g => ((1 - r) * G) ^ (g + 1)) (fun g => (1 - h) ^ (g + 1)) N <
      refused v (fun g => ((1 - r) * G) ^ (g + 1)) N := by
  have hvb : 0 < v + b := by linarith
  refine (refusal_worth_more v b 1 hvb _ _ (fun g => pow_nonneg (by linarith) _)
    (lasting_sum_infinite _ 1 one_pos fun g => one_le_pow₀ hG1) ?_ ((div_lt_one hvb).2 (by linarith))).2
  rw [sub_self]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp (tendsto_add_atTop_nat 1)

/-! ### 5. The total is chosen once -/

/-- **The test made again after each survival.** Let `A k` be the event that the first `k` totals were spent with no
catastrophe, and let each total, given that the earlier ones were survived, bring a catastrophe with chance at most
`b / (v + b)`, which passes the test of (i) again every time. Then the chance of surviving `k` totals is at least
`(v / (v + b)) ^ k`, and it is that where each total is used in full. -/
theorem renewed_survival {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (v b : ℝ)
    (hv : 0 ≤ v) (hvb : 0 < v + b) (A : ℕ → Set Ω) (hA : ∀ k, MeasurableSet (A k)) (hA0 : A 0 = Set.univ)
    (hA' : Antitone A) :
    ((∀ k, μ.real (A k \ A (k + 1)) ≤ b / (v + b) * μ.real (A k)) → ∀ k, (v / (v + b)) ^ k ≤ μ.real (A k)) ∧
      ((∀ k, μ.real (A k \ A (k + 1)) = b / (v + b) * μ.real (A k)) → ∀ k, μ.real (A k) = (v / (v + b)) ^ k) := by
  have h0 : v / (v + b) = 1 - b / (v + b) := by field_simp; ring
  have h1 : ∀ k, μ.real (A (k + 1)) = μ.real (A k) - μ.real (A k \ A (k + 1)) := fun k => by
    rw [measureReal_sdiff (hA' (Nat.le_succ k)) (hA _)]; ring
  constructor
  · intro h k
    induction k with
    | zero => rw [pow_zero, hA0, probReal_univ]
    | succ k ih =>
      have h2 := mul_le_mul_of_nonneg_right ih (div_nonneg hv hvb.le)
      rw [pow_succ, h1]
      have h3 : μ.real (A k) * (v / (v + b)) = μ.real (A k) - b / (v + b) * μ.real (A k) := by rw [h0]; ring
      linarith [h k]
  · intro h k
    induction k with
    | zero => rw [pow_zero, hA0, probReal_univ]
    | succ k ih => rw [pow_succ, h1, h k, ← ih, h0]; ring

/-- **From the second on, the first chooser refuses the whole.** Two or more totals of `b / (v + b)`, each taken after
the last was survived, come to more than `b / (v + b)`; so where the sum of the `S g` is infinite, refusing all of them
is worth more from some `N` on (fact (ii)). The chance of surviving `k` of them falls to zero as `k` grows. -/
theorem renewed_refused (v b : ℝ) (hv : 0 < v) (hb : 0 < b) :
    (∀ k, 2 ≤ k → b / (v + b) < 1 - (v / (v + b)) ^ k ∧ ∀ S q : ℕ → ℝ, (∀ g, 0 ≤ S g) → ¬ Summable S →
      Tendsto q atTop (𝓝 ((v / (v + b)) ^ k)) → ∀ᶠ N in atTop, worked v (fun _ => b) S q N < refused v S N) ∧
      Tendsto (fun k : ℕ => (v / (v + b)) ^ k) atTop (𝓝 0) := by
  have hvb : 0 < v + b := by linarith
  have h0 : 0 < v / (v + b) := div_pos hv hvb
  have h1 : v / (v + b) < 1 := (div_lt_one hvb).2 (by linarith)
  have h2 : ∀ k, 2 ≤ k → b / (v + b) < 1 - (v / (v + b)) ^ k := fun k hk => by
    have h3 : (v / (v + b)) ^ k < v / (v + b) := by
      calc (v / (v + b)) ^ k < (v / (v + b)) ^ 1 := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
        _ = v / (v + b) := pow_one _
    have h4 : v / (v + b) = 1 - b / (v + b) := by field_simp; ring
    linarith
  refine ⟨fun k hk => ⟨h2 k hk, fun S q hS hsum hlim => ?_⟩, tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1⟩
  refine (refusal_worth_more v b (1 - (v / (v + b)) ^ k) hvb S q hS hsum ?_ (h2 k hk)).2
  rwa [sub_sub_cancel]

/-! ### 6. Gains that fall to zero -/

/-- **Gains that fall to zero.** If what the work adds to a generation falls to zero, and the sum of the `S g` is
infinite, every `P > 0` is refused: refusing is worth more from some `N` on, however large the early gains were. -/
theorem fading_gains (v P : ℝ) (hv : 0 < v) (hP : 0 < P) (b S q : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (hb : Tendsto b atTop (𝓝 0)) (hlim : Tendsto q atTop (𝓝 (1 - P))) :
    ∀ᶠ N in atTop, worked v b S q N < refused v S N := by
  refine (refusal_worth_more_gains v 0 P b S q hS hsum hb hlim ?_).2
  linarith [mul_pos hv hP]

/-- **What a slack buys, the outside sealed.** Where nothing refused runs outside, refusing all work has no hazard, and
a plan within the slack `ξ` has a hazard of at most `ξ`. It then serves no party more than `ξ / c`, with `c = γ ῑ`. -/
theorem slack_serves {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ Fintype.card ι) (c ξ : ℝ)
    (hc : 0 < c) (u e : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (h : Veil.hazard m c u e ≤ ξ) (p : ι) :
    e p ≤ ξ / c := by
  obtain ⟨A, hA, hc'⟩ := exists_superset_card_eq (s := {p}) (by rw [card_singleton]; exact hm1) hm
  have h1 : e p ≤ Veil.topSum m e :=
    (single_le_sum (fun q _ => he q) (hA (mem_singleton_self p))).trans (Veil.le_topSum m e A hc')
  have h2 : 0 ≤ ∑ q, u q * e q := sum_nonneg fun q _ => mul_nonneg (hu q) (he q)
  rw [le_div_iff₀ hc]
  unfold Veil.hazard at h
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]

/-- **A tolerance for all time buys service that fades.** If the slacks have a finite sum and the charge `c` for a unit
stays, what every party is served falls to zero. -/
theorem service_fades {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ Fintype.card ι) (c : ℝ)
    (hc : 0 < c) (ξ : ℕ → ℝ) (hξ : Summable ξ) (u e : ℕ → ι → ℝ) (hu : ∀ t p, 0 ≤ u t p) (he : ∀ t p, 0 ≤ e t p)
    (h : ∀ t, Veil.hazard m c (u t) (e t) ≤ ξ t) (p : ι) : Tendsto (fun t => e t p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => ξ t / c) atTop (𝓝 0) := by simpa using hξ.tendsto_atTop_zero.div_const c
  exact squeeze_zero (fun t => he t p) (fun t => slack_serves m hm1 hm c (ξ t) hc (u t) (e t) (hu t) (he t) (h t) p) h1

/-! ### 7. A bounded worth of the whole -/

/-- **If the whole is worth a bounded function of the sum, no chance is small enough in the long run.** Let refusing be
safe, let `U` be the worth of a sum of worths, below a bound `Umax` that it approaches, and let `p i` be the chance
that the work ends the world after `i` generations. If any `p i` is positive, refusing is worth more from some `N` on.
-/
theorem bounded_worth (v b : ℝ) (hv : 0 < v) (U : ℝ → ℝ) (Umax : ℝ) (hU : ∀ x, U x < Umax)
    (hlim : Tendsto U atTop (𝓝 Umax)) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∀ N, ∑ i ∈ range N, p i ≤ 1) (j : ℕ)
    (hj : 0 < p j) :
    ∀ᶠ N : ℕ in atTop,
      ∑ i ∈ range N, p i * U (i * (v + b)) + (1 - ∑ i ∈ range N, p i) * U (N * (v + b)) < U (N * v) := by
  have h1 : 0 < p j * (Umax - U (j * (v + b))) := mul_pos hj (sub_pos.2 (hU _))
  have h2 : Tendsto (fun N : ℕ => U (N * v)) atTop (𝓝 Umax) :=
    hlim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hv)
  filter_upwards [h2.eventually (lt_mem_nhds (sub_lt_self Umax h1)), eventually_gt_atTop j] with N h3 h4
  refine lt_of_le_of_lt ?_ h3
  have h5 : ∑ i ∈ range N, p i * U (i * (v + b)) ≤
      ∑ i ∈ range N, (p i * Umax - if i = j then p j * (Umax - U (j * (v + b))) else 0) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i = j
    · rw [hi, ite_eq_left rfl]; linarith
    · rw [ite_eq_right hi, sub_zero]; exact mul_le_mul_of_nonneg_left (hU _).le (hp i)
  rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_range.2 h4), ← sum_mul] at h5
  have h6 : (1 - ∑ i ∈ range N, p i) * U (N * (v + b)) ≤ (1 - ∑ i ∈ range N, p i) * Umax :=
    mul_le_mul_of_nonneg_left (hU _).le (sub_nonneg.2 (hsum N))
  linarith

/-! ### 8. What every role could accept -/

/-- **One role.** A role that loses `v > 0` in a catastrophe and gains `b ≥ 0` otherwise, and judges by expected worth
beside a safe refusal, accepts a chance `P` exactly up to `b / (v + b)`. -/
theorem role_accepts (v b P : ℝ) (hvb : 0 < v + b) : 0 ≤ (1 - P) * b - P * v ↔ P ≤ b / (v + b) := by
  rw [le_div_iff₀ hvb]
  constructor <;> intro h <;> linarith

/-- **All roles.** All accept a chance `P` exactly up to the least `b i / (v i + b i)`. -/
theorem all_roles_accept {ι : Type*} [Fintype ι] [Nonempty ι] (v b : ι → ℝ) (hv : ∀ i, 0 < v i) (hb : ∀ i, 0 ≤ b i)
    (P : ℝ) : (∀ i, 0 ≤ (1 - P) * b i - P * v i) ↔
      P ≤ univ.inf' univ_nonempty fun i => b i / (v i + b i) := by
  rw [le_inf'_iff]
  exact ⟨fun h i _ => (role_accepts _ _ P (by linarith [hv i, hb i])).1 (h i),
    fun h i => (role_accepts _ _ P (by linarith [hv i, hb i])).2 (h i (mem_univ i))⟩

/-- **Behind the veil, a lottery over the roles** with weights `w i` accepts a chance `P` exactly up to the mean gain
over the mean of stake and gain: how the gain is shared does not count where the stakes are equal. -/
theorem lottery_accepts {ι : Type*} [Fintype ι] (w v b : ι → ℝ) (hvb : 0 < ∑ i, w i * (v i + b i)) (P : ℝ) :
    0 ≤ ∑ i, w i * ((1 - P) * b i - P * v i) ↔ P ≤ (∑ i, w i * b i) / ∑ i, w i * (v i + b i) := by
  have h1 : ∑ i, w i * ((1 - P) * b i - P * v i) = ∑ i, w i * b i - P * ∑ i, w i * (v i + b i) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h1, le_div_iff₀ hvb, sub_nonneg]

/-! ### 9. The worked figures -/

/-- **The limit at a tenth.** Work that adds a tenth to what a generation is worth allows a total of `1 / 11`; a total
of `1 / 100` needs a gain of `1 / 99`. -/
theorem worked_total (v b : ℝ) (hv : 0 < v) (hb : 0 ≤ b) :
    (b = v / 10 → b / (v + b) = 1 / 11) ∧ (1 / 100 ≤ b / (v + b) ↔ 1 / 99 ≤ b / v) := by
  constructor
  · rintro rfl; field_simp; norm_num
  · rw [div_le_div_iff₀ (by norm_num) (by linarith), div_le_div_iff₀ (by norm_num) hv]
    constructor <;> intro h <;> linarith

/-- **Renewed totals.** At a gain of a tenth the chance of surviving is `0.62` after five totals and `0.009` after
fifty. -/
theorem worked_renewals (v b : ℝ) (hv : 0 < v) (hb : b = v / 10) :
    |(v / (v + b)) ^ 5 - 62 / 100| ≤ 5 / 1000 ∧ |(v / (v + b)) ^ 50 - 9 / 1000| ≤ 5 / 10000 := by
  have h1 : v / (v + b) = 10 / 11 := by rw [hb]; field_simp; norm_num
  rw [h1, abs_le, abs_le]
  norm_num

/-- **Fixed hazards, a year at a time.** At a gain of a tenth the limit is `1` in `8,700,001` where the hazard from
elsewhere is `1` in `870,000`, and `1` in `10,001` where it is `1` in `1,000`. -/
theorem worked_fixed (v b : ℝ) (hv : 0 < v) (hb : b = v / 10) :
    b * (1 / 870000) / (v + b * (1 / 870000)) = 1 / 8700001 ∧ b * (1 / 1000) / (v + b * (1 / 1000)) = 1 / 10001 := by
  subst hb
  constructor <;> field_simp <;> norm_num

/-- **Growth.** At a hazard of `1 / 100` a generation from elsewhere, growth of one percent a generation puts a
hundredth of it in its place, and growth of two percent leaves none. -/
theorem worked_growth : (1 : ℝ) - (1 - 1 / 100) * (1 + 1 / 100) = 1 / 100 * (1 / 100) ∧
    (1 : ℝ) ≤ (1 - 1 / 100) * (1 + 2 / 100) := by
  norm_num

/-- **Ten roles with equal stakes.** If nine gain a ninth of a stake each and one gains nothing, together they accept
only `P = 0`; if the gain is shared equally, all accept `1 / 11`; an equal chance of every role accepts `1 / 11` either
way. -/
theorem worked_roles (b : Fin 10 → ℝ) (hb : b = fun i => if i = 0 then 0 else 1 / 9) (P : ℝ) (hP : 0 ≤ P) :
    ((∀ i, 0 ≤ (1 - P) * b i - P * 1) ↔ P = 0) ∧
      ((∀ _i : Fin 10, 0 ≤ (1 - P) * (1 / 10) - P * 1) ↔ P ≤ 1 / 11) ∧
      (0 ≤ ∑ i, 1 / 10 * ((1 - P) * b i - P * 1) ↔ P ≤ 1 / 11) ∧
      (0 ≤ ∑ _i : Fin 10, 1 / 10 * ((1 - P) * (1 / 10) - P * 1) ↔ P ≤ 1 / 11) := by
  subst hb
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, fun h _ => ?_⟩, ?_, ?_⟩
  · have := h 0
    simp only [ite_true] at this
    linarith
  · rintro rfl i
    dsimp only
    split_ifs <;> norm_num
  · linarith [h 0]
  · linarith
  · rw [Fin.sum_univ_succ]
    simp only [ite_true, Fin.succ_ne_zero, ite_false, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    constructor <;> intro h <;> linarith
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    constructor <;> intro h <;> linarith

end Veil.Tolerance
