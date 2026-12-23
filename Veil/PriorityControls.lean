/-
veil: release 57, negative controls for `Veil.Priority` (Section 10, severe harm first). PROOFS, 23 December 2026.
The statements are those of statements/PriorityControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Priority

/-!
# Veil.PriorityControls: what each premise is for

In every example plan `x` has the smaller chance of a world-ending harm, or an equal one where that is the premise
dropped, and `y` is worth more all the same.
1. `Veil.Priority.severe_harm_first` and `passing_gain_loses` need the infinite sum of the `S g` (`needs_infinite_sum`),
   a gain with a finite sum (`needs_passing_gain`), a life worth at least a fixed `v > 0` (`needs_positive_floor`), and
   a harm that ends the world or is felt in every later generation: one from which the world recovers has a price
   (`passing_harm_has_a_price`).
2. `Veil.Priority.postponing_better` needs that the expected number of generations under the work is infinite
   (`waiting_needs_lasting`). `Veil.Priority.no_best_plan` needs charges that never stop: `best_where_charges_stop`.
   Its premises can be met together: `no_best_plan_example`.
3. `Veil.Priority.worst_off_first` needs that no generation under `x` is worth less than the later ones
   (`worst_off_needs_level`).
4. A chooser with a bounded valuation of the whole sum, not of each generation's life, need not rank by the chances
   (`bounded_whole_can_differ`).
-/

open Filter Finset
open scoped Topology
open Veil.Priority

namespace Veil.PriorityControls

/-- (helper) The powers of one half from the second on add up to less than one half. -/
theorem half_sum (n : ℕ) : ∑ g ∈ range n, (1 / 2 : ℝ) ^ (g + 1 + 1) < 1 / 2 := by
  have h1 : ∑ g ∈ range n, (1 / 2 : ℝ) ^ (g + 1 + 1) = 1 / 2 - (1 / 2) ^ (n + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ (1 / 2 : ℝ) (n + 1)]; ring
  rw [h1]
  linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (n + 1)]

/-- (helper) A gain to the first generation only. -/
theorem first_only (w : ℕ → ℝ) (c : ℝ) : {g : ℕ | w g < if g = 0 then c else w g}.Finite := by
  refine (Set.finite_singleton 0).subset fun g hg => ?_
  rw [Set.mem_ofPred_eq] at hg
  rw [Set.mem_singleton_iff]
  by_contra h
  rw [ite_eq_right h] at hg
  exact lt_irrefl _ hg

/-- **The infinite sum is needed.** With a hazard of `1 / 2` a generation from elsewhere, a plan that ends the world
with chance `1 / 10` and gives the first generation ten times as much is worth more, for every `N` from one on. The
expected number of generations is finite, and that makes a price. -/
theorem needs_infinite_sum : ∃ S wy : ℕ → ℝ, (∀ g, 0 < S g) ∧ Summable S ∧ {g | (1 : ℝ) < wy g}.Finite ∧
    ∀ N, 1 ≤ N → total S (fun _ => 1) (fun _ => 1) N < total S (fun _ => 1 - 1 / 10) wy N := by
  refine ⟨fun g => (1 / 2) ^ (g + 1), fun g => if g = 0 then 10 else 1, fun g => by positivity,
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num)), first_only (fun _ => 1) 10,
    fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h1 := half_sum n
  rw [total, total, sum_range_succ', sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, ite_true, mul_one, ← sum_mul]
  norm_num at h1 ⊢
  linarith

/-- **A gain that lasts is not covered.** Where nothing else ends the world, a work that doubles what every generation
is worth and ends the world with chance `1 / 4 < b / (v + b) = 1 / 2` is worth more for every `N` from one on
(`Veil.Tolerance.total_enough`). -/
theorem needs_passing_gain : ¬ Summable (fun _ : ℕ => (1 : ℝ) * max 0 (2 - 1)) ∧
    ∀ N, 1 ≤ N → total (fun _ => 1) (fun _ => 1) (fun _ => 1) N <
      total (fun _ => 1) (fun _ => 1 - 1 / 4) (fun _ => 2) N := by
  constructor
  · intro h
    have h1 := (summable_const_iff _).1 h
    norm_num at h1
  · intro N hN
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    simp only [total, sum_const, card_range, nsmul_eq_mul]
    linarith

/-- **A life worth at least a fixed amount is needed.** Where nothing else ends the world but what a life is worth falls
to zero, halving with each generation, a plan that ends the world with chance `1 / 2` and gives ten to the first
generation is worth more for every `N` from one on, although every life is worth something. -/
theorem needs_positive_floor : (∀ g : ℕ, (0 : ℝ) < (1 / 2) ^ (g + 1)) ∧
    {g : ℕ | (1 / 2 : ℝ) ^ (g + 1) < if g = 0 then 10 else (1 / 2) ^ (g + 1)}.Finite ∧
    ∀ N, 1 ≤ N → total (fun _ => 1) (fun _ => 1) (fun g => (1 / 2) ^ (g + 1)) N <
      total (fun _ => 1) (fun _ => 1 - 1 / 2) (fun g => if g = 0 then 10 else (1 / 2) ^ (g + 1)) N := by
  refine ⟨fun g => by positivity, first_only _ 10, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h1 := half_sum n
  rw [total, total, sum_range_succ', sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, ite_true, one_mul, ← mul_sum]
  norm_num at h1 ⊢
  linarith

/-- **A harm from which the world recovers has a price.** Let nothing end the world under either plan. If `y` gives one
generation a hundred times what a life is worth and takes from the next one everything, `y` leads by `98` lives' worth
for every `N` from two on: a loss to one generation, however severe, is weighed against a gain. -/
theorem passing_harm_has_a_price (N : ℕ) (hN : 2 ≤ N) :
    total (fun _ => 1) (fun _ => 1) (fun g => if g = 0 then 100 else if g = 1 then 0 else 1) N -
      total (fun _ => 1) (fun _ => 1) (fun _ => 1) N = 98 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [total, sum_range_succ]
  | succ n hn ih =>
    have h1 : ∀ w : ℕ → ℝ, total (fun _ => 1) (fun _ => 1) w (n + 1) = total (fun _ => 1) (fun _ => 1) w n + w n :=
      fun w => by rw [total, sum_range_succ, ← total, one_mul, one_mul]
    rw [h1, h1, ite_eq_right (by omega), ite_eq_right (by omega)]
    linarith

/-- **Waiting needs a work that may last.** With a charge of `1 / 2` in every generation the work ends the world for
certain, and so does the plan that waits one generation. If the work gives the first generation ten times as much, doing
it at once is worth more for every `N` from one on: a sum below two for waiting, five from the first generation for not
waiting. So `P y < 1`, or an infinite expected number of generations under `y`, is a premise. -/
theorem waiting_needs_lasting : ¬ Summable (fun _ : ℕ => (1 : ℝ)) ∧
    Tendsto (lasts fun _ => 1 / 2) atTop (𝓝 (1 - 1)) ∧
    ∀ N, 1 ≤ N → total (fun _ => 1) (lasts (postponed (fun _ => 0) (fun _ => 1 / 2) (1 : ℕ)))
      (postponed (fun _ => 1) (fun g => if g = 0 then 10 else 1) (1 : ℕ)) N <
        total (fun _ => 1) (lasts fun _ => 1 / 2) (fun g => if g = 0 then 10 else 1) N := by
  have h0 : ∀ g, lasts (fun _ => 1 / 2) g = (1 / 2 : ℝ) ^ (g + 1) := fun g => by
    rw [lasts, prod_const, card_range]; norm_num
  have h1 : ∀ g, lasts (postponed (fun _ => 0) (fun _ => 1 / 2) (1 : ℕ)) g = (1 / 2 : ℝ) ^ g := fun g => by
    rw [lasts, prod_range_succ', postponed_lt _ _ 1 0 one_pos,
      prod_congr rfl fun i _ => by rw [postponed_ge _ _ 1 (i + 1) (Nat.le_add_left 1 i)], prod_const, card_range]
    norm_num
  refine ⟨fun h => one_ne_zero ((summable_const_iff _).1 h), ?_, fun N hN => ?_⟩
  · simp only [funext h0, sub_self]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [total, total, sum_range_succ', sum_range_succ', postponed_lt _ _ 1 0 one_pos]
    have h2 : ∑ g ∈ range n, 1 * lasts (postponed (fun _ => 0) (fun _ => 1 / 2) (1 : ℕ)) (g + 1) *
        postponed (fun _ => 1) (fun g => if g = 0 then 10 else 1) (1 : ℕ) (g + 1) =
          2 * ∑ g ∈ range n, (1 / 2 : ℝ) ^ (g + 1 + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun g _ => ?_
      rw [h1, postponed_ge _ _ 1 (g + 1) (Nat.le_add_left 1 g), ite_eq_right (Nat.succ_ne_zero g), pow_succ _ (g + 1)]
      ring
    have h3 : 0 ≤ ∑ g ∈ range n, 1 * lasts (fun _ => 1 / 2) (g + 1) * (if g + 1 = 0 then 10 else (1 : ℝ)) := by
      refine sum_nonneg fun g _ => ?_
      rw [h0, ite_eq_right (Nat.succ_ne_zero g)]
      positivity
    rw [h2, h0, h1, ite_eq_left rfl]
    have h4 := half_sum n
    linarith

/-- **Where the charges stop there is a best plan.** If the work has a charge above zero in each of its first `m`
generations and none after, the plan that waits `m` generations and then works is worth at least as much from some `N`
on as every other plan of the family, refusing forever included. -/
theorem best_where_charges_stop (v b : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (S p : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g)
    (hsum : ¬ Summable S) (h1 : ∀ i, p i < 1) (m : ℕ) (hp : ∀ i < m, 0 < p i) (hp' : ∀ i, m ≤ i → p i = 0) (M : ℕ∞) :
    ∀ᶠ N in atTop, waits v b S p M N ≤ waits v b S p m N := by
  have h0 : ∀ i, 0 ≤ p i := fun i => by
    rcases lt_or_ge i m with hi | hi
    · exact (hp i hi).le
    · exact (hp' i hi).ge
  rcases lt_or_ge M (m : ℕ∞) with hM | hM
  · lift M to ℕ using hM.ne_top
    have hM' : M < m := Nat.cast_lt.1 hM
    have hq := charge_bounds p h0 (fun i => (h1 i).le) M
    have hq1 : ∀ i : ℕ, postponed (fun _ => 0) p M i < 1 := fun i => by
      unfold postponed; split_ifs <;> [exact zero_lt_one; exact h1 i]
    have hle : ∀ i : ℕ, postponed (fun _ => 0) p M i ≤ p i := fun i => by
      unfold postponed; split_ifs <;> [exact h0 i; exact le_rfl]
    have hps : Summable p := summable_of_hasFiniteSupport ((Set.finite_lt_nat m).subset fun i hi => by
      rw [Set.mem_ofPred_eq]
      by_contra h
      exact hi (hp' i (not_lt.1 h)))
    obtain ⟨c, hc, hc'⟩ := Veil.prod_bdd_below_of_bdd (postponed (fun _ => 0) p M) hq.1 hq1
      ⟨∑' i, p i, fun t => (sum_le_sum fun i _ => hle i).trans (hps.sum_le_tsum _ fun i _ => h0 i)⟩
    filter_upwards [lead_eventually _ _ (waiting_longer v b hv hb S p hS h0 (fun i => (h1 i).le) M m
      ⟨M, le_rfl, hM', hp M hM'⟩ (still_infinite S _ c hc hS hsum fun g => hc' (g + 1)))] with N hN using hN.le
  · have h2 : ∀ M' : ℕ∞, (m : ℕ∞) ≤ M' → ∀ g, lasts (postponed (fun _ => 0) p M') g = 1 := fun M' hM' g => by
      refine prod_eq_one fun i _ => ?_
      unfold postponed
      split_ifs with hi
      · rw [sub_zero]
      · rw [hp' i (Nat.cast_le.1 (hM'.trans (not_lt.1 hi))), sub_zero]
    refine Eventually.of_forall fun N => ?_
    rw [waits, waits, total, total]
    refine sum_le_sum fun g _ => ?_
    rw [h2 M hM, h2 m le_rfl]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [hS g])
    unfold postponed
    split_ifs with h3 h4
    · exact le_rfl
    · linarith
    · exact absurd (lt_of_lt_of_le ‹_› hM) h3
    · exact le_rfl

/-- **The premises of `Veil.Priority.no_best_plan` can be met together.** Where nothing else ends the world, a work that
gives a lasting tenth and has a charge of `1 / 2`, then `1 / 4`, `1 / 8`, and so on: no plan that waits is best, and
refusing forever is not. -/
theorem no_best_plan_example (M : ℕ∞) : ∃ M' : ℕ, Tendsto (fun N =>
    waits 1 (1 / 10) (fun _ => 1) (fun i => (1 / 2) ^ (i + 1)) M' N -
      waits 1 (1 / 10) (fun _ => 1) (fun i => (1 / 2) ^ (i + 1)) M N) atTop atTop := by
  refine no_best_plan 1 (1 / 10) one_pos (by norm_num) _ _ (fun _ => zero_le_one)
    (fun h => one_ne_zero ((summable_const_iff _).1 h)) (fun i => by positivity)
    (fun i => pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero i))
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
    (Frequently.of_forall fun i => by positivity) M

/-- **The worst-off generation: a level that all have is needed.** Where nothing else ends the world, `v = b = 1`: `x`
waits one generation, after which the work has no charge left, and `y` works at once with chance `1 / 10`. The lowest
prospect is `1` under `x`, that of the generation that waited, and `9 / 5` under `y`. -/
theorem worst_off_needs_level : (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / (1 + 1) ∧
    ⨅ g : ℕ, (1 : ℝ) * 1 * (if g = 0 then 1 else 2) = 1 ∧ ⨅ _g : ℕ, (1 : ℝ) * (1 - 1 / 10) * 2 = 9 / 5 := by
  refine ⟨by norm_num, by norm_num, le_antisymm ?_ (le_ciInf fun g => by split_ifs <;> norm_num), ?_⟩
  · refine (ciInf_le ⟨0, ?_⟩ 0).trans (by norm_num)
    rintro _ ⟨g, rfl⟩
    dsimp only
    split_ifs <;> norm_num
  · rw [ciInf_const]
    norm_num

/-- **A bounded valuation of the whole need not rank by the chances.** Let each generation be worth `1`, let the whole
be worth `s / (1 + s)` if the sum is `s`, and let nothing else end the world. Under `x` the world ends at the start with
chance `1 / 10`; under `y` it ends after nine generations with chance `2 / 10`. From nine generations on `y` is worth
more to this chooser: a harm that comes late costs it little. If `x` is safe, it is worth more for every bounded
valuation (`Veil.Tolerance.bounded_worth`). -/
theorem bounded_whole_can_differ (N : ℕ) (hN : 9 ≤ N) :
    1 / 10 * ((0 : ℝ) / (1 + 0)) + 9 / 10 * (N / (1 + N)) < 2 / 10 * (9 / (1 + 9)) + 8 / 10 * ((N : ℝ) / (1 + N)) := by
  have h1 : (N : ℝ) / (1 + N) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

end Veil.PriorityControls
