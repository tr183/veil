/-
veil: no finite horizon. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Horizon_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs were first written by a blind reader that saw only the statements and
their intended text, then checked here: the word-for-word check, a build, the axiom audit and a replay. Two
helpers prove stated results under weaker premises (`survival_floor_weak`, `prod_le_exp_neg_sum_weak`), and
`harm_exceeds_budget` joins `survival_floor` and `floor_exceeds_budget`.
The premise: one severe harm may be total and permanent, so the objective is the chance of a severe harm ever. Write
`S t` for the chance that no severe harm has happened in the first `t` rounds. If, after every history free of harm,
the next round carries a chance at least `q` of one, then `S (t + 1) ≤ (1 − q)·S t`, and the chance of a harm within
`t` rounds is at least `1 − (1 − q)^t`, which tends to one and so exceeds every lifetime budget below one. Conversely,
with chances `h t ∈ [0, 1]` of harm in successive rounds given no harm before, the chance of none is a product of the
`1 − h t`, at least `1 − Σ h t` and at most `exp (−Σ h t)`. For the wrongful-finding rate: a party referred in each
round with chance at least `r > 0` reaches every finite trial cap; the core is that fewer than `J` successes in `t`
independent trials of chance `r` become ever less likely. `prod_bdd_below_of_bdd`, the converse of
`prod_tendsto_zero_of_not_bdd` for chances below one, was added after the blind read, which proposed and
proved it.
-/
import Mathlib

open scoped BigOperators
open Filter Topology

namespace Veil

/-- (helper) `survival_floor` without `hq0`: only `q ≤ 1` is used, so that `1 − q ≥ 0`. -/
theorem survival_floor_weak (S : ℕ → ℝ) (q : ℝ) (hq1 : q ≤ 1) (hS0 : S 0 ≤ 1)
    (hstep : ∀ t, S (t + 1) ≤ (1 - q) * S t) (t : ℕ) :
    S t ≤ (1 - q) ^ t := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  induction t with
  | zero => simpa using hS0
  | succ n ih =>
    calc S (n + 1) ≤ (1 - q) * S n := hstep n
      _ ≤ (1 - q) * (1 - q) ^ n := mul_le_mul_of_nonneg_left ih h1q
      _ = (1 - q) ^ (n + 1) := by ring

/-- **Proposition 10.8(a), the floor.** If the chance `S t` of no harm in the first `t` rounds starts at most `1` and
each round keeps at most the share `1 − q` of it (`0 ≤ q ≤ 1`: after every history free of harm the next round
carries a chance at least `q` of one), then `S t ≤ (1 − q)^t` for every `t`. No independence is assumed: the step is
the conditional chance given the past. -/
theorem survival_floor (S : ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hS0 : S 0 ≤ 1)
    (hstep : ∀ t, S (t + 1) ≤ (1 - q) * S t) (t : ℕ) :
    S t ≤ (1 - q) ^ t := by
  exact survival_floor_weak S q hq1 hS0 hstep t

/-- **Proposition 10.8(a), the floor makes harm certain.** For `0 < q ≤ 1`, the lower bound `1 − (1 − q)^t` on the
chance of a harm within `t` rounds tends to `1` as `t` grows. -/
theorem floor_tendsto_one (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (fun t : ℕ => 1 - (1 - q) ^ t) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq1) (by linarith : 1 - q < 1)
  have h' := h.const_sub (1 : ℝ)
  rwa [sub_zero] at h'

/-- **Proposition 10.8(a), every lifetime budget below one is exceeded.** For `0 < q ≤ 1` and any `L < 1`, some
number of rounds `t` has `1 − (1 − q)^t > L`. -/
theorem floor_exceeds_budget (q L : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hL : L < 1) :
    ∃ t : ℕ, L < 1 - (1 - q) ^ t := by
  exact ((floor_tendsto_one q hq0 hq1).eventually (lt_mem_nhds hL)).exists

/-- (helper) `survival_floor` and `floor_exceeds_budget` joined: under the floor's premises with `0 < q`, the chance
`1 − S t` of a harm within `t` rounds itself exceeds any `L < 1` for some `t`. -/
theorem harm_exceeds_budget (S : ℕ → ℝ) (q L : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hS0 : S 0 ≤ 1)
    (hstep : ∀ t, S (t + 1) ≤ (1 - q) * S t) (hL : L < 1) :
    ∃ t : ℕ, L < 1 - S t := by
  obtain ⟨t, ht⟩ := floor_exceeds_budget q L hq0 hq1 hL
  exact ⟨t, by linarith [survival_floor S q hq0.le hq1 hS0 hstep t]⟩

/-- (helper) Weierstrass's product inequality over any finite set of indices. -/
theorem one_sub_sum_le_prod_finset (h : ℕ → ℝ) (s : Finset ℕ) (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1) :
    1 - ∑ i ∈ s, h i ≤ ∏ i ∈ s, (1 - h i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hP1 : ∏ i ∈ s, (1 - h i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (h1 i)) (fun i _ => by linarith [h0 i])
    nlinarith [mul_nonneg (sub_nonneg.mpr hP1) (h0 a), h0 a, h1 a]

/-- **Proposition 10.8(b), Weierstrass's product inequality.** For chances `h i ∈ [0, 1]`,
`1 − (h 0 + … + h (t − 1)) ≤ (1 − h 0)·…·(1 − h (t − 1))`: the chance of no harm is at least one minus the sum of the
rounds' chances. -/
theorem one_sub_sum_le_prod (h : ℕ → ℝ) (t : ℕ) (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1) :
    1 - ∑ i ∈ Finset.range t, h i ≤ ∏ i ∈ Finset.range t, (1 - h i) := by
  exact one_sub_sum_le_prod_finset h (Finset.range t) h0 h1

/-- (helper) `prod_le_exp_neg_sum` without `h0`: only `h i ≤ 1` is used, so that every factor is at least `0`. -/
theorem prod_le_exp_neg_sum_weak (h : ℕ → ℝ) (t : ℕ) (h1 : ∀ i, h i ≤ 1) :
    ∏ i ∈ Finset.range t, (1 - h i) ≤ Real.exp (-(∑ i ∈ Finset.range t, h i)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (h1 i)) (fun i _ => Real.one_sub_le_exp_neg (h i))

/-- **Proposition 10.8(b), the other side.** For chances `h i ∈ [0, 1]`,
`(1 − h 0)·…·(1 − h (t − 1)) ≤ exp (−(h 0 + … + h (t − 1)))`: if the sum has no bound, the chance of no harm tends to
zero. -/
theorem prod_le_exp_neg_sum (h : ℕ → ℝ) (t : ℕ) (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1) :
    ∏ i ∈ Finset.range t, (1 - h i) ≤ Real.exp (-(∑ i ∈ Finset.range t, h i)) := by
  exact prod_le_exp_neg_sum_weak h t h1

/-- **Proposition 10.8(b), survival forever needs a finite sum.** For chances `h i ∈ [0, 1]` whose partial sums have
no upper bound, the products `∏_{i < t} (1 − h i)` tend to `0`. -/
theorem prod_tendsto_zero_of_not_bdd (h : ℕ → ℝ) (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1)
    (hunb : ∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range t, h i) :
    Tendsto (fun t : ℕ => ∏ i ∈ Finset.range t, (1 - h i)) atTop (𝓝 0) := by
  have hmono : Monotone (fun t : ℕ => ∑ i ∈ Finset.range t, h i) := by
    refine monotone_nat_of_le_succ fun n => ?_
    show ∑ i ∈ Finset.range n, h i ≤ ∑ i ∈ Finset.range (n + 1), h i
    rw [Finset.sum_range_succ]
    linarith [h0 n]
  have htop : Tendsto (fun t : ℕ => ∑ i ∈ Finset.range t, h i) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
    obtain ⟨t, ht⟩ := hunb b
    exact ⟨t, ht.le⟩
  have hexp : Tendsto (fun t : ℕ => Real.exp (-(∑ i ∈ Finset.range t, h i))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp htop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun t => Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h1 i)) (fun t => prod_le_exp_neg_sum h t h0 h1)

/-- **Proposition 10.8(b), the converse.** For chances `h i ∈ [0, 1)` whose partial sums have an upper bound, the
products `∏_{i < t} (1 − h i)` stay above a positive constant: survival forever has positive chance. The strict
`h i < 1` is needed: `h 0 = 1` makes every product from `t = 1` on zero. -/
theorem prod_bdd_below_of_bdd (h : ℕ → ℝ) (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i < 1)
    (hbdd : ∃ M : ℝ, ∀ t : ℕ, ∑ i ∈ Finset.range t, h i ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, c ≤ ∏ i ∈ Finset.range t, (1 - h i) := by
  obtain ⟨M, hM⟩ := hbdd
  have hB : BddAbove (Set.range fun t : ℕ => ∑ i ∈ Finset.range t, h i) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hM t
  have hle : ∀ t : ℕ, ∑ i ∈ Finset.range t, h i ≤ ⨆ t : ℕ, ∑ i ∈ Finset.range t, h i :=
    fun t => le_ciSup hB t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (⨆ t : ℕ, ∑ i ∈ Finset.range t, h i) - 1 / 2 < ∑ i ∈ Finset.range N, h i :=
    exists_lt_of_lt_ciSup (by linarith)
  have hPpos : ∀ t : ℕ, 0 < ∏ i ∈ Finset.range t, (1 - h i) :=
    fun t => Finset.prod_pos fun i _ => by linarith [h1 i]
  have hanti : Antitone (fun t : ℕ => ∏ i ∈ Finset.range t, (1 - h i)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    show ∏ i ∈ Finset.range (n + 1), (1 - h i) ≤ ∏ i ∈ Finset.range n, (1 - h i)
    rw [Finset.prod_range_succ]
    nlinarith [mul_nonneg (hPpos n).le (h0 n)]
  refine ⟨(∏ i ∈ Finset.range N, (1 - h i)) / 2, by linarith [hPpos N], fun t => ?_⟩
  rcases le_total t N with htN | hNt
  · have hNt' : ∏ i ∈ Finset.range N, (1 - h i) ≤ ∏ i ∈ Finset.range t, (1 - h i) := hanti htN
    linarith [hPpos N]
  · rw [← Finset.prod_range_mul_prod_Ico _ hNt]
    have htail : 1 - ∑ i ∈ Finset.Ico N t, h i ≤ ∏ i ∈ Finset.Ico N t, (1 - h i) :=
      one_sub_sum_le_prod_finset h (Finset.Ico N t) h0 (fun i => (h1 i).le)
    have hsplit : ∑ i ∈ Finset.range N, h i + ∑ i ∈ Finset.Ico N t, h i = ∑ i ∈ Finset.range t, h i :=
      Finset.sum_range_add_sum_Ico _ hNt
    have hQ : 1 / 2 ≤ ∏ i ∈ Finset.Ico N t, (1 - h i) := by linarith [hle t]
    have hmul := mul_le_mul_of_nonneg_left hQ (hPpos N).le
    linarith

/-- (helper) One term of the binomial lower tail tends to `0`: for `0 < r ≤ 1` and fixed `j`,
`C(t, j)·r^j·(1 − r)^(t − j) → 0` as `t → ∞`. -/
theorem binomial_term_tendsto_zero (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (j : ℕ) :
    Tendsto (fun t : ℕ => (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hr1 with hr | hr
  · subst hr
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with t ht
    have htj : t - j ≠ 0 := by omega
    show (0 : ℝ) = (t.choose j : ℝ) * 1 ^ j * (1 - 1) ^ (t - j)
    rw [sub_self, zero_pow htj, mul_zero]
  · have hc0 : 0 < 1 - r := by linarith
    have hc1 : |1 - r| < 1 := by rw [abs_of_pos hc0]; linarith
    have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one j hc1).mul_const (r ^ j / (1 - r) ^ j)
    rw [zero_mul] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun t =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _)) (pow_nonneg hc0.le _)
    · filter_upwards [eventually_ge_atTop j] with t ht
      have hpow : (1 - r) ^ (t - j) = (1 - r) ^ t / (1 - r) ^ j := by
        rw [pow_sub₀ _ hc0.ne' ht, div_eq_mul_inv]
      have hch : (t.choose j : ℝ) ≤ (t : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow t j
      calc (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)
          = (t.choose j : ℝ) * (1 - r) ^ t * (r ^ j / (1 - r) ^ j) := by rw [hpow]; ring
        _ ≤ (t : ℝ) ^ j * (1 - r) ^ t * (r ^ j / (1 - r) ^ j) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (pow_nonneg hr0.le _) (pow_nonneg hc0.le _))
          exact mul_le_mul_of_nonneg_right hch (pow_nonneg hc0.le _)

/-- **Proposition 7.15(c), the core.** For `0 < r ≤ 1` and any cap `J`, the chance of fewer than `J` successes in `t`
independent trials of chance `r`, `Σ_{j < J} C(t, j)·r^j·(1 − r)^(t − j)`, tends to `0` as `t` grows. -/
theorem binomial_lower_tail_tendsto_zero (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (J : ℕ) :
    Tendsto (fun t : ℕ => ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun t : ℕ => ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)) atTop
      (𝓝 (∑ j ∈ Finset.range J, (0 : ℝ))) :=
    tendsto_finsetSum (Finset.range J) (fun j _ => binomial_term_tendsto_zero r hr0 hr1 j)
  simpa only [Finset.sum_const_zero] using hsum

/-- **Negative control.** The floor needs `q > 0`: with `q = 0` the bound `1 − (1 − q)^t` stays at `0` and exceeds no
budget `L ≥ 0`. -/
theorem floor_zero_exceeds_nothing (L : ℝ) (hL : 0 ≤ L) : ¬ ∃ t : ℕ, L < 1 - (1 - (0 : ℝ)) ^ t := by
  rintro ⟨t, ht⟩
  rw [sub_zero, one_pow, sub_self] at ht
  linarith

end Veil
