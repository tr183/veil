/-
veil: negative controls for `Veil.Levels`. PROOFS, 4 December 2026.
The statements are those of statements/LevelsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Levels

open scoped BigOperators

namespace Veil.LevelsControls

open Veil Veil.Levels

/-- **Control for `floor_per_work`: exposures must be nonnegative.** One party, `m = 1`, `γ = ῑ = 1`, `s = 0`,
`e = −1` and `h = −1`: the deliberate term is `−1 ≤ h`, while `γ·s·(m/n)·Σe = 0 > h`. -/
theorem floor_needs_nonneg_exposure :
    ¬ ∀ (m : ℕ) (γ s iota h : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 ≤ γ → 0 ≤ s → s ≤ iota →
      γ * iota * topSum m e ≤ h → γ * s * ((m : ℝ) / Fintype.card (Fin 1)) * ∑ p, e p ≤ h := by
  intro H
  have h1 : (1 : ℝ) * 1 * topSum 1 (fun _ : Fin 1 => (-1 : ℝ)) ≤ -1 := by
    rw [topSum_const 1 (-1) (by simp)]
    norm_num
  have := H 1 1 0 1 (-1) (fun _ => -1) (by simp) (by norm_num) (le_refl 0) (by norm_num) h1
  norm_num at this

/-- **Control for `floor_per_work`: the share `m/n` is needed.** Two parties at `1`, `m = 1`, `γ = s = ῑ = 1`,
`h = Top_1(e) = 1`: the whole work `γ·s·Σe = 2` exceeds `h`. -/
theorem floor_not_without_share :
    ¬ ∀ (e : Fin 2 → ℝ) (h : ℝ), (∀ p, 0 ≤ e p) → 1 * 1 * topSum 1 e ≤ h → 1 * 1 * ∑ p, e p ≤ h := by
  intro H
  have h1 : (1 : ℝ) * 1 * topSum 1 (fun _ : Fin 2 => (1 : ℝ)) ≤ 1 := by
    rw [topSum_const 1 1 (by simp)]
    norm_num
  have := H (fun _ => 1) 1 (fun _ => zero_le_one) h1
  norm_num at this

/-- **Control for `share_rule_spends`: the allowance must be nonnegative.** With `L₀ = −1` and projections
`κ t s = (1/2)^s` (positive, with finite sums), the first allotment is `−1/2 < 0`. -/
theorem allot_needs_nonneg_allowance : allot (-1) (fun _ s => (1 / 2 : ℝ) ^ s) 0 < 0 := by
  unfold allot
  simp only [remaining, pow_zero, zero_add]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- **Control for `share_rule_equal`: the projections must not be revised.** With `L₀ = 1`, `κ 0 s = (1/2)^s` and the
projections doubled from round `1` on, `κ t s = 2·(1/2)^s`, round `1`'s work `a 1/κ 1 1 = 1/4` is not
`L₀/Σ_s κ 0 s = 1/2`. -/
theorem equal_needs_unrevised :
    allot 1 (fun t s => if t = 0 then (1 / 2 : ℝ) ^ s else 2 * (1 / 2 : ℝ) ^ s) 1 /
        (fun t s => if t = 0 then (1 / 2 : ℝ) ^ s else 2 * (1 / 2 : ℝ) ^ s) 1 1 ≠
      1 / ∑' s, (fun t s => if t = 0 then (1 / 2 : ℝ) ^ s else 2 * (1 / 2 : ℝ) ^ s) 0 s := by
  have hg : ∑' j : ℕ, (1 / 2 : ℝ) ^ j = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hg1 : ∑' j : ℕ, 2 * (1 / 2 : ℝ) ^ (1 + j) = 2 := by
    rw [tsum_mul_left]
    simp_rw [pow_add, pow_one]
    rw [tsum_mul_left, hg]
    norm_num
  simp only [allot, remaining, if_neg (one_ne_zero : (1 : ℕ) ≠ 0), zero_add, pow_zero, ↓reduceIte]
  rw [hg, hg1]
  norm_num

/-- **Control for `share_rule_best`: the hazard per unit of work must be positive.** With `k = 0`, `h = 0`, `L₀ = 0` and
`w = W = 1` every other premise holds, while `L₀/Σ k = 0 < W`. -/
theorem best_needs_positive_projection :
    ¬ ∀ (L₀ W : ℝ) (k w h : ℕ → ℝ), (∀ s, 0 ≤ k s) → (∀ t, k t * w t ≤ h t) →
      (∀ T, ∑ t ∈ Finset.range T, h t ≤ L₀) → (∀ t, W ≤ w t) → W ≤ L₀ / ∑' s, k s := by
  intro H
  have := H 0 1 (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => le_refl 0) (fun t => by norm_num)
    (fun T => by simp) (fun t => le_refl 1)
  norm_num at this

/-- **Control for `constant_floor_work_tendsto_zero`: the floor must be positive.** With `φ = 0`, `w = 1`, `h = 0` and
`L = 0` every other premise holds and the work does not tend to `0`. -/
theorem tendsto_needs_positive_floor :
    ¬ ∀ (φ L : ℝ) (w h : ℕ → ℝ), 0 ≤ φ → (∀ t, 0 ≤ w t) → (∀ t, φ * w t ≤ h t) →
      (∀ T, ∑ t ∈ Finset.range T, h t ≤ L) → Filter.Tendsto w Filter.atTop (nhds 0) := by
  intro H
  have h := H 0 0 (fun _ => 1) (fun _ => 0) (le_refl 0) (fun _ => zero_le_one) (fun t => by norm_num)
    (fun T => by simp)
  have := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at this

/-- **Control for `constant_rate_lineages`: the other factors must not fall.** With `c t = 1/(t + 1)` (potency times
blind rounds falling), `μ = 0`, `m_L = 1` and `n_L t = t + 1 ≤ 1 + 1·t`, the floor is `1/(t + 1)²`, which has a
finite sum. -/
theorem lineages_summable_if_others_fall :
    Summable (fun t : ℕ => 1 / ((t : ℝ) + 1) * (0 + 1 / ((t : ℝ) + 1) * (1 - 0))) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine h.congr fun t => ?_
  have ht : (t : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp <;> ring

/-- **Control for `sum_log_bounds`: the upper bound needs its first term.** At `a = b = c₀ = 1` and `T = 1` the sum is
`1`, above `log 2`. -/
theorem log_bound_needs_first_term :
    ¬ (∑ t ∈ Finset.range 1, (1 : ℝ) / (1 + 1 * t) ≤ 1 / 1 * Real.log ((1 + 1 * ((1 : ℕ) : ℝ)) / 1)) := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

/-- **Control for `seats_floor_and_growth`: the target must be below one.** With `c = 0` and `τ = 1`, `k = 0` seats
meet the target for every `d`, so no `d₀` forces `k ≥ 1`. -/
theorem seats_growth_needs_tau_lt_one :
    ¬ ∀ K : ℕ, ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ d : ℝ, 0 < d → d ≤ d₀ → ∀ k : ℕ, (0 : ℝ) + (1 - 0) * (1 - d) ^ k ≤ 1 → K ≤ k := by
  intro H
  obtain ⟨d₀, hd₀, hH⟩ := H 1
  have := hH d₀ hd₀ (le_refl _) 0 (by norm_num)
  omega

/-- **Control for `newlevel_pass_ge_mono`: `d ≥ 0` is needed for the rise with the share.** At `c = 0`, `d = −1` and
`k = 1` the closed form is `2` at `σ = 0` and `1` at `σ = 1`. -/
theorem pass_mono_needs_d_nonneg : panelPass 0 1 (-1) 1 < panelPass 0 0 (-1) 1 := by
  rw [(newlevel_pass_eq 0 1 (-1) 1).1, (newlevel_pass_eq 0 0 (-1) 1).1]
  norm_num

/-- **Control for `zero_record_ge`: the level must be below one.** At `δ = 1` every certificate is valid; with `P = 0`
the certificate `0` is, and `β(0) = 1 > 0`. -/
theorem zero_record_needs_delta_lt_one :
    ¬ ∀ (δ : ℝ) (P : ℕ) (bnd : (Fin P → Bool) → ℝ), 0 < δ → δ ≤ 1 →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        ∑ ω ∈ Finset.univ.filter (fun ω => bnd ω < x), roundsLaw (fun _ => x) ω ≤ δ) →
      zeroBound δ P ≤ bnd (fun _ => false) := by
  intro H
  have hv : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∑ ω ∈ Finset.univ.filter (fun ω => (fun _ : Fin 0 → Bool => (0 : ℝ)) ω < x), roundsLaw (fun _ => x) ω ≤ 1 := by
    intro x _ _
    calc _ ≤ ∑ ω : Fin 0 → Bool, roundsLaw (fun _ => x) ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ω _ _ => by simp [roundsLaw])
      _ = 1 := (no_harm_prod 0 (fun _ => x)).2
  have := H 1 0 (fun _ => 0) one_pos (le_refl 1) hv
  norm_num [zeroBound] at this

/-- **Control for `levels_without_end`: evidence growing in proportion to the levels does not meet its condition.**
With `P_i = i` and `δ = 1/6000`, `Σ_i 1/(P_i + log(1/δ))` has no finite sum. -/
theorem linear_levels_not_summable :
    ¬ Summable (fun i : ℕ => 1 / ((i : ℝ) + Real.log (1 / (1 / 6000)))) := by
  intro hs
  have ha : 0 < Real.log (1 / (1 / 6000)) := Real.log_pos (by norm_num)
  generalize Real.log (1 / (1 / 6000)) = a at ha hs
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun i => one_div_nonneg.2 (Nat.cast_nonneg _)) (fun i => ?_)
    (hs.mul_left (1 + a))
  show 1 / ((i + 1 : ℕ) : ℝ) ≤ (1 + a) * (1 / ((i : ℝ) + a))
  have hpos : 0 < (i : ℝ) + a := by positivity
  have hi : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  rw [mul_one_div, div_le_div_iff₀ hi hpos]
  push_cast
  nlinarith [mul_nonneg ha.le (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- **Control for `best_of_n_ratio`: `P₀` must be a law.** With one output of weight `2` and `n = 3` draws, the output
is kept with "chance" `2³ = 8 > 3·2`. -/
theorem best_of_n_needs_law :
    ¬ ∀ (P₀ : Unit → ℝ), (∀ y, 0 ≤ P₀ y) → ∀ (n : ℕ) (pick : (Fin n → Unit) → Fin n) (y : Unit),
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Unit => ω (pick ω) = y), ∏ i, P₀ (ω i) ≤ n * P₀ y := by
  intro H
  have := H (fun _ => 2) (fun _ => by norm_num) 3 (fun _ => 0) ()
  norm_num at this

/-- **Control for `best_of_n_ratio`: the factor `n` is needed.** Two fair draws of `true`/`false`, keeping a `true` if
either is one, keep `true` with chance `3/4`, above `1·(1/2)`. -/
theorem best_of_two_exceeds_one :
    (1 : ℝ) * (1 / 2) <
      ∑ ω ∈ Finset.univ.filter
          (fun ω : Fin 2 → Bool => ω ((fun ω : Fin 2 → Bool => if ω 0 = true then (0 : Fin 2) else 1) ω) = true),
        ∏ _i : Fin 2, (1 / 2 : ℝ) := by
  rw [Finset.sum_filter, ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  norm_num [Fintype.sum_bool, Fin.prod_univ_two]

/-- **Control for `worked_lineage_floor`: "130 rounds" among a hundred lineages is a rounding.** At the floor with one
adversarial lineage among a hundred, `130` rounds of full service cost more than `L = 9/1000`; `129` fit. -/
theorem lineage_floor_not_130_full :
    ¬ ((130 : ℝ) * (100 * (1 / 1000 * (1 / 100) * (6 / 100 + 1 / 100 * (1 - 6 / 100)))) ≤ 9 / 1000) ∧
      (129 : ℝ) * (100 * (1 / 1000 * (1 / 100) * (6 / 100 + 1 / 100 * (1 - 6 / 100)))) ≤ 9 / 1000 := by
  norm_num

/-- **Control for `prod_superlevel_convex`: the stocks must be positive.** `y = (−1, −1)` and `y' = (1, 1)` both have
product `1`, and their midpoint `(0, 0)` has product `0`. -/
theorem superlevel_needs_positive :
    ¬ ∀ (y y' : Fin 2 → ℝ) (k lam : ℝ), k ≤ ∏ i, y i → k ≤ ∏ i, y' i → 0 ≤ lam → lam ≤ 1 →
      k ≤ ∏ i, ((1 - lam) * y i + lam * y' i) := by
  intro H
  have := H (fun _ => -1) (fun _ => 1) 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `equal_margin_least`: the common margin must be nonnegative.** One factor with cost `C(y) = −y`
(convex), `y* = 1` and `μ = −1`: the stock `y = 2` has a larger product and costs `−2 < −1`. -/
theorem margin_needs_nonneg :
    ¬ ∀ (C : Fin 1 → ℝ → ℝ) (ystar y : Fin 1 → ℝ) (μ : ℝ), (∀ i, ConvexOn ℝ (Set.Ioi 0) (C i)) →
      (∀ i, 0 < ystar i) → (∀ i, 0 < y i) → (∀ i, DifferentiableAt ℝ (C i) (ystar i)) →
      (∀ i, ystar i * deriv (C i) (ystar i) = μ) → ∏ i, ystar i ≤ ∏ i, y i →
      ∑ i, C i (ystar i) ≤ ∑ i, C i (y i) := by
  intro H
  have hconv : ConvexOn ℝ (Set.Ioi 0) (fun y : ℝ => -y) :=
    ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have := H (fun _ y => -y) (fun _ => 1) (fun _ => 2) (-1) (fun _ => hconv) (fun _ => one_pos)
    (fun _ => two_pos) (fun _ => by fun_prop) (fun _ => by simp) (by norm_num)
  norm_num at this

end Veil.LevelsControls
