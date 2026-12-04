/-
veil: negative controls for `Veil.Spillover`. PROOFS, 4 December 2026.
The statements are those of statements/SpilloverControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
The companions, in their own section, are not controls: they are claims of the paper the statements of `Veil.Spillover`
leave out, stated in its model, and the bridge from `Veil.Spillover.topSum` to the package's `Veil.topSum`.
-/
import Veil.Spillover
import Veil.TopSum

/-! ## Propositions 5.3, 14.2, 14.3 and 14.4: a step judged by what it leaves, an added review, order of service, the exchange rule -/

section

namespace Veil.SpilloverControls

/-! ## Proposition 5.3: a step judged by what it leaves -/

/-- **Control for `step_judged`: the passing test is needed.** With `μ = g = 0` and `V t = t`, at `τ = t = 1` the
left side is `1` and `V 0 = 0`. -/
theorem step_judged_needs_pass :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ), ∀ t ≤ τ, (∑ i ∈ Finset.range t, (μ i + g i)) + V t ≤ V 0 := by
  intro h
  have := h (fun _ => 0) (fun _ => 0) (fun t => (t : ℝ)) 1 1 le_rfl
  norm_num at this

/-- **Control for `fallback_funded`: margins `≥ 0` are needed.** `μ = 0`, `g = −1`, `V t = t`, `τ = 1`, `L = 0`:
the step passes (`0 − 1 + 1 ≤ 0`) and `V 1 = 1 > L`. -/
theorem fallback_funded_needs_margin_nonneg :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ) (L : ℝ), V 0 ≤ L → (∀ t < τ, μ t + g t + V (t + 1) ≤ V t) →
      ∀ t ≤ τ, V t ≤ L - ∑ i ∈ Finset.range t, μ i := by
  intro h
  have := h (fun _ => 0) (fun _ => -1) (fun t => (t : ℝ)) 1 0 (by norm_num)
    (fun t _ => by push_cast; linarith) 1 le_rfl
  norm_num at this

/-- **Control for `fallback_funded`: `V 0 ≤ L` is needed.** `μ = g = 0`, `V = 1`, `τ = 0`, `L = 0`. -/
theorem fallback_funded_needs_allowance :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ) (L : ℝ), (∀ t, 0 ≤ g t) → (∀ t < τ, μ t + g t + V (t + 1) ≤ V t) →
      ∀ t ≤ τ, V t ≤ L - ∑ i ∈ Finset.range t, μ i := by
  intro h
  have := h (fun _ => 0) (fun _ => 0) (fun _ => 1) 0 0 (fun _ => le_rfl)
    (fun t ht => absurd ht (Nat.not_lt_zero t)) 0 le_rfl
  norm_num at this

/-- **Control for `fallback_funded`: the passing test is needed.** `μ = g = 0`, `V t = t`, `τ = 1`, `L = 0`. -/
theorem fallback_funded_needs_pass :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ) (L : ℝ), (∀ t, 0 ≤ g t) → V 0 ≤ L →
      ∀ t ≤ τ, V t ≤ L - ∑ i ∈ Finset.range t, μ i := by
  intro h
  have := h (fun _ => 0) (fun _ => 0) (fun t => (t : ℝ)) 1 0 (fun _ => le_rfl) (by norm_num) 1 le_rfl
  norm_num at this

/-- **Control for `margins_le`: hazards `≥ 0` are needed.** `μ = −1`, `g = 1`, `V = 0`, `τ = 1`: the step passes and
the margins sum to `1 > V 0`. -/
theorem margins_le_needs_hazard_nonneg :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ), (∀ t, 0 ≤ V t) → (∀ t < τ, μ t + g t + V (t + 1) ≤ V t) →
      ∑ i ∈ Finset.range τ, g i ≤ V 0 := by
  intro h
  have := h (fun _ => -1) (fun _ => 1) (fun _ => 0) 1 (fun _ => le_rfl) (fun t _ => by norm_num)
  norm_num at this

/-- **Control for `margins_le`: allowances `≥ 0` are needed.** `μ = 0`, `g = 1`, `V t = −t`, `τ = 1`. -/
theorem margins_le_needs_allowance_nonneg :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ), (∀ t, 0 ≤ μ t) → (∀ t < τ, μ t + g t + V (t + 1) ≤ V t) →
      ∑ i ∈ Finset.range τ, g i ≤ V 0 := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) (fun t => -(t : ℝ)) 1 (fun _ => le_rfl)
    (fun t _ => by push_cast; linarith)
  norm_num at this

/-- **Control for `margins_le`: the passing test is needed.** `μ = 0`, `V = 0`, `g = 1`, `τ = 1`. -/
theorem margins_le_needs_pass :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ), (∀ t, 0 ≤ μ t) → (∀ t, 0 ≤ V t) →
      ∑ i ∈ Finset.range τ, g i ≤ V 0 := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 (fun _ => le_rfl) (fun _ => le_rfl)
  norm_num at this

/-- **Control for `fixed_margin_count`: hazards `≥ 0` are needed.** `μ = −1`, `g = g₀ = 1`, `V = 0`, `τ = 1`. -/
theorem fixed_margin_count_needs_hazard_nonneg :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ) (g₀ : ℝ), (∀ t, 0 ≤ V t) → (∀ t < τ, g₀ ≤ g t) →
      (∀ t < τ, μ t + g t + V (t + 1) ≤ V t) → (τ : ℝ) * g₀ ≤ V 0 := by
  intro h
  have := h (fun _ => -1) (fun _ => 1) (fun _ => 0) 1 1 (fun _ => le_rfl) (fun _ _ => le_rfl)
    (fun t _ => by norm_num)
  norm_num at this

/-- **Control for `fixed_margin_count`: allowances `≥ 0` are needed.** `μ = 0`, `g = g₀ = 1`, `V t = −t`,
`τ = 1`. -/
theorem fixed_margin_count_needs_allowance_nonneg :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ) (g₀ : ℝ), (∀ t, 0 ≤ μ t) → (∀ t < τ, g₀ ≤ g t) →
      (∀ t < τ, μ t + g t + V (t + 1) ≤ V t) → (τ : ℝ) * g₀ ≤ V 0 := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) (fun t => -(t : ℝ)) 1 1 (fun _ => le_rfl) (fun _ _ => le_rfl)
    (fun t _ => by push_cast; linarith)
  norm_num at this

/-- **Control for `fixed_margin_count`: the margin floor is needed.** `μ = g = 0`, `V = 0`, `τ = 1`, `g₀ = 1`. -/
theorem fixed_margin_count_needs_margin :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ) (g₀ : ℝ), (∀ t, 0 ≤ μ t) → (∀ t, 0 ≤ V t) →
      (∀ t < τ, μ t + g t + V (t + 1) ≤ V t) → (τ : ℝ) * g₀ ≤ V 0 := by
  intro h
  have := h (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 1 (fun _ => le_rfl) (fun _ => le_rfl)
    (fun t _ => by norm_num)
  norm_num at this

/-- **Control for `fixed_margin_count`: the passing test is needed.** `μ = 0`, `V = 0`, `g = g₀ = 1`, `τ = 1`. -/
theorem fixed_margin_count_needs_pass :
    ¬ ∀ (μ g V : ℕ → ℝ) (τ : ℕ) (g₀ : ℝ), (∀ t, 0 ≤ μ t) → (∀ t, 0 ≤ V t) → (∀ t < τ, g₀ ≤ g t) →
      (τ : ℝ) * g₀ ≤ V 0 := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 1 (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl)
  norm_num at this

/-- **Control, Proposition 5.3 part 3: the round's own comparison does not imply part 1.** Three states. The plan
goes from `0` and from `1` to the absorbing state `2` at hazard `1`, so its worst case, the total along the plan's
path (`Vf s = μf s + Vf (planNext s)`), is `Vf = (1, 1, 0)`. A step at state `0` that costs its round no more than
the plan's round (`1 ≤ 1`) but leads to state `1`, leaving work waiting, is charged `1 + Vf 1 = 2 > Vf 0` at
`t = 1`. -/
theorem round_comparison_not_enough :
    ¬ ∀ (planNext : Fin 3 → Fin 3) (μf Vf : Fin 3 → ℝ) (ω : ℕ → Fin 3) (μ : ℕ → ℝ) (τ : ℕ),
      (∀ s, Vf s = μf s + Vf (planNext s)) → (∀ s, 0 ≤ μf s) →
      (∀ t < τ, μ t ≤ μf (ω t)) →
      ∀ t ≤ τ, (∑ i ∈ Finset.range t, μ i) + Vf (ω t) ≤ Vf (ω 0) := by
  intro h
  have := h (fun _ => 2) ![1, 1, 0] ![1, 1, 0] (fun t => if t = 0 then 0 else 1) (fun _ => 1) 1
    (by intro s; fin_cases s <;> simp) (by intro s; fin_cases s <;> simp)
    (by intro t ht; interval_cases t; simp) 1 le_rfl
  norm_num at this

/-- **Control, Proposition 5.3 part 3: no comparison over a finite horizon implies part 1.** For every horizon `H`,
the plan charges nothing (its worst case is `V0 = 0`), and a step that charges nothing before round `H` and `1` at
round `H` passes the comparison over `H` rounds that values what is left after it at zero, yet has charged
`1 > V0` by round `H + 1`. -/
theorem finite_horizon_not_enough (H : ℕ) :
    ¬ ∀ (μ μplan : ℕ → ℝ) (V0 : ℝ), (∀ t, 0 ≤ μ t) → (∀ t, ∑ i ∈ Finset.range t, μplan i ≤ V0) →
      ∑ i ∈ Finset.range H, μ i ≤ ∑ i ∈ Finset.range H, μplan i →
      ∀ t, ∑ i ∈ Finset.range t, μ i ≤ V0 := by
  intro h
  have := h (fun t => if t = H then 1 else 0) (fun _ => 0) 0 (by intro t; split_ifs <;> norm_num)
    (by intro t; simp) (by simp) (H + 1)
  simp at this
  norm_num at this

/-! ## Proposition 14.2: what an added review must beat -/

/-- **Control for `topSum_add_le`: Top_m is subadditive, not additive.** `n = 2`, `m = 1`, `v = (1, 0)`,
`y = (0, 1)`: `Top_1(v + y) = 1` while `Top_1(v) + Top_1(y) = 2`. -/
theorem topSum_not_additive :
    ¬ ∀ (n m : ℕ), m ≤ n → ∀ v y : Fin n → ℝ,
      Veil.Spillover.topSum m (v + y) = Veil.Spillover.topSum m v + Veil.Spillover.topSum m y := by
  intro h
  have h1 := h 2 1 (by norm_num) ![1, 0] ![0, 1]
  have e : (![1, 0] + ![0, 1] : Fin 2 → ℝ) = fun _ => 1 := by
    funext i
    fin_cases i <;> simp
  rw [e] at h1
  have hc : Veil.Spillover.topSum 1 (fun _ : Fin 2 => (1 : ℝ)) ≤ 1 := by
    apply Veil.Spillover.topSum_le (by norm_num)
    intro s hs
    simp [Finset.sum_const, hs]
  have ha : (1 : ℝ) ≤ Veil.Spillover.topSum 1 (![1, 0] : Fin 2 → ℝ) := by
    refine le_trans ?_ (Veil.Spillover.blind_le_topSum 1 _ {0} (by simp))
    simp
  have hb : (1 : ℝ) ≤ Veil.Spillover.topSum 1 (![0, 1] : Fin 2 → ℝ) := by
    refine le_trans ?_ (Veil.Spillover.blind_le_topSum 1 _ {1} (by simp))
    simp
  linarith

/-- **Control for `topSum_sub_le`: `B_m(y)` cannot be replaced by `Top_m(y)`.** `n = 2`, `m = 1`, `v = 0`,
`y = (0, 1) ≥ 0`: `Top_1(v − y) = 0` while `Top_1(v) − Top_1(y) = −1`. -/
theorem topSum_sub_needs_botSum :
    ¬ ∀ (n m : ℕ), m ≤ n → ∀ v y : Fin n → ℝ, 0 ≤ y →
      Veil.Spillover.topSum m (v - y) ≤ Veil.Spillover.topSum m v - Veil.Spillover.topSum m y := by
  intro h
  have h1 := h 2 1 (by norm_num) (fun _ => 0) ![0, 1] (by rw [Pi.le_def]; intro i; fin_cases i <;> simp)
  have hv : Veil.Spillover.topSum 1 (fun _ : Fin 2 => (0 : ℝ)) ≤ 0 := by
    apply Veil.Spillover.topSum_le (by norm_num)
    intro s hs
    simp
  have hy : (1 : ℝ) ≤ Veil.Spillover.topSum 1 (![0, 1] : Fin 2 → ℝ) := by
    refine le_trans ?_ (Veil.Spillover.blind_le_topSum 1 _ {1} (by simp))
    simp
  have hvy : (0 : ℝ) ≤ Veil.Spillover.topSum 1 ((fun _ : Fin 2 => (0 : ℝ)) - ![0, 1]) := by
    refine le_trans ?_ (Veil.Spillover.blind_le_topSum 1 _ {0} (by simp))
    simp
  linarith

/-- **Control for `botSum_const`: `m ≤ n` is needed.** With no parties (`n = 0`) there is no set of one party, so
`B_1 = 0`, while `m c = 1` at `m = 1`, `c = 1`. -/
theorem botSum_const_needs_card :
    ¬ ∀ (n m : ℕ) (c : ℝ), Veil.Spillover.botSum m (fun _ : Fin n => c) = m * c := by
  intro h
  have h1 := h 0 1 1
  rw [Veil.Spillover.botSum_of_lt (n := 0) (m := 1) (by norm_num)] at h1
  norm_num at h1

/-! ## Proposition 14.3: order of service with reviews that cannot be left -/

/-- **Control for `residual_rate_latency`: `Ω − Y1 ≠ 0` is needed.** `Ω = Y1 = 1`, `T = 0`, `b = 1`, `Y0 = 0`,
`x = 0`: the left side is `−1`, the right side `0` (Lean's `x / 0 = 0`). -/
theorem residual_needs_gap :
    ¬ ∀ (Ω T b Y0 Y1 x : ℝ),
      Ω * (x - T) - b - (Y0 + Y1 * x) = (Ω - Y1) * (x - (Ω * T + b + Y0) / (Ω - Y1)) := by
  intro h
  have := h 1 0 1 0 1 0
  norm_num at this

/-- **Control for `wait_rate_latency`: `R > 0` is needed.** `R = 0`, `Y1 = 0`, `Y0 = 1`, `T' = 0`, `x = w = 0`:
`1 > 0`. -/
theorem wait_needs_rate_pos :
    ¬ ∀ (R T' Y0 Y1 : ℝ), 0 ≤ Y1 → Y1 ≤ R →
      ∀ x ≥ (0 : ℝ), ∀ w ≥ T' + Y0 / R, Y0 + Y1 * x ≤ R * (x + w - T') := by
  intro h
  have := h 0 0 1 0 le_rfl le_rfl 0 le_rfl 0 (by norm_num)
  norm_num at this

/-- **Control for `wait_rate_latency`: `Y1 ≤ R` is needed.** `R = 1`, `Y1 = 2`, `Y0 = 0`, `T' = 0`, `w = 0`, `x = 1`:
`2 > 1`. -/
theorem wait_needs_rate_cover :
    ¬ ∀ (R T' Y0 Y1 : ℝ), 0 < R → 0 ≤ Y1 →
      ∀ x ≥ (0 : ℝ), ∀ w ≥ T' + Y0 / R, Y0 + Y1 * x ≤ R * (x + w - T') := by
  intro h
  have := h 1 0 0 2 one_pos (by norm_num) 1 (by norm_num) 0 (by norm_num)
  norm_num at this

/-- **Control for `urgent_wait_mixed`: `Ωr > 0` is needed.** `Ωr = 0`, `Ω = 1`, `T = 0`, `b' = 0`, `Y0 = 1`,
`Y1 = 0`, `x = w = 0`: `1 > 0`. -/
theorem urgent_needs_rate_pos :
    ¬ ∀ (Ω Ωr T b' Y0 Y1 : ℝ), Ωr ≤ Ω → 0 ≤ Y1 → Y1 ≤ Ωr →
      ∀ x ≥ (0 : ℝ), ∀ w ≥ T + min (Y0 / Ωr) (b' / Ω + Y0 / Ω),
        Y0 + Y1 * x ≤ max (Ωr * (x + w - T)) (Ω * (x + w - T) - b') := by
  intro h
  have := h 1 0 0 0 1 0 (by norm_num) le_rfl le_rfl 0 le_rfl 0
    (by rw [ge_iff_le, zero_add]; exact (min_le_left _ _).trans (by norm_num))
  norm_num at this

/-- **Control for `urgent_wait_mixed`: `Ωr ≤ Ω` is needed (as stated, with `b'` of any sign).** `Ωr = 2`, `Ω = 1`,
`T = 0`, `b' = −1`, `Y0 = 1`, `Y1 = 2`, `w = 0`, `x = 1`: `3 > 2`. -/
theorem urgent_needs_rate_le :
    ¬ ∀ (Ω Ωr T b' Y0 Y1 : ℝ), 0 < Ωr → 0 ≤ Y1 → Y1 ≤ Ωr →
      ∀ x ≥ (0 : ℝ), ∀ w ≥ T + min (Y0 / Ωr) (b' / Ω + Y0 / Ω),
        Y0 + Y1 * x ≤ max (Ωr * (x + w - T)) (Ω * (x + w - T) - b') := by
  intro h
  have := h 1 2 0 (-1) 1 2 (by norm_num) (by norm_num) le_rfl 1 (by norm_num) 0
    (by rw [ge_iff_le, zero_add]; exact (min_le_right _ _).trans (by norm_num))
  norm_num at this

/-- **Control for `urgent_wait_mixed`: `Y1 ≤ Ωr` is needed.** `Ωr = Ω = 1`, `Y1 = 2`, `Y0 = 0`, `b' = 0`, `T = 0`,
`w = 0`, `x = 1`: `2 > 1`. -/
theorem urgent_needs_rate_cover :
    ¬ ∀ (Ω Ωr T b' Y0 Y1 : ℝ), 0 < Ωr → Ωr ≤ Ω → 0 ≤ Y1 →
      ∀ x ≥ (0 : ℝ), ∀ w ≥ T + min (Y0 / Ωr) (b' / Ω + Y0 / Ω),
        Y0 + Y1 * x ≤ max (Ωr * (x + w - T)) (Ω * (x + w - T) - b') := by
  intro h
  have := h 1 1 0 0 0 2 one_pos le_rfl (by norm_num) 1 (by norm_num) 0
    (by rw [ge_iff_le, zero_add]; exact (min_le_left _ _).trans (by norm_num))
  norm_num at this

/-! ## Proposition 14.4: the exchange rule -/

/-- **Control for `exchange_optimal`: steps that never rise are needed.** Two classes, `δ 0 = (0, 10, 0, …)` (the
second review of class `0` saves `10`, the first nothing), `δ 1 = (1, 0, …)`, `K = 2`: `k = (0, 2)` saves `1` and no
move of one review improves it, while `k' = (2, 0)` saves `10`. -/
theorem exchange_needs_antitone :
    ¬ ∀ (J : ℕ) (δ : Fin J → ℕ → ℝ), (∀ j i, 0 ≤ δ j i) → ∀ (k : Fin J → ℕ) (K : ℕ), ∑ j, k j = K →
      (∀ j j', 0 < k j' → δ j (k j) ≤ δ j' (k j' - 1)) →
      ∀ k' : Fin J → ℕ, ∑ j, k' j ≤ K → Veil.Spillover.saving δ k' ≤ Veil.Spillover.saving δ k := by
  intro h
  have := h 2 (fun j i => if j = 0 then (if i = 1 then 10 else 0) else (if i = 0 then 1 else 0))
    (by intro j i; split_ifs <;> norm_num) ![0, 2] 2 (by simp)
    (by
      intro j j' hj'
      fin_cases j <;> fin_cases j' <;> simp_all)
    ![2, 0] (by simp)
  simp [Veil.Spillover.saving] at this

/-- **Control for `exchange_optimal`: steps `≥ 0` are needed for allocations of fewer than `K` reviews.** One class,
`δ ≡ −1`, `K = 1`: `k = (1)` saves `−1`, while `k' = (0)` saves `0`. -/
theorem exchange_needs_nonneg_steps :
    ¬ ∀ (J : ℕ) (δ : Fin J → ℕ → ℝ), (∀ j, Antitone (δ j)) → ∀ (k : Fin J → ℕ) (K : ℕ), ∑ j, k j = K →
      (∀ j j', 0 < k j' → δ j (k j) ≤ δ j' (k j' - 1)) →
      ∀ k' : Fin J → ℕ, ∑ j, k' j ≤ K → Veil.Spillover.saving δ k' ≤ Veil.Spillover.saving δ k := by
  intro h
  have := h 1 (fun _ _ => -1) (fun _ => antitone_const) ![1] 1 (by simp) (by intro j j' _; simp) ![0] (by simp)
  simp [Veil.Spillover.saving] at this
  norm_num at this

/-- **Control for `exchange_optimal`: the allocation must use all `K` reviews.** One class, `δ = (1, 0, …)`, `K = 1`,
`k = (0)`: no move is possible, and `k' = (1)` saves `1 > 0`. -/
theorem exchange_needs_count :
    ¬ ∀ (J : ℕ) (δ : Fin J → ℕ → ℝ), (∀ j, Antitone (δ j)) → (∀ j i, 0 ≤ δ j i) → ∀ (k : Fin J → ℕ) (K : ℕ),
      (∀ j j', 0 < k j' → δ j (k j) ≤ δ j' (k j' - 1)) →
      ∀ k' : Fin J → ℕ, ∑ j, k' j ≤ K → Veil.Spillover.saving δ k' ≤ Veil.Spillover.saving δ k := by
  intro h
  have := h 1 (fun _ i => if i = 0 then 1 else 0)
    (by
      intro j a b hab
      simp only
      split_ifs <;> first | (exfalso; omega) | norm_num)
    (by intro j i; split_ifs <;> norm_num) ![0] 1
    (by intro j j' hj'; fin_cases j'; simp at hj') ![1] (by simp)
  simp [Veil.Spillover.saving] at this
  norm_num at this

/-- **Control for `exchange_optimal`: the exchange test is needed.** Two classes, `δ 0 ≡ 2`, `δ 1 ≡ 1`, `K = 1`:
`k = (0, 1)` saves `1`, while `k' = (1, 0)` saves `2`. -/
theorem exchange_needs_no_improving_move :
    ¬ ∀ (J : ℕ) (δ : Fin J → ℕ → ℝ), (∀ j, Antitone (δ j)) → (∀ j i, 0 ≤ δ j i) → ∀ (k : Fin J → ℕ) (K : ℕ),
      ∑ j, k j = K →
      ∀ k' : Fin J → ℕ, ∑ j, k' j ≤ K → Veil.Spillover.saving δ k' ≤ Veil.Spillover.saving δ k := by
  intro h
  have := h 2 (fun j _ => if j = 0 then 2 else 1) (fun j => antitone_const) (by intro j i; split_ifs <;> norm_num)
    ![0, 1] 1 (by simp) ![1, 0] (by simp)
  simp [Veil.Spillover.saving] at this

/-- The hazard when only the worst of three classes counts (Proposition 14.4, part 3): `max_j h j (k j)`, where
`h j a` is class `j`'s hazard after `a` reviews. -/
def worstHazard (h : Fin 3 → ℕ → ℝ) (k : Fin 3 → ℕ) : ℝ :=
  max (max (h 0 (k 0)) (h 1 (k 1))) (h 2 (k 2))

/-- The allocation after one review moves from class `j'` to class `j` (unchanged when `j = j'`). -/
def moveOne (k : Fin 3 → ℕ) (j' j : Fin 3) : Fin 3 → ℕ :=
  fun i => if i = j' ∧ i = j then k i else if i = j' then k i - 1 else if i = j then k i + 1 else k i

/-- **Control, Proposition 14.4 part 3: when only the worst class counts, part 1 fails.** Classes `0` and `1` have
hazard `7·(1/7)^a` after `a` reviews and class `2` has `1` whatever it gets (part 2's family `X(s + (1 − s)ρ^a)` with
`X = 7`, `s = 0`, `ρ = 1/7`, and with `X = 1`, `s = 1`); the hazards never rise and their steps never rise. With two
reviews, the allocation `(0, 0, 2)` has worst class `7` and no move of one review lowers it, while `(1, 1, 0)` has
worst class `1`. -/
theorem worst_class_exchange_fails :
    ∃ (h : Fin 3 → ℕ → ℝ) (k k' : Fin 3 → ℕ),
      (∀ j, Antitone (h j)) ∧ (∀ j, Antitone (fun a => h j a - h j (a + 1))) ∧
      ∑ j, k j = ∑ j, k' j ∧
      (∀ j j', 0 < k j' → worstHazard h k ≤ worstHazard h (moveOne k j' j)) ∧
      worstHazard h k = 7 ∧ worstHazard h k' = 1 := by
  refine ⟨fun j a => if j = 2 then 1 else 7 * (1 / 7 : ℝ) ^ a, ![0, 0, 2], ![1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a b hab
    simp only
    split_ifs
    · exact le_rfl
    · have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num) hab
      linarith
  · intro j a b hab
    simp only
    split_ifs
    · simp
    · have e : ∀ c : ℕ, 7 * (1 / 7 : ℝ) ^ c - 7 * (1 / 7) ^ (c + 1) = 6 * (1 / 7) ^ c := by
        intro c
        rw [pow_succ]
        ring
      rw [e, e]
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num) hab
      linarith
  · simp [Fin.sum_univ_three]
  · intro j j' hj'
    fin_cases j' <;> simp at hj'
    fin_cases j <;> simp [worstHazard, moveOne]
  · norm_num [worstHazard, max_def]
  · norm_num [worstHazard, max_def]

/-- **Control for `moment_steps_antitone`: nonnegative weights are needed.** `w = −1`, `θ = 1/2`, `k = 0`:
`−1/4 > −1/2`. -/
theorem moment_needs_weights :
    ¬ ∀ (s : Finset Unit) (w θ : Unit → ℝ), (∀ i ∈ s, 0 ≤ θ i ∧ θ i ≤ 1) → ∀ k : ℕ,
      ∑ i ∈ s, w i * (θ i ^ (k + 1) - θ i ^ (k + 2)) ≤ ∑ i ∈ s, w i * (θ i ^ k - θ i ^ (k + 1)) := by
  intro h
  have := h Finset.univ (fun _ => -1) (fun _ => 1 / 2) (by intro i _; norm_num) 0
  norm_num at this

/-- **Control for `moment_steps_antitone`: `θ ≥ 0` is needed** (while `θ ≤ 1` is not). `w = 1`, `θ = −1`, `k = 1`:
`2 > −2`. -/
theorem moment_needs_theta_nonneg :
    ¬ ∀ (s : Finset Unit) (w θ : Unit → ℝ), (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, θ i ≤ 1) → ∀ k : ℕ,
      ∑ i ∈ s, w i * (θ i ^ (k + 1) - θ i ^ (k + 2)) ≤ ∑ i ∈ s, w i * (θ i ^ k - θ i ^ (k + 1)) := by
  intro h
  have := h Finset.univ (fun _ => 1) (fun _ => -1) (by intro i _; norm_num) (by intro i _; norm_num) 1
  norm_num at this

/-- **Control for `box_dominance_iff`: with shared inputs the comparison of extremes is stronger.** One input
`x ∈ {0, 1}` shared by both savings, `v_a = (0, 10)`, `v_b = v_a + 1`: the move gains at every point, yet the least
of `v_b` (`1`) is below the largest of `v_a` (`10`). -/
theorem box_shared_inputs_stronger :
    ¬ ∀ (va vb : Fin 2 → ℝ), (∀ x, va x < vb x) →
      Finset.univ.sup' Finset.univ_nonempty va < Finset.univ.inf' Finset.univ_nonempty vb := by
  intro h
  have h1 := h ![0, 10] ![1, 11] (by intro x; fin_cases x <;> norm_num)
  have h2 : (10 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (![0, 10] : Fin 2 → ℝ) :=
    Finset.le_sup' (![0, 10] : Fin 2 → ℝ) (Finset.mem_univ 1)
  have h3 : Finset.univ.inf' Finset.univ_nonempty (![1, 11] : Fin 2 → ℝ) ≤ 1 :=
    Finset.inf'_le (![1, 11] : Fin 2 → ℝ) (Finset.mem_univ 0)
  linarith

/-! ## Companions: claims of the paper the statements of `Veil.Spillover` leave out (not controls) -/

/-- **Companion, the bridge.** `Veil.Spillover.topSum` is the package's `Veil.topSum` on `Fin n`, for every `m` (both
are `0` when `m > n`), so every package lemma about `Veil.topSum` applies to it. -/
theorem topSum_eq_package {n : ℕ} (m : ℕ) (v : Fin n → ℝ) :
    Veil.Spillover.topSum m v = Veil.topSum m v := by
  rcases le_or_gt m n with hm | hm
  · apply le_antisymm
    · apply Veil.Spillover.topSum_le hm
      intro s hs
      exact Veil.le_topSum m v s hs
    · obtain ⟨A, hA, hAe⟩ := Veil.exists_topSum_eq m v (by simpa using hm)
      rw [← hAe]
      exact Veil.Spillover.blind_le_topSum m v A hA
  · rw [Veil.Spillover.blind_topSum_of_lt hm, Veil.topSum_of_lt v (by simpa using hm)]

/-- **Companion, Proposition 5.3 part 1, the total over all time.** If, from round `τ` on, the plan's rounds charge
at most its worst case `V τ = V_f(ω_τ)`, then the hazard charged by any round is at most `V 0 − Σ_{i<τ} g i`. -/
theorem total_charged_le {μ g V : ℕ → ℝ} {τ : ℕ} (hμ : ∀ t, 0 ≤ μ t)
    (hpass : ∀ t < τ, μ t + g t + V (t + 1) ≤ V t)
    (hplan : ∀ t, τ ≤ t → ∑ i ∈ Finset.Ico τ t, μ i ≤ V τ) :
    ∀ t, ∑ i ∈ Finset.range t, μ i ≤ V 0 - ∑ i ∈ Finset.range τ, g i := by
  intro t
  have hJ := Veil.Spillover.step_judged hpass τ le_rfl
  rw [Finset.sum_add_distrib] at hJ
  have hVτ : 0 ≤ V τ := by simpa using hplan τ le_rfl
  rcases le_or_gt τ t with h | h
  · have hsplit : ∑ i ∈ Finset.range t, μ i = ∑ i ∈ Finset.range τ, μ i + ∑ i ∈ Finset.Ico τ t, μ i :=
      (Finset.sum_range_add_sum_Ico μ h).symm
    have := hplan t h
    linarith
  · have hsub : ∑ i ∈ Finset.range t, μ i ≤ ∑ i ∈ Finset.range τ, μ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h.le) (fun i _ _ => hμ i)
    linarith

/-- **Companion, Proposition 5.3 part 2, the count.** With every margin `≥ 0`, the steps before `τ` whose margin is
at least `g₀` number at most `V 0 / g₀`: their count times `g₀` is at most `V 0`. -/
theorem margin_count {μ g V : ℕ → ℝ} {τ : ℕ} {g₀ : ℝ} (hμ : ∀ t, 0 ≤ μ t) (hV : ∀ t, 0 ≤ V t)
    (hg : ∀ t < τ, 0 ≤ g t) (hpass : ∀ t < τ, μ t + g t + V (t + 1) ≤ V t) :
    (((Finset.range τ).filter (fun t => g₀ ≤ g t)).card : ℝ) * g₀ ≤ V 0 := by
  have h := Veil.Spillover.margins_le hμ hV hpass
  have h1 : ∑ i ∈ (Finset.range τ).filter (fun t => g₀ ≤ g t), g i ≤ ∑ i ∈ Finset.range τ, g i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => hg i (Finset.mem_range.mp hi))
  have h2 : ((Finset.range τ).filter (fun t => g₀ ≤ g t)).card • g₀ ≤
      ∑ i ∈ (Finset.range τ).filter (fun t => g₀ ≤ g t), g i :=
    Finset.card_nsmul_le_sum _ _ _ (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [nsmul_eq_mul] at h2
  linarith

/-- **Companion, Proposition 14.2, `G` at a common exposure.** Lowering every party's entry by the same `c` lowers
`Top_m` by exactly `m c`; so `G = γ(ῑ_j − ῑ'_j) m θ_j` when every party holds `θ_j` in class `j`. -/
theorem topSum_sub_const {n m : ℕ} (hm : m ≤ n) (v : Fin n → ℝ) (c : ℝ) :
    Veil.Spillover.topSum m (fun p => v p - c) = Veil.Spillover.topSum m v - m * c := by
  apply le_antisymm
  · apply Veil.Spillover.topSum_le hm
    intro s hs
    have h1 := Veil.Spillover.blind_le_topSum m v s hs
    simp only [Finset.sum_sub_distrib, Finset.sum_const, hs, nsmul_eq_mul]
    linarith
  · have h2 : Veil.Spillover.topSum m v ≤ Veil.Spillover.topSum m (fun p => v p - c) + m * c := by
      apply Veil.Spillover.topSum_le hm
      intro s hs
      have h1 := Veil.Spillover.blind_le_topSum m (fun p => v p - c) s hs
      simp only [Finset.sum_sub_distrib, Finset.sum_const, hs, nsmul_eq_mul] at h1
      linarith
    linarith

/-- **Companion, Proposition 14.4 part 1 over exactly `K` reviews.** With steps that never rise, of any sign, an
allocation that no move of one review improves saves at least as much as every allocation of as many reviews. -/
theorem exchange_optimal_exact {J : ℕ} (δ : Fin J → ℕ → ℝ) (hanti : ∀ j, Antitone (δ j))
    (k : Fin J → ℕ) (hswap : ∀ j j', 0 < k j' → δ j (k j) ≤ δ j' (k j' - 1)) :
    ∀ k' : Fin J → ℕ, ∑ j, k' j = ∑ j, k j → Veil.Spillover.saving δ k' ≤ Veil.Spillover.saving δ k := by
  intro k' hk'
  obtain ⟨c, hup, hdown, -⟩ := Veil.Spillover.blind_threshold δ k hswap
  have hd := Veil.Spillover.saving_diff δ hanti k k' c hup hdown
  rw [hk', sub_self, mul_zero] at hd
  linarith

/-- **Companion, Proposition 14.4 part 1, the converse.** An allocation that saves at least as much as every
allocation of as many reviews admits no improving move: moving one review from class `j'` to another class `j` gains
at most what it gives up. -/
theorem exchange_converse {J : ℕ} (δ : Fin J → ℕ → ℝ) (k : Fin J → ℕ)
    (hopt : ∀ k' : Fin J → ℕ, ∑ j, k' j = ∑ j, k j → Veil.Spillover.saving δ k' ≤ Veil.Spillover.saving δ k) :
    ∀ j j', j ≠ j' → 0 < k j' → δ j (k j) ≤ δ j' (k j' - 1) := by
  intro j j' hne hpos
  obtain ⟨b, hb⟩ : ∃ b, k j' = b + 1 := ⟨k j' - 1, by omega⟩
  let k' : Fin J → ℕ := fun i => if i = j then k j + 1 else if i = j' then b else k i
  have hk'j : k' j = k j + 1 := by simp [k']
  have hk'j' : k' j' = b := by simp [k', Ne.symm hne]
  have hk'o : ∀ i, i ≠ j ∧ i ≠ j' → k' i = k i := by
    intro i hi
    simp [k', hi.1, hi.2]
  have hz : ∑ i, ((k' i : ℤ) - (k i : ℤ)) = 0 := by
    rw [Fintype.sum_eq_add j j' hne]
    · rw [hk'j, hk'j', hb]
      push_cast
      ring
    · intro i hi
      rw [hk'o i hi]
      ring
  have hsum : ∑ i, k' i = ∑ i, k i := by
    have h2 : ((∑ i, k' i : ℕ) : ℤ) = ((∑ i, k i : ℕ) : ℤ) := by
      push_cast
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      exact hz
    exact_mod_cast h2
  have hle := hopt k' hsum
  have hdiff : Veil.Spillover.saving δ k - Veil.Spillover.saving δ k' = δ j' b - δ j (k j) := by
    unfold Veil.Spillover.saving
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add j j' hne]
    · rw [hk'j, hk'j', hb, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    · intro i hi
      rw [hk'o i hi]
      ring
  rw [hb, Nat.add_sub_cancel]
  linarith

/-- **Companion, Proposition 14.4 part 4, "implies" with shared inputs.** On every finite nonempty box, if the least
saving after the move exceeds the largest saving where the review is, the move gains at every point. -/
theorem box_dominance_shared {X : Type*} [Fintype X] [Nonempty X] (va vb : X → ℝ)
    (h : Finset.univ.sup' Finset.univ_nonempty va < Finset.univ.inf' Finset.univ_nonempty vb) :
    ∀ x, va x < vb x := by
  intro x
  calc va x ≤ Finset.univ.sup' Finset.univ_nonempty va := Finset.le_sup' va (Finset.mem_univ x)
    _ < Finset.univ.inf' Finset.univ_nonempty vb := h
    _ ≤ vb x := Finset.inf'_le vb (Finset.mem_univ x)

end Veil.SpilloverControls

end

/-! ## Proposition 14.2: what an added review must beat, with each delayed unit charged from its own bound -/

section

open scoped BigOperators

namespace Veil.SpilloverControls

open Veil.Spillover

/-- `retained_review_le` needs `hg` (`γ ≥ 0`): one party, one class, `γ = −1`, `ῑ = ῑ' = 1`, `λ = 0`, `ῑ_z = 1`,
`e = z = 1`: `0 ≤ −1` fails. -/
theorem retained_review_needs_hg :
    ¬ ∀ (m : ℕ) (g : ℝ) (io : Fin 1 → ℝ) (j : Fin 1) (ij' : ℝ) (i2 : Fin 1 → ℝ) (lam iz : ℝ)
        (e z : Fin 1 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
        (∀ i p, 0 ≤ z i p) → (∀ i, i ≠ j → io i ≤ i2 i) → (∀ i p, 0 < z i p → iz ≤ io i) →
        Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
          ≤ retainedBound m g io j ij' i2 lam iz e z r := by
  intro h
  have := h 1 (-1) (fun _ => 1) 0 1 (fun _ => 1) 0 1 (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0)
    (fun _ _ => by norm_num) (fun i hi => absurd (Subsingleton.elim i 0) hi) (fun _ _ _ => le_refl _)
  norm_num [retainedBound, advVec, newBound, topSum_one_fin_one, Finset.sum_erase_eq_sub] at this

/-- `retained_review_le` needs `hz` (delayed work never negative): `γ = 1`, `ῑ = ῑ' = 1`, `λ = 0`, `ῑ_z = 1`, `e = 0`,
`z = −1`: `1 ≤ 0` fails. -/
theorem retained_review_needs_hz :
    ¬ ∀ (m : ℕ) (g : ℝ) (io : Fin 1 → ℝ) (j : Fin 1) (ij' : ℝ) (i2 : Fin 1 → ℝ) (lam iz : ℝ)
        (e z : Fin 1 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
        0 ≤ g → (∀ i, i ≠ j → io i ≤ i2 i) → (∀ i p, 0 < z i p → iz ≤ io i) →
        Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
          ≤ retainedBound m g io j ij' i2 lam iz e z r := by
  intro h
  have := h 1 1 (fun _ => 1) 0 1 (fun _ => 1) 0 1 (fun _ _ => 0) (fun _ _ => -1) (fun _ => 0)
    (by norm_num) (fun i hi => absurd (Subsingleton.elim i 0) hi) (fun _ _ hp => by norm_num at hp)
  norm_num [retainedBound, advVec, newBound, topSum_one_fin_one, Finset.sum_erase_eq_sub] at this

/-- `retained_review_le` needs `hload` (the load never lowers another class's bound): two classes, `j = 0`,
`ῑ = (0, 1)`, `ῑ'_0 = 0`, `ῑ''_1 = 0`, `λ = ῑ_z = 1`, class-1 work `1`, all of it delayed: `1 ≤ 0` fails. -/
theorem retained_review_needs_hload :
    ¬ ∀ (m : ℕ) (g : ℝ) (io : Fin 2 → ℝ) (j : Fin 2) (ij' : ℝ) (i2 : Fin 2 → ℝ) (lam iz : ℝ)
        (e z : Fin 2 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
        0 ≤ g → (∀ i p, 0 ≤ z i p) → (∀ i p, 0 < z i p → iz ≤ io i) →
        Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
          ≤ retainedBound m g io j ij' i2 lam iz e z r := by
  intro h
  have := h 1 1 ![0, 1] 0 0 (fun _ => 0) 1 1 (fun i _ => ![(0 : ℝ), 1] i) (fun i _ => ![(0 : ℝ), 1] i) (fun _ => 0)
    (by norm_num) (fun i _ => by fin_cases i <;> norm_num) (fun i _ hp => by fin_cases i <;> simp at hp ⊢)
  norm_num [retainedBound, advVec, newBound, topSum_one_fin_one, Finset.sum_erase_eq_sub,
    Fin.sum_univ_two] at this

/-- `retained_review_le` needs `hiz` (the price floor at most the old bound of every class with delayed work): one
class, `ῑ = ῑ' = 0`, `λ = ῑ_z = 1`, `e = z = 1`: `1 ≤ 0` fails. -/
theorem retained_review_needs_hiz :
    ¬ ∀ (m : ℕ) (g : ℝ) (io : Fin 1 → ℝ) (j : Fin 1) (ij' : ℝ) (i2 : Fin 1 → ℝ) (lam iz : ℝ)
        (e z : Fin 1 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
        0 ≤ g → (∀ i p, 0 ≤ z i p) → (∀ i, i ≠ j → io i ≤ i2 i) →
        Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
          ≤ retainedBound m g io j ij' i2 lam iz e z r := by
  intro h
  have := h 1 1 (fun _ => 0) 0 0 (fun _ => 0) 1 1 (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0)
    (by norm_num) (fun _ _ => by norm_num) (fun i hi => absurd (Subsingleton.elim i 0) hi)
  norm_num [retainedBound, advVec, newBound, topSum_one_fin_one, Finset.sum_erase_eq_sub] at this

/-- `whole_class_review_le` needs `hg`: the instance of `retained_review_needs_hg`. -/
theorem whole_class_needs_hg :
    ¬ ∀ (m : ℕ) (g : ℝ) (io : Fin 1 → ℝ) (j : Fin 1) (ij' : ℝ) (i2 : Fin 1 → ℝ) (lam iz : ℝ)
        (e z : Fin 1 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
        (∀ i p, 0 ≤ z i p) → (∀ i, i ≠ j → io i ≤ i2 i) →
        (∀ p, 0 < z j p → iz ≤ ij') → (∀ i p, i ≠ j → 0 < z i p → iz ≤ io i) →
        Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
          ≤ wholeClassBound m g io j ij' i2 lam iz e z r := by
  intro h
  have := h 1 (-1) (fun _ => 1) 0 1 (fun _ => 1) 0 1 (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0)
    (fun _ _ => by norm_num) (fun i hi => absurd (Subsingleton.elim i 0) hi) (fun _ _ => le_refl _)
    (fun i _ hi => absurd (Subsingleton.elim i 0) hi)
  norm_num [wholeClassBound, advVec, newBound, topSum_one_fin_one, Finset.sum_erase_eq_sub] at this

/-- `whole_class_review_le` needs `hz`: the instance of `retained_review_needs_hz`. -/
theorem whole_class_needs_hz :
    ¬ ∀ (m : ℕ) (g : ℝ) (io : Fin 1 → ℝ) (j : Fin 1) (ij' : ℝ) (i2 : Fin 1 → ℝ) (lam iz : ℝ)
        (e z : Fin 1 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
        0 ≤ g → (∀ i, i ≠ j → io i ≤ i2 i) →
        (∀ p, 0 < z j p → iz ≤ ij') → (∀ i p, i ≠ j → 0 < z i p → iz ≤ io i) →
        Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
          ≤ wholeClassBound m g io j ij' i2 lam iz e z r := by
  intro h
  have := h 1 1 (fun _ => 1) 0 1 (fun _ => 1) 0 1 (fun _ _ => 0) (fun _ _ => -1) (fun _ => 0)
    (by norm_num) (fun i hi => absurd (Subsingleton.elim i 0) hi) (fun _ hp => by norm_num at hp)
    (fun i _ hi => absurd (Subsingleton.elim i 0) hi)
  norm_num [wholeClassBound, advVec, newBound, topSum_one_fin_one, Finset.sum_erase_eq_sub] at this

/-- `whole_class_review_le` needs `hload`: the instance of `retained_review_needs_hload`. -/
theorem whole_class_needs_hload :
    ¬ ∀ (m : ℕ) (g : ℝ) (io : Fin 2 → ℝ) (j : Fin 2) (ij' : ℝ) (i2 : Fin 2 → ℝ) (lam iz : ℝ)
        (e z : Fin 2 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
        0 ≤ g → (∀ i p, 0 ≤ z i p) →
        (∀ p, 0 < z j p → iz ≤ ij') → (∀ i p, i ≠ j → 0 < z i p → iz ≤ io i) →
        Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
          ≤ wholeClassBound m g io j ij' i2 lam iz e z r := by
  intro h
  have := h 1 1 ![0, 1] 0 0 (fun _ => 0) 1 1 (fun i _ => ![(0 : ℝ), 1] i) (fun i _ => ![(0 : ℝ), 1] i) (fun _ => 0)
    (by norm_num) (fun i _ => by fin_cases i <;> norm_num) (fun _ hp => by norm_num at hp)
    (fun i _ _ hp => by fin_cases i <;> simp at hp ⊢)
  norm_num [wholeClassBound, advVec, newBound, topSum_one_fin_one, Finset.sum_erase_eq_sub,
    Fin.sum_univ_two] at this

/-- `whole_class_review_le` needs `hiz` (the price floor at most the old bound of every OTHER class with delayed
work): two classes, `j = 0` with no work, `ῑ = (0, 0)`, `ῑ'_0 = 0`, `ῑ''_1 = 0`, `λ = ῑ_z = 1`, class-1 work `1`, all
delayed: `1 ≤ 0` fails. -/
theorem whole_class_needs_hiz :
    ¬ ∀ (m : ℕ) (g : ℝ) (io : Fin 2 → ℝ) (j : Fin 2) (ij' : ℝ) (i2 : Fin 2 → ℝ) (lam iz : ℝ)
        (e z : Fin 2 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
        0 ≤ g → (∀ i p, 0 ≤ z i p) → (∀ i, i ≠ j → io i ≤ i2 i) → (∀ p, 0 < z j p → iz ≤ ij') →
        Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
          ≤ wholeClassBound m g io j ij' i2 lam iz e z r := by
  intro h
  have := h 1 1 (fun _ => 0) 0 0 (fun _ => 0) 1 1 (fun i _ => ![(0 : ℝ), 1] i) (fun i _ => ![(0 : ℝ), 1] i)
    (fun _ => 0) (by norm_num) (fun i _ => by fin_cases i <;> norm_num) (fun _ _ => le_refl _)
    (fun _ hp => by norm_num at hp)
  norm_num [wholeClassBound, advVec, newBound, topSum_one_fin_one, Finset.sum_erase_eq_sub,
    Fin.sum_univ_two] at this

/-- `own_delay_le` needs `hz`: `u° − u = 1`, `dl = 0`, `dlbar = 1`, `z = −1`: `0 ≤ −1` fails. -/
theorem own_delay_needs_hz :
    ¬ ∀ (u uo dl dlbar z : Fin 1 → ℝ), (∀ p, 0 ≤ dl p) → (∀ p, dl p ≤ dlbar p) →
        ∑ p, (uo p - u p) * dl p * z p ≤ ∑ p, max (uo p - u p) 0 * dlbar p * z p := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => le_refl _)
    (fun _ => by norm_num)
  norm_num at this

/-- `own_delay_le` needs `hdl0`: `u° − u = −1`, `dl = −1`, `dlbar = 0`, `z = 1`: `1 ≤ 0` fails. -/
theorem own_delay_needs_hdl0 :
    ¬ ∀ (u uo dl dlbar z : Fin 1 → ℝ), (∀ p, 0 ≤ z p) → (∀ p, dl p ≤ dlbar p) →
        ∑ p, (uo p - u p) * dl p * z p ≤ ∑ p, max (uo p - u p) 0 * dlbar p * z p := by
  intro h
  have := h (fun _ => 1) (fun _ => 0) (fun _ => -1) (fun _ => 0) (fun _ => 1) (fun _ => by norm_num)
    (fun _ => by norm_num)
  norm_num at this

/-- `own_delay_le` needs `hdl`: `u° − u = 1`, `dl = 2`, `dlbar = 0`, `z = 1`: `2 ≤ 0` fails. -/
theorem own_delay_needs_hdl :
    ¬ ∀ (u uo dl dlbar z : Fin 1 → ℝ), (∀ p, 0 ≤ z p) → (∀ p, 0 ≤ dl p) →
        ∑ p, (uo p - u p) * dl p * z p ≤ ∑ p, max (uo p - u p) 0 * dlbar p * z p := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 1) (fun _ => by norm_num)
    (fun _ => by norm_num)
  norm_num at this

end Veil.SpilloverControls

end

/-! ## Proposition 14.3: order of service with reviews that cannot be left, at the queue -/

section

open scoped BigOperators

namespace Veil.SpilloverControls

/-- `first_class_wait_le` needs `hQ0`: `Q 0 = 5`, one unit admitted at round 0, nothing served (`Ω = 1`,
`T = b = 0`, `Y0 = 1`, `Y1 = 0`): no stretch starts empty, and at `u = 0`, `t = 2`, `1 ≤ 0` fails. -/
theorem first_class_needs_hQ0 :
    ¬ ∀ (a c cL Q : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ),
        (∀ j, Q (j + 1) = Q j + a j - c j) →
        (∀ j, 0 ≤ Q j) →
        (∀ j, 0 ≤ a j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        Y1 ≤ Ω →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun j => if j = 0 then 1 else 0) (fun _ => 0) (fun _ => 0) (fun j => if j = 0 then 5 else 6) 1 0 1 0 0
    (fun j => by split_ifs <;> first | contradiction | omega | norm_num) (fun j => by split_ifs <;> norm_num)
    (fun j => by split_ifs <;> norm_num) (fun _ => le_refl _)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t _ hs => absurd hs (by split_ifs <;> norm_num))
    (fun s t _ hs => absurd hs (by split_ifs <;> norm_num)) (by norm_num) (by norm_num) 0 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `first_class_wait_le` needs `hQ` (the backlog moves by admissions less completions): `Q ≡ 0` while one unit
admitted at round 0 is never served: no stretch longer than none qualifies; at `u = 0`, `t = 2`, `1 ≤ 0` fails. -/
theorem first_class_needs_hQ :
    ¬ ∀ (a c cL Q : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ),
        Q 0 = 0 →
        (∀ j, 0 ≤ Q j) →
        (∀ j, 0 ≤ a j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        Y1 ≤ Ω →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun j => if j = 0 then 1 else 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 0 1 0 0
    (by norm_num) (fun _ => le_refl _) (fun j => by split_ifs <;> norm_num) (fun _ => le_refl _)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t hst _ hpos => by
      rcases Nat.eq_or_lt_of_le hst with rfl | hlt
      · simp
      · exact absurd (hpos (s + 1) (by omega) (by omega)) (lt_irrefl 0))
    (fun s t hst _ hpos => by
      rcases Nat.eq_or_lt_of_le hst with rfl | hlt
      · simp
      · exact absurd (hpos (s + 1) (by omega) (by omega)) (lt_irrefl 0))
    (by norm_num) (by norm_num) 0 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `first_class_wait_le` needs `hQnn`: `a = (0, 2, 0, …)`, `c = (1, 0, …)`, `Q = (0, −1, 1, 1, …)`, `Y0 = 2`,
`Y1 = 0`, `Ω = 1`, `T = b = 0`: no stretch beyond its first round qualifies; at `u = 1`, `t = 4`, `2 ≤ 1` fails. -/
theorem first_class_needs_hQnn :
    ¬ ∀ (a c cL Q : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ),
        Q 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) →
        (∀ j, 0 ≤ a j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        Y1 ≤ Ω →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun j => if j = 1 then 2 else 0) (fun j => if j = 0 then 1 else 0) (fun _ => 0)
    (fun j => if j = 0 then 0 else if j = 1 then -1 else 1) 2 0 1 0 0
    (by norm_num) (fun j => by split_ifs <;> first | contradiction | omega | norm_num)
    (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t hst hs hpos => by
      have hs0 : s = 0 := by
        by_contra hne
        revert hs
        split_ifs <;> first | omega | norm_num
      subst hs0
      rcases Nat.eq_or_lt_of_le hst with rfl | hlt
      · simp
      · have h1 := hpos 1 (by omega) (by omega)
        norm_num at h1)
    (fun s t hst hs hpos => by
      have hs0 : s = 0 := by
        by_contra hne
        revert hs
        split_ifs <;> first | omega | norm_num
      subst hs0
      rcases Nat.eq_or_lt_of_le hst with rfl | hlt
      · simp
      · have h1 := hpos 1 (by omega) (by omega)
        norm_num at h1)
    (by norm_num) (by norm_num) 1 4 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `first_class_wait_le` needs `ha`: `a = (1, −1, 0, …)`, nothing served, `Q = (0, 1, 0, …)`, `T = 1`,
`Y0 = 1`, `Y1 = 0`, `Ω = 1`, `b = 0`: at `u = 0`, `t = 3`, `1 ≤ 0` fails. -/
theorem first_class_needs_ha :
    ¬ ∀ (a c cL Q : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ),
        Q 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) →
        (∀ j, 0 ≤ Q j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        Y1 ≤ Ω →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun j => if j = 0 then 1 else if j = 1 then -1 else 0) (fun _ => 0) (fun _ => 0)
    (fun j => if j = 1 then 1 else 0) 1 0 1 1 0
    (by norm_num) (fun j => by split_ifs <;> first | contradiction | omega | norm_num) (fun j => by split_ifs <;> norm_num)
    (fun _ => le_refl _)
    (fun s t _ => by
      have h1 : ∑ j ∈ Finset.Ico s t, (if j = 0 then (1 : ℝ) else if j = 1 then -1 else 0)
          ≤ ∑ j ∈ Finset.Ico s t, (if j = 0 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
      rw [Finset.sum_ite_eq'] at h1
      split_ifs at h1 <;> linarith)
    (fun s t hst _ hpos => by
      have ht : t ≤ s + 1 := by
        by_contra hne
        have h1 := hpos (s + 1) (by omega) (by omega)
        have h2 := hpos (s + 2) (by omega) (by omega)
        split_ifs at h1 h2 <;> first | omega | (norm_num at h1 <;> done) | (norm_num at h2 <;> done)
      have hx : ((t : ℝ) - s) - 1 ≤ 0 := by
        have : (t : ℝ) ≤ s + 1 := by exact_mod_cast ht
        linarith
      simp [max_eq_left hx])
    (fun _ _ _ _ _ => by simp) (by norm_num) (by norm_num) 0 3 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `first_class_wait_le` needs `harr`: two admitted and one completed every round, `Q j = j`, `Y0 = Y1 = 0`,
`Ω = 1`, `T = b = 0`: at `u = 1`, `t = 2`, `4 ≤ 2` fails. -/
theorem first_class_needs_harr :
    ¬ ∀ (a c cL Q : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ),
        Q 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) →
        (∀ j, 0 ≤ Q j) →
        (∀ j, 0 ≤ a j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        Y1 ≤ Ω →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun _ => 2) (fun _ => 1) (fun _ => 0) (fun j => (j : ℝ)) 0 0 1 0 0
    (by simp) (fun j => by push_cast; ring) (fun j => Nat.cast_nonneg j) (fun _ => by norm_num)
    (fun _ => by norm_num)
    (fun s t _ hs _ => by
      have : s = 0 := by exact_mod_cast hs
      subst this
      simp [max_eq_right (Nat.cast_nonneg (α := ℝ) t)])
    (fun _ _ _ _ _ => by simp) (by norm_num) (by norm_num) 1 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `first_class_wait_le` needs `hserv`: one unit admitted at round 0, never served: at `u = 0`, `t = 2`,
`1 ≤ 0` fails. -/
theorem first_class_needs_hserv :
    ¬ ∀ (a c cL Q : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ),
        Q 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) →
        (∀ j, 0 ≤ Q j) →
        (∀ j, 0 ≤ a j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        Y1 ≤ Ω →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun j => if j = 0 then 1 else 0) (fun _ => 0) (fun _ => 0) (fun j => if j = 0 then 0 else 1) 1 0 1 0 0
    (by norm_num) (fun j => by split_ifs <;> first | contradiction | omega | norm_num) (fun j => by split_ifs <;> norm_num)
    (fun j => by split_ifs <;> norm_num) (fun _ => le_refl _)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun _ _ _ _ _ => by simp) (by norm_num) (by norm_num) 0 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `first_class_wait_le` needs `hblock`: one unit admitted at round 0 is never served while later work is
completed at `1` a round (`b = 0`): at `u = 0`, `t = 2`, `1 ≤ 0` fails. -/
theorem first_class_needs_hblock :
    ¬ ∀ (a c cL Q : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ),
        Q 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) →
        (∀ j, 0 ≤ Q j) →
        (∀ j, 0 ≤ a j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j)) →
        0 < Ω →
        Y1 ≤ Ω →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun j => if j = 0 then 1 else 0) (fun _ => 0) (fun _ => 1) (fun j => if j = 0 then 0 else 1) 1 0 1 0 0
    (by norm_num) (fun j => by split_ifs <;> first | contradiction | omega | norm_num) (fun j => by split_ifs <;> norm_num)
    (fun j => by split_ifs <;> norm_num) (fun _ => le_refl _)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t _ hs _ => by
      have : s = 0 := by
        by_contra hne
        simp [hne] at hs
      subst this
      simp [max_eq_right (Nat.cast_nonneg (α := ℝ) t)])
    (by norm_num) (by norm_num) 0 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `first_class_wait_le` needs `hY1`: two admitted and one completed every round, `Q j = j`, `Y0 = 0`, `Y1 = 2`,
`Ω = 1`, `T = b = 0`: at `u = 1`, `t = 2`, `4 ≤ 2` fails. -/
theorem first_class_needs_hY1 :
    ¬ ∀ (a c cL Q : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ),
        Q 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) →
        (∀ j, 0 ≤ Q j) →
        (∀ j, 0 ≤ a j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun _ => 2) (fun _ => 1) (fun _ => 0) (fun j => (j : ℝ)) 0 2 1 0 0
    (by simp) (fun j => by push_cast; ring) (fun j => Nat.cast_nonneg j) (fun _ => by norm_num)
    (fun _ => by norm_num)
    (fun s t hst => by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hst]
      linarith)
    (fun s t _ hs _ => by
      have : s = 0 := by exact_mod_cast hs
      subst this
      simp [max_eq_right (Nat.cast_nonneg (α := ℝ) t)])
    (fun _ _ _ _ _ => by simp) (by norm_num) 1 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `class_wait_le` needs `hR`: earlier work admitted and completed at `1` a round (`Y1H = 1`, so `R = 0`), one
unit of class `c` admitted at round 0 and never served, `Ω = 1`, `T = b = 0`, `Y0 = 1`, `Y1 = 0`: the bound is
`u + 1` (divisions by `0` are `0`), and at `u = 0`, `t = 1`, `1 ≤ 0` fails. -/
theorem class_wait_needs_hR :
    ¬ ∀ (aH aM cH cM cL QH QM : ℕ → ℝ) (Y0H Y1H Y0 Y1 Ω T b : ℝ),
        QH 0 = 0 →
        QM 0 = 0 →
        (∀ j, QH (j + 1) = QH j + aH j - cH j) →
        (∀ j, QM (j + 1) = QM j + aM j - cM j) →
        (∀ j, 0 ≤ QH j) →
        (∀ j, 0 ≤ QM j) →
        (∀ j, 0 ≤ aM j) →
        (∀ j, 0 ≤ cM j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aH j ≤ Y0H + Y1H * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aM j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j)) →
        (∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        Y1 ≤ Ω - Y1H →
        ∀ u t : ℕ, (u : ℝ) + 1 + (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) ≤ t →
          ∑ j ∈ Finset.range (u + 1), aM j ≤ ∑ j ∈ Finset.range t, cM j := by
  intro h
  have := h (fun _ => 1) (fun j => if j = 0 then 1 else 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun j => if j = 0 then 0 else 1) 0 1 1 0 1 0 0
    (by norm_num) (by norm_num) (fun _ => by norm_num) (fun j => by split_ifs <;> first | contradiction | omega | norm_num)
    (fun _ => le_refl _) (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)
    (fun _ => le_refl _)
    (fun s t hst => by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hst]
      linarith)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t _ hs _ => by
      have : s = 0 := by
        by_contra hne
        simp [hne] at hs
      subst this
      simp [max_eq_right (Nat.cast_nonneg (α := ℝ) t)])
    (fun _ _ _ _ _ => by simp) (by norm_num) (by norm_num) 0 1 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `class_wait_le` needs `harrH`: the trace of `class_wait_needs_hR` with `Y1H = 0`: at `u = 0`, `t = 2`,
`1 ≤ 0` fails. -/
theorem class_wait_needs_harrH :
    ¬ ∀ (aH aM cH cM cL QH QM : ℕ → ℝ) (Y0H Y1H Y0 Y1 Ω T b : ℝ),
        QH 0 = 0 →
        QM 0 = 0 →
        (∀ j, QH (j + 1) = QH j + aH j - cH j) →
        (∀ j, QM (j + 1) = QM j + aM j - cM j) →
        (∀ j, 0 ≤ QH j) →
        (∀ j, 0 ≤ QM j) →
        (∀ j, 0 ≤ aM j) →
        (∀ j, 0 ≤ cM j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aM j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j)) →
        (∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        0 < Ω - Y1H →
        Y1 ≤ Ω - Y1H →
        ∀ u t : ℕ, (u : ℝ) + 1 + (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) ≤ t →
          ∑ j ∈ Finset.range (u + 1), aM j ≤ ∑ j ∈ Finset.range t, cM j := by
  intro h
  have := h (fun _ => 1) (fun j => if j = 0 then 1 else 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun j => if j = 0 then 0 else 1) 0 0 1 0 1 0 0
    (by norm_num) (by norm_num) (fun _ => by norm_num) (fun j => by split_ifs <;> first | contradiction | omega | norm_num)
    (fun _ => le_refl _) (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)
    (fun _ => le_refl _)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t _ hs _ => by
      have : s = 0 := by
        by_contra hne
        simp [hne] at hs
      subst this
      simp [max_eq_right (Nat.cast_nonneg (α := ℝ) t)])
    (fun _ _ _ _ _ => by simp) (by norm_num) (by norm_num) (by norm_num) 0 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `class_wait_le` needs `hQH0`: `QH ≡ 5`, nothing earlier admitted or served, one unit of class `c` at round 0
never served: at `u = 0`, `t = 2`, `1 ≤ 0` fails. -/
theorem class_wait_needs_hQH0 :
    ¬ ∀ (aH aM cH cM cL QH QM : ℕ → ℝ) (Y0H Y1H Y0 Y1 Ω T b : ℝ),
        QM 0 = 0 →
        (∀ j, QH (j + 1) = QH j + aH j - cH j) →
        (∀ j, QM (j + 1) = QM j + aM j - cM j) →
        (∀ j, 0 ≤ QH j) →
        (∀ j, 0 ≤ QM j) →
        (∀ j, 0 ≤ aM j) →
        (∀ j, 0 ≤ cM j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aH j ≤ Y0H + Y1H * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aM j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j)) →
        (∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        0 < Ω - Y1H →
        Y1 ≤ Ω - Y1H →
        ∀ u t : ℕ, (u : ℝ) + 1 + (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) ≤ t →
          ∑ j ∈ Finset.range (u + 1), aM j ≤ ∑ j ∈ Finset.range t, cM j := by
  intro h
  have := h (fun _ => 0) (fun j => if j = 0 then 1 else 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 5)
    (fun j => if j = 0 then 0 else 1) 0 0 1 0 1 0 0
    (by norm_num) (fun _ => by norm_num) (fun j => by split_ifs <;> first | contradiction | omega | norm_num)
    (fun _ => by norm_num) (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)
    (fun _ => le_refl _) (fun _ _ _ => by simp)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t _ hs => absurd hs (by split_ifs <;> norm_num))
    (fun s t _ hs => absurd hs (by split_ifs <;> norm_num)) (by norm_num) (by norm_num) (by norm_num)
    0 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `class_wait_le` needs `hQH`: `QH ≡ 0` while earlier work is completed at `1` a round with nothing admitted:
at `u = 0`, `t = 2`, `1 ≤ 0` fails. -/
theorem class_wait_needs_hQH :
    ¬ ∀ (aH aM cH cM cL QH QM : ℕ → ℝ) (Y0H Y1H Y0 Y1 Ω T b : ℝ),
        QH 0 = 0 →
        QM 0 = 0 →
        (∀ j, QM (j + 1) = QM j + aM j - cM j) →
        (∀ j, 0 ≤ QH j) →
        (∀ j, 0 ≤ QM j) →
        (∀ j, 0 ≤ aM j) →
        (∀ j, 0 ≤ cM j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aH j ≤ Y0H + Y1H * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aM j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j)) →
        (∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        0 < Ω - Y1H →
        Y1 ≤ Ω - Y1H →
        ∀ u t : ℕ, (u : ℝ) + 1 + (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) ≤ t →
          ∑ j ∈ Finset.range (u + 1), aM j ≤ ∑ j ∈ Finset.range t, cM j := by
  intro h
  have := h (fun _ => 0) (fun j => if j = 0 then 1 else 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun j => if j = 0 then 0 else 1) 0 0 1 0 1 0 0
    (by norm_num) (by norm_num) (fun j => by split_ifs <;> first | contradiction | omega | norm_num)
    (fun _ => le_refl _) (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)
    (fun _ => le_refl _) (fun _ _ _ => by simp)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t _ hs _ => by
      have : s = 0 := by
        by_contra hne
        simp [hne] at hs
      subst this
      simp [max_eq_right (Nat.cast_nonneg (α := ℝ) t)])
    (fun _ _ _ _ _ => by simp) (by norm_num) (by norm_num) (by norm_num) 0 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `class_wait_le` needs `hQHnn`: earlier work completed at `1` a round with nothing admitted, `QH j = −j`: no
stretch beyond its first round qualifies; at `u = 0`, `t = 2`, `1 ≤ 0` fails. -/
theorem class_wait_needs_hQHnn :
    ¬ ∀ (aH aM cH cM cL QH QM : ℕ → ℝ) (Y0H Y1H Y0 Y1 Ω T b : ℝ),
        QH 0 = 0 →
        QM 0 = 0 →
        (∀ j, QH (j + 1) = QH j + aH j - cH j) →
        (∀ j, QM (j + 1) = QM j + aM j - cM j) →
        (∀ j, 0 ≤ QM j) →
        (∀ j, 0 ≤ aM j) →
        (∀ j, 0 ≤ cM j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aH j ≤ Y0H + Y1H * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aM j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j)) →
        (∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω →
        0 < Ω - Y1H →
        Y1 ≤ Ω - Y1H →
        ∀ u t : ℕ, (u : ℝ) + 1 + (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) ≤ t →
          ∑ j ∈ Finset.range (u + 1), aM j ≤ ∑ j ∈ Finset.range t, cM j := by
  intro h
  have := h (fun _ => 0) (fun j => if j = 0 then 1 else 0) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun j => -(j : ℝ)) (fun j => if j = 0 then 0 else 1) 0 0 1 0 1 0 0
    (by simp) (by norm_num) (fun j => by push_cast; ring) (fun j => by split_ifs <;> first | contradiction | omega | norm_num)
    (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)
    (fun _ => le_refl _) (fun _ _ _ => by simp)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t hst _ hpos => by
      rcases Nat.eq_or_lt_of_le hst with rfl | hlt
      · simp
      · have h1 := hpos (s + 1) (by omega) (by omega)
        push_cast at h1
        linarith [Nat.cast_nonneg (α := ℝ) s])
    (fun _ _ _ _ _ => by simp) (by norm_num) (by norm_num) (by norm_num) 0 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `urgent_wait_two_le` needs `hΩr`: `Ωr = 0`, `Ω = 1`, `Y0 = 2`, `Y1 = 0`, `T = b' = 0`, two units admitted at
round 0 and one served in each of rounds 0 and 1: the bound is `u + 1`, and at `u = 0`, `t = 1`, `2 ≤ 1` fails. -/
theorem urgent_needs_hΩr :
    ¬ ∀ (a c Q : ℕ → ℝ) (Y0 Y1 Ω Ωr T b' : ℝ),
        Q 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) →
        (∀ j, 0 ≤ Q j) →
        (∀ j, 0 ≤ a j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          max (Ωr * max 0 (((t : ℝ) - s) - T)) (Ω * max 0 (((t : ℝ) - s) - T) - b')
            ≤ ∑ j ∈ Finset.Ico s t, c j) →
        Ωr ≤ Ω →
        Y1 ≤ Ωr →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + min (Y0 / Ωr) ((b' + Y0) / Ω) ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun j => if j = 0 then 2 else 0) (fun j => if j < 2 then 1 else 0) (fun j => if j = 1 then 1 else 0)
    2 0 1 0 0 0
    (by norm_num) (fun j => by split_ifs <;> first | contradiction | omega | norm_num) (fun j => by split_ifs <;> norm_num)
    (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t hst hs hpos => by
      rcases Nat.eq_or_lt_of_le hst with rfl | hlt
      · simp
      · have h1 := hpos (s + 1) (by omega) (by omega)
        have hs0 : s = 0 := by split_ifs at h1 <;> first | omega | (norm_num at h1 <;> done)
        subst hs0
        have ht : t = 1 := by
          by_contra hne
          have h2 := hpos 2 (by omega) (by omega)
          norm_num at h2
        subst ht
        rw [show Finset.Ico 0 1 = {0} by decide, Finset.sum_singleton]
        norm_num)
    (by norm_num) (by norm_num) 0 1 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num at this

/-- `urgent_wait_two_le` needs `hΩ` (`Ωr ≤ Ω`): the trace of `urgent_needs_hΩr` with `Ωr = 1`, `Ω = 0`. -/
theorem urgent_needs_hΩ :
    ¬ ∀ (a c Q : ℕ → ℝ) (Y0 Y1 Ω Ωr T b' : ℝ),
        Q 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) →
        (∀ j, 0 ≤ Q j) →
        (∀ j, 0 ≤ a j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          max (Ωr * max 0 (((t : ℝ) - s) - T)) (Ω * max 0 (((t : ℝ) - s) - T) - b')
            ≤ ∑ j ∈ Finset.Ico s t, c j) →
        0 < Ωr →
        Y1 ≤ Ωr →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + min (Y0 / Ωr) ((b' + Y0) / Ω) ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun j => if j = 0 then 2 else 0) (fun j => if j < 2 then 1 else 0) (fun j => if j = 1 then 1 else 0)
    2 0 0 1 0 0
    (by norm_num) (fun j => by split_ifs <;> first | contradiction | omega | norm_num) (fun j => by split_ifs <;> norm_num)
    (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)
    (fun s t _ => by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num)
    (fun s t hst hs hpos => by
      rcases Nat.eq_or_lt_of_le hst with rfl | hlt
      · simp
      · have h1 := hpos (s + 1) (by omega) (by omega)
        have hs0 : s = 0 := by split_ifs at h1 <;> first | omega | (norm_num at h1 <;> done)
        subst hs0
        have ht : t = 1 := by
          by_contra hne
          have h2 := hpos 2 (by omega) (by omega)
          norm_num at h2
        subst ht
        rw [show Finset.Ico 0 1 = {0} by decide, Finset.sum_singleton]
        norm_num)
    (by norm_num) (by norm_num) 0 1 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num at this

/-- `urgent_wait_two_le` needs `hY1`: two admitted and one completed every round, `Ωr = Ω = 1`, `Y0 = 0`,
`Y1 = 2`, `T = b' = 0`: at `u = 1`, `t = 2`, `4 ≤ 2` fails. -/
theorem urgent_needs_hY1 :
    ¬ ∀ (a c Q : ℕ → ℝ) (Y0 Y1 Ω Ωr T b' : ℝ),
        Q 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) →
        (∀ j, 0 ≤ Q j) →
        (∀ j, 0 ≤ a j) →
        (∀ j, 0 ≤ c j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
          max (Ωr * max 0 (((t : ℝ) - s) - T)) (Ω * max 0 (((t : ℝ) - s) - T) - b')
            ≤ ∑ j ∈ Finset.Ico s t, c j) →
        0 < Ωr →
        Ωr ≤ Ω →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + min (Y0 / Ωr) ((b' + Y0) / Ω) ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have := h (fun _ => 2) (fun _ => 1) (fun j => (j : ℝ)) 0 2 1 1 0 0
    (by simp) (fun j => by push_cast; ring) (fun j => Nat.cast_nonneg j) (fun _ => by norm_num)
    (fun _ => by norm_num)
    (fun s t hst => by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hst]
      linarith)
    (fun s t _ hs _ => by
      have : s = 0 := by exact_mod_cast hs
      subst this
      simp [max_eq_right (Nat.cast_nonneg (α := ℝ) t)])
    (by norm_num) (by norm_num) 1 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at this

/-- `strict_gives_class_service` needs `hQL`: with `QL ≡ −10` no stretch is busy in the strict sense, so the strict
premise holds with nothing served; the class premise asks `1` at `s = 0`, `t = 1`. -/
theorem strict_needs_hQL :
    ¬ ∀ (cH cM cL QH QM QL : ℕ → ℝ) (Ω T : ℝ),
        (∀ s t, s ≤ t → (∀ j, s < j → j ≤ t → 0 < QH j + QM j + QL j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j)) →
        ∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j) := by
  intro h
  have := h (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun j => if j = 0 then 0 else 1) (fun _ => -10) 1 0
    (fun s t hst hpos => by
      rcases Nat.eq_or_lt_of_le hst with rfl | hlt
      · simp
      · have h1 := hpos (s + 1) (by omega) (by omega)
        split_ifs at h1 <;> norm_num at h1)
    0 1 (by norm_num) (by norm_num) (fun j h1 h2 => by
      have : j = 1 := by omega
      subst this
      norm_num)
  norm_num at this

end Veil.SpilloverControls

end

/-! ## Proposition 14.4: the exchange rule, priced reviews and the box of inputs -/

section

open scoped BigOperators

namespace Veil.SpilloverControls

open Veil.Spillover

/-- `priced_allocation_le` needs `hlam`: one class, `w = 1`, `K = 1`, `k = 1`, `λ = −1`, steps `(−1/2, −1, −1, …)`, `k' = 0`: `0 ≤ −1/2` fails. -/
theorem priced_le_needs_hlam :
    ¬ ∀ (δ : Fin 1 → ℕ → ℝ) (w k : Fin 1 → ℕ) (K : ℕ) (lam : ℝ),
        (∀ j i, i < k j → lam * (w j : ℝ) ≤ δ j i) →
        (∀ j i, k j ≤ i → δ j i ≤ lam * (w j : ℝ)) →
        ∀ k' : Fin 1 → ℕ, ∑ j, w j * k' j ≤ K →
          layerSaving δ k' ≤ layerSaving δ k + lam * ((K : ℝ) - ∑ j, (w j : ℝ) * (k j : ℝ)) := by
  intro h
  have := h (fun _ i => if i = 0 then -1 / 2 else -1) (fun _ => 1) (fun _ => 1) 1 (-1)
    (fun j i hi => by
      have : i = 0 := Nat.lt_one_iff.mp hi
      subst this
      norm_num)
    (fun j i hi => by
      have : i ≠ 0 := Nat.one_le_iff_ne_zero.mp hi
      simp [this])
    (fun _ => 0) (by simp)
  norm_num [layerSaving, Finset.sum_range_one] at this

/-- `priced_allocation_le` needs `hused`: one class, `w = 1`, `K = 1`, `k = 1`, `λ = 0`, steps `(−5, 0, 0, …)`, `k' = 0`: `0 ≤ −5` fails. -/
theorem priced_le_needs_hused :
    ¬ ∀ (δ : Fin 1 → ℕ → ℝ) (w k : Fin 1 → ℕ) (K : ℕ) (lam : ℝ),
        0 ≤ lam →
        (∀ j i, k j ≤ i → δ j i ≤ lam * (w j : ℝ)) →
        ∀ k' : Fin 1 → ℕ, ∑ j, w j * k' j ≤ K →
          layerSaving δ k' ≤ layerSaving δ k + lam * ((K : ℝ) - ∑ j, (w j : ℝ) * (k j : ℝ)) := by
  intro h
  have := h (fun _ i => if i = 0 then -5 else 0) (fun _ => 1) (fun _ => 1) 1 0 (le_refl 0)
    (fun j i hi => by
      have : i ≠ 0 := Nat.one_le_iff_ne_zero.mp hi
      simp [this])
    (fun _ => 0) (by simp)
  norm_num [layerSaving, Finset.sum_range_one] at this

/-- `priced_allocation_le` needs `hleft`: one class, `w = 0`, `K = 0`, `k = 0`, `λ = 0`, steps `(5, 0, 0, …)`, `k' = 1`: `5 ≤ 0` fails. -/
theorem priced_le_needs_hleft :
    ¬ ∀ (δ : Fin 1 → ℕ → ℝ) (w k : Fin 1 → ℕ) (K : ℕ) (lam : ℝ),
        0 ≤ lam →
        (∀ j i, i < k j → lam * (w j : ℝ) ≤ δ j i) →
        ∀ k' : Fin 1 → ℕ, ∑ j, w j * k' j ≤ K →
          layerSaving δ k' ≤ layerSaving δ k + lam * ((K : ℝ) - ∑ j, (w j : ℝ) * (k j : ℝ)) := by
  intro h
  have := h (fun _ i => if i = 0 then 5 else 0) (fun _ => 0) (fun _ => 0) 0 0 (le_refl 0)
    (fun j i hi => absurd hi (Nat.not_lt_zero i))
    (fun _ => 1) (by simp)
  norm_num [layerSaving, Finset.sum_range_one] at this

/-- `priced_allocation_least` needs `hlam`: the instance of `priced_le_needs_hlam` (there the cost of `k` is `K`). -/
theorem priced_least_needs_hlam :
    ¬ ∀ (δ : Fin 1 → ℕ → ℝ) (w k : Fin 1 → ℕ) (K : ℕ) (lam : ℝ),
        ∑ j, w j * k j = K →
        (∀ j i, i < k j → lam * (w j : ℝ) ≤ δ j i) →
        (∀ j i, k j ≤ i → δ j i ≤ lam * (w j : ℝ)) →
        ∀ k' : Fin 1 → ℕ, ∑ j, w j * k' j ≤ K → layerSaving δ k' ≤ layerSaving δ k := by
  intro h
  have := h (fun _ i => if i = 0 then -1 / 2 else -1) (fun _ => 1) (fun _ => 1) 1 (-1) (by simp)
    (fun j i hi => by
      have : i = 0 := Nat.lt_one_iff.mp hi
      subst this
      norm_num)
    (fun j i hi => by
      have : i ≠ 0 := Nat.one_le_iff_ne_zero.mp hi
      simp [this])
    (fun _ => 0) (by simp)
  norm_num [layerSaving, Finset.sum_range_one] at this

/-- `priced_allocation_least` needs `hused`: the instance of `priced_le_needs_hused` (there the cost of `k` is `K`). -/
theorem priced_least_needs_hused :
    ¬ ∀ (δ : Fin 1 → ℕ → ℝ) (w k : Fin 1 → ℕ) (K : ℕ) (lam : ℝ),
        0 ≤ lam →
        ∑ j, w j * k j = K →
        (∀ j i, k j ≤ i → δ j i ≤ lam * (w j : ℝ)) →
        ∀ k' : Fin 1 → ℕ, ∑ j, w j * k' j ≤ K → layerSaving δ k' ≤ layerSaving δ k := by
  intro h
  have := h (fun _ i => if i = 0 then -5 else 0) (fun _ => 1) (fun _ => 1) 1 0 (le_refl 0) (by simp)
    (fun j i hi => by
      have : i ≠ 0 := Nat.one_le_iff_ne_zero.mp hi
      simp [this])
    (fun _ => 0) (by simp)
  norm_num [layerSaving, Finset.sum_range_one] at this

/-- `priced_allocation_least` needs `hleft`: the instance of `priced_le_needs_hleft` (there the cost of `k` is `K`). -/
theorem priced_least_needs_hleft :
    ¬ ∀ (δ : Fin 1 → ℕ → ℝ) (w k : Fin 1 → ℕ) (K : ℕ) (lam : ℝ),
        0 ≤ lam →
        ∑ j, w j * k j = K →
        (∀ j i, i < k j → lam * (w j : ℝ) ≤ δ j i) →
        ∀ k' : Fin 1 → ℕ, ∑ j, w j * k' j ≤ K → layerSaving δ k' ≤ layerSaving δ k := by
  intro h
  have := h (fun _ i => if i = 0 then 5 else 0) (fun _ => 0) (fun _ => 0) 0 0 (le_refl 0) (by simp)
    (fun j i hi => absurd hi (Nat.not_lt_zero i))
    (fun _ => 1) (by simp)
  norm_num [layerSaving, Finset.sum_range_one] at this

/-- `priced_allocation_least` needs `hK` (no idle seat-time): one class, `w = 1`, `K = 1`, `k = 0`, `λ = 1`,
steps `1`, `k' = 1`: `1 ≤ 0` fails. -/
theorem priced_least_needs_hK :
    ¬ ∀ (δ : Fin 1 → ℕ → ℝ) (w k : Fin 1 → ℕ) (K : ℕ) (lam : ℝ),
        0 ≤ lam →
        (∀ j i, i < k j → lam * (w j : ℝ) ≤ δ j i) →
        (∀ j i, k j ≤ i → δ j i ≤ lam * (w j : ℝ)) →
        ∀ k' : Fin 1 → ℕ, ∑ j, w j * k' j ≤ K → layerSaving δ k' ≤ layerSaving δ k := by
  intro h
  have := h (fun _ _ => 1) (fun _ => 1) (fun _ => 0) 1 1 zero_le_one
    (fun j i hi => absurd hi (Nat.not_lt_zero i))
    (fun j i _ => by norm_num)
    (fun _ => 1) (by simp)
  norm_num [layerSaving, Finset.sum_range_one] at this

/-- `box_dominance_common_point` needs `hb`: `va = (1, 2)`, `vb = (2, 3)`, `x₀ = 1` (it gives `va` its largest value,
not `vb` its least): every point gains, and `max va = min vb = 2`. -/
theorem box_needs_hb :
    ¬ ∀ (va vb : Fin 2 → ℝ) (x₀ : Fin 2), (∀ x, va x ≤ va x₀) →
        ((∀ x, va x < vb x) ↔
          Finset.univ.sup' Finset.univ_nonempty va < Finset.univ.inf' Finset.univ_nonempty vb) := by
  intro h
  have := (h ![1, 2] ![2, 3] 1 (fun x => by fin_cases x <;> norm_num)).mp (fun x => by fin_cases x <;> norm_num)
  rw [sup'_fin_two, inf'_fin_two] at this
  norm_num at this

/-- `box_dominance_common_point` needs `ha`: the same savings, `x₀ = 0` (it gives `vb` its least value, not `va` its
largest). -/
theorem box_needs_ha :
    ¬ ∀ (va vb : Fin 2 → ℝ) (x₀ : Fin 2), (∀ x, vb x₀ ≤ vb x) →
        ((∀ x, va x < vb x) ↔
          Finset.univ.sup' Finset.univ_nonempty va < Finset.univ.inf' Finset.univ_nonempty vb) := by
  intro h
  have := (h ![1, 2] ![2, 3] 0 (fun x => by fin_cases x <;> norm_num)).mp (fun x => by fin_cases x <;> norm_num)
  rw [sup'_fin_two, inf'_fin_two] at this
  norm_num at this

/-- `ratio_nine_pointwise` needs `hρ0`: `ρ = 1/10`, `s = 0`. -/
theorem ratio_nine_needs_hρ0 :
    ¬ ∀ ρ s : ℝ, ρ ≤ 154 / 1000 → 0 ≤ s → s ≤ 1 / 100 →
        (1 - s) * ρ * (1 - ρ) < 9 * ((1 - s) * ρ ^ 2 * (1 - ρ)) := by
  intro h
  have := h (1 / 10) 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- `ratio_nine_pointwise` needs `hρ1`: `ρ = 1`, `s = 0`. -/
theorem ratio_nine_needs_hρ1 :
    ¬ ∀ ρ s : ℝ, 12 / 100 ≤ ρ → 0 ≤ s → s ≤ 1 / 100 →
        (1 - s) * ρ * (1 - ρ) < 9 * ((1 - s) * ρ ^ 2 * (1 - ρ)) := by
  intro h
  have := h 1 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- `ratio_nine_pointwise` needs `hs1`: `ρ = 12/100`, `s = 1`. -/
theorem ratio_nine_needs_hs1 :
    ¬ ∀ ρ s : ℝ, 12 / 100 ≤ ρ → ρ ≤ 154 / 1000 → 0 ≤ s →
        (1 - s) * ρ * (1 - ρ) < 9 * ((1 - s) * ρ ^ 2 * (1 - ρ)) := by
  intro h
  have := h (12 / 100) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- `displaced_end_le` needs `hρ1`: `ρ = 1/2`, `s = 0`. -/
theorem displaced_needs_hρ1 :
    ¬ ∀ ρ s : ℝ, 12 / 100 ≤ ρ → 0 ≤ s → s ≤ 1 / 100 →
        (1 - s) * ρ * (1 - ρ) ≤ (1 - 0) * (154 / 1000) * (1 - 154 / 1000) := by
  intro h
  have := h (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- `displaced_end_le` needs `hs0`: `ρ = 154/1000`, `s = −1`. -/
theorem displaced_needs_hs0 :
    ¬ ∀ ρ s : ℝ, 12 / 100 ≤ ρ → ρ ≤ 154 / 1000 → s ≤ 1 / 100 →
        (1 - s) * ρ * (1 - ρ) ≤ (1 - 0) * (154 / 1000) * (1 - 154 / 1000) := by
  intro h
  have := h (154 / 1000) (-1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- `new_end_ge` needs `hρ0`: `ρ = 1/10`, `s = 0`. -/
theorem new_end_needs_hρ0 :
    ¬ ∀ ρ s : ℝ, ρ ≤ 154 / 1000 → 0 ≤ s → s ≤ 1 / 100 →
        (1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100) ≤ (1 - s) * ρ ^ 2 * (1 - ρ) := by
  intro h
  have := h (1 / 10) 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- `new_end_ge` needs `hρ1`: `ρ = 1`, `s = 0`. -/
theorem new_end_needs_hρ1 :
    ¬ ∀ ρ s : ℝ, 12 / 100 ≤ ρ → 0 ≤ s → s ≤ 1 / 100 →
        (1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100) ≤ (1 - s) * ρ ^ 2 * (1 - ρ) := by
  intro h
  have := h 1 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- `new_end_ge` needs `hs1`: `ρ = 12/100`, `s = 1`. -/
theorem new_end_needs_hs1 :
    ¬ ∀ ρ s : ℝ, 12 / 100 ≤ ρ → ρ ≤ 154 / 1000 → 0 ≤ s →
        (1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100) ≤ (1 - s) * ρ ^ 2 * (1 - ρ) := by
  intro h
  have := h (12 / 100) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

end Veil.SpilloverControls

end
