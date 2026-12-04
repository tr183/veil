/-
veil: negative controls for `Veil.ThreeLines`. PROOFS, 4 December 2026.
The statements are those of statements/ThreeLinesControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.ThreeLines

open scoped BigOperators
open Filter Topology MeasureTheory Finset

namespace Veil.ThreeLinesControls

open Veil.ThreeLines

/-! ### Proposition 10.12 -/

/-- **Control for `units_times_chance`: `hHE` is needed.** A point mass on `true`, `E j = ∅` and `H j = univ`: the
union has chance `1`, the bound is `ρ · 0`. -/
theorem units_needs_hHE :
    ¬ ∀ (E H : ℕ → Set Bool) (ρ : ENNReal),
      Measure.dirac true (⋃ j, H j) ≤ ρ * ∑' j, Measure.dirac true (E j) := by
  intro h
  have h1 := h (fun _ => ∅) (fun _ => Set.univ) 1
  simp at h1

/-! ### Proposition 10.13 -/

/-- **Control for `leak_floor`: `hγ` is needed.** `γ = −1`, `s = 10`, `λ = 1`, `D = 1`, `e = 1/4`: the floor is
`−1/2`, the larger route `−3/4`. -/
theorem leak_floor_needs_hγ :
    ¬ ∀ (γ s lam D e : ℝ), 0 ≤ s → 0 ≤ lam → 0 ≤ e → e ≤ D →
      γ * min s lam * D / 2 ≤ max (γ * s * e) (γ * lam * (D - e)) := by
  intro h
  have h1 := h (-1) 10 1 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [min_def, max_def] at h1

/-- **Control for `leak_floor`: `he0` and `heD` are not both redundant.** `γ = s = 1`, `λ = 100`, `D = −2`,
`e = −3/2`: the floor is `−1`, the larger route `−3/2`. -/
theorem leak_floor_needs_he0_or_heD :
    ¬ ∀ (γ s lam D e : ℝ), 0 ≤ γ → 0 ≤ s → 0 ≤ lam →
      γ * min s lam * D / 2 ≤ max (γ * s * e) (γ * lam * (D - e)) := by
  intro h
  have h1 := h 1 1 100 (-2) (-3 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [min_def, max_def] at h1

/-- **Control for `leak_floor`: the factor `1/2` is needed.** `γ = s = λ = D = 1`, `e = 1/2`: the larger route is
`1/2`, below `γ min(s, λ) D = 1`. -/
theorem leak_floor_half_needed :
    ¬ ∀ (γ s lam D e : ℝ), 0 ≤ γ → 0 ≤ s → 0 ≤ lam → 0 ≤ e → e ≤ D →
      γ * min s lam * D ≤ max (γ * s * e) (γ * lam * (D - e)) := by
  intro h
  have h1 := h 1 1 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [min_def, max_def] at h1

/-- **Control for `leak_floor_additive`: `hγ` is needed.** `γ = −1`, `s = 10`, `λ = 1`, `D = 1`, `e = 1/4`:
`−1 > −13/4`. -/
theorem leak_floor_additive_needs_hγ :
    ¬ ∀ (γ s lam D e : ℝ), 0 ≤ s → 0 ≤ lam → 0 ≤ e → e ≤ D →
      γ * min s lam * D ≤ γ * s * e + γ * lam * (D - e) := by
  intro h
  have h1 := h (-1) 10 1 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [min_def] at h1

/-- **Control for `leak_floor_additive`: `he0` is needed.** `γ = 1`, `s = 2`, `λ = 1`, `D = 1`, `e = −1`: `1 > 0`. -/
theorem leak_floor_additive_needs_he0 :
    ¬ ∀ (γ s lam D e : ℝ), 0 ≤ γ → 0 ≤ s → 0 ≤ lam → e ≤ D →
      γ * min s lam * D ≤ γ * s * e + γ * lam * (D - e) := by
  intro h
  have h1 := h 1 2 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [min_def] at h1

/-- **Control for `leak_floor_additive`: `heD` is needed.** `γ = s = 1`, `λ = 2`, `D = 0`, `e = 1`: `0 > −1`. -/
theorem leak_floor_additive_needs_heD :
    ¬ ∀ (γ s lam D e : ℝ), 0 ≤ γ → 0 ≤ s → 0 ≤ lam → 0 ≤ e →
      γ * min s lam * D ≤ γ * s * e + γ * lam * (D - e) := by
  intro h
  have h1 := h 1 1 2 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [min_def] at h1

/-- **Control for `const_leak_not_summable`: `hl` is needed.** A leak of `0` is summable. -/
theorem const_leak_needs_hl : ¬ ∀ lam : ℝ, ¬ Summable (fun _ : ℕ => lam) := by
  intro h
  exact h 0 summable_zero

/-! ### Proposition 10.14 -/

/-- **Control for `survival_varying_floor`: `hq1` is needed.** `q = 2`, `S t = −5 (−1)^t`: `S 1 = 5 > 1 − 2`. -/
theorem survival_needs_hq1 :
    ¬ ∀ (S q : ℕ → ℝ), (∀ t, 0 ≤ q t) → S 0 ≤ 1 → (∀ t, S (t + 1) ≤ (1 - q t) * S t) →
      ∀ T : ℕ, S T ≤ ∏ t ∈ range T, (1 - q t) := by
  intro h
  have h1 := h (fun t => -5 * (-1) ^ t) (fun _ => 2) (fun _ => by norm_num) (by norm_num)
    (fun t => le_of_eq (by ring)) 1
  norm_num at h1

/-- **Control for `survival_varying_floor`: `hS0` is needed.** `S = 2`, `q = 0`, `T = 0`. -/
theorem survival_needs_hS0 :
    ¬ ∀ (S q : ℕ → ℝ), (∀ t, 0 ≤ q t) → (∀ t, q t ≤ 1) → (∀ t, S (t + 1) ≤ (1 - q t) * S t) →
      ∀ T : ℕ, S T ≤ ∏ t ∈ range T, (1 - q t) := by
  intro h
  have h1 := h (fun _ => 2) (fun _ => 0) (fun _ => le_refl _) (fun _ => by norm_num) (fun _ => by norm_num) 0
  norm_num at h1

/-- **Control for `survival_varying_floor`: `hstep` is needed.** `S = 1`, `q = 1`, `T = 1`. -/
theorem survival_needs_hstep :
    ¬ ∀ (S q : ℕ → ℝ), (∀ t, 0 ≤ q t) → (∀ t, q t ≤ 1) → S 0 ≤ 1 →
      ∀ T : ℕ, S T ≤ ∏ t ∈ range T, (1 - q t) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => by norm_num) (fun _ => le_refl _) (le_refl _) 1
  norm_num at h1

/-- **Control for `prod_one_sub_le_of_floor`: `hqh` is needed.** `h = 0`, `q = 1/2`, `T = 1`. -/
theorem prod_floor_needs_hqh :
    ¬ ∀ (q h : ℕ → ℝ), (∀ t, 0 ≤ q t) → (∀ t, h t ≤ 1) →
      ∀ T : ℕ, ∏ t ∈ range T, (1 - h t) ≤ ∏ t ∈ range T, (1 - q t) := by
  intro h
  have h1 := h (fun _ => 1 / 2) (fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num) 1
  norm_num at h1

/-- **Control for `prod_one_sub_le_of_floor`: `hh1` is needed.** `h = 3`, `q = 0`, `T = 2`: `4 > 1`. -/
theorem prod_floor_needs_hh1 :
    ¬ ∀ (q h : ℕ → ℝ), (∀ t, 0 ≤ q t) → (∀ t, q t ≤ h t) →
      ∀ T : ℕ, ∏ t ∈ range T, (1 - h t) ≤ ∏ t ∈ range T, (1 - q t) := by
  intro h
  have h1 := h (fun _ => 0) (fun _ => 3) (fun _ => le_refl _) (fun _ => by norm_num) 2
  norm_num [Finset.prod_range_succ] at h1

/-- **Control for `first_attempt_certain`: `h0` is needed.** `β = −1`, `γ = s = ℓ = 1`, `S = 1`. -/
theorem first_attempt_needs_h0 :
    ¬ ∀ (β γ s ℓ S : ℕ → ℝ), (∀ t, β t * γ t * s t * ℓ t ≤ 1) →
      ¬ Summable (fun t => β t * γ t * s t * ℓ t) → S 0 ≤ 1 → (∀ t, 0 ≤ S t) →
      (∀ t, S (t + 1) ≤ (1 - β t * γ t * s t * ℓ t) * S t) → Tendsto S atTop (𝓝 0) := by
  intro h
  have hd : ¬ Summable (fun _ : ℕ => (-1 : ℝ) * 1 * 1 * 1) := by
    rw [summable_const_iff]
    norm_num
  have h1 := h (fun _ => -1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => by norm_num) hd
    (le_refl _) (fun _ => by norm_num) (fun _ => by norm_num)
  rw [tendsto_const_nhds_iff] at h1
  norm_num at h1

/-- **Control for `first_attempt_certain`: `hdiv` is needed.** `β = 0`, `γ = s = ℓ = 1`, `S = 1`. -/
theorem first_attempt_needs_hdiv :
    ¬ ∀ (β γ s ℓ S : ℕ → ℝ), (∀ t, 0 ≤ β t * γ t * s t * ℓ t) → (∀ t, β t * γ t * s t * ℓ t ≤ 1) →
      S 0 ≤ 1 → (∀ t, 0 ≤ S t) →
      (∀ t, S (t + 1) ≤ (1 - β t * γ t * s t * ℓ t) * S t) → Tendsto S atTop (𝓝 0) := by
  intro h
  have h1 := h (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => by norm_num)
    (fun _ => by norm_num) (le_refl _) (fun _ => by norm_num) (fun _ => by norm_num)
  rw [tendsto_const_nhds_iff] at h1
  norm_num at h1

/-- **Control for `first_attempt_certain`: `hS` is needed.** `β = γ = s = ℓ = 1`, `S t = −t`. -/
theorem first_attempt_needs_hS :
    ¬ ∀ (β γ s ℓ S : ℕ → ℝ), (∀ t, 0 ≤ β t * γ t * s t * ℓ t) → (∀ t, β t * γ t * s t * ℓ t ≤ 1) →
      ¬ Summable (fun t => β t * γ t * s t * ℓ t) → S 0 ≤ 1 →
      (∀ t, S (t + 1) ≤ (1 - β t * γ t * s t * ℓ t) * S t) → Tendsto S atTop (𝓝 0) := by
  intro h
  have hd : ¬ Summable (fun _ : ℕ => (1 : ℝ) * 1 * 1 * 1) := by
    rw [summable_const_iff]
    norm_num
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun t => -(t : ℝ)) (fun _ => by norm_num)
    (fun _ => by norm_num) hd (by norm_num) (fun t => by push_cast; nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hbot : Tendsto (fun t : ℕ => -(t : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atBot hbot 0 h1

/-- **Control for `first_attempt_certain`: `hstep` is needed.** `β = γ = s = ℓ = 1`, `S = 1`. -/
theorem first_attempt_needs_hstep :
    ¬ ∀ (β γ s ℓ S : ℕ → ℝ), (∀ t, 0 ≤ β t * γ t * s t * ℓ t) → (∀ t, β t * γ t * s t * ℓ t ≤ 1) →
      ¬ Summable (fun t => β t * γ t * s t * ℓ t) → S 0 ≤ 1 → (∀ t, 0 ≤ S t) →
      Tendsto S atTop (𝓝 0) := by
  intro h
  have hd : ¬ Summable (fun _ : ℕ => (1 : ℝ) * 1 * 1 * 1) := by
    rw [summable_const_iff]
    norm_num
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => by norm_num)
    (fun _ => by norm_num) hd (le_refl _) (fun _ => by norm_num)
  rw [tendsto_const_nhds_iff] at h1
  norm_num at h1

/-! ### Line 2 and Proposition 10.15 -/

/-- **Control for `units_needed_iff`: `hc` is needed.** `c = 0`, `z = 1`, `R = m = 0`: `1 ≤ 0` is false while
`0 / 0 = 0 ≤ 0`. -/
theorem units_needed_needs_hc : ¬ ∀ z R c m : ℕ, (z ≤ m * c + R ↔ (z - R + c - 1) / c ≤ m) := by
  intro h
  exact absurd (h 1 0 0 0) (by decide)

/-- **Control for `patient_capture_markov`: `hX` is needed.** A point mass on `true`, `X = −1`, `k = 1`. -/
theorem markov_needs_hX :
    ¬ ∀ (X : Bool → ℝ) (k : ℝ), Integrable X (Measure.dirac true) → 0 < k →
      (Measure.dirac true).real {ω | k ≤ X ω} ≤ (∫ ω, X ω ∂(Measure.dirac true)) / k := by
  intro h
  have h1 := h (fun _ => -1) 1 (integrable_const _) one_pos
  norm_num [integral_const] at h1

/-- **Control for `patient_capture_markov`: `hk` is needed.** A point mass on `true`, `X = 0`, `k = 0`: the chance is
`1`, the bound `0 / 0 = 0`. -/
theorem markov_needs_hk :
    ¬ ∀ (X : Bool → ℝ) (k : ℝ), 0 ≤ᵐ[Measure.dirac true] X → Integrable X (Measure.dirac true) →
      (Measure.dirac true).real {ω | k ≤ X ω} ≤ (∫ ω, X ω ∂(Measure.dirac true)) / k := by
  intro h
  have h1 := h (fun _ => 0) 0 (ae_of_all _ fun _ => le_refl _) (integrable_const _)
  norm_num at h1

/-- **Control for `patient_capture_markov`: `hint` is needed.** The uniform law on `(0, 1]` is a probability, and
`X x = 1/x` is nonnegative there and not integrable, so its integral is `0` by convention, while `X ≥ 1` has
chance `1`. -/
theorem markov_needs_hint :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
    ¬ ∀ (X : ℝ → ℝ) (k : ℝ), 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] X → 0 < k →
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).real {ω | k ≤ X ω} ≤
        (∫ ω, X ω ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) / k := by
  refine ⟨⟨by simp [Real.volume_Ioc]⟩, ?_⟩
  intro h
  have hX : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] (fun x : ℝ => x⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact inv_nonneg.mpr hx.1.le
  have h1 := h (fun x => x⁻¹) 1 hX one_pos
  have hni : ¬ Integrable (fun x : ℝ => x⁻¹) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro hi
    have h2 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
    rw [intervalIntegrable_inv_iff] at h2
    simp at h2
  rw [integral_undef hni] at h1
  have hset : {ω : ℝ | 1 ≤ ω⁻¹} ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
    ext x
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨(one_le_inv₀ hx.1).mpr hx.2, hx⟩
  have hreal : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real {ω | 1 ≤ ω⁻¹} = 1 := by
    rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioc, hset, Real.volume_Ioc]
    norm_num
  rw [hreal] at h1
  norm_num at h1

/-- **Control for `entries_after_every_round`: `h0` is needed.** `β = −1`: the product from `0` is `2^T`. -/
theorem entries_needs_h0 :
    ¬ ∀ (β : ℕ → ℝ), (∀ t, β t ≤ 1) → ¬ Summable β →
      ∀ t₀ : ℕ, Tendsto (fun T => ∏ t ∈ Ico t₀ T, (1 - β t)) atTop (𝓝 0) := by
  intro h
  have hd : ¬ Summable (fun _ : ℕ => (-1 : ℝ)) := by
    rw [summable_const_iff]
    norm_num
  have h1 := h (fun _ => -1) (fun _ => by norm_num) hd 0
  have key : ∀ T : ℕ, (1 : ℝ) ≤ ∏ t ∈ Ico 0 T, (1 - (fun _ : ℕ => (-1 : ℝ)) t) := by
    intro T
    rw [Finset.prod_const]
    exact one_le_pow₀ (by norm_num)
  have h2 := ge_of_tendsto h1 (Filter.Eventually.of_forall key)
  norm_num at h2

/-- **Control for `entries_after_every_round`: `h1` is needed.** `β = 2`: the product from `0` is `(−1)^T`. -/
theorem entries_needs_h1 :
    ¬ ∀ (β : ℕ → ℝ), (∀ t, 0 ≤ β t) → ¬ Summable β →
      ∀ t₀ : ℕ, Tendsto (fun T => ∏ t ∈ Ico t₀ T, (1 - β t)) atTop (𝓝 0) := by
  intro h
  have hd : ¬ Summable (fun _ : ℕ => (2 : ℝ)) := by
    rw [summable_const_iff]
    norm_num
  have h1 := h (fun _ => 2) (fun _ => by norm_num) hd 0
  have h2 := h1.abs
  have key : ∀ T : ℕ, |∏ t ∈ Ico 0 T, (1 - (fun _ : ℕ => (2 : ℝ)) t)| = 1 := by
    intro T
    rw [Finset.prod_const, abs_pow]
    norm_num
  simp only [key, abs_zero] at h2
  rw [tendsto_const_nhds_iff] at h2
  norm_num at h2

/-- **Control for `entries_after_every_round`: `hdiv` is needed.** `β = 0`: the product is `1`. -/
theorem entries_needs_hdiv :
    ¬ ∀ (β : ℕ → ℝ), (∀ t, 0 ≤ β t) → (∀ t, β t ≤ 1) →
      ∀ t₀ : ℕ, Tendsto (fun T => ∏ t ∈ Ico t₀ T, (1 - β t)) atTop (𝓝 0) := by
  intro h
  have h1 := h (fun _ => 0) (fun _ => le_refl _) (fun _ => by norm_num) 0
  simp only [sub_zero, Finset.prod_const_one] at h1
  rw [tendsto_const_nhds_iff] at h1
  norm_num at h1

/-- **Control for `poisson_tail_partial_le`: `hμ` is needed.** `μ = −1`, `j = 1`, `n = 0`: `0 > −1`. -/
theorem tail_needs_hμ :
    ¬ ∀ (μ : ℝ) (j n : ℕ),
      ∑ i ∈ range n, Real.exp (-μ) * μ ^ (j + i) / (Nat.factorial (j + i)) ≤ μ ^ j / (Nat.factorial j) := by
  intro h
  have h1 := h (-1) 1 0
  norm_num at h1

/-- **Control for `poisson_shift_partial`: `hb` is needed.** `b = −1`, `g = 1` at `3` and `0` elsewhere, `n = 3`:
`−e/6 > −e/2`. -/
theorem shift_needs_hb :
    ¬ ∀ (b : ℝ) (g : ℕ → ℝ), (∀ k, 0 ≤ g k) → ∀ n : ℕ,
      ∑ k ∈ range n, Real.exp (-b) * b ^ (k + 1) / (Nat.factorial (k + 1)) * g (k + 1)
        ≤ b * ∑ k ∈ range n, Real.exp (-b) * b ^ k / (Nat.factorial k) * g (k + 1) := by
  intro h
  have h1 := h (-1) (fun k => if k = 3 then 1 else 0) (fun k => by split_ifs <;> norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  linarith [Real.exp_pos 1]

/-- **Control for `poisson_shift_partial`: `hg` is needed.** `b = 1`, `g = −1` at `2` and `0` elsewhere, `n = 2`:
`−1/(2e) > −1/e`. -/
theorem shift_needs_hg :
    ¬ ∀ (b : ℝ) (g : ℕ → ℝ), 0 ≤ b → ∀ n : ℕ,
      ∑ k ∈ range n, Real.exp (-b) * b ^ (k + 1) / (Nat.factorial (k + 1)) * g (k + 1)
        ≤ b * ∑ k ∈ range n, Real.exp (-b) * b ^ k / (Nat.factorial k) * g (k + 1) := by
  intro h
  have h1 := h 1 (fun k => if k = 2 then -1 else 0) zero_le_one 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  linarith [Real.exp_pos (-1)]

/-- (helper) The mean present after the first round is the first round's entries. -/
theorem meanPresent_one (τ : ℝ) (b : ℕ → ℝ) : meanPresent τ b 1 = b 0 := by
  show (1 - τ) * meanPresent τ b 0 + b 0 = b 0
  rw [show meanPresent τ b 0 = 0 from rfl]
  ring

/-- **Control for `threshold_closed_form`: `hτ0` is needed.** `τ = 0`, `b = 1`, `m = 2`, `T = 1`: `1 > 1/0 = 0`. -/
theorem closed_needs_hτ0 :
    ¬ ∀ (τ : ℝ) (b : ℕ → ℝ) (m T : ℕ), τ ≤ 1 → (∀ t, 0 ≤ b t) → 1 ≤ m →
      ∑ t ∈ range T, b t * meanPresent τ b (t + 1) ^ (m - 1) ≤ (∑ t ∈ range T, b t ^ m) / τ ^ (m - 1) := by
  intro h
  have h1 := h 0 (fun _ => 1) 2 1 (by norm_num) (fun _ => by norm_num) (by norm_num)
  norm_num [meanPresent_one] at h1

/-- **Control for `threshold_closed_form`: `hτ1` is needed.** `τ = 2`, `b = 1`, `m = 2`, `T = 1`: `1 > 1/2`. -/
theorem closed_needs_hτ1 :
    ¬ ∀ (τ : ℝ) (b : ℕ → ℝ) (m T : ℕ), 0 < τ → (∀ t, 0 ≤ b t) → 1 ≤ m →
      ∑ t ∈ range T, b t * meanPresent τ b (t + 1) ^ (m - 1) ≤ (∑ t ∈ range T, b t ^ m) / τ ^ (m - 1) := by
  intro h
  have h1 := h 2 (fun _ => 1) 2 1 (by norm_num) (fun _ => by norm_num) (by norm_num)
  norm_num [meanPresent_one] at h1

/-- **Control for `threshold_closed_form`: `hb` is needed.** `τ = 1/2`, `b = −1`, `m = 3`, `T = 1`: `−1 > −4`. -/
theorem closed_needs_hb :
    ¬ ∀ (τ : ℝ) (b : ℕ → ℝ) (m T : ℕ), 0 < τ → τ ≤ 1 → 1 ≤ m →
      ∑ t ∈ range T, b t * meanPresent τ b (t + 1) ^ (m - 1) ≤ (∑ t ∈ range T, b t ^ m) / τ ^ (m - 1) := by
  intro h
  have h1 := h (1 / 2) (fun _ => -1) 3 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num [meanPresent_one] at h1

/-- **Control for `threshold_closed_form`: `hm` is needed.** `m = 0`, `τ = 1/2`, `b = 2`, `T = 1`: `2 > 1`. -/
theorem closed_needs_hm :
    ¬ ∀ (τ : ℝ) (b : ℕ → ℝ) (m T : ℕ), 0 < τ → τ ≤ 1 → (∀ t, 0 ≤ b t) →
      ∑ t ∈ range T, b t * meanPresent τ b (t + 1) ^ (m - 1) ≤ (∑ t ∈ range T, b t ^ m) / τ ^ (m - 1) := by
  intro h
  have h1 := h (1 / 2) (fun _ => 2) 0 1 (by norm_num) (by norm_num) (fun _ => by norm_num)
  norm_num [meanPresent_one] at h1

/-- **Control for `pow_floor_not_summable` (as restated): `hb0` is needed.** `b = −1 = b̄`, `m = 0`, `n = 1`: the floor
is `e`, the partial sum `e (1 − 1) = 0`. -/
theorem pow_floor_needs_hb0 :
    ¬ ∀ (b : ℕ → ℝ) (bbar : ℝ), (∀ t, b t ≤ bbar) → ∀ m : ℕ, ¬ Summable (fun t => b t ^ m) →
      (∀ t n, Real.exp (-bbar) * b t ^ m / (Nat.factorial m) ≤
        ∑ i ∈ range (n + 1), Real.exp (-b t) * b t ^ (m + i) / (Nat.factorial (m + i))) ∧
      ¬ Summable (fun t => Real.exp (-bbar) * b t ^ m / (Nat.factorial m)) := by
  intro h
  have hd : ¬ Summable (fun _ : ℕ => (-1 : ℝ) ^ 0) := by
    rw [summable_const_iff]
    norm_num
  have h1 := (h (fun _ => -1) (-1) (fun _ => le_refl _) 0 hd).1 0 1
  norm_num [Finset.sum_range_succ] at h1
  linarith [Real.exp_pos 1]

/-- **Control for `pow_floor_not_summable` (as restated): `hbb` is needed.** `b = 1`, `b̄ = 0`, `m = 0`, `n = 0`:
`1 > e^{−1}`. -/
theorem pow_floor_needs_hbb :
    ¬ ∀ (b : ℕ → ℝ) (bbar : ℝ), (∀ t, 0 ≤ b t) → ∀ m : ℕ, ¬ Summable (fun t => b t ^ m) →
      (∀ t n, Real.exp (-bbar) * b t ^ m / (Nat.factorial m) ≤
        ∑ i ∈ range (n + 1), Real.exp (-b t) * b t ^ (m + i) / (Nat.factorial (m + i))) ∧
      ¬ Summable (fun t => Real.exp (-bbar) * b t ^ m / (Nat.factorial m)) := by
  intro h
  have hd : ¬ Summable (fun _ : ℕ => (1 : ℝ) ^ 0) := by
    rw [summable_const_iff]
    norm_num
  have h1 := (h (fun _ => 1) 0 (fun _ => zero_le_one) 0 hd).1 0 0
  norm_num at h1

/-- **Control for `pow_floor_not_summable`: `hdiv` is needed.** `b = 0 = b̄`, `m = 1`: every floor is `0`. -/
theorem pow_floor_needs_hdiv :
    ¬ ∀ (b : ℕ → ℝ) (bbar : ℝ), (∀ t, 0 ≤ b t) → (∀ t, b t ≤ bbar) → ∀ m : ℕ,
      (∀ t n, Real.exp (-bbar) * b t ^ m / (Nat.factorial m) ≤
        ∑ i ∈ range (n + 1), Real.exp (-b t) * b t ^ (m + i) / (Nat.factorial (m + i))) ∧
      ¬ Summable (fun t => Real.exp (-bbar) * b t ^ m / (Nat.factorial m)) := by
  intro h
  have h1 := (h (fun _ => 0) 0 (fun _ => le_refl _) (fun _ => le_refl _) 1).2
  apply h1
  simp

/-- **Control for `stationary_mean`: `hτ` is needed.** `τ = 0`, `b = 1`: `1 ≠ 1/0 = 0`. -/
theorem stationary_needs_hτ : ¬ ∀ b τ : ℝ, (1 - τ) * (b / τ) + b = b / τ := by
  intro h
  have h1 := h 1 0
  norm_num at h1

/-- **Control for `weeding_costs_honest`: `hmim` is needed.** `ν = 10`, `κ_d = 1`, `α = d_TV = 0`. -/
theorem weeding_needs_hmim : ¬ ∀ α κd dTV ν : ℝ, κd ≤ ν → κd - dTV ≤ α := by
  intro h
  have h1 := h 0 1 0 10 (by norm_num)
  norm_num at h1

/-- **Control for `weeding_costs_honest`: `hk` is needed.** `κ_d = 10`, `ν = α = d_TV = 0`. -/
theorem weeding_needs_hk : ¬ ∀ α κd dTV ν : ℝ, ν ≤ α + dTV → κd - dTV ≤ α := by
  intro h
  have h1 := h 0 10 0 0 (by norm_num)
  norm_num at h1

/-! ### Proposition 10.16 -/

/-- **Control for `inter_three_le_min`: the product is no bound whatever the dependence.** Half a point mass and three
equal (nested) events: all fail together with chance `1/2`, above `(1/2)^3`. -/
theorem inter_three_product_not_bound :
    ¬ ∀ (μ : Measure Bool) (A B C : Set Bool), μ (A ∩ B ∩ C) ≤ μ A * μ B * μ C := by
  intro h
  have h1 := h ((2 : ENNReal)⁻¹ • Measure.dirac true) {true} {true} {true}
  simp only [Set.inter_self, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton true),
    mul_one] at h1
  have hi : (2 : ENNReal)⁻¹ ≠ ⊤ := by simp
  rw [← ENNReal.toReal_le_toReal hi (ENNReal.mul_ne_top (ENNReal.mul_ne_top hi hi) hi)] at h1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h1
  norm_num at h1

/-- **Control for `beta_factor_bounds`: `hsc1` is needed.** `s_c = 2`, `p = 1/2`. -/
theorem beta_needs_hsc1 :
    ¬ ∀ (sc p₁ p₂ p₃ : ℝ), 0 ≤ sc → 0 ≤ p₁ → p₁ ≤ 1 → 0 ≤ p₂ → p₂ ≤ 1 → 0 ≤ p₃ → p₃ ≤ 1 →
      sc ≤ sc + (1 - sc) * (p₁ * p₂ * p₃) ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₁ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₂ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₃ := by
  intro h
  have h1 := h 2 (1 / 2) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `beta_factor_bounds`: `h₁0` is needed.** `p₁ = −1`, `p₂ = p₃ = 1`, `s_c = 0`. -/
theorem beta_needs_h₁0 :
    ¬ ∀ (sc p₁ p₂ p₃ : ℝ), 0 ≤ sc → sc ≤ 1 → p₁ ≤ 1 → 0 ≤ p₂ → p₂ ≤ 1 → 0 ≤ p₃ → p₃ ≤ 1 →
      sc ≤ sc + (1 - sc) * (p₁ * p₂ * p₃) ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₁ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₂ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₃ := by
  intro h
  have h1 := h 0 (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h1

/-- **Control for `beta_factor_bounds`: `h₁1` is needed.** `p₁ = 2`, `p₂ = p₃ = 1`, `s_c = 0`: `2 > p₂`. -/
theorem beta_needs_h₁1 :
    ¬ ∀ (sc p₁ p₂ p₃ : ℝ), 0 ≤ sc → sc ≤ 1 → 0 ≤ p₁ → 0 ≤ p₂ → p₂ ≤ 1 → 0 ≤ p₃ → p₃ ≤ 1 →
      sc ≤ sc + (1 - sc) * (p₁ * p₂ * p₃) ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₁ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₂ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₃ := by
  intro h
  have h1 := h 0 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h1

/-- **Control for `beta_factor_bounds`: `h₂0` is needed.** `p₂ = −1`, `p₁ = p₃ = 1`, `s_c = 0`. -/
theorem beta_needs_h₂0 :
    ¬ ∀ (sc p₁ p₂ p₃ : ℝ), 0 ≤ sc → sc ≤ 1 → 0 ≤ p₁ → p₁ ≤ 1 → p₂ ≤ 1 → 0 ≤ p₃ → p₃ ≤ 1 →
      sc ≤ sc + (1 - sc) * (p₁ * p₂ * p₃) ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₁ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₂ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₃ := by
  intro h
  have h1 := h 0 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h1

/-- **Control for `beta_factor_bounds`: `h₂1` is needed.** `p₂ = 2`, `p₁ = p₃ = 1`, `s_c = 0`: `2 > p₁`. -/
theorem beta_needs_h₂1 :
    ¬ ∀ (sc p₁ p₂ p₃ : ℝ), 0 ≤ sc → sc ≤ 1 → 0 ≤ p₁ → p₁ ≤ 1 → 0 ≤ p₂ → 0 ≤ p₃ → p₃ ≤ 1 →
      sc ≤ sc + (1 - sc) * (p₁ * p₂ * p₃) ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₁ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₂ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₃ := by
  intro h
  have h1 := h 0 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h1

/-- **Control for `beta_factor_bounds`: `h₃0` is needed.** `p₃ = −1`, `p₁ = p₂ = 1`, `s_c = 0`. -/
theorem beta_needs_h₃0 :
    ¬ ∀ (sc p₁ p₂ p₃ : ℝ), 0 ≤ sc → sc ≤ 1 → 0 ≤ p₁ → p₁ ≤ 1 → 0 ≤ p₂ → p₂ ≤ 1 → p₃ ≤ 1 →
      sc ≤ sc + (1 - sc) * (p₁ * p₂ * p₃) ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₁ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₂ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₃ := by
  intro h
  have h1 := h 0 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h1

/-- **Control for `beta_factor_bounds`: `h₃1` is needed.** `p₃ = 2`, `p₁ = p₂ = 1`, `s_c = 0`: `2 > p₁`. -/
theorem beta_needs_h₃1 :
    ¬ ∀ (sc p₁ p₂ p₃ : ℝ), 0 ≤ sc → sc ≤ 1 → 0 ≤ p₁ → p₁ ≤ 1 → 0 ≤ p₂ → p₂ ≤ 1 → 0 ≤ p₃ →
      sc ≤ sc + (1 - sc) * (p₁ * p₂ * p₃) ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₁ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₂ ∧
        sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₃ := by
  intro h
  have h1 := h 0 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h1

/-! ### Costs to the honest -/

/-- **Control for `successors_decaying` (as restated): `hε` is needed.** `ε = 0`, `δ = 1`, `ℓ = i = 1`: `1 < 1/0 = 0` is
false. -/
theorem decaying_needs_hε :
    ¬ ∀ (δ ε : ℝ) (ℓ i : ℕ), 1 ≤ ℓ → 1 ≤ i →
      ε ≤ δ / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * ((i : ℝ) * ((i : ℝ) + 1))) → ((ℓ : ℝ) * (i : ℝ)) ^ 2 < δ / ε := by
  intro h
  have h1 := h 1 0 1 1 (le_refl _) (le_refl _) (by norm_num)
  norm_num at h1

/-- **Control for `successors_decaying` (as restated): `h` is needed.** `δ = 0`, `ε = 1`, `ℓ = i = 1`. -/
theorem decaying_needs_h :
    ¬ ∀ (δ ε : ℝ) (ℓ i : ℕ), 0 < ε → 1 ≤ ℓ → 1 ≤ i → ((ℓ : ℝ) * (i : ℝ)) ^ 2 < δ / ε := by
  intro h
  have h1 := h 0 1 1 1 one_pos (le_refl _) (le_refl _)
  norm_num at h1

/-- **Control for `successors_even`: `hε` is needed.** `ε = δ = 0`, `n = 1`: `1 > 0/0 = 0`. -/
theorem even_needs_hε : ¬ ∀ (δ ε : ℝ) (n : ℕ), (n : ℝ) * ε ≤ δ → (n : ℝ) ≤ δ / ε := by
  intro h
  have h1 := h 0 0 1 (by norm_num)
  norm_num at h1

/-- **Control for `successors_even`: `h` is needed.** `n = 1`, `δ = 0`, `ε = 1`. -/
theorem even_needs_h : ¬ ∀ (δ ε : ℝ) (n : ℕ), 0 < ε → (n : ℝ) ≤ δ / ε := by
  intro h
  have h1 := h 0 1 1 one_pos
  norm_num at h1

end Veil.ThreeLinesControls
