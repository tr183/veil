/-
veil: release 52, the structure of the advice (Propositions 10.27 to 10.33). PROOFS, 10 December 2026.
The statements are those of statements/AdviseProps_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Advise

/-!
# Veil.AdviseProps: how the advice depends on its circumstance

The paper's Section 10, Propositions 10.27 to 10.31 and 10.33, and their proofs in Appendix F.2. The advice of
Proposition 10.23 (`Veil.Advise`) takes, among the configurations within the budget and the thresholds, one of least bound. This
module proves how that choice depends on what it is given:

* what it does not read: a common factor on the bound, the level of potency, a monotone change of scale, and a
  ratio error on the bounds, which costs at most its spread (10.27);
* prices: for every price, the least of bound plus price times cost, less price times budget, is at most the bound of
  every configuration within the budget, and no schedule of configurations over rounds beats it (10.28);
* substitutes and complements: the cross-difference of a product is the product of the two improvements and that of
  `⊕` is minus it, so a product makes two safeguards substitutes and `⊕` complements; the best of two certificates
  makes them substitutes and the worst of two routes complements; with complements and costs that add, the greatest
  configuration a price supports only grows as the price falls (10.29);
* stability: the least bound moves no more than the bounds do, and the advice computed before a move is within twice
  the move of the least after it; `⊕` is subhomogeneous, so a ratio error passes through a route as a factor, a
  scaled estimate above `1` included, and the seats raise it to their number; the advice stays least when each
  pair's factors fit within the margin, ties included (10.30);
* certification: planned values no better than certified ones bound the least from below, and the advice on planned
  values that uses measured levels only is least; the clean-record bound's derivative; square-root allocation of
  hours; the cost of splitting the level over `n`, in real and in whole draws (10.31);
* practice: a worse measurement cannot lower the least bound, a certificate of optimality is sound, and rounding
  costs down to a grid costs at most one step a safeguard (10.33).

Every statement is about real numbers and finite sets; `⊕` is `Veil.Advise.oplus`. A cost function `c` is the
text's `cost`, and a price `υ` is the text's `υ`.
-/

open Finset Veil.Advise

namespace Veil.AdviseProps

/-! ## Proposition 10.29(a): substitutes and complements are read off the route's formula -/

/-- **A product node (Proposition 10.29(a)).** The cross-difference of a product is the product of the two
improvements. -/
theorem cross_mul (a a' b b' : ℝ) :
    a * b - a' * b - a * b' + a' * b' = (a - a') * (b - b') := by
  ring

/-- **A `⊕` node (Proposition 10.29(a)).** The cross-difference of `⊕` is minus the product of the two improvements. -/
theorem cross_oplus (a a' b b' : ℝ) :
    oplus a b - oplus a' b - oplus a b' + oplus a' b' = -((a - a') * (b - b')) := by
  unfold oplus; ring

/-- **The nodes above (Proposition 10.29(a)).** A node affine in the child that holds both terms, with slope `Z`,
multiplies that child's cross-difference by `Z`. -/
theorem cross_affine (Z Q n₁₁ n₀₁ n₁₀ n₀₀ : ℝ) :
    (Z * n₁₁ + Q) - (Z * n₀₁ + Q) - (Z * n₁₀ + Q) + (Z * n₀₀ + Q) = Z * (n₁₁ - n₀₁ - n₁₀ + n₀₀) := by
  ring

/-- **`⊕` is affine in each child (Proposition 10.29(a)),** with slope `1 - C`, at least `0` on chances. -/
theorem oplus_affine (C M : ℝ) : oplus C M = (1 - C) * M + C := by
  unfold oplus; ring

/-- **A product makes substitutes (Proposition 10.29(a)).** For improvements `a' ≤ a`, `b' ≤ b` and a slope `Z ≥ 0`
from the nodes above, the cross-difference through a product node is at least `0`. -/
theorem substitutes_of_mul {Z a a' b b' : ℝ} (hS : 0 ≤ Z) (ha : a' ≤ a) (hb : b' ≤ b) :
    0 ≤ Z * (a * b - a' * b - a * b' + a' * b') := by
  rw [cross_mul]; exact mul_nonneg hS (mul_nonneg (by linarith) (by linarith))

/-- **`⊕` makes complements (Proposition 10.29(a)).** Through a `⊕` node the cross-difference is at most `0`. -/
theorem complements_of_oplus {Z a a' b b' : ℝ} (hS : 0 ≤ Z) (ha : a' ≤ a) (hb : b' ≤ b) :
    Z * (oplus a b - oplus a' b - oplus a b' + oplus a' b') ≤ 0 := by
  rw [cross_oplus]
  have : 0 ≤ (a - a') * (b - b') := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **The best of two certificates on one term makes them substitutes (Proposition 10.29(a)),** for any
nondecreasing `F` of the term. -/
theorem cross_min {F : ℝ → ℝ} (hF : Monotone F) {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b) :
    0 ≤ F (min a b) - F (min a' b) - F (min a b') + F (min a' b') := by
  have h00 : min a' b' = min (min a' b) (min a b') := by
    apply le_antisymm
    · exact le_min (min_le_min le_rfl hb) (min_le_min ha le_rfl)
    · exact le_min ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  have hge1 : F (min a' b) ≤ F (min a b) := hF (min_le_min ha le_rfl)
  have hge2 : F (min a b') ≤ F (min a b) := hF (min_le_min le_rfl hb)
  rw [h00]
  rcases le_total (min a' b) (min a b') with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- **The worst of two routes of a class makes them complements (Proposition 10.29(a)),** for any nondecreasing
`F`. -/
theorem cross_max {F : ℝ → ℝ} (hF : Monotone F) {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b) :
    F (max a b) - F (max a' b) - F (max a b') + F (max a' b') ≤ 0 := by
  have h11 : max a b = max (max a' b) (max a b') := by
    apply le_antisymm
    · exact max_le ((le_max_left a b').trans (le_max_right _ _)) ((le_max_right a' b).trans (le_max_left _ _))
    · exact max_le (max_le_max ha le_rfl) (max_le_max le_rfl hb)
  have hle1 : F (max a' b') ≤ F (max a' b) := hF (max_le_max le_rfl hb)
  have hle2 : F (max a' b') ≤ F (max a b') := hF (max_le_max ha le_rfl)
  rw [h11]
  rcases le_total (max a' b) (max a b') with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- **A better per-seat pass chance and one more seat (Proposition 10.29(a)).** The cross-difference of `ρ ^ k` in
`ρ` and the seats is `g ρ - g ρ'`, with `g ρ = ρ ^ k (1 - ρ)`: its sign is that of `g`'s change, so the two are
substitutes where `g` rises (`ρ ≤ k/(k+1)`) and complements where it falls. -/
theorem cross_seats (ρ ρ' : ℝ) (k : ℕ) :
    ρ ^ k - ρ' ^ k - ρ ^ (k + 1) + ρ' ^ (k + 1) = ρ ^ k * (1 - ρ) - ρ' ^ k * (1 - ρ') := by
  ring

/-- **Each added seat removes no more than the last (Proposition 10.29(a)),** on a pass chance in `[0, 1]`. -/
theorem seat_returns_fall {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k : ℕ) :
    ρ ^ (k + 1) * (1 - ρ) ≤ ρ ^ k * (1 - ρ) := by
  have : ρ ^ (k + 1) ≤ ρ ^ k := pow_le_pow_of_le_one h0 h1 (Nat.le_succ k)
  exact mul_le_mul_of_nonneg_right this (by linarith)

/-! ## Proposition 10.30(b): a ratio error passes through `⊕` as a factor -/

/-- **`⊕` is subhomogeneous above 1 (Proposition 10.30(b)).** For `r ≥ 1` and `x, y ≥ 0`,
`(r x) ⊕ (r y) ≤ r (x ⊕ y)`. -/
theorem oplus_scale_le {x y r : ℝ} (ha : 0 ≤ x) (hb : 0 ≤ y) (ht : 1 ≤ r) :
    oplus (r * x) (r * y) ≤ r * oplus x y := by
  have key : r * oplus x y - oplus (r * x) (r * y) = r * (r - 1) * (x * y) := by unfold oplus; ring
  have : 0 ≤ r * (r - 1) * (x * y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg ha hb)
  linarith

/-- **`⊕` is superhomogeneous below 1 (Proposition 10.30(b)).** For `0 ≤ r ≤ 1` and `x, y ≥ 0`,
`r (x ⊕ y) ≤ (r x) ⊕ (r y)`. -/
theorem oplus_scale_ge {x y r : ℝ} (ha : 0 ≤ x) (hb : 0 ≤ y) (ht0 : 0 ≤ r) (ht1 : r ≤ 1) :
    r * oplus x y ≤ oplus (r * x) (r * y) := by
  have key : oplus (r * x) (r * y) - r * oplus x y = r * (1 - r) * (x * y) := by unfold oplus; ring
  have : 0 ≤ r * (1 - r) * (x * y) :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (mul_nonneg ha hb)
  linarith

/-- **The seats raise a ratio error to their number, exactly (Proposition 10.30(b)):** `(K ρ)^k = K^k ρ^k`, so the
factor `K^k` is attained. -/
theorem seats_amplify (K ρ : ℝ) (k : ℕ) : (K * ρ) ^ k = K ^ k * ρ ^ k := by
  exact mul_pow K ρ k

/-- **A ratio error passes through `⊕` (Proposition 10.30(b)), a scaled estimate above `1` included.** For chances
`x, y, xh, yh` and `K ≥ 1`, if `x ≤ K xh` and `y ≤ K yh`, then `x ⊕ y ≤ K (xh ⊕ yh)`. With the true values and the
estimates exchanged, it is also the lower side. The proof uses `x, y ≤ 1` but not `x, y ≥ 0`. -/
theorem oplus_ratio_le {x y xh yh K : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (_hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hxh0 : 0 ≤ xh) (hxh1 : xh ≤ 1) (hyh0 : 0 ≤ yh) (hyh1 : yh ≤ 1) (hK : 1 ≤ K)
    (hx : x ≤ K * xh) (hy : y ≤ K * yh) : oplus x y ≤ K * oplus xh yh := by
  unfold oplus
  by_cases hc : K * xh ≤ 1 ∧ K * yh ≤ 1
  · obtain ⟨hc1, -⟩ := hc
    have h1 := mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy1)
    have h2 := mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hc1)
    have h3 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 hK)) (mul_nonneg hxh0 hyh0)
    nlinarith [h1, h2, h3]
  · have hle : x + (1 - x) * y ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1)]
    rcases not_and_or.mp hc with h | h
    · have h' := not_le.mp h
      have h4 : xh ≤ xh + (1 - xh) * yh := by nlinarith [mul_nonneg hyh0 (sub_nonneg.2 hxh1)]
      have h5 : K * xh ≤ K * (xh + (1 - xh) * yh) := mul_le_mul_of_nonneg_left h4 (by linarith)
      linarith
    · have h' := not_le.mp h
      have h4 : yh ≤ xh + (1 - xh) * yh := by nlinarith [mul_nonneg hxh0 (sub_nonneg.2 hyh1)]
      have h5 : K * yh ≤ K * (xh + (1 - xh) * yh) := mul_le_mul_of_nonneg_left h4 (by linarith)
      linarith

/-! ## Proposition 10.27: what the advice depends on -/

section Finite
variable {ι : Type*}

/-- **A ratio error costs at most its spread (Proposition 10.27(c)).** If every feasible configuration's true bound
lies within `[α, β]` times the bound the advice was computed on (the text's `K̲` and `K̄`), the advice is within
`β/α` of the true least. -/
theorem regret_le_ratio (F : Finset ι) (Φ Φh : ι → ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hlo : ∀ σ ∈ F, α * Φh σ ≤ Φ σ) (hhi : ∀ σ ∈ F, Φ σ ≤ β * Φh σ)
    {σh : ι} (hσ : σh ∈ F) (hmin : ∀ τ ∈ F, Φh σh ≤ Φh τ) :
    ∀ τ ∈ F, Φ σh ≤ (β / α) * Φ τ := by
  intro τ hτ
  have h1 : Φ σh ≤ β * Φh σh := hhi σh hσ
  have h2 : β * Φh σh ≤ β * Φh τ := mul_le_mul_of_nonneg_left (hmin τ hτ) hβ
  have h3 : Φh τ ≤ Φ τ / α := by rw [le_div_iff₀ hα]; linarith [hlo τ hτ]
  have h4 : β * Φh τ ≤ β * (Φ τ / α) := mul_le_mul_of_nonneg_left h3 hβ
  calc Φ σh ≤ β * (Φ τ / α) := by linarith
    _ = (β / α) * Φ τ := by ring

/-- **The advice stays least under ratio errors (Proposition 10.30(b)), ties on the estimates included.** If every
feasible configuration's true bound is within its factor `K σ > 0` of its estimate on both sides, and
`K σh * K τ * Φh σh ≤ Φh τ` for every other feasible `τ`, then `σh` is least for the true bounds. -/
theorem stays_least (F : Finset ι) (Φ Φh K : ι → ℝ) (hK : ∀ σ ∈ F, 0 < K σ)
    (hup : ∀ σ ∈ F, Φ σ ≤ K σ * Φh σ) (hdn : ∀ σ ∈ F, Φh σ ≤ K σ * Φ σ)
    {σh : ι} (hσ : σh ∈ F) (hcond : ∀ τ ∈ F, τ ≠ σh → K σh * K τ * Φh σh ≤ Φh τ) :
    ∀ τ ∈ F, Φ σh ≤ Φ τ := by
  intro τ hτ
  by_cases he : τ = σh
  · rw [he]
  · have h4 : K τ * (K σh * Φh σh) ≤ K τ * Φ τ := by
      have := hcond τ hτ he; have := hdn τ hτ; nlinarith
    exact (hup σh hσ).trans (le_of_mul_le_mul_left h4 (hK τ hτ))

/-- **The level of potency does not enter the choice (Proposition 10.27(b)).** With one class, a part `P` that no
potency multiplies, and `γ > 0`, a configuration is least for `γ A + P` exactly when it is least for `A` (the
text's `Φ_1`). -/
theorem potency_invariant (F : Finset ι) (A : ι → ℝ) {γ : ℝ} (hγ : 0 < γ) (P : ℝ) (σ : ι) :
    (∀ τ ∈ F, γ * A σ + P ≤ γ * A τ + P) ↔ (∀ τ ∈ F, A σ ≤ A τ) := by
  constructor
  · intro h τ hτ
    have := h τ hτ
    exact le_of_mul_le_mul_left (by linarith) hγ
  · intro h τ hτ
    have := mul_le_mul_of_nonneg_left (h τ hτ) hγ.le
    linarith

/-- **Potency errors by class bound the ratio error (Proposition 10.27(c)).** Potencies by class, each true one
within `[α, β]` times the one entered (the text's `K̲` and `K̄`), with `α ≤ 1 ≤ β` and a part `P ≥ 0` that no potency
multiplies: every configuration's true bound lies within `[α, β]` times its estimate. -/
theorem potency_ratio_bounds {κ : Type*} (C : Finset κ) (γ γh A : κ → ℝ) (P : ℝ) {α β : ℝ}
    (hA : ∀ c ∈ C, 0 ≤ A c) (hP : 0 ≤ P) (hα1 : α ≤ 1) (hβ1 : 1 ≤ β)
    (hlo : ∀ c ∈ C, α * γh c ≤ γ c) (hhi : ∀ c ∈ C, γ c ≤ β * γh c) :
    α * (∑ c ∈ C, γh c * A c + P) ≤ ∑ c ∈ C, γ c * A c + P ∧
      ∑ c ∈ C, γ c * A c + P ≤ β * (∑ c ∈ C, γh c * A c + P) := by
  constructor
  · rw [mul_add, Finset.mul_sum]
    have hs : ∑ c ∈ C, α * (γh c * A c) ≤ ∑ c ∈ C, γ c * A c := by
      refine Finset.sum_le_sum fun c hc => ?_
      have := mul_le_mul_of_nonneg_right (hlo c hc) (hA c hc)
      linarith [mul_assoc α (γh c) (A c)]
    have : α * P ≤ P := by nlinarith
    linarith
  · rw [mul_add, Finset.mul_sum]
    have hs : ∑ c ∈ C, γ c * A c ≤ ∑ c ∈ C, β * (γh c * A c) := by
      refine Finset.sum_le_sum fun c hc => ?_
      have := mul_le_mul_of_nonneg_right (hhi c hc) (hA c hc)
      linarith [mul_assoc β (γh c) (A c)]
    have : P ≤ β * P := by nlinarith
    linarith

/-- **The two modes read one frontier (Proposition 10.27(d)).** The least bound within budget `B` is at most `Θ`
exactly when the least cost within tolerance `Θ` is at most `B` (one resource; both minima in `WithTop ℝ`, `⊤` when
nothing qualifies). -/
theorem target_inverse (F : Finset ι) (c Φ : ι → ℝ) (B Θ : ℝ) :
    (F.filter fun σ => c σ ≤ B).inf (fun σ => ((Φ σ : ℝ) : WithTop ℝ)) ≤ (Θ : WithTop ℝ) ↔
      (F.filter fun σ => Φ σ ≤ Θ).inf (fun σ => ((c σ : ℝ) : WithTop ℝ)) ≤ (B : WithTop ℝ) := by
  rw [Finset.inf_le_iff (WithTop.coe_lt_top Θ), Finset.inf_le_iff (WithTop.coe_lt_top B)]
  simp only [Finset.mem_filter, WithTop.coe_le_coe]
  constructor
  · rintro ⟨σ, ⟨hσ, hc⟩, hΦ⟩; exact ⟨σ, ⟨hσ, hΦ⟩, hc⟩
  · rintro ⟨σ, ⟨hσ, hΦ⟩, hc⟩; exact ⟨σ, ⟨hσ, hc⟩, hΦ⟩

/-! ## Proposition 10.30(a): stability of the least bound -/

/-- **The least bound moves no more than the bounds do (Proposition 10.30(a)).** -/
theorem least_lipschitz (F : Finset ι) (hF : F.Nonempty) (f g : ι → ℝ) {Ξ : ℝ}
    (h : ∀ σ ∈ F, |f σ - g σ| ≤ Ξ) : |F.inf' hF f - F.inf' hF g| ≤ Ξ := by
  obtain ⟨σf, hσf, hf⟩ := Finset.exists_mem_eq_inf' hF f
  obtain ⟨σg, hσg, hg⟩ := Finset.exists_mem_eq_inf' hF g
  have h1 : F.inf' hF f ≤ f σg := Finset.inf'_le f hσg
  have h2 : F.inf' hF g ≤ g σf := Finset.inf'_le g hσf
  obtain ⟨e1l, e1r⟩ := abs_le.mp (h σg hσg)
  obtain ⟨e2l, e2r⟩ := abs_le.mp (h σf hσf)
  rw [abs_le]
  constructor <;> linarith

/-- **The advice computed before a move is within twice the move (Proposition 10.30(a)).** A configuration least for
`g`, with `|f - g| ≤ Ξ` on every feasible configuration, is within `2Ξ` of the least for `f`. -/
theorem near_optimal (F : Finset ι) (f g : ι → ℝ) {Ξ : ℝ} (h : ∀ σ ∈ F, |f σ - g σ| ≤ Ξ)
    {σh : ι} (hσ : σh ∈ F) (hmin : ∀ τ ∈ F, g σh ≤ g τ) : ∀ τ ∈ F, f σh ≤ f τ + 2 * Ξ := by
  intro τ hτ
  obtain ⟨e1l, e1r⟩ := abs_le.mp (h σh hσ)
  obtain ⟨e2l, e2r⟩ := abs_le.mp (h τ hτ)
  have := hmin τ hτ
  linarith

/-- **A measurement that comes in worse cannot lower the least bound (Proposition 10.33(b)).** If every feasible
configuration's bound rises or stays, so does the least: the least before the change bounds the least after it from
below. -/
theorem least_mono (F : Finset ι) (hF : F.Nonempty) (f g : ι → ℝ) (h : ∀ σ ∈ F, f σ ≤ g σ) :
    F.inf' hF f ≤ F.inf' hF g := by
  obtain ⟨σ, hσ, he⟩ := Finset.exists_mem_eq_inf' hF g
  rw [he]; exact (Finset.inf'_le f hσ).trans (h σ hσ)

/-! ## Proposition 10.31(a): certifying what the advice on planned values uses -/

/-- **The stopping rule (Proposition 10.31(a)).** If planned values are no better than certified ones (so every mixed
bound is at most the true one), and a configuration least for the mixed bounds uses measured levels only (its mixed
bound is its true bound), it is least for the true bounds. -/
theorem optimistic_stop (F : Finset ι) (Φmix Φact : ι → ℝ) (hle : ∀ σ ∈ F, Φmix σ ≤ Φact σ)
    {σh : ι} (hmin : ∀ τ ∈ F, Φmix σh ≤ Φmix τ) (huses : Φact σh = Φmix σh) :
    ∀ τ ∈ F, Φact σh ≤ Φact τ := by
  intro τ hτ
  rw [huses]
  exact (hmin τ hτ).trans (hle τ hτ)

/-- **The sandwich (Proposition 10.31(a)).** The least mixed bound is at most the least once all is measured, which
is at most the least over the configurations of measured levels only (a subset `S`; that least is the text's `Φ*_meas`). -/
theorem certification_sandwich (F S : Finset ι) (hS : S.Nonempty) (hSF : S ⊆ F) (Φmix Φact : ι → ℝ)
    (hle : ∀ σ ∈ F, Φmix σ ≤ Φact σ) :
    F.inf' (hS.mono hSF) Φmix ≤ F.inf' (hS.mono hSF) Φact ∧
      F.inf' (hS.mono hSF) Φact ≤ S.inf' hS Φact := by
  constructor
  · obtain ⟨σ, hσ, he⟩ := Finset.exists_mem_eq_inf' (hS.mono hSF) Φact
    rw [he]; exact (Finset.inf'_le Φmix hσ).trans (hle σ hσ)
  · obtain ⟨σ, hσ, he⟩ := Finset.exists_mem_eq_inf' hS Φact
    rw [he]; exact Finset.inf'_le Φact (hSF hσ)

/-! ## Proposition 10.28: prices, and schedules over rounds -/

/-- **Weak duality (Proposition 10.28(a)).** For any price `υ ≥ 0`, `min_σ (Φ σ + υ c σ) - υ B` is at most the bound
of every configuration within `B`. -/
theorem weak_duality (F : Finset ι) (hF : F.Nonempty) (c Φ : ι → ℝ) {υ B : ℝ} (hlam : 0 ≤ υ)
    {σ : ι} (hσ : σ ∈ F) (hc : c σ ≤ B) : F.inf' hF (fun τ => Φ τ + υ * c τ) - υ * B ≤ Φ σ := by
  have h1 : F.inf' hF (fun τ => Φ τ + υ * c τ) ≤ Φ σ + υ * c σ := Finset.inf'_le _ hσ
  have h2 : υ * c σ ≤ υ * B := mul_le_mul_of_nonneg_left hc hlam
  linarith

/-- **No schedule beats the hull (Proposition 10.28(c)).** A schedule of `T` rounds whose costs total at most `T B`
has total charge at least `T (min_σ (Φ σ + υ c σ) - υ B)` for every price `υ ≥ 0`. -/
theorem schedule_lower (F : Finset ι) (hF : F.Nonempty) (c Φ : ι → ℝ) {υ B : ℝ} (hlam : 0 ≤ υ)
    {T : ℕ} (s : Fin T → ι) (hs : ∀ t, s t ∈ F) (hbud : ∑ t, c (s t) ≤ T * B) :
    T * (F.inf' hF (fun τ => Φ τ + υ * c τ) - υ * B) ≤ ∑ t, Φ (s t) := by
  have hpt : ∀ t, F.inf' hF (fun τ => Φ τ + υ * c τ) ≤ Φ (s t) + υ * c (s t) :=
    fun t => Finset.inf'_le _ (hs t)
  have hsum : ∑ _t : Fin T, F.inf' hF (fun τ => Φ τ + υ * c τ) ≤ ∑ t, (Φ (s t) + υ * c (s t)) :=
    Finset.sum_le_sum (fun t _ => hpt t)
  have hconst : ∑ _t : Fin T, F.inf' hF (fun τ => Φ τ + υ * c τ) =
      (T : ℝ) * F.inf' hF (fun τ => Φ τ + υ * c τ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsplit : ∑ t, (Φ (s t) + υ * c (s t)) = ∑ t, Φ (s t) + υ * ∑ t, c (s t) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h3 : υ * ∑ t, c (s t) ≤ υ * (T * B) := mul_le_mul_of_nonneg_left hbud hlam
  nlinarith

/-! ## Proposition 10.33: a certificate of optimality, and costs rounded to a grid -/

/-- **A certificate of optimality is sound (Proposition 10.33(c)).** Cells that cover every feasible configuration,
each with a lower bound below the bound of each of its feasible members, and a number `L` (the text's `Φ̲`) below every
cell's lower bound: `L` is below the bound of every feasible configuration. So the incumbent's bound less `L` bounds
its gap. -/
theorem certificate_sound {κ : Type*} (F : Finset ι) (C : Finset κ) (mem : κ → ι → Prop) (lb : κ → ℝ)
    (Φ : ι → ℝ) (hcover : ∀ σ ∈ F, ∃ k ∈ C, mem k σ) (hlb : ∀ k ∈ C, ∀ σ ∈ F, mem k σ → lb k ≤ Φ σ)
    {L : ℝ} (hL : ∀ k ∈ C, L ≤ lb k) : ∀ σ ∈ F, L ≤ Φ σ := by
  intro σ hσ
  obtain ⟨k, hk, hm⟩ := hcover σ hσ
  exact (hL k hk).trans (hlb k hk σ hσ hm)

/-- **Rounding costs down to a grid costs at most one step a safeguard (Proposition 10.33(d)).** With every cost
rounded down to a multiple of `u > 0`, a set of safeguards costs no more at the rounded costs than at the true ones,
and at the true costs no more than at the rounded ones plus `u` for each safeguard in it. -/
theorem round_cost_bicriteria (S : Finset ι) (c : ι → ℝ) {u : ℝ} (hu : 0 < u) :
    ∑ i ∈ S, (⌊c i / u⌋ : ℝ) * u ≤ ∑ i ∈ S, c i ∧
      ∑ i ∈ S, c i ≤ ∑ i ∈ S, (⌊c i / u⌋ : ℝ) * u + S.card * u := by
  constructor
  · exact Finset.sum_le_sum fun i _ => (le_div_iff₀ hu).mp (Int.floor_le (c i / u))
  · have h : ∑ i ∈ S, c i ≤ ∑ i ∈ S, ((⌊c i / u⌋ : ℝ) * u + u) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one (c i / u))
      have h2 : ((⌊c i / u⌋ : ℝ) + 1) * u = (⌊c i / u⌋ : ℝ) * u + u := by ring
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
    exact h

end Finite

/-! ## Proposition 10.29(b): complements, and the configurations a price supports are nested -/

section Lattice
variable {α : Type*} [Lattice α]

/-- **Closure at the lower price (Proposition 10.29(b)).** With `Φ` submodular on the lattice of levels and `c`
modular and monotone, if `x` is least for `Φ + υ c` and `y` for `Φ + υ' c` with `υ' ≤ υ`, then `x ⊔ y` is least for
`Φ + υ' c`. -/
theorem sup_least_at_lower_price (Φ c : α → ℝ)
    (hsub : ∀ x y, Φ (x ⊔ y) + Φ (x ⊓ y) ≤ Φ x + Φ y)
    (hmod : ∀ x y, c (x ⊔ y) + c (x ⊓ y) = c x + c y) (hmono : Monotone c)
    {υ υ' : ℝ} (hl : υ' ≤ υ) {x y : α}
    (hx : ∀ z, Φ x + υ * c x ≤ Φ z + υ * c z) (hy : ∀ z, Φ y + υ' * c y ≤ Φ z + υ' * c z) :
    ∀ z, Φ (x ⊔ y) + υ' * c (x ⊔ y) ≤ Φ z + υ' * c z := by
  intro z
  have h1 := hsub x y
  have h2 := hmod x y
  have h3 := hx (x ⊓ y)
  have h4 : c (x ⊓ y) ≤ c x := hmono inf_le_left
  have h5 : 0 ≤ (υ - υ') * (c x - c (x ⊓ y)) := mul_nonneg (by linarith) (by linarith)
  have h6 := hy z
  have h7 : υ' * c (x ⊔ y) = υ' * (c x + c y - c (x ⊓ y)) := by linear_combination υ' * h2
  nlinarith

/-- **Closure at the higher price (Proposition 10.29(b)).** In the same setting, `x ⊓ y` is least for `Φ + υ c`. -/
theorem inf_least_at_higher_price (Φ c : α → ℝ)
    (hsub : ∀ x y, Φ (x ⊔ y) + Φ (x ⊓ y) ≤ Φ x + Φ y)
    (hmod : ∀ x y, c (x ⊔ y) + c (x ⊓ y) = c x + c y) (hmono : Monotone c)
    {υ υ' : ℝ} (hl : υ' ≤ υ) {x y : α}
    (hx : ∀ z, Φ x + υ * c x ≤ Φ z + υ * c z) (hy : ∀ z, Φ y + υ' * c y ≤ Φ z + υ' * c z) :
    ∀ z, Φ (x ⊓ y) + υ * c (x ⊓ y) ≤ Φ z + υ * c z := by
  intro z
  have h1 := hsub x y
  have h2 := hmod x y
  have h3 := hy (x ⊔ y)
  have h4 : c y ≤ c (x ⊔ y) := hmono le_sup_right
  have h5 : 0 ≤ (υ - υ') * (c (x ⊔ y) - c y) := mul_nonneg (by linarith) (by linarith)
  have h6 := hx z
  have h7 : υ * c (x ⊓ y) = υ * (c x + c y - c (x ⊔ y)) := by linear_combination υ * h2
  nlinarith

/-- **Nested (Proposition 10.29(b)).** If `y` is the greatest configuration least for `Φ + υ' c`, every configuration
least for `Φ + υ c` at a price `υ ≥ υ'` lies below it: as the price falls, the greatest supported configuration never
gives up a safeguard or lowers a level. -/
theorem greatest_least_monotone (Φ c : α → ℝ)
    (hsub : ∀ x y, Φ (x ⊔ y) + Φ (x ⊓ y) ≤ Φ x + Φ y)
    (hmod : ∀ x y, c (x ⊔ y) + c (x ⊓ y) = c x + c y) (hmono : Monotone c)
    {υ υ' : ℝ} (hl : υ' ≤ υ) {x y : α}
    (hx : ∀ z, Φ x + υ * c x ≤ Φ z + υ * c z) (hy : ∀ z, Φ y + υ' * c y ≤ Φ z + υ' * c z)
    (hgreatest : ∀ w, (∀ z, Φ w + υ' * c w ≤ Φ z + υ' * c z) → w ≤ y) : x ≤ y := by
  have := hgreatest (x ⊔ y) (sup_least_at_lower_price Φ c hsub hmod hmono hl hx hy)
  exact le_sup_left.trans this

end Lattice

/-! ## Proposition 10.31(c), (d): the worth of a draw, square-root allocation, and the split of the level -/

/-- **The clean-record bound's derivative (Proposition 10.31(c)).** `1 - exp(-z/N)` falls at the rate
`(z/N²) exp(-z/N)` per draw. -/
theorem clean_bound_deriv {z N : ℝ} (hN : N ≠ 0) :
    HasDerivAt (fun N : ℝ => 1 - Real.exp (-z / N)) (-(z / N ^ 2 * Real.exp (-z / N))) N := by
  have h1 : HasDerivAt (fun N : ℝ => -z / N) (z / N ^ 2) N := by
    have := (hasDerivAt_inv hN).const_mul (-z)
    convert this using 1
    · ext M; simp [div_eq_mul_inv]
    · rw [neg_mul_neg, div_eq_mul_inv]
  have h2 := h1.exp
  have h3 := h2.const_sub 1
  convert h3 using 1
  ring

/-- **Square-root allocation (Proposition 10.31(c)).** For hours `y i > 0`, `(∑ s)² / ∑ y ≤ ∑ s² / y`
(Cauchy–Schwarz): with `s i = √(w_i z_i / Ṅ_i)` (the text's `Ṅ_i` draws an hour), the least sampled part for a total of `Y` hours is `(∑ s)²/Y`,
attained at `y ∝ s`. -/
theorem sqrt_allocation {τ : Type*} (T : Finset τ) (s y : τ → ℝ) (hy : ∀ i ∈ T, 0 < y i) :
    (∑ i ∈ T, s i) ^ 2 / ∑ i ∈ T, y i ≤ ∑ i ∈ T, s i ^ 2 / y i := by
  exact Finset.sq_sum_div_le_sum_sq_div T s hy

/-- **The even split's overhead (Proposition 10.31(d)).** The share `δ/n`, over `n` levels (the text's `|𝓛|`),
costs `ln n` beyond `ln(1/δ)`. -/
theorem split_overhead {n δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) :
    Real.log (1 / (δ / n)) = Real.log (1 / δ) + Real.log n := by
  rw [one_div_div, Real.log_div hn.ne' hδ.ne', one_div, Real.log_inv]; ring

/-- **One more level (Proposition 10.31(d)).** Splitting over `n + 1` levels in place of `n` (the text's `|𝓛|`)
costs the `n` levels at most
one unit of `ln` in all: `n ln((n+1)/n) ≤ 1`. -/
theorem add_level_cost {n : ℝ} (hn : 0 < n) : n * Real.log ((n + 1) / n) ≤ 1 := by
  have hpos : 0 < (n + 1) / n := by positivity
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 : (n + 1) / n - 1 = 1 / n := by rw [add_div, div_self hn.ne']; ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hn.le
  rwa [mul_one_div_cancel hn.ne'] at h3

/-- **A count rounded up rises by less than one draw more than the real count (Proposition 10.31(d)).** -/
theorem ceil_rise_lt (a b : ℝ) : (((⌈b⌉ - ⌈a⌉ : ℤ)) : ℝ) < b - a + 1 := by
  have h1 : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
  have h2 : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  push_cast
  linarith

/-- **One more level, in whole draws (Proposition 10.31(d)).** With `xt > 0` (the text's `x̃`) and the whole count
`⌈ln(M/δ)/xt⌉` for each of the `M` levels split before, splitting over `M + 1` levels in place of `M` raises the `M`
whole counts by less than `M + 1/xt` in all. -/
theorem add_level_cost_whole {δ xt : ℝ} {M : ℕ} (hM : 0 < M) (hδ : 0 < δ) (hxt : 0 < xt) :
    (M : ℝ) * (((⌈Real.log (((M : ℝ) + 1) / δ) / xt⌉ - ⌈Real.log ((M : ℝ) / δ) / xt⌉ : ℤ)) : ℝ)
      < (M : ℝ) + 1 / xt := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hrise := ceil_rise_lt (Real.log ((M : ℝ) / δ) / xt) (Real.log (((M : ℝ) + 1) / δ) / xt)
  have hlog : Real.log (((M : ℝ) + 1) / δ) / xt - Real.log ((M : ℝ) / δ) / xt
      = Real.log (((M : ℝ) + 1) / M) / xt := by
    rw [Real.log_div (by positivity) hδ.ne', Real.log_div hM0.ne' hδ.ne',
      Real.log_div (by positivity) hM0.ne']
    ring
  rw [hlog] at hrise
  have h1 : (M : ℝ) * (Real.log (((M : ℝ) + 1) / M) / xt) ≤ 1 / xt := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (add_level_cost hM0) hxt.le
  have h2 := mul_lt_mul_of_pos_left hrise hM0
  nlinarith [h1, h2]

end Veil.AdviseProps
