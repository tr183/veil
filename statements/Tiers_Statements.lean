/-
veil: the round's program with finite demand (supplement Section S2). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Tiers.lean` repeats every definition and statement word for word.
The model is `Veil.Round`'s: parties form a finite type `ι` with `n = Fintype.card ι` members, `e p` is party `p`'s
exposure in one round, `D p` its demand, and the certified hazard `hazard m c u e = c·Top_m(e) + Σ_p u p·e p` must be
within the allotment `a`. The objective is the role lottery of supplement Section S2, `ϖ·F(e) + α·Σ_p e p` with `α = (1 − ϖ)/n`,
where the floor `F(e)` is the largest `φ` with `min (D p) φ ≤ e p` for every party. Proposition S2.1 says that an optimal
allocation serves the parties in three tiers set by thresholds on their records. The common level of the middle tier is
stated as `ℓ = max φ v`, with `v` the `m`-th largest exposure, which is what the proof's subgradient argument uses: `ℓ`
is not always the `m`-th largest exposure (the control `mth_below_floor`). The proof in the paper uses
linear-programming duality, which mathlib does not provide. The module also states the marginal costs that the text
after the proof gives: a unit above the common level costs `c + u p`, a unit up to it costs `u p`.
-/
import Veil.Round

open scoped BigOperators

namespace Veil.Tiers

open Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The `m`-th largest exposure.** `v` is the `m`-th largest value of `e`: fewer than `m` parties hold more than
`v`, and at least `m` hold at least `v`. (Exactly one `v` has this property when `0 < m ≤ n`, and none otherwise.) -/
def IsMth (m : ℕ) (e : ι → ℝ) (v : ℝ) : Prop :=
  (Finset.univ.filter (fun p => v < e p)).card < m ∧ m ≤ (Finset.univ.filter (fun p => v ≤ e p)).card

/-- **Proposition S2.1 (three tiers by record).** Let `c > 0`, every `u p ≥ 0`, `0 < m ≤ n`, demands `D p ≥ 0`, a
weight `ϖ ∈ [0, 1)` and `α = (1 − ϖ)/n`, and let the allotment bind: serving every demand in full exceeds it,
`a < hazard (D)`. Let `e` be feasible (`0 ≤ e ≤ D`, `hazard e ≤ a`), let `φ` be its floor (the largest level with
`min (D p) φ ≤ e p` for every `p`), and let `e` maximize `ϖ·ψ + α·Σ_p e' p` over every feasible `e'` and every level
`ψ` of `e'`. Then there are a hazard price `λ > 0` and, with `t₂ = α/λ` and `t₁ = t₂ − c`, the `m`-th largest
exposure `v` of `e`, such that, with the common level `ℓ = max φ v`, every party with `u p > t₂` is served
`min (D p) φ` (floor tier), every party with `t₁ < u p < t₂` is served `min (D p) ℓ` (cap tier), and every party with
`u p < t₁` is served `D p` (full tier); parties with `u p = t₁` or `u p = t₂` are not constrained. When `0 < φ < v`
(so `φ < ℓ`), the floor satisfies `ϖ + α·n_F = λ·U_F`, with `n_F` and `U_F` the number and the sum of `u p` of the
floor-tier parties whose demand exceeds `φ`. -/
theorem three_tiers (m : ℕ) (c a ϖ α φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hD : ∀ p, 0 ≤ D p) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ < 1)
    (hα : α = (1 - ϖ) / Fintype.card ι) (hbind : a < hazard m c u D)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hφ : IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p) :
    ∃ lam t₂ v : ℝ, 0 < lam ∧ t₂ = α / lam ∧ IsMth m e v ∧
      (∀ p, t₂ < u p → e p = min (D p) φ) ∧
      (∀ p, t₂ - c < u p → u p < t₂ → e p = min (D p) (max φ v)) ∧
      (∀ p, u p < t₂ - c → e p = D p) ∧
      (0 < φ → φ < v →
        ϖ + α * ((Finset.univ.filter (fun p => t₂ < u p ∧ φ < D p)).card : ℝ) =
          lam * ∑ p ∈ Finset.univ.filter (fun p => t₂ < u p ∧ φ < D p), u p) := by
  sorry

/-- **A unit above the common level costs `c + u p` (supplement Section S2, after Proposition S2.1).** If party `p` holds at
least the `m`-th largest exposure `v`, raising its exposure by `δ ≥ 0` raises `Top_m` by `δ`, so the certified
hazard rises by `(c + u p)·δ`: the added units enter the adversary's `m` largest. -/
theorem hazard_raise_top (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι) (hv : IsMth m e v) (hp : v ≤ e p)
    (hδ : 0 ≤ δ) :
    hazard m c u (Function.update e p (e p + δ)) = hazard m c u e + (c + u p) * δ := by
  sorry

/-- **A unit up to the common level costs `u p` (supplement Section S2, after Proposition S2.1).** If party `p` holds less than
the `m`-th largest exposure `v`, raising its exposure by `δ ≥ 0` to at most `v` leaves `Top_m` unchanged, so the
certified hazard rises by `u p·δ` only. -/
theorem hazard_raise_below (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι) (hv : IsMth m e v) (hp : e p < v)
    (hδ : 0 ≤ δ) (hpv : e p + δ ≤ v) :
    hazard m c u (Function.update e p (e p + δ)) = hazard m c u e + u p * δ := by
  sorry

end Veil.Tiers
