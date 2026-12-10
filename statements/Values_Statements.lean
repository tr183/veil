/-
veil: where the tolerance comes from. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Values.lean` repeats every definition and statement word for word.
Honest demand the bottleneck refuses goes in part to routes it does not reach, where a unit of party `p`'s refused
demand carries hazard `h p`. The total hazard of an allocation is the certified hazard inside (`hazard`, from
`Veil.Round`) plus `h p` for each unit of demand left unserved. The statements give each party's best service at a
level `ν` (three tiers by record), the least total hazard when `ν` is chosen best, that withdrawing service from a
party whose own hazard is at least the outside's never raises the total, the value of a test of a stake, and the
falling steps of a composite's chance.
-/
import Veil.Round

open scoped BigOperators

namespace Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The least-hazard rule, the total hazard of an allocation.** The certified hazard inside, `hazard m c u e`, plus `h p` for each unit
of party `p`'s demand `D p` left unserved. -/
noncomputable def totalHazard (m : ℕ) (c : ℝ) (u h D e : ι → ℝ) : ℝ :=
  hazard m c u e + ∑ p, h p * (D p - e p)

/-- **The least-hazard rule, a party's tier at the level `ν`.** Not served if its own hazard `u` is at least the outside's `h`; served in
full (`D`) if `u + c < h`; otherwise served to `min D ν`. -/
noncomputable def tier (c ν u h D : ℝ) : ℝ :=
  if h ≤ u then 0 else if u + c < h then D else min D ν

/-- **The least-hazard rule, a party's part of the separated problem at the level `ν`.** `c·max (x − ν) 0 + (u − h)·x`. -/
noncomputable def partCost (c ν u h x : ℝ) : ℝ :=
  c * max (x - ν) 0 + (u - h) * x

/-- **The tier lies within demand (Proposition 10.6).** For `0 ≤ ν` and `0 ≤ D`, `0 ≤ tier c ν u h D ≤ D`. -/
theorem tier_mem (c ν u h D : ℝ) (hν : 0 ≤ ν) (hD : 0 ≤ D) :
    0 ≤ tier c ν u h D ∧ tier c ν u h D ≤ D := by
  sorry

/-- **The tier is each party's best (Proposition 10.6).** For `0 ≤ c`, `0 ≤ ν` and `0 ≤ D`, the tier minimizes the
party's part over `0 ≤ x ≤ D`. -/
theorem tier_min (c ν u h D x : ℝ) (hc : 0 ≤ c) (hν : 0 ≤ ν) (hD : 0 ≤ D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    partCost c ν u h (tier c ν u h D) ≤ partCost c ν u h x := by
  sorry

/-- **Least total hazard (Proposition 10.6).** Let `0 ≤ c`, `m ≤ n` and every `D p ≥ 0`, and let `ν ≥ 0` minimize
`c·m·θ + Σ_p partCost c θ (u p) (h p) (tier c θ (u p) (h p) (D p))` over `θ ≥ 0`. Then serving every party its tier at
`ν` gives a total hazard at most that of every allocation `e` with `0 ≤ e ≤ D`. -/
theorem least_harm_le (m : ℕ) (c ν : ℝ) (u h D e : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hD : ∀ p, 0 ≤ D p) (hν : 0 ≤ ν)
    (hmin : ∀ θ : ℝ, 0 ≤ θ →
      c * m * ν + ∑ p, partCost c ν (u p) (h p) (tier c ν (u p) (h p) (D p)) ≤
        c * m * θ + ∑ p, partCost c θ (u p) (h p) (tier c θ (u p) (h p) (D p)))
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    totalHazard m c u h D (fun p => tier c ν (u p) (h p) (D p)) ≤ totalHazard m c u h D e := by
  sorry

/-- **Withdrawing service from a party at least as hazardous as the outside (Proposition 10.6).** With `0 ≤ c`, if
`h q ≤ u q` and `0 ≤ e q`, setting party `q`'s exposure to `0` does not raise the total hazard. -/
theorem exclude_lowers (m : ℕ) (c : ℝ) (u h D e : ι → ℝ) (q : ι) (hc : 0 ≤ c) (hq : h q ≤ u q) (he : 0 ≤ e q) :
    totalHazard m c u h D (Function.update e q 0) ≤ totalHazard m c u h D e := by
  sorry

/-- **The value of a test of a stake (Section 9.3).** A stake worth `V` a round when it works, which it does with
chance `w`, costs `C ≥ 0` a round. Deciding with an answer that is never wrong is worth `w·max (V − C) 0` a round,
deciding without it `max (w·V − C) 0`. Their difference is `min (w·(V − C)) ((1 − w)·C)` if `C < V`, and `0`
otherwise. -/
theorem voi_eq (w V C : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hC : 0 ≤ C) :
    w * max (V - C) 0 - max (w * V - C) 0 = if C < V then min (w * (V - C)) ((1 - w) * C) else 0 := by
  sorry

/-- **A composite's chance falls by smaller steps (Section 10).** With `P k = C(S, k)/C(N, k)`, the chance that a
coalition holding `S` of `N` roles completes an outcome that needs `k` roles drawn without replacement: if `S < N` and
`k + 2 ≤ N`, the step from `k + 1` to `k + 2` is at most the step from `k` to `k + 1`. -/
theorem composite_steps (S N k : ℕ) (hS : S < N) (hk : k + 2 ≤ N) :
    (S.choose (k + 1) : ℝ) / N.choose (k + 1) - (S.choose (k + 2) : ℝ) / N.choose (k + 2) ≤
      (S.choose k : ℝ) / N.choose k - (S.choose (k + 1) : ℝ) / N.choose (k + 1) := by
  sorry

end Veil
