/-
Staked Responsibility II: Proposition 54 for a comparison of two arms, 3 December 2026
(written in the review of the outside package of 3 December 2026, which proves the case n = 1 for one pair of laws).
Uses the definitions of Limits.Defs and the proved `identification_limit` and `dataLaw_eq` unchanged.
-/
import Limits.Ident2

namespace AfS.Limits

open Finset

/-- The law of the data of a comparison: `m` systems drawn independently into arm 1 from `μ₁` and `m'` into arm 2
from `μ₂`, every system run through the same `n`-case assay. -/
noncomputable def armsLaw (μ₁ μ₂ : MixLaw) (n m m' : ℕ) (x : Fin m → Fin n → Bool)
    (y : Fin m' → Fin n → Bool) : ℝ :=
  dataLaw μ₁ n m x * dataLaw μ₂ n m' y

/-- **Corollary 54.1 (the sign of a comparison is not identified).** For every n and every c in (0, 1) there are
two laws of p such that, with arm 1 drawn from the first and arm 2 from the second, or the other way round, the data
of the comparison have the same law for every number of systems in each arm, while the difference of the arms' bad
shares is +δ_n in one world and −δ_n in the other, δ_n = C(n, ⌊n/2⌋)/2^n > 0. So every rule, randomized or not,
that reads the data accepts with the same chance in both worlds. -/
theorem arms_sign_not_identified (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ μ ν : MixLaw,
      (∀ m m' x y, armsLaw μ ν n m m' x y = armsLaw ν μ n m m' x y) ∧
      (∀ m m' (φ : (Fin m → Fin n → Bool) → (Fin m' → Fin n → Bool) → ℝ),
        ∑ x, ∑ y, φ x y * armsLaw μ ν n m m' x y = ∑ x, ∑ y, φ x y * armsLaw ν μ n m m' x y) ∧
      badShare μ c - badShare ν c = (n.choose (n / 2) : ℝ) / 2 ^ n ∧
      badShare ν c - badShare μ c = -((n.choose (n / 2) : ℝ) / 2 ^ n) ∧
      0 < (n.choose (n / 2) : ℝ) / 2 ^ n := by
  obtain ⟨μ, ν, -, hseq, hgap, -⟩ := identification_limit n c hc0 hc1
  have hdata : ∀ m x, dataLaw μ n m x = dataLaw ν n m x := fun m x => dataLaw_eq μ ν n hseq m x
  have hlaw : ∀ m m' x y, armsLaw μ ν n m m' x y = armsLaw ν μ n m m' x y := by
    intro m m' x y
    unfold armsLaw
    rw [hdata m x, ← hdata m' y]
  refine ⟨μ, ν, hlaw, ?_, hgap, ?_, ?_⟩
  · intro m m' φ
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hlaw]
  · linarith
  · have : 0 < n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
    positivity

end AfS.Limits
