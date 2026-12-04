/-
veil: caps from the veil (V2). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Caps.lean` repeats every statement word for word.
Parties form a finite type `ι`; `e p` is party `p`'s exposure at the bottleneck in one round. An adversary may hold
any `m` parties, and a record does not tell which (mimicry), so what matters is what every set of `m` parties holds.
-/
import Mathlib

open scoped BigOperators

namespace Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **V2(b), a cap bounds every coalition.** If every party's exposure is at most `θ ≥ 0`, any set of at most `m`
parties holds at most `m·θ` together. -/
theorem coalition_le_of_cap (e : ι → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (hcap : ∀ p, e p ≤ θ) (m : ℕ) (A : Finset ι)
    (hA : A.card ≤ m) : ∑ p ∈ A, e p ≤ m * θ := by
  sorry

/-- **Averaging.** For `m` at most the number `n` of parties, some set of exactly `m` parties holds at least the
share `m/n` of all exposure: `m · Σ_p e p ≤ n · Σ_{p ∈ A} e p`. So the `m` largest exposures, which an adversary
holding `m` parties may hold, are together at least `m/n` of the total. -/
theorem exists_card_avg (e : ι → ℝ) (m : ℕ) (hm : m ≤ Fintype.card ι) :
    ∃ A : Finset ι, A.card = m ∧ (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * ∑ p ∈ A, e p := by
  sorry

/-- **V2(c), the common cap is best for total work.** If every set of exactly `m` parties holds at most `m·θ`, with
`0 < m ≤ n`, then the total exposure is at most `n·θ`, which the common cap `θ` attains. -/
theorem total_le_of_coalitions (e : ι → ℝ) (θ : ℝ) (m : ℕ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (htop : ∀ A : Finset ι, A.card = m → ∑ p ∈ A, e p ≤ m * θ) :
    ∑ p, e p ≤ (Fintype.card ι : ℝ) * θ := by
  sorry

/-- **V2(c), the common cap is best for the worst-off party.** Under the same premise, some party's exposure is at
most `θ`, which the common cap gives every party. -/
theorem exists_le_of_coalitions (e : ι → ℝ) (θ : ℝ) (m : ℕ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (htop : ∀ A : Finset ι, A.card = m → ∑ p ∈ A, e p ≤ m * θ) :
    ∃ p, e p ≤ θ := by
  sorry

/-- **V2(c) together.** For `0 < m ≤ n`, the common cap `θ` meets the premise, and no allocation that meets it has a
larger total or a larger least exposure. -/
theorem common_cap_optimal (θ : ℝ) (m : ℕ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) :
    (∀ A : Finset ι, A.card = m → ∑ _p ∈ A, θ ≤ m * θ) ∧
    ∀ e : ι → ℝ, (∀ A : Finset ι, A.card = m → ∑ p ∈ A, e p ≤ m * θ) →
      ∑ p, e p ≤ ∑ _p : ι, θ ∧ ∃ p, e p ≤ θ := by
  sorry

/-- **V2(d), with demands.** Let `D p` be party `p`'s demand and give each party `min (D p) θ`, with `θ ≥ 0`. Suppose
that `θ` is tight: some set `K` of at most `m` parties holds at least `X` under that allocation, with `0 < m`. Then
every allocation `e ≤ D` under which every set of at most `m` parties holds at most `X` has a total no larger than
that of the common cap. -/
theorem demand_cap_optimal (D e : ι → ℝ) (θ X : ℝ) (m : ℕ) (hθ : 0 ≤ θ) (hm0 : 0 < m)
    (he : ∀ p, e p ≤ D p)
    (hfeas : ∀ A : Finset ι, A.card ≤ m → ∑ p ∈ A, e p ≤ X)
    (K : Finset ι) (hK : K.card ≤ m) (htight : X ≤ ∑ p ∈ K, min (D p) θ) :
    ∑ p, e p ≤ ∑ p, min (D p) θ := by
  sorry

end Veil
