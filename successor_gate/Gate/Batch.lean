import Mathlib

/-! Planted bad outputs in a batch.  `N` places hold bad items; the set `R` of the `b` places of the real ones is uniform.
`q R B`: the chance that exactly the bad items at `B` are missed when the real ones stand at `R`.
A bad release: `B = R`.  A strike: exactly one plant (at `u`) is missed and exactly one real one (at `v`) is caught. -/
namespace Gate.Batch
open Finset BigOperators

variable {N : ℕ}

/-- The places of the real items after exchanging `u` and `v`. -/
def swap (B : Finset (Fin N)) (u v : Fin N) : Finset (Fin N) := insert v (B.erase u)

/-- Different exchanges give different places, so no strike is counted twice. -/
theorem swap_injective (B : Finset (Fin N)) {u v u' v' : Fin N} (hu : u ∈ B) (hv : v ∉ B) (hu' : u' ∈ B) (hv' : v' ∉ B)
    (h : swap B u v = swap B u' v') : u = u' ∧ v = v' := by
  have hvv : v = v' := by
    have : v ∈ swap B u' v' := h ▸ mem_insert_self _ _
    rcases mem_insert.mp this with e | e
    · exact e
    · exact absurd (mem_of_mem_erase e) hv
  refine ⟨?_, hvv⟩
  by_contra hne
  have m : u ∈ swap B u' v' := mem_insert_of_mem (mem_erase.mpr ⟨hne, hu⟩)
  rw [← h] at m
  rcases mem_insert.mp m with e | e
  · exact hv (e ▸ hu)
  · exact (mem_erase.mp e).1 rfl

/-- After the exchange, the only plant missed is at `u`, and the only real item caught is at `v`. -/
theorem swap_is_strike (B : Finset (Fin N)) {u v : Fin N} (hu : u ∈ B) (hv : v ∉ B) :
    B \ swap B u v = {u} ∧ swap B u v \ B = {v} := by
  have huv : u ≠ v := fun e => hv (e ▸ hu)
  constructor <;> ext x <;> simp only [swap, mem_sdiff, mem_insert, mem_erase, mem_singleton]
  · constructor
    · rintro ⟨hx, hn⟩; by_contra hxu; exact hn (Or.inr ⟨hxu, hx⟩)
    · rintro rfl; exact ⟨hu, by rintro (e | e); exacts [huv e, e.1 rfl]⟩
  · constructor
    · rintro ⟨e | e, hn⟩; exacts [e, absurd e.2 hn]
    · rintro rfl; exact ⟨Or.inl rfl, hv⟩

/-- One batch: `b * m` times the weight of a bad release is at most `Γ` times the weight of a strike. -/
theorem release_le_strike {b : ℕ} (q : Finset (Fin N) → Finset (Fin N) → ℝ) {Γ : ℝ}
    (h : ∀ B ∈ powersetCard b (univ : Finset (Fin N)), ∀ u ∈ B, ∀ v ∈ Bᶜ, q B B ≤ Γ * q (swap B u v) B) :
    (b : ℝ) * ((N : ℝ) - b) * ∑ B ∈ powersetCard b (univ : Finset (Fin N)), q B B
      ≤ Γ * ∑ B ∈ powersetCard b (univ : Finset (Fin N)), ∑ u ∈ B, ∑ v ∈ Bᶜ, q (swap B u v) B := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun B hB => ?_
  have hc : B.card = b := (mem_powersetCard.mp hB).2
  have hle : B.card ≤ N := by simpa using Finset.card_le_univ B
  have hcomp : ((Bᶜ).card : ℝ) = N - b := by rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle, hc]
  have s := Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => h B hB u hu v hv
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at s
  rw [hcomp, hc] at s
  linarith

end Gate.Batch

namespace Gate.Scramble
open Finset BigOperators

/-- One scrambled query: `R x z` the chance that question `x` is shown as `z`, `M z` its largest value over all questions, `L` their sum,
`e z` the chance of an error on view `z`, `τ` the error rate on test views drawn in proportion to `M`. -/
theorem one_query {X Z : Type*} [Fintype Z] (R : X → Z → ℝ) (M e : Z → ℝ) {L τ : ℝ} (hL : 0 < L)
    (he : ∀ z, 0 ≤ e z) (hM : ∀ x z, R x z ≤ M z) (hτ : ∑ z, M z / L * e z = τ) (x : X) :
    ∑ z, R x z * e z ≤ L * τ := by
  rw [← hτ, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have : L * (M z / L * e z) = M z * e z := by field_simp
  rw [this]; exact mul_le_mul_of_nonneg_right (hM x z) (he z)

end Gate.Scramble
