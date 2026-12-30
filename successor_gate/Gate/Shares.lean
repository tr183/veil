import Mathlib

/-! Renewed shares (Section 8).  `m` holders, a fresh sharing of the key every hour, threshold `k`.  Time runs through phases:
phase `2t` is hour `t`, phase `2t+1` the renewal between the hours `t` and `t+1`.  `broken p ω`: the holders that are in the
thief's power at some moment of phase `p`.  Cryptography is used only as the premise `secret`: the shares and messages are
worth nothing unless the thief holds `k` shares of one hour. -/
namespace Gate.Shares
open Finset MeasureTheory
open scoped ENNReal

variable {Ω : Type*} {m : ℕ}

/-- The holders whose share of hour `t` the thief gets: broken into in hour `t`, or during the renewal before or after it. -/
def held (broken : ℕ → Ω → Finset (Fin m)) (t : ℕ) (ω : Ω) : Finset (Fin m) :=
  broken (2 * t) ω ∪ broken (2 * t + 1) ω ∪ (if t = 0 then ∅ else broken (2 * t - 1) ω)

/-- A holder broken into during a renewal counts for the hour before and for the hour after. -/
theorem renewal_counts_twice (broken : ℕ → Ω → Finset (Fin m)) (t : ℕ) (ω : Ω) :
    broken (2 * t + 1) ω ⊆ held broken t ω ∧ broken (2 * t + 1) ω ⊆ held broken (t + 1) ω := by
  constructor <;> intro x hx
  · simp [held, hx]
  · have : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
    simp [held, this, hx]

/-- The holders in `K` *come to be* all in the thief's power in hour `t`: they are now, and were not the hour before. -/
def comes (broken : ℕ → Ω → Finset (Fin m)) (K : Finset (Fin m)) (t : ℕ) : Set Ω :=
  {ω | K ⊆ held broken t ω ∧ ∀ s, t = s + 1 → ¬ K ⊆ held broken s ω}

/-- **The union bound.**  If any `k` given holders come to be all in the thief's power in any given hour with chance at most `q`,
then he gets the key from the shares within `T` hours with chance at most `T * binom(m,k) * q`.  The break-ins may depend on
each other in any way.  Before the first hour nobody is held, so for hour 0 "come to be" means "are". -/
theorem renewed [MeasurableSpace Ω] (μ : Measure Ω) (broken : ℕ → Ω → Finset (Fin m)) (k T : ℕ) (q : ℝ≥0∞) (gets : Set Ω)
    (secret : ∀ ω ∈ gets, ∃ t < T, k ≤ (held broken t ω).card)
    (hq : ∀ K : Finset (Fin m), K.card = k → ∀ t < T, μ (comes broken K t) ≤ q) : μ gets ≤ T * m.choose k * q := by
  classical
  have sub : gets ⊆ ⋃ x ∈ range T ×ˢ powersetCard k (univ : Finset (Fin m)), comes broken x.2 x.1 := by
    intro ω hω
    obtain ⟨t, ht, hk⟩ := secret ω hω
    obtain ⟨K, hK, hc⟩ := exists_subset_card_eq hk
    have ex : ∃ t, K ⊆ held broken t ω := ⟨t, hK⟩
    refine Set.mem_iUnion₂.2 ⟨(Nat.find ex, K), mem_product.2 ⟨mem_range.2 (lt_of_le_of_lt (Nat.find_min' ex hK) ht),
      mem_powersetCard.2 ⟨subset_univ _, hc⟩⟩, Nat.find_spec ex, fun s hs => Nat.find_min ex ?_⟩
    show s < Nat.find ex
    have hs' : Nat.find ex = s + 1 := hs
    omega
  calc μ gets ≤ ∑ x ∈ range T ×ˢ powersetCard k (univ : Finset (Fin m)), μ (comes broken x.2 x.1) :=
        (measure_mono sub).trans (measure_biUnion_finset_le _ _)
    _ ≤ (range T ×ˢ powersetCard k (univ : Finset (Fin m))).card • q := by
        refine sum_le_card_nsmul _ _ _ fun x hx => ?_
        obtain ⟨h1, h2⟩ := mem_product.1 hx
        exact hq x.2 (mem_powersetCard.1 h2).2 x.1 (mem_range.1 h1)
    _ = _ := by rw [card_product, card_range, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl

end Gate.Shares
