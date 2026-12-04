/-
veil: caps from the veil (V2). PROOFS, 4 December 2026.
The statements are those of statements/Caps_Statements.lean, word for word.
Parties form a finite type `ι`; `e p` is party `p`'s exposure at the bottleneck in one round. An adversary may hold
any `m` parties, and a record does not tell which (mimicry), so what matters is what every set of `m` parties holds.
-/
import Mathlib

open scoped BigOperators

namespace Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Helper lemmas (proofs only) -/

/-- (helper) Averaging inside a finset: if `m ≤ S.card`, some `A ⊆ S` with `m` elements has
`m · Σ_S e ≤ S.card · Σ_A e` (take the `m` largest; built by removing a smallest element). -/
theorem exists_subset_avg (e : ι → ℝ) (m : ℕ) : ∀ (k : ℕ) (S : Finset ι), S.card = k → m ≤ k →
    ∃ A ⊆ S, A.card = m ∧ (m : ℝ) * ∑ p ∈ S, e p ≤ (S.card : ℝ) * ∑ p ∈ A, e p := by
  intro k
  induction k with
  | zero =>
    intro S hS hm
    have hm0 : m = 0 := by omega
    refine ⟨∅, Finset.empty_subset _, by simp [hm0], by simp [hm0]⟩
  | succ k ih =>
    intro S hS hm
    rcases Nat.lt_or_ge k m with hlt | hge
    · have hmk : m = S.card := by omega
      exact ⟨S, Finset.Subset.refl _, hmk.symm, by rw [hmk]⟩
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S e hne
      have hcard : (S.erase p).card = k := by rw [Finset.card_erase_of_mem hp]; omega
      obtain ⟨A, hAS, hAc, hAv⟩ := ih (S.erase p) hcard hge
      refine ⟨A, hAS.trans (Finset.erase_subset p S), hAc, ?_⟩
      have hsum : ∑ q ∈ S, e q = e p + ∑ q ∈ S.erase p, e q := (Finset.add_sum_erase S e hp).symm
      have hA_ge : (m : ℝ) * e p ≤ ∑ q ∈ A, e q := by
        have h1 : ∑ _q ∈ A, e p ≤ ∑ q ∈ A, e q :=
          Finset.sum_le_sum fun q hq => hmin q (Finset.mem_of_mem_erase (hAS hq))
        simpa [Finset.sum_const, hAc, nsmul_eq_mul] using h1
      rw [hcard] at hAv
      have hSc : (S.card : ℝ) = (k : ℝ) + 1 := by rw [hS]; push_cast; ring
      rw [hsum, hSc]
      nlinarith

/-- (helper) Every element of a finset `A` with `e ≤ θ` on `A` gives `Σ_A e ≤ A.card · θ`. -/
theorem sum_le_card_mul (e : ι → ℝ) (θ : ℝ) (A : Finset ι) (h : ∀ p ∈ A, e p ≤ θ) :
    ∑ p ∈ A, e p ≤ (A.card : ℝ) * θ := by
  calc ∑ p ∈ A, e p ≤ ∑ _p ∈ A, θ := Finset.sum_le_sum h
    _ = (A.card : ℝ) * θ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **V2(b), a cap bounds every coalition.** If every party's exposure is at most `θ ≥ 0`, any set of at most `m`
parties holds at most `m·θ` together. -/
theorem coalition_le_of_cap (e : ι → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (hcap : ∀ p, e p ≤ θ) (m : ℕ) (A : Finset ι)
    (hA : A.card ≤ m) : ∑ p ∈ A, e p ≤ m * θ := by
  calc ∑ p ∈ A, e p ≤ (A.card : ℝ) * θ := sum_le_card_mul e θ A fun p _ => hcap p
    _ ≤ (m : ℝ) * θ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hθ

/-- **Averaging.** For `m` at most the number `n` of parties, some set of exactly `m` parties holds at least the
share `m/n` of all exposure: `m · Σ_p e p ≤ n · Σ_{p ∈ A} e p`. So the `m` largest exposures, which an adversary
holding `m` parties may hold, are together at least `m/n` of the total. -/
theorem exists_card_avg (e : ι → ℝ) (m : ℕ) (hm : m ≤ Fintype.card ι) :
    ∃ A : Finset ι, A.card = m ∧ (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * ∑ p ∈ A, e p := by
  obtain ⟨A, _, hAc, hAv⟩ := exists_subset_avg e m _ Finset.univ rfl (by simpa using hm)
  exact ⟨A, hAc, by simpa using hAv⟩

/-- **V2(c), the common cap is best for total work.** If every set of exactly `m` parties holds at most `m·θ`, with
`0 < m ≤ n`, then the total exposure is at most `n·θ`, which the common cap `θ` attains. -/
theorem total_le_of_coalitions (e : ι → ℝ) (θ : ℝ) (m : ℕ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (htop : ∀ A : Finset ι, A.card = m → ∑ p ∈ A, e p ≤ m * θ) :
    ∑ p, e p ≤ (Fintype.card ι : ℝ) * θ := by
  obtain ⟨A, hAc, hAv⟩ := exists_card_avg e m hm
  have hA := htop A hAc
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have h1 : (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * (m * θ) :=
    hAv.trans (mul_le_mul_of_nonneg_left hA hn)
  have h2 : (m : ℝ) * ∑ p, e p ≤ (m : ℝ) * ((Fintype.card ι : ℝ) * θ) := by linarith
  exact le_of_mul_le_mul_left h2 hm' 

/-- **V2(c), the common cap is best for the worst-off party.** Under the same premise, some party's exposure is at
most `θ`, which the common cap gives every party. -/
theorem exists_le_of_coalitions (e : ι → ℝ) (θ : ℝ) (m : ℕ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (htop : ∀ A : Finset ι, A.card = m → ∑ p ∈ A, e p ≤ m * θ) :
    ∃ p, e p ≤ θ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨A, -, hAc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa using hm)
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : ∑ _p ∈ A, θ < ∑ p ∈ A, e p := Finset.sum_lt_sum_of_nonempty hne fun p _ => hcon p
  have := htop A hAc
  simp [Finset.sum_const, hAc, nsmul_eq_mul] at hlt
  linarith

/-- **V2(c) together.** For `0 < m ≤ n`, the common cap `θ` meets the premise, and no allocation that meets it has a
larger total or a larger least exposure. -/
theorem common_cap_optimal (θ : ℝ) (m : ℕ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) :
    (∀ A : Finset ι, A.card = m → ∑ _p ∈ A, θ ≤ m * θ) ∧
    ∀ e : ι → ℝ, (∀ A : Finset ι, A.card = m → ∑ p ∈ A, e p ≤ m * θ) →
      ∑ p, e p ≤ ∑ _p : ι, θ ∧ ∃ p, e p ≤ θ := by
  refine ⟨fun A hA => by simp [Finset.sum_const, hA, nsmul_eq_mul], fun e he => ⟨?_, ?_⟩⟩
  · have := total_le_of_coalitions e θ m hm0 hm he
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  · exact exists_le_of_coalitions e θ m hm0 hm he

/-- **V2(d), with demands.** Let `D p` be party `p`'s demand and give each party `min (D p) θ`, with `θ ≥ 0`. Suppose
that `θ` is tight: some set `K` of at most `m` parties holds at least `X` under that allocation, with `0 < m`. Then
every allocation `e ≤ D` under which every set of at most `m` parties holds at most `X` has a total no larger than
that of the common cap. -/
theorem demand_cap_optimal (D e : ι → ℝ) (θ X : ℝ) (m : ℕ) (hθ : 0 ≤ θ) (hm0 : 0 < m)
    (he : ∀ p, e p ≤ D p)
    (hfeas : ∀ A : Finset ι, A.card ≤ m → ∑ p ∈ A, e p ≤ X)
    (K : Finset ι) (hK : K.card ≤ m) (htight : X ≤ ∑ p ∈ K, min (D p) θ) :
    ∑ p, e p ≤ ∑ p, min (D p) θ := by
  classical
  set x : ι → ℝ := fun p => min (D p) θ with hxdef
  set U : Finset ι := Finset.univ.filter (fun p => x p < e p) with hUdef
  have hxle : ∀ p, x p ≤ θ := fun p => min_le_right _ _
  have hUx : ∀ p ∈ U, x p = θ := by
    intro p hp
    have hlt : x p < e p := (Finset.mem_filter.mp hp).2
    have hθD : θ ≤ D p := by
      by_contra hc; push Not at hc
      have h1 : x p = D p := min_eq_left hc.le
      have h2 := he p; linarith
    exact min_eq_right hθD
  have hUc : ∀ p ∉ U, e p ≤ x p := by
    intro p hp
    by_contra hc; push Not at hc
    exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc⟩)
  have hSUx : ∑ p ∈ U, x p = (U.card : ℝ) * θ := by
    rw [Finset.sum_congr rfl hUx]; simp [Finset.sum_const, nsmul_eq_mul]
  have hKx : X ≤ (K.card : ℝ) * θ := htight.trans (sum_le_card_mul x θ K fun p _ => hxle p)
  have hXm : X ≤ (m : ℝ) * θ := hKx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hθ)
  have hcompl : ∀ (A : Finset ι), (∀ p ∈ Aᶜ, p ∉ U) → ∑ p ∈ Aᶜ, e p ≤ ∑ p ∈ Aᶜ, x p :=
    fun A hA => Finset.sum_le_sum fun p hp => hUc p (hA p hp)
  rcases Nat.lt_or_ge (U.card) m with hum | hmu
  · -- fewer than m parties exceed the common cap
    set B : Finset ι := K \ U with hBdef
    have hBK : B.card + (K ∩ U).card = K.card := Finset.card_sdiff_add_card_inter K U
    have hUK : (U \ K).card + (U ∩ K).card = U.card := Finset.card_sdiff_add_card_inter U K
    have hinter : (K ∩ U).card = (U ∩ K).card := by rw [Finset.inter_comm]
    obtain ⟨r, hr_le, hr_ge, hr_m⟩ : ∃ r : ℕ, r ≤ B.card ∧ B.card ≤ r + (U \ K).card ∧ U.card + r ≤ m := by
      rcases le_total B.card (m - U.card) with hc | hc
      · exact ⟨B.card, le_rfl, by omega, by omega⟩
      · exact ⟨m - U.card, hc, by omega, by omega⟩
    obtain ⟨K₂, hK₂B, hK₂c⟩ := Finset.exists_subset_card_eq hr_le
    have hdisj : Disjoint U K₂ :=
      Finset.disjoint_of_subset_right hK₂B Finset.disjoint_sdiff
    -- what K holds under x
    have hKsplit : ∑ p ∈ K, x p = ∑ p ∈ K ∩ U, x p + ∑ p ∈ B, x p :=
      (Finset.sum_inter_add_sum_sdiff K U x).symm
    have hKU : ∑ p ∈ K ∩ U, x p = ((K ∩ U).card : ℝ) * θ := by
      rw [Finset.sum_congr rfl fun p hp => hUx p (Finset.mem_inter.mp hp).2]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hBsplit : ∑ p ∈ B, x p = ∑ p ∈ K₂, x p + ∑ p ∈ B \ K₂, x p :=
      by
      have hs : ∑ p ∈ B \ K₂, x p + ∑ p ∈ K₂, x p = ∑ p ∈ B, x p := Finset.sum_sdiff hK₂B
      linarith
    have hBrest : ∑ p ∈ B \ K₂, x p ≤ ((B \ K₂).card : ℝ) * θ := sum_le_card_mul x θ _ fun p _ => hxle p
    have hBK₂ : (B \ K₂).card = B.card - r := by rw [Finset.card_sdiff_of_subset hK₂B, hK₂c]
    have hcardR : ((B \ K₂).card : ℝ) ≤ ((U \ K).card : ℝ) := by
      rw [hBK₂]; exact_mod_cast (by omega : B.card - r ≤ (U \ K).card)
    have hUcard : (U.card : ℝ) = ((U \ K).card : ℝ) + ((K ∩ U).card : ℝ) := by
      rw [hinter]; exact_mod_cast hUK.symm
    have hXle : X ≤ (U.card : ℝ) * θ + ∑ p ∈ K₂, x p := by
      have := mul_le_mul_of_nonneg_right hcardR hθ
      rw [hUcard]; linarith
    -- feasibility on U ∪ K₂
    have hcardA : (U ∪ K₂).card ≤ m := by rw [Finset.card_union_of_disjoint hdisj, hK₂c]; omega
    have hfe := hfeas (U ∪ K₂) hcardA
    rw [Finset.sum_union hdisj] at hfe
    have hout : ∀ p ∈ (U ∪ K₂)ᶜ, p ∉ U := fun p hp hpU =>
      (Finset.mem_compl.mp hp) (Finset.mem_union_left _ hpU)
    have hrest := hcompl (U ∪ K₂) hout
    have he_tot := Finset.sum_add_sum_compl (U ∪ K₂) e
    have hx_tot := Finset.sum_add_sum_compl (U ∪ K₂) x
    rw [Finset.sum_union hdisj] at he_tot hx_tot
    rw [← he_tot, ← hx_tot, hSUx]
    linarith
  · -- at least m parties exceed it
    obtain ⟨A, hAU, hAc, hAv⟩ := exists_subset_avg e m U.card U rfl hmu
    have hA := hfeas A hAc.le
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    have hu0 : (0 : ℝ) ≤ U.card := by positivity
    have h1 : (m : ℝ) * ∑ p ∈ U, e p ≤ (U.card : ℝ) * ((m : ℝ) * θ) :=
      hAv.trans (mul_le_mul_of_nonneg_left (hA.trans hXm) hu0)
    have h2 : ∑ p ∈ U, e p ≤ (U.card : ℝ) * θ := by
      have h3 : (m : ℝ) * ∑ p ∈ U, e p ≤ (m : ℝ) * ((U.card : ℝ) * θ) := by linarith
      exact le_of_mul_le_mul_left h3 hm'
    have hout : ∀ p ∈ Uᶜ, p ∉ U := fun p hp => Finset.mem_compl.mp hp
    have hrest := hcompl U hout
    have he_tot := Finset.sum_add_sum_compl U e
    have hx_tot := Finset.sum_add_sum_compl U x
    rw [← he_tot, ← hx_tot, hSUx]
    linarith

end Veil
