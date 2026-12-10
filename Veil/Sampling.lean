/-
veil: release 46, drawing without replacement with chances that differ (Section S5, "The simulations as checks", "Authorizers"). PROOFS, 9 December 2026.
The statements are those of statements/Sampling_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
A panel drawn uniformly without replacement from a pool, its seats passing an attempt independently with chances that
may differ from seat to seat, passes in full no more often than a panel of independent draws: at most the `k`-th power
of the seats' mean chance (Hoeffding 1963, Theorem 4, for the product), proved through Chebyshev's sum inequality on
the elementary symmetric sums (`draw_mixed_chances_le`); so the escape chance of such a panel is within the formula of
Proposition 7.1 (`drawn_mixed_escape_le`). `Veil.Draws.draw_without_replacement_le` (release 9) is the case of one
common chance for the honest seats. Section S5 of the supplement, "The simulations as checks", "Authorizers".
-/
import Mathlib

open scoped BigOperators
open Finset

namespace Veil.Sampling

variable {ι : Type*} [DecidableEq ι]

/-- The `k`-th elementary symmetric sum of `z` over `s`: the sum, over the `k`-element subsets of `s`, of the products
of `z` over them. Divided by `C(|s|, k)` it is the chance that `k` seats drawn uniformly without replacement from `s`
all pass, seat `i` passing with chance `z i` independently of the others. -/
noncomputable def esymm (z : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ := ∑ T ∈ s.powersetCard k, ∏ i ∈ T, z i

omit [DecidableEq ι] in
/-- (helper) `e_0 = 1`. -/
theorem esymm_zero (z : ι → ℝ) (s : Finset ι) : esymm z s 0 = 1 := by
  simp [esymm, powersetCard_zero]

omit [DecidableEq ι] in
/-- (helper) Sums of products of nonnegative numbers are nonnegative. -/
theorem esymm_nonneg (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (s : Finset ι) (k : ℕ) : 0 ≤ esymm z s k := by
  exact sum_nonneg (fun _ _ => prod_nonneg (fun i _ => hz i))

omit [DecidableEq ι] in
/-- (helper) The empty set has no subset of `k + 1` elements. -/
theorem esymm_empty_succ (z : ι → ℝ) (k : ℕ) : esymm z ∅ (k + 1) = 0 := by
  rw [esymm, powersetCard_eq_empty.mpr (by simp)]
  simp

/-- (helper) Splitting the subsets by whether they hold `i`: for `i ∉ s`,
`e_{k+1}(insert i s) = e_{k+1}(s) + z_i e_k(s)`. -/
theorem esymm_insert (z : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∉ s) (k : ℕ) :
    esymm z (insert i s) (k + 1) = esymm z s (k + 1) + z i * esymm z s k := by
  have hnot : ∀ T ∈ s.powersetCard k, i ∉ T := fun T hT h => hi ((mem_powersetCard.mp hT).1 h)
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert i)) := by
    rw [disjoint_left]
    intro U hU hU'
    obtain ⟨T, _, rfl⟩ := mem_image.mp hU'
    exact hi ((mem_powersetCard.mp hU).1 (mem_insert_self i T))
  have hinj : Set.InjOn (insert i) (s.powersetCard k : Set (Finset ι)) := by
    intro T₁ h₁ T₂ h₂ he
    calc T₁ = (insert i T₁).erase i := (erase_insert (hnot T₁ (mem_coe.mp h₁))).symm
      _ = (insert i T₂).erase i := by rw [he]
      _ = T₂ := erase_insert (hnot T₂ (mem_coe.mp h₂))
  have hp := powersetCard_succ_insert hi k
  simp only [Nat.succ_eq_add_one] at hp
  unfold esymm
  rw [hp, sum_union hdisj, sum_image hinj, mul_sum]
  congr 1
  apply sum_congr rfl
  intro T hT
  rw [prod_insert (hnot T hT)]

/-- (helper) Each `(k + 1)`-subset counted once for each of its members:
`Σ_{i ∈ s} z_i e_k(s ∖ {i}) = (k + 1) e_{k+1}(s)`. -/
theorem sum_mul_esymm_erase (z : ι → ℝ) (s : Finset ι) :
    ∀ k : ℕ, ∑ i ∈ s, z i * esymm z (s.erase i) k = ((k : ℝ) + 1) * esymm z s (k + 1) := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [esymm_empty_succ]
    simp
  | insert a t ha ih =>
    intro k
    have herase : ∀ i ∈ t, (insert a t).erase i = insert a (t.erase i) :=
      fun i hi => erase_insert_of_ne (fun h => ha (h ▸ hi))
    have hna : ∀ i ∈ t, a ∉ t.erase i := fun i _ h => ha (mem_of_mem_erase h)
    rw [sum_insert ha, erase_insert ha]
    have hcongr : ∑ i ∈ t, z i * esymm z ((insert a t).erase i) k =
        ∑ i ∈ t, z i * esymm z (insert a (t.erase i)) k :=
      sum_congr rfl (fun i hi => by rw [herase i hi])
    rw [hcongr]
    cases k with
    | zero =>
      have h0 := ih 0
      rw [esymm_insert z ha 0]
      simp only [esymm_zero] at h0 ⊢
      push_cast at h0 ⊢
      linarith
    | succ k =>
      have h1 := ih (k + 1)
      have h0 := ih k
      have hc2 : ∑ i ∈ t, z i * esymm z (insert a (t.erase i)) (k + 1) =
          ∑ i ∈ t, z i * esymm z (t.erase i) (k + 1) + z a * ∑ i ∈ t, z i * esymm z (t.erase i) k := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        rw [esymm_insert z (hna i hi) k]
        ring
      rw [hc2, h1, h0, esymm_insert z ha (k + 1)]
      push_cast
      ring

/-- (helper) Each `k`-subset avoided by `|s| − k` members: `Σ_{i ∈ s} e_k(s ∖ {i}) = (|s| − k) e_k(s)`. -/
theorem sum_esymm_erase (z : ι → ℝ) (s : Finset ι) :
    ∀ k : ℕ, ∑ i ∈ s, esymm z (s.erase i) k = ((s.card : ℝ) - k) * esymm z s k := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [esymm_empty_succ]
      simp
  | insert a t ha ih =>
    intro k
    have herase : ∀ i ∈ t, (insert a t).erase i = insert a (t.erase i) :=
      fun i hi => erase_insert_of_ne (fun h => ha (h ▸ hi))
    have hna : ∀ i ∈ t, a ∉ t.erase i := fun i _ h => ha (mem_of_mem_erase h)
    rw [sum_insert ha, erase_insert ha, card_insert_of_notMem ha]
    have hcongr : ∑ i ∈ t, esymm z ((insert a t).erase i) k = ∑ i ∈ t, esymm z (insert a (t.erase i)) k :=
      sum_congr rfl (fun i hi => by rw [herase i hi])
    rw [hcongr]
    cases k with
    | zero =>
      simp only [esymm_zero, sum_const, nsmul_eq_mul, mul_one]
      push_cast
      ring
    | succ k =>
      have h1 := ih (k + 1)
      have h0 := ih k
      have hc2 : ∑ i ∈ t, esymm z (insert a (t.erase i)) (k + 1) =
          ∑ i ∈ t, esymm z (t.erase i) (k + 1) + z a * ∑ i ∈ t, esymm z (t.erase i) k := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        rw [esymm_insert z (hna i hi) k]
      rw [hc2, h1, h0, esymm_insert z ha k]
      push_cast
      ring

/-- (helper) For `i ≠ j` in `s`: `e_{k+1}(s ∖ {i}) − e_{k+1}(s ∖ {j}) = (z_j − z_i) e_k(s ∖ {i, j})`. -/
theorem esymm_erase_sub (z : ι → ℝ) {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (k : ℕ) :
    esymm z (s.erase i) (k + 1) - esymm z (s.erase j) (k + 1) =
      (z j - z i) * esymm z ((s.erase i).erase j) k := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hij, hi⟩
  have e1 : s.erase i = insert j ((s.erase i).erase j) := (insert_erase hj').symm
  have e2 : s.erase j = insert i ((s.erase i).erase j) := by
    rw [erase_right_comm]
    exact (insert_erase hi').symm
  have nj : j ∉ (s.erase i).erase j := fun h => (mem_erase.mp h).1 rfl
  have ni : i ∉ (s.erase i).erase j := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  calc esymm z (s.erase i) (k + 1) - esymm z (s.erase j) (k + 1)
      = esymm z (insert j ((s.erase i).erase j)) (k + 1) - esymm z (insert i ((s.erase i).erase j)) (k + 1) := by
        rw [← e1, ← e2]
    _ = (z j - z i) * esymm z ((s.erase i).erase j) k := by
        rw [esymm_insert z nj k, esymm_insert z ni k]
        ring

/-- (helper) Chebyshev's sum inequality for the deletion sums: for `z ≥ 0`,
`|s| Σ_i e_k(s ∖ {i}) z_i ≤ (Σ_i e_k(s ∖ {i}))(Σ_i z_i)`, since a larger `z_i` leaves a smaller `e_k(s ∖ {i})`. -/
theorem card_mul_sum_le (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (s : Finset ι) (k : ℕ) :
    (s.card : ℝ) * ∑ i ∈ s, esymm z (s.erase i) k * z i ≤
      (∑ i ∈ s, esymm z (s.erase i) k) * ∑ i ∈ s, z i := by
  apply AntivaryOn.card_mul_sum_le_sum_mul_sum
  intro i hi j hj hlt
  have hij : i ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  cases k with
  | zero => simp [esymm_zero]
  | succ k =>
    have hd := esymm_erase_sub z (mem_coe.mp hi) (mem_coe.mp hj) hij k
    have hn := esymm_nonneg z hz ((s.erase i).erase j) k
    nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) hn]

/-- (helper) The ratio step: `|s| (k + 1) e_{k+1}(s) ≤ (|s| − k) e_k(s) Σ_{i ∈ s} z_i`. -/
theorem esymm_step (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (s : Finset ι) (k : ℕ) :
    (s.card : ℝ) * (((k : ℝ) + 1) * esymm z s (k + 1)) ≤ ((s.card : ℝ) - k) * esymm z s k * ∑ i ∈ s, z i := by
  have h := card_mul_sum_le z hz s k
  rw [sum_esymm_erase z s k] at h
  have e : ∑ i ∈ s, esymm z (s.erase i) k * z i = ((k : ℝ) + 1) * esymm z s (k + 1) := by
    rw [← sum_mul_esymm_erase z s k]
    apply sum_congr rfl
    intro i _
    ring
  rw [e] at h
  exact h

/-- (helper) `e_k(s) ≤ C(|s|, k) m^k` for `k ≤ |s|`, `m` the mean of `z` over a nonempty `s`. -/
theorem esymm_le_choose_mul_pow (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (s : Finset ι) (hs : 0 < s.card) :
    ∀ k, k ≤ s.card → esymm z s k ≤ (s.card.choose k : ℝ) * ((∑ i ∈ s, z i) / s.card) ^ k := by
  have hn0 : (0 : ℝ) < s.card := by exact_mod_cast hs
  have hm0 : 0 ≤ (∑ i ∈ s, z i) / s.card := div_nonneg (sum_nonneg (fun i _ => hz i)) hn0.le
  have hne : (s.card : ℝ) ≠ 0 := hn0.ne'
  have hsum : ∑ i ∈ s, z i = (s.card : ℝ) * ((∑ i ∈ s, z i) / s.card) := by
    rw [mul_div_assoc']
    exact (mul_div_cancel_left₀ _ hne).symm
  intro k
  induction k with
  | zero =>
    intro _
    simp [esymm_zero]
  | succ k ih =>
    intro hk
    have hk' : k < s.card := by omega
    have ihk := ih (by omega)
    have hstep := esymm_step z hz s k
    rw [hsum] at hstep
    have hnk : (0 : ℝ) ≤ (s.card : ℝ) - k := by
      have : (k : ℝ) < s.card := by exact_mod_cast hk'
      linarith
    have hch : ((s.card.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = (s.card.choose k : ℝ) * ((s.card : ℝ) - k) := by
      have h := Nat.choose_succ_right_eq s.card k
      have h' : ((s.card.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((s.card.choose k * (s.card - k) : ℕ) : ℝ) := by
        rw [h]
      push_cast [Nat.cast_sub hk'.le] at h'
      exact h'
    set m := (∑ i ∈ s, z i) / s.card with hm
    have h2 : ((s.card : ℝ) - k) * esymm z s k * ((s.card : ℝ) * m) ≤
        ((s.card : ℝ) - k) * ((s.card.choose k : ℝ) * m ^ k) * ((s.card : ℝ) * m) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hn0.le hm0)
      exact mul_le_mul_of_nonneg_left ihk hnk
    have h3 : (s.card : ℝ) * (((k : ℝ) + 1) * esymm z s (k + 1)) ≤
        (s.card : ℝ) * (((k : ℝ) + 1) * ((s.card.choose (k + 1) : ℝ) * m ^ (k + 1))) := by
      calc (s.card : ℝ) * (((k : ℝ) + 1) * esymm z s (k + 1))
          ≤ ((s.card : ℝ) - k) * esymm z s k * ((s.card : ℝ) * m) := hstep
        _ ≤ ((s.card : ℝ) - k) * ((s.card.choose k : ℝ) * m ^ k) * ((s.card : ℝ) * m) := h2
        _ = (s.card : ℝ) * (((k : ℝ) + 1) * ((s.card.choose (k + 1) : ℝ) * m ^ (k + 1))) := by
          linear_combination (-((s.card : ℝ) * m ^ (k + 1))) * hch
    have h4 := le_of_mul_le_mul_left h3 hn0
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact le_of_mul_le_mul_left h4 hk1

/-- **Drawing without replacement passes no more often than drawing independently, whatever each seat's chance (Section S5, "The simulations as checks", "Authorizers").**
Let the seats of a pool be the finite type `ι`, seat `i` passing an attempt with chance `z i ≥ 0`, independently of
the others (an adversarial seat with chance `1`, an honest one with the chance that it misses). A panel of `k` seats
drawn uniformly without replacement passes the attempt in full with chance equal to the mean, over the `k`-element
sets of seats, of the products of their pass chances. That mean is at most `ρ^k`, `ρ` the mean pass chance of a seat,
which is the chance that `k` seats drawn independently all pass (Hoeffding 1963, Theorem 4, for this function). -/
theorem draw_mixed_chances_le {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → ℝ) (hz : ∀ i, 0 ≤ z i)
    (k : ℕ) (hk : k ≤ Fintype.card κ) :
    (∑ T ∈ (univ : Finset κ).powersetCard k, ∏ i ∈ T, z i) / ((Fintype.card κ).choose k : ℝ) ≤
      ((∑ i, z i) / Fintype.card κ) ^ k := by
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [powersetCard_zero]
  · have h := esymm_le_choose_mul_pow z hz univ (by simpa using hpos) k (by simpa using hk)
    have hc : (0 : ℝ) < ((Fintype.card κ).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    rw [div_le_iff₀ hc]
    simp only [card_univ] at h
    unfold esymm at h
    linarith [mul_comm ((Fintype.card κ).choose k : ℝ) (((∑ i, z i) / Fintype.card κ) ^ k)]

/-- **The escape chance of a panel drawn without replacement is within the formula (Section S5, "The simulations as checks", "Authorizers").**
With blind rounds of chance `s ∈ [0, 1]`, the escape chance `s + (1 − s)·P` of a panel of `k` seats drawn uniformly
without replacement, `P` the chance that all `k` pass, is at most `s + (1 − s)ρ^k` (Proposition 7.1), `ρ` the mean
pass chance of a seat. -/
theorem drawn_mixed_escape_le {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → ℝ) (hz : ∀ i, 0 ≤ z i) (s : ℝ)
    (hs1 : s ≤ 1) (k : ℕ) (hk : k ≤ Fintype.card κ) :
    s + (1 - s) * ((∑ T ∈ (univ : Finset κ).powersetCard k, ∏ i ∈ T, z i) / ((Fintype.card κ).choose k : ℝ)) ≤
      s + (1 - s) * ((∑ i, z i) / Fintype.card κ) ^ k := by
  have h := draw_mixed_chances_le z hz k hk
  have h1 : 0 ≤ 1 - s := by linarith
  have h2 := mul_le_mul_of_nonneg_left h h1
  linarith

end Veil.Sampling
