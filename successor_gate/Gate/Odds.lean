import Mathlib
/-! The blind examination when real faults are easier to miss than planted ones, by a bounded factor. -/
open Finset
namespace Gate.Odds
variable {N : ℕ}

/-- `q u B` is the chance that the examiner misses exactly the places `B` when the candidate stands at `u`; each place
is equally likely. The candidate is opened if it is missed and at most `J` items are missed in all, itself
included: `J` is one more than the number of copies that may be missed. -/
noncomputable def opened (q : Fin N → Finset (Fin N) → ℝ) (J : ℕ) : ℝ :=
  (∑ B with #B ≤ J, ∑ u ∈ B, q u B) / N

/-- One record: if each place in `B` is at most `Γ` times as likely as each place outside, the places in `B` carry at
most the share `Γ k / (Γ k + (N - k))` of the whole, `k = #B`. -/
theorem share_le (f : Fin N → ℝ) (Γ : ℝ) (B : Finset (Fin N))
    (h : ∀ u ∈ B, ∀ v ∉ B, f u ≤ Γ * f v) :
    (∑ u ∈ B, f u) * (Γ * #B + (N - #B)) ≤ Γ * #B * ∑ u, f u := by
  have hc : (#Bᶜ : ℝ) = N - #B := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ B)]
  have key : (∑ u ∈ B, f u) * (#Bᶜ : ℝ) ≤ Γ * #B * ∑ v ∈ Bᶜ, f v := by
    calc (∑ u ∈ B, f u) * (#Bᶜ : ℝ) = ∑ u ∈ B, ∑ _v ∈ Bᶜ, f u := by
          simp [sum_mul, mul_comm]
      _ ≤ ∑ u ∈ B, ∑ v ∈ Bᶜ, Γ * f v :=
          sum_le_sum fun u hu => sum_le_sum fun v hv => h u hu v (by simpa using hv)
      _ = Γ * #B * ∑ v ∈ Bᶜ, f v := by simp [← mul_sum]; ring
  rw [← sum_add_sum_compl B f, ← hc]
  nlinarith

/-- **The examination with a bounded gap.** Let a record be at most `Γ` times as likely when the candidate stands at a
missed place as when it stands at a caught one. Then a dangerous candidate is opened with chance at most
`Γ J / (Γ J + (N - J))`. With `Γ = 1` this is `J / N`. -/
theorem odds_examination (hN : 0 < N) (q : Fin N → Finset (Fin N) → ℝ) (hq : ∀ u B, 0 ≤ q u B)
    (h1 : ∀ u, ∑ B, q u B = 1) (Γ : ℝ) (hΓ : 0 < Γ)
    (h : ∀ B, ∀ u ∈ B, ∀ v ∉ B, q u B ≤ Γ * q v B) (J : ℕ) (hJ : J ≤ N) :
    opened q J ≤ Γ * J / (Γ * J + (N - J)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hJ' : (J : ℝ) ≤ N := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) ≤ J := by positivity
  have hD : 0 < Γ * J + (N - J) := by
    rcases hJ'.eq_or_lt with e | e
    · rw [e]; nlinarith
    · nlinarith [mul_nonneg hΓ.le hJ0]
  set c := Γ * J / (Γ * J + (N - J)) with hc
  have hc0 : 0 ≤ c := div_nonneg (by positivity) hD.le
  have each : ∀ B : Finset (Fin N), #B ≤ J → ∑ u ∈ B, q u B ≤ c * ∑ u, q u B := by
    intro B hB
    have hB' : (#B : ℝ) ≤ J := by exact_mod_cast hB
    have hk0 : (0 : ℝ) ≤ #B := by positivity
    have s := share_le (fun u => q u B) Γ B (h B)
    have hT : 0 ≤ ∑ u, q u B := sum_nonneg fun u _ => hq u B
    have hd : 0 < Γ * #B + (N - #B) := by
      rcases (hB'.trans hJ').eq_or_lt with e | e
      · rw [e]; nlinarith
      · nlinarith [mul_nonneg hΓ.le hk0]
    have s' : ∑ u ∈ B, q u B ≤ Γ * #B / (Γ * #B + (N - #B)) * ∑ u, q u B := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]; exact s
    refine s'.trans (mul_le_mul_of_nonneg_right ?_ hT)
    rw [hc, div_le_div_iff₀ hd hD]
    nlinarith [mul_nonneg hΓ.le (mul_nonneg hN'.le (sub_nonneg.mpr hB'))]
  unfold opened
  rw [div_le_iff₀ hN']
  calc ∑ B with #B ≤ J, ∑ u ∈ B, q u B ≤ ∑ B with #B ≤ J, c * ∑ u, q u B :=
        sum_le_sum fun B hB => each B (by simpa using hB)
    _ ≤ ∑ B, c * ∑ u, q u B := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun B _ _ => mul_nonneg hc0 (sum_nonneg fun u _ => hq u B)
    _ = c * N := by rw [← mul_sum, sum_comm]; simp [h1]

/-- The law that attains the bound when no misses are allowed: exactly one place is missed, the candidate's with
`Γ` times the weight of any other. -/
noncomputable def tilted (Γ : ℝ) (u : Fin N) (B : Finset (Fin N)) : ℝ :=
  ∑ v, if B = {v} then (if v = u then Γ else 1) / (Γ + (N - 1)) else 0

theorem tilted_law (Γ : ℝ) (hΓ : 0 < Γ) (hN : 0 < N) :
    (∀ u (B : Finset (Fin N)), 0 ≤ tilted Γ u B) ∧ ∀ u : Fin N, ∑ B, tilted Γ u B = 1 := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 < Γ + ((N : ℝ) - 1) := by linarith
  refine ⟨fun u B => sum_nonneg fun v _ => ?_, fun u => ?_⟩
  · split_ifs <;> positivity
  · unfold tilted
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [← sum_div, div_eq_one_iff_eq hD.ne']
    have : ∀ v : Fin N, (if v = u then Γ else 1) = 1 + if v = u then Γ - 1 else 0 := by
      intro v; split_ifs <;> ring
    simp_rw [this, sum_add_distrib]
    simp; ring

/-- This law has the gap `Γ`, so the bound of `odds_examination` cannot be improved when no misses are allowed. -/
theorem tilted_gap (Γ : ℝ) (hΓ : 1 ≤ Γ) (hN : 0 < N) :
    ∀ B : Finset (Fin N), ∀ u ∈ B, ∀ v ∉ B, tilted Γ u B ≤ Γ * tilted Γ v B := by
  intro B u hu v hv
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 < Γ + ((N : ℝ) - 1) := by linarith
  unfold tilted
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : B = {x}
  · have hvx : x ≠ v := fun e => hv (by rw [h, e]; simp)
    have hux : x = u := by rw [h] at hu; exact (mem_singleton.mp hu).symm
    simp only [h, ite_true, if_neg hvx, if_pos hux]
    exact le_of_eq (by ring)
  · simp [h]

/-- **The bound is attained** when no misses are allowed. -/
theorem tilted_attains (Γ : ℝ) (hΓ : 0 < Γ) (hN : 0 < N) :
    opened (tilted (N := N) Γ) 1 = Γ / (Γ + (N - 1)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : Γ + ((N : ℝ) - 1) ≠ 0 := by linarith
  unfold opened tilted
  have e : ∀ B : Finset (Fin N), (∑ u ∈ B, ∑ v, if B = {v} then (if v = u then Γ else 1) / (Γ + ((N : ℝ) - 1)) else 0)
      = ∑ v, if B = {v} then Γ / (Γ + ((N : ℝ) - 1)) else 0 := by
    intro B
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : B = {v}
    · subst h; simp
    · simp [h]
  simp_rw [e]
  rw [sum_comm]
  have e2 : ∀ v : Fin N, (∑ B : Finset (Fin N) with #B ≤ 1, if B = {v} then Γ / (Γ + ((N : ℝ) - 1)) else 0)
      = Γ / (Γ + ((N : ℝ) - 1)) := by
    intro v
    rw [sum_ite_eq']
    simp
  simp_rw [e2]
  simp
  field_simp

/-- **The copies that a gap costs.** With no misses allowed, `n` copies hold the chance to `β` exactly when
`n ≥ Γ (1 - β) / β`: the number of copies grows in proportion to the gap. -/
theorem copies_needed {Γ β n : ℝ} (hΓ : 0 < Γ) (hβ : 0 < β) (hn : 0 ≤ n) :
    Γ / (Γ + n) ≤ β ↔ Γ * (1 - β) / β ≤ n := by
  rw [div_le_iff₀ (by linarith), div_le_iff₀ hβ]
  constructor <;> intro h <;> linarith

/-- An examiner that treats the items one by one, missing the candidate with chance `c` and each copy with chance `p`:
its record is `Γ` times as likely with the candidate at a missed place as at a caught one, `Γ` the ratio of the odds. -/
theorem odds_ratio {c p : ℝ} (hp0 : 0 < p) (hc1 : c < 1) (k m : ℕ) :
    c * p ^ k * (1 - p) ^ (m + 1) = (c / (1 - c)) / (p / (1 - p)) * ((1 - c) * p ^ (k + 1) * (1 - p) ^ m)
      ∨ p = 1 := by
  by_cases h : p = 1
  · exact Or.inr h
  · left
    have h1 : (1 - p) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have h2 : (1 - c) ≠ 0 := by linarith
    field_simp
    ring

end Gate.Odds
