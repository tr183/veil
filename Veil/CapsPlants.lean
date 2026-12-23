/-
veil: release 55, caps and plants, complements inside a seat and substitutes across seats (Proposition 10.29(a)).
PROOFS, 22 December 2026.
The statements are those of statements/CapsPlants_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Advise

/-!
# Veil.CapsPlants: caps and plants are not always complements

A correction to Proposition 10.29(a) of version 4. The charge of one class is `γ (s ⊕ ρ ^ k)`, with `ρ = q ⊕ u` the
chance that one seat passes an attempt: `q` is what the caps leave, `u` is `1 - d`, what the plants leave, `s` is the
floor that checks for other reasons lower, `k` the seats, and `γ` the potency. Version 4 says that caps and plants are
complements. They are inside one seat, and they are substitutes across two seats; a cap or a plant moves every seat at
once, so the sign is that of the sum.

1. `caps_plants_substitutes`, `caps_plants_substitutes_strict`: substitutes when `ρ ≤ (k - 1)/k` before the two
   improvements.
2. `caps_plants_complements`, `caps_plants_complements_strict`: complements when `(k - 1)/k ≤ ρ` after both. With one
   seat this is every case (`one_seat`).
3. `example_two_seats`, `v4_clause_false`, `crossing_either_sign`: the clause is false for every `k ≥ 2`, and when `ρ`
   crosses `(k - 1)/k` either sign occurs. `two_seats_criterion`: with two seats, the pass chance at the midpoints
   decides.
4. `charge_substitutes`, `charge_complements`: the same signs for the whole charge.
5. `potency_and_checks`: potency is a substitute for every other safeguard, and checks are complements to seats, caps,
   and plants, for every `k`. `below_the_turn`, `above_the_turn`: inside the panel, seats, caps, and plants are
   substitutes pairwise below the turn and complements pairwise above it.
6. `cap_seat_substitutes`, `cap_seat_complements`: the sign rule for a better pass chance and `m` more seats, which
   version 4 states for `m = 1` and proves in the text only.
7. `caps_plants_not_nested`: a lower price can give up a cap for a plant.
8. `oplus_eq_advise`: `oplus` is `Veil.Advise.oplus`, the operation of Proposition 10.29.
-/

open Set

namespace Veil.CapsPlants

/-! ### Definitions -/

/-- **Either of two chances:** `a ⊕ b = a + b - a b`, written as in `Veil.Advise.oplus`. -/
noncomputable def oplus (a b : ℝ) : ℝ := a + (1 - a) * b

/-- **`oplus` is the operation of Proposition 10.29,** `Veil.Advise.oplus`. -/
theorem oplus_eq_advise (a b : ℝ) : oplus a b = Veil.Advise.oplus a b := by
  rfl

/-- **The cross-difference** `Δ_x Δ_y F` of Proposition 10.29, from `x` to `x'` and from `y` to `y'`. -/
def cross {α β : Type*} (F : α → β → ℝ) (x x' : α) (y y' : β) : ℝ := F x y - F x' y - F x y' + F x' y'

/-- **Substitutes** (Proposition 10.29): the cross-difference is at least `0`. -/
def Substitutes {α β : Type*} (F : α → β → ℝ) (x x' : α) (y y' : β) : Prop := 0 ≤ cross F x x' y y'

/-- **Complements** (Proposition 10.29): the cross-difference is at most `0`. -/
def Complements {α β : Type*} (F : α → β → ℝ) (x x' : α) (y y' : β) : Prop := cross F x x' y y' ≤ 0

/-- **The panel:** the chance that all `k` seats pass, each with chance `q ⊕ u`. -/
noncomputable def panel (k : ℕ) (q u : ℝ) : ℝ := (oplus q u) ^ k

/-- **The charge** `γ (s ⊕ (q ⊕ u) ^ k)`. -/
noncomputable def charge (γ s q u : ℝ) (k : ℕ) : ℝ := γ * oplus s (panel k q u)

/-! ### `⊕` on chances -/

/-- (helper) The paper's form of `⊕`. -/
theorem oplus_eq (a b : ℝ) : oplus a b = a + b - a * b := by unfold oplus; ring

/-- (helper) Survival multiplies. -/
theorem one_sub_oplus (a b : ℝ) : 1 - oplus a b = (1 - a) * (1 - b) := by unfold oplus; ring

/-- (helper) `⊕` of chances is at least `0`. -/
theorem oplus_nonneg {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) : 0 ≤ oplus a b := by
  unfold oplus; have := mul_nonneg (sub_nonneg.2 ha1) hb; linarith

/-- (helper) `⊕` of chances is at most `1`. -/
theorem oplus_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) : oplus a b ≤ 1 := by
  have := one_sub_oplus a b
  have := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)
  linarith

/-- (helper) `⊕` rises with each chance. -/
theorem oplus_mono {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b) (ha1 : a ≤ 1) (hb1 : b' ≤ 1) :
    oplus a' b' ≤ oplus a b := by
  have h : oplus a b - oplus a' b' = (a - a') * (1 - b') + (1 - a) * (b - b') := by unfold oplus; ring
  have h1 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb1)
  have h2 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb)
  linarith

/-- (helper) `⊕` rises strictly in the second chance while the first is below `1`. -/
theorem oplus_lt_right {a b b' : ℝ} (ha1 : a < 1) (hb : b' < b) : oplus a b' < oplus a b := by
  unfold oplus; have := mul_lt_mul_of_pos_left hb (sub_pos.2 ha1); linarith

/-! ### The gain from more seats, and where it turns -/

/-- (helper) What `m` more seats remove from `ρ ^ n`: `ρ ^ n (1 - ρ ^ m)`. With `m = 1` it is the `g` of Proposition
10.29(a). -/
def gain (n m : ℕ) (x : ℝ) : ℝ := x ^ n * (1 - x ^ m)

/-- (helper) The derivative of `gain`, times `x`. -/
theorem gain_hasDerivAt (n m : ℕ) (x : ℝ) :
    ∃ D : ℝ, HasDerivAt (gain n m) D x ∧ x * D = x ^ n * (n - (n + m) * x ^ m) := by
  have h1 := (hasDerivAt_pow n x).sub (hasDerivAt_pow (n + m) x)
  have hf : gain n m = (fun x : ℝ => x ^ n) - fun x : ℝ => x ^ (n + m) := by
    funext y; simp only [gain, Pi.sub_apply]; ring
  have key : ∀ j : ℕ, x * ((j : ℝ) * x ^ (j - 1)) = j * x ^ j := by
    intro j
    cases j with
    | zero => simp
    | succ j => simp only [Nat.add_sub_cancel]; ring
  refine ⟨_, hf ▸ h1, ?_⟩
  rw [mul_sub, key, key]
  push_cast
  ring

/-- (helper) The gain is continuous. -/
theorem gain_continuous (n m : ℕ) : Continuous (gain n m) := by unfold gain; fun_prop

/-- **Below the turn the gain rises.** For `0 ≤ x < y` with `(n + m) y ^ m ≤ n`, `m ≥ 1`. -/
theorem gain_lt_of_le {n m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : (n + m : ℝ) * y ^ m ≤ n) : gain n m x < gain n m y := by
  refine strictMonoOn_of_deriv_pos (convex_Icc x y) (gain_continuous n m).continuousOn ?_
    (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
  intro z hz
  rw [interior_Icc] at hz
  have hz0 : 0 < z := lt_of_le_of_lt hx hz.1
  obtain ⟨D, hD, hzD⟩ := gain_hasDerivAt n m z
  rw [hD.deriv]
  have hpow : z ^ m < y ^ m := pow_lt_pow_left₀ hz.2 hz0.le (by omega)
  have hnm : (0 : ℝ) < n + m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2 : (n + m : ℝ) * z ^ m < n := lt_of_lt_of_le (mul_lt_mul_of_pos_left hpow hnm) hy
  have h3 : 0 < z * D := by rw [hzD]; exact mul_pos (pow_pos hz0 n) (by linarith)
  exact (pos_iff_pos_of_mul_pos h3).1 hz0

/-- **Above the turn the gain falls.** For `0 ≤ x < y` with `n ≤ (n + m) x ^ m`, `m ≥ 1`. -/
theorem gain_lt_of_ge {n m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hx' : (n : ℝ) ≤ (n + m) * x ^ m) : gain n m y < gain n m x := by
  refine strictAntiOn_of_deriv_neg (convex_Icc x y) (gain_continuous n m).continuousOn ?_
    (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
  intro z hz
  rw [interior_Icc] at hz
  have hz0 : 0 < z := lt_of_le_of_lt hx hz.1
  obtain ⟨D, hD, hzD⟩ := gain_hasDerivAt n m z
  rw [hD.deriv]
  have hpow : x ^ m < z ^ m := pow_lt_pow_left₀ hz.1 hx (by omega)
  have hnm : (0 : ℝ) < n + m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2 : (n : ℝ) < (n + m) * z ^ m := lt_of_le_of_lt hx' (mul_lt_mul_of_pos_left hpow hnm)
  have h3 : z * D < 0 := by rw [hzD]; exact mul_neg_of_pos_of_neg (pow_pos hz0 n) (by linarith)
  by_contra hD0
  exact absurd (mul_nonneg hz0.le (not_lt.1 hD0)) (not_le.2 h3)

/-! ### 1 and 2. Caps and plants under `k` seats -/

/-- (helper) What the better plant removes from the panel at the cap term `t`. -/
noncomputable def removed (n : ℕ) (u u' t : ℝ) : ℝ := (oplus t u) ^ (n + 1) - (oplus t u') ^ (n + 1)

/-- (helper) The slope in `t` of `(t ⊕ u) ^ (n + 1) - (t ⊕ u') ^ (n + 1)`, times `1 - t`, is `n + 1` times the change
of the one-seat gain from `t ⊕ u'` to `t ⊕ u`: caps and plants under `n + 1` seats have the sign of a better pass
chance and one more seat under `n`. -/
theorem slope_hasDerivAt (n : ℕ) (u u' t : ℝ) :
    ∃ D : ℝ, HasDerivAt (removed n u u') D t ∧
      (1 - t) * D = (n + 1) * (gain n 1 (oplus t u) - gain n 1 (oplus t u')) := by
  have hl : ∀ v : ℝ, HasDerivAt (fun t => oplus t v) (1 - v) t := by
    intro v
    have h : HasDerivAt (fun t : ℝ => t + (1 - t) * v) (1 + (0 - 1) * v) t :=
      (hasDerivAt_id t).add (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const v)
    have h' : (1 + (0 - 1) * v : ℝ) = 1 - v := by ring
    rw [h'] at h
    exact h
  refine ⟨_, ((hl u).pow (n + 1)).sub ((hl u').pow (n + 1)), ?_⟩
  have e1 := one_sub_oplus t u
  have e2 := one_sub_oplus t u'
  simp only [gain, Nat.add_sub_cancel, pow_one, e1, e2]
  push_cast
  ring

/-- (helper) What the better plant removes is continuous in the cap term. -/
theorem removed_continuous (n : ℕ) (u u' : ℝ) : Continuous (removed n u u') := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨D, hD, -⟩ := slope_hasDerivAt n u u' t
  exact hD.continuousAt

/-- (helper) Strict substitutes under `n + 1` seats. -/
theorem cross_pos {n : ℕ} {q q' u u' : ℝ} (hq0 : 0 ≤ q') (hq : q' < q) (hq1 : q ≤ 1) (hu0 : 0 ≤ u') (hu : u' < u)
    (hu1 : u ≤ 1) (h : (n + 1 : ℝ) * oplus q u ≤ n) : 0 < cross (panel (n + 1)) q q' u u' := by
  have hmono : removed n u u' q' < removed n u u' q := by
    refine strictMonoOn_of_deriv_pos (convex_Icc q' q) (removed_continuous n u u').continuousOn ?_
      (left_mem_Icc.2 hq.le) (right_mem_Icc.2 hq.le) hq
    intro t ht
    rw [interior_Icc] at ht
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hq1
    obtain ⟨D, hD, hE⟩ := slope_hasDerivAt n u u' t
    rw [hD.deriv]
    have h0 : 0 ≤ oplus t u' := oplus_nonneg (hq0.trans ht.1.le) ht1.le hu0
    have hle : oplus t u ≤ oplus q u := oplus_mono ht.2.le le_rfl hq1 hu1
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hg : gain n 1 (oplus t u') < gain n 1 (oplus t u) := by
      refine gain_lt_of_le le_rfl h0 (oplus_lt_right ht1 hu) ?_
      have := mul_le_mul_of_nonneg_left hle hn.le
      push_cast
      rw [pow_one]
      linarith
    have h3 : 0 < (1 - t) * D := by rw [hE]; exact mul_pos hn (sub_pos.2 hg)
    exact (pos_iff_pos_of_mul_pos h3).1 (sub_pos.2 ht1)
  unfold removed at hmono
  unfold cross panel
  linarith

/-- (helper) Strict complements under `n + 1` seats. -/
theorem cross_neg {n : ℕ} {q q' u u' : ℝ} (hq0 : 0 ≤ q') (hq : q' < q) (hq1 : q ≤ 1) (hu0 : 0 ≤ u') (hu : u' < u)
    (hu1 : u ≤ 1) (h : (n : ℝ) ≤ (n + 1) * oplus q' u') : cross (panel (n + 1)) q q' u u' < 0 := by
  have hanti : removed n u u' q < removed n u u' q' := by
    refine strictAntiOn_of_deriv_neg (convex_Icc q' q) (removed_continuous n u u').continuousOn ?_
      (left_mem_Icc.2 hq.le) (right_mem_Icc.2 hq.le) hq
    intro t ht
    rw [interior_Icc] at ht
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hq1
    obtain ⟨D, hD, hE⟩ := slope_hasDerivAt n u u' t
    rw [hD.deriv]
    have h0 : 0 ≤ oplus t u' := oplus_nonneg (hq0.trans ht.1.le) ht1.le hu0
    have hle : oplus q' u' ≤ oplus t u' := oplus_mono ht.1.le le_rfl ht1.le (hu.le.trans hu1)
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hg : gain n 1 (oplus t u) < gain n 1 (oplus t u') := by
      refine gain_lt_of_ge le_rfl h0 (oplus_lt_right ht1 hu) ?_
      have := mul_le_mul_of_nonneg_left hle hn.le
      push_cast
      rw [pow_one]
      linarith
    have h3 : (1 - t) * D < 0 := by rw [hE]; exact mul_neg_of_pos_of_neg hn (sub_neg.2 hg)
    by_contra hD0
    exact absurd (mul_nonneg (sub_pos.2 ht1).le (not_lt.1 hD0)) (not_le.2 h3)
  unfold removed at hanti
  unfold cross panel
  linarith

/-- (helper) The turn `(k - 1)/k`, cleared of the division. -/
theorem le_turn_iff (n : ℕ) (x : ℝ) : x ≤ (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ↔ (n + 1 : ℝ) * x ≤ n := by
  rw [le_div_iff₀ (by positivity)]; push_cast; constructor <;> intro h <;> linarith

/-- (helper) The turn `(k - 1)/k` from above, cleared of the division. -/
theorem turn_le_iff (n : ℕ) (x : ℝ) : (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ≤ x ↔ (n : ℝ) ≤ (n + 1) * x := by
  rw [div_le_iff₀ (by positivity)]; push_cast; constructor <;> intro h <;> linarith

/-- (helper) No improvement in the first term, no cross-difference. -/
theorem cross_self_left {α β : Type*} (F : α → β → ℝ) (x : α) (y y' : β) : cross F x x y y' = 0 := by
  unfold cross; ring

/-- (helper) No improvement in the second term, no cross-difference. -/
theorem cross_self_right {α β : Type*} (F : α → β → ℝ) (x x' : α) (y : β) : cross F x x' y y = 0 := by
  unfold cross; ring

/-- **Caps and plants, strictly substitutes below the turn.** If `q ⊕ u ≤ (k - 1)/k` before the improvements and both
improvements are real (`q' < q`, `u' < u`), the cross-difference of `(q ⊕ u) ^ k` is above `0`. No more is needed:
`k ≥ 2` follows from the premises. -/
theorem caps_plants_substitutes_strict {k : ℕ} (hk : 1 ≤ k) {q q' u u' : ℝ} (hq0 : 0 ≤ q') (hq : q' < q) (hq1 : q ≤ 1)
    (hu0 : 0 ≤ u') (hu : u' < u) (hu1 : u ≤ 1) (h : oplus q u ≤ ((k : ℝ) - 1) / k) :
    0 < cross (panel k) q q' u u' := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact cross_pos hq0 hq hq1 hu0 hu hu1 ((le_turn_iff n _).1 h)

/-- **Caps and plants are substitutes below the turn:** `q ⊕ u ≤ (k - 1)/k` before the improvements. -/
theorem caps_plants_substitutes {k : ℕ} (hk : 1 ≤ k) {q q' u u' : ℝ} (hq0 : 0 ≤ q') (hq : q' ≤ q) (hq1 : q ≤ 1)
    (hu0 : 0 ≤ u') (hu : u' ≤ u) (hu1 : u ≤ 1) (h : oplus q u ≤ ((k : ℝ) - 1) / k) :
    Substitutes (panel k) q q' u u' := by
  unfold Substitutes
  rcases hq.eq_or_lt with rfl | hq
  · rw [cross_self_left]
  rcases hu.eq_or_lt with rfl | hu
  · rw [cross_self_right]
  exact (caps_plants_substitutes_strict hk hq0 hq hq1 hu0 hu hu1 h).le

/-- **Caps and plants, strictly complements above the turn.** If `(k - 1)/k ≤ q' ⊕ u'` after both improvements and
both are real, the cross-difference of `(q ⊕ u) ^ k` is below `0`. -/
theorem caps_plants_complements_strict {k : ℕ} (hk : 1 ≤ k) {q q' u u' : ℝ} (hq0 : 0 ≤ q') (hq : q' < q) (hq1 : q ≤ 1)
    (hu0 : 0 ≤ u') (hu : u' < u) (hu1 : u ≤ 1) (h : ((k : ℝ) - 1) / k ≤ oplus q' u') :
    cross (panel k) q q' u u' < 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact cross_neg hq0 hq hq1 hu0 hu hu1 ((turn_le_iff n _).1 h)

/-- **Caps and plants are complements above the turn:** `(k - 1)/k ≤ q' ⊕ u'` after both improvements. -/
theorem caps_plants_complements {k : ℕ} (hk : 1 ≤ k) {q q' u u' : ℝ} (hq0 : 0 ≤ q') (hq : q' ≤ q) (hq1 : q ≤ 1)
    (hu0 : 0 ≤ u') (hu : u' ≤ u) (hu1 : u ≤ 1) (h : ((k : ℝ) - 1) / k ≤ oplus q' u') :
    Complements (panel k) q q' u u' := by
  unfold Complements
  rcases hq.eq_or_lt with rfl | hq
  · rw [cross_self_left]
  rcases hu.eq_or_lt with rfl | hu
  · rw [cross_self_right]
  exact (caps_plants_complements_strict hk hq0 hq hq1 hu0 hu hu1 h).le

/-- **With one seat they are always complements,** and the cross-difference is minus the product of the two
improvements, for every four numbers. This is the case version 4's clause covers. -/
theorem one_seat (q q' u u' : ℝ) : cross (panel 1) q q' u u' = -((q - q') * (u - u')) := by
  unfold cross panel oplus; ring

/-- **The mixed derivative.** With `n + 2` seats, the slope of `ρ ^ (n + 2)` in `q` is `(n + 2) ρ ^ (n + 1) (1 - u)`,
and the slope of that in `u` is `(n + 2) ρ ^ n ((n + 1) - (n + 2) ρ)`: with `k = n + 2`, `k ρ ^ (k - 2) ((k - 1) - k
ρ)`, which turns at `(k - 1)/k`. -/
theorem mixed_derivative (n : ℕ) (q u : ℝ) :
    HasDerivAt (fun q => panel (n + 2) q u) ((n + 2) * (oplus q u) ^ (n + 1) * (1 - u)) q ∧
      HasDerivAt (fun u => (n + 2) * (oplus q u) ^ (n + 1) * (1 - u))
        ((n + 2) * (oplus q u) ^ n * ((n + 1) - (n + 2) * oplus q u)) u := by
  constructor
  · have h : HasDerivAt (fun t : ℝ => oplus t u) (1 + (0 - 1) * u) q :=
      (hasDerivAt_id q).add (((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).mul_const u)
    have h2 : HasDerivAt (fun q => panel (n + 2) q u)
        (((n + 2 : ℕ) : ℝ) * (oplus q u) ^ (n + 1) * (1 + (0 - 1) * u)) q := h.pow (n + 2)
    convert h2 using 1
    push_cast
    ring
  · have h : HasDerivAt (fun t : ℝ => oplus q t) ((1 - q) * 1) u :=
      ((hasDerivAt_id u).const_mul (1 - q)).const_add q
    have h1 : HasDerivAt (fun t : ℝ => (oplus q t) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (oplus q u) ^ n * ((1 - q) * 1)) u :=
      h.pow (n + 1)
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := (hasDerivAt_id u).const_sub 1
    have h3 : HasDerivAt (fun u => (n + 2) * (oplus q u) ^ (n + 1) * (1 - u))
        ((n + 2) * (((n + 1 : ℕ) : ℝ) * (oplus q u) ^ n * ((1 - q) * 1)) * (1 - u) +
          (n + 2) * (oplus q u) ^ (n + 1) * (-1)) u := (h1.const_mul ((n : ℝ) + 2)).mul h2
    convert h3 using 1
    have e := one_sub_oplus q u
    push_cast
    linear_combination ((n + 2) * (n + 1) * (oplus q u) ^ n : ℝ) * e

/-- **Why the sign turns: complements inside a seat, substitutes across two.** Give each seat its own terms, and let
`R ≥ 0` be the chance that the other seats pass. A better cap and a better plant at one seat are complements, by
`R` times the product of the improvements; a better cap at one seat and a better plant at another are substitutes. A
cap or a plant that every seat repeats moves `k` pairs of the first kind and `k (k - 1)` of the second, so the
formula with `ρ ^ k` is not read-once in `q` and `u`, and the node rule of 10.29(a) does not give their sign. -/
theorem within_and_across {R q₁ q₁' u₁ u₁' q₂ u₂ u₂' : ℝ} (hR : 0 ≤ R) (hq : q₁' ≤ q₁) (hu : u₁' ≤ u₁)
    (hv : u₂' ≤ u₂) (hu1 : u₁ ≤ 1) (hq2 : 0 ≤ q₂) (hq21 : q₂ ≤ 1) (hu2 : 0 ≤ u₂) :
    Complements (fun q u => oplus q u * oplus q₂ u₂ * R) q₁ q₁' u₁ u₁' ∧
      Substitutes (fun q u => oplus q u₁ * oplus q₂ u * R) q₁ q₁' u₂ u₂' := by
  constructor
  · have h : cross (fun q u => oplus q u * oplus q₂ u₂ * R) q₁ q₁' u₁ u₁' =
        -((q₁ - q₁') * (u₁ - u₁') * (oplus q₂ u₂ * R)) := by unfold cross oplus; ring
    unfold Complements
    rw [h]
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hu)) (mul_nonneg (oplus_nonneg hq2 hq21 hu2) hR)
    linarith
  · have h : cross (fun q u => oplus q u₁ * oplus q₂ u * R) q₁ q₁' u₂ u₂' =
        (q₁ - q₁') * (1 - u₁) * ((1 - q₂) * (u₂ - u₂')) * R := by unfold cross oplus; ring
    unfold Substitutes
    rw [h]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hu1))
      (mul_nonneg (sub_nonneg.2 hq21) (sub_nonneg.2 hv))) hR

/-- **For small improvements above the turn, the side `ρ` is on decides.** If `(k - 1)/k < q ⊕ u`, all improvements of
at most some `ε > 0` are complements. (Below or at the turn every improvement is a substitute, whatever its size.) -/
theorem small_improvements {k : ℕ} (hk : 1 ≤ k) {q u : ℝ} (hq1 : q ≤ 1) (hu1 : u ≤ 1)
    (h : ((k : ℝ) - 1) / k < oplus q u) :
    ∃ ε > 0, ∀ q' u' : ℝ, 0 ≤ q' → q' ≤ q → q - ε ≤ q' → 0 ≤ u' → u' ≤ u → u - ε ≤ u' →
      Complements (panel k) q q' u u' := by
  refine ⟨(oplus q u - ((k : ℝ) - 1) / k) / 2, by linarith, ?_⟩
  intro q' u' hq0 hq hqe hu0 hu hue
  refine caps_plants_complements hk hq0 hq hq1 hu0 hu hu1 ?_
  have e : oplus q u - oplus q' u' = (q - q') * (1 - u') + (u - u') * (1 - q) := by unfold oplus; ring
  have h1 : (q - q') * (1 - u') ≤ q - q' := by nlinarith [mul_nonneg (sub_nonneg.2 hq) hu0]
  have h2 : (u - u') * (1 - q) ≤ u - u' := by nlinarith [mul_nonneg (sub_nonneg.2 hu) (hq0.trans hq)]
  linarith

/-! ### 3. The examples -/

/-- **Two seats: the midpoints decide.** With `k = 2` the cross-difference is
`2 (q - q') (u - u') (1 - 2 (q̃ ⊕ ũ))`, with `q̃` and `ũ` the midpoints of the two improvements. -/
theorem two_seats (q q' u u' : ℝ) :
    cross (panel 2) q q' u u' =
      2 * ((q - q') * (u - u')) * (1 - 2 * oplus ((q + q') / 2) ((u + u') / 2)) := by
  unfold cross panel oplus; ring

/-- **Two seats, the criterion.** For real improvements, caps and plants are substitutes exactly when the pass chance
at the midpoints is at most `1/2`, and strictly so exactly when it is below. -/
theorem two_seats_criterion {q q' u u' : ℝ} (hq : q' < q) (hu : u' < u) :
    (0 ≤ cross (panel 2) q q' u u' ↔ oplus ((q + q') / 2) ((u + u') / 2) ≤ 1 / 2) ∧
      (0 < cross (panel 2) q q' u u' ↔ oplus ((q + q') / 2) ((u + u') / 2) < 1 / 2) := by
  have hp : 0 < 2 * ((q - q') * (u - u')) := by
    have := mul_pos (sub_pos.2 hq) (sub_pos.2 hu); linarith
  rw [two_seats]
  constructor
  · rw [mul_nonneg_iff_of_pos_left hp]; constructor <;> intro h <;> linarith
  · rw [mul_pos_iff_of_pos_left hp]; constructor <;> intro h <;> linarith

/-- **The example.** Two seats, `q = u = 1/10`, both taken to `0`: the cross-difference is `161/10000`, above `0`.
Caps and plants are substitutes there, and version 4's clause is false. -/
theorem example_two_seats : cross (panel 2) (1 / 10) 0 (1 / 10) 0 = 161 / 10000 := by
  unfold cross panel oplus; norm_num

/-- **At the paper's worked values** (`γ = 1/1000`, `s = 1/100`, `q = 6/100`, `1 - d = 1/10`, two seats), halving both
terms gives a cross-difference of the charge of `910899/400000000000`, above `0`: substitutes. -/
theorem worked_example :
    cross (fun q u => charge (1 / 1000) (1 / 100) q u 2) (6 / 100) (3 / 100) (1 / 10) (1 / 20) =
      910899 / 400000000000 := by
  unfold cross charge panel oplus; norm_num

/-- **Across the turn, either sign, and none.** With two seats the turn is `1/2`. From `q = u = 3/10` to `0`, `ρ` falls
from `51/100` to `0` and the cross-difference is above `0`; from `q = u = 9/10` to `0`, `ρ` falls from `99/100` to `0`
and it is below `0`; from `q = 2/3`, `u = 1/2` to `0` it is `0`. -/
theorem crossing_two_seats :
    (oplus (3 / 10) (3 / 10) = 51 / 100 ∧ cross (panel 2) (3 / 10) 0 (3 / 10) 0 = 801 / 10000) ∧
      (oplus (9 / 10) (9 / 10) = 99 / 100 ∧ cross (panel 2) (9 / 10) 0 (9 / 10) 0 = -(6399 / 10000)) ∧
      (oplus (2 / 3) (1 / 2) = 5 / 6 ∧ cross (panel 2) (2 / 3) 0 (1 / 2) 0 = 0) ∧
      oplus 0 0 = 0 := by
  unfold cross panel oplus; norm_num

/-- (helper) `2 < (1 + 1/k) ^ k` for `k ≥ 2`. -/
theorem two_lt_pow {k : ℕ} (hk : 2 ≤ k) : 2 < (1 + 1 / (k : ℝ)) ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set x : ℝ := 1 / ((n + 1 : ℕ) : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hnx : ((n : ℝ) + 1) * x = 1 := by
    rw [hx]; push_cast; field_simp
  have hb : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := one_add_mul_le_pow (by linarith) n
  have h1 : (1 + (n : ℝ) * x) * (1 + x) ≤ (1 + x) ^ (n + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right hb (by linarith)
  have h2 : (0 : ℝ) < n * x * x := by positivity
  nlinarith

/-- **For every number of seats from two on, a crossing can have either sign.** From `q = u = (k - 1)/k` to `0`, the
pass chance falls from `1 - 1/k ^ 2`, above the turn, to `0`, below it, and the two are strictly substitutes; from
`q = u = 1` to `0` it falls from `1` to `0`, and they are strictly complements. -/
theorem crossing_either_sign {k : ℕ} (hk : 2 ≤ k) :
    (((k : ℝ) - 1) / k < oplus (((k : ℝ) - 1) / k) (((k : ℝ) - 1) / k) ∧
        0 < cross (panel k) (((k : ℝ) - 1) / k) 0 (((k : ℝ) - 1) / k) 0) ∧
      (((k : ℝ) - 1) / k < oplus 1 1 ∧ cross (panel k) 1 0 1 0 = -1) ∧
      oplus 0 0 < ((k : ℝ) - 1) / k := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkne : k ≠ 0 := by omega
  set t : ℝ := ((k : ℝ) - 1) / k with ht
  have ht0 : 0 < t := div_pos (by linarith) hk0
  have ht1 : t < 1 := by rw [ht, div_lt_one hk0]; linarith
  have h2t : 1 + 1 / (k : ℝ) = 2 - t := by rw [ht]; field_simp; ring
  have hz : oplus 0 0 = 0 := by unfold oplus; norm_num
  have ho : oplus 1 1 = 1 := by unfold oplus; norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have := mul_pos (sub_pos.2 ht1) ht0
    unfold oplus; linarith
  · have hpow : 2 < (2 - t) ^ k := by rw [← h2t]; exact two_lt_pow hk
    have e1 : oplus t t = t * (2 - t) := by unfold oplus; ring
    have e2 : oplus 0 t = t := by unfold oplus; ring
    have e3 : oplus t 0 = t := by unfold oplus; ring
    have e : cross (panel k) t 0 t 0 = t ^ k * ((2 - t) ^ k - 2) := by
      unfold cross panel
      rw [e1, e2, e3, hz, mul_pow, zero_pow hkne]; ring
    rw [e]
    exact mul_pos (pow_pos ht0 k) (by linarith)
  · rw [ho]; exact ht1
  · have e2 : oplus 0 1 = 1 := by unfold oplus; norm_num
    have e3 : oplus 1 0 = 1 := by unfold oplus; norm_num
    unfold cross panel
    rw [ho, e2, e3, hz, zero_pow hkne]; norm_num
  · rw [hz]; exact ht0

/-! ### 4. The whole charge -/

/-- (helper) The charge's cross-difference in caps and plants is `γ (1 - s)` times the panel's. -/
theorem cross_charge (γ s q q' u u' : ℝ) (k : ℕ) :
    cross (fun q u => charge γ s q u k) q q' u u' = γ * (1 - s) * cross (panel k) q q' u u' := by
  unfold cross charge
  simp only [oplus]
  ring

/-- **The charge below the turn: caps and plants are substitutes,** strictly when `γ > 0`, `s < 1`, and both
improvements are real. -/
theorem charge_substitutes {γ s q q' u u' : ℝ} {k : ℕ} (hk : 1 ≤ k) (hγ : 0 ≤ γ) (hs1 : s ≤ 1) (hq0 : 0 ≤ q')
    (hq : q' ≤ q) (hq1 : q ≤ 1) (hu0 : 0 ≤ u') (hu : u' ≤ u) (hu1 : u ≤ 1) (h : oplus q u ≤ ((k : ℝ) - 1) / k) :
    Substitutes (fun q u => charge γ s q u k) q q' u u' ∧
      (0 < γ → s < 1 → q' < q → u' < u → 0 < cross (fun q u => charge γ s q u k) q q' u u') := by
  unfold Substitutes
  rw [cross_charge]
  refine ⟨mul_nonneg (mul_nonneg hγ (sub_nonneg.2 hs1)) (caps_plants_substitutes hk hq0 hq hq1 hu0 hu hu1 h), ?_⟩
  intro hγ' hs' hq' hu'
  exact mul_pos (mul_pos hγ' (sub_pos.2 hs')) (caps_plants_substitutes_strict hk hq0 hq' hq1 hu0 hu' hu1 h)

/-- **The charge above the turn: caps and plants are complements,** strictly when `γ > 0`, `s < 1`, and both
improvements are real. -/
theorem charge_complements {γ s q q' u u' : ℝ} {k : ℕ} (hk : 1 ≤ k) (hγ : 0 ≤ γ) (hs1 : s ≤ 1) (hq0 : 0 ≤ q')
    (hq : q' ≤ q) (hq1 : q ≤ 1) (hu0 : 0 ≤ u') (hu : u' ≤ u) (hu1 : u ≤ 1) (h : ((k : ℝ) - 1) / k ≤ oplus q' u') :
    Complements (fun q u => charge γ s q u k) q q' u u' ∧
      (0 < γ → s < 1 → q' < q → u' < u → cross (fun q u => charge γ s q u k) q q' u u' < 0) := by
  unfold Complements
  rw [cross_charge]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ (sub_nonneg.2 hs1))
    (caps_plants_complements hk hq0 hq hq1 hu0 hu hu1 h), ?_⟩
  intro hγ' hs' hq' hu'
  exact mul_neg_of_pos_of_neg (mul_pos hγ' (sub_pos.2 hs'))
    (caps_plants_complements_strict hk hq0 hq' hq1 hu0 hu' hu1 h)

/-- **Version 4's clause is false for every number of seats from two on,** at every potency above `0` and every floor
below `1`: some improvements of the caps and the plants have a cross-difference of the charge above `0`. -/
theorem v4_clause_false {γ s : ℝ} {k : ℕ} (hk : 2 ≤ k) (hγ : 0 < γ) (hs : s < 1) :
    ¬ ∀ q q' u u' : ℝ, 0 ≤ q' → q' ≤ q → q ≤ 1 → 0 ≤ u' → u' ≤ u → u ≤ 1 →
      Complements (fun q u => charge γ s q u k) q q' u u' := by
  intro hall
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have ht0 : 0 ≤ ((k : ℝ) - 1) / k := (div_pos (by linarith) hk0).le
  have ht1 : ((k : ℝ) - 1) / k ≤ 1 := by rw [div_le_one hk0]; linarith
  have h := hall _ 0 _ 0 le_rfl ht0 ht1 le_rfl ht0 ht1
  unfold Complements at h
  rw [cross_charge] at h
  exact absurd (mul_pos (mul_pos hγ (sub_pos.2 hs)) (crossing_either_sign hk).1.2) (not_lt.2 h)

/-! ### 5. The other pairs -/

/-- (helper) A factor and the rest: the cross-difference is the product of the two improvements. -/
theorem cross_factor {β : Type*} (g : β → ℝ) (γ γ' : ℝ) (y y' : β) :
    cross (fun γ y => γ * g y) γ γ' y y' = (γ - γ') * (g y - g y') := by unfold cross; ring

/-- (helper) A floor and the rest: the cross-difference is minus the product of the two improvements. -/
theorem cross_floor {β : Type*} (g : β → ℝ) (γ s s' : ℝ) (y y' : β) :
    cross (fun s y => γ * oplus s (g y)) s s' y y' = -(γ * ((s - s') * (g y - g y'))) := by
  unfold cross oplus; ring

/-- (helper) `⊕` with a floor rises in the panel's chance. -/
theorem floor_mono {s x x' : ℝ} (hs1 : s ≤ 1) (hx : x' ≤ x) : oplus s x' ≤ oplus s x := by
  unfold oplus; have := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs1); linarith

/-- **The pairs whose sign is the same for every number of seats.** From a configuration with potency `γ`, floor `s`,
terms `q` and `u`, and `k` seats, to improvements `γ' ≤ γ`, `s' ≤ s`, `q' ≤ q`, `u' ≤ u`, and `k' ≥ k`: a safeguard on
potency is a substitute for the checks, the caps, the plants, and the seats; and the checks are complements to the
caps, the plants, and the seats. The premises hold at every level of the others, so the signs do. -/
theorem potency_and_checks {γ γ' s s' q q' u u' : ℝ} {k k' : ℕ} (hγ0 : 0 ≤ γ) (hγ : γ' ≤ γ)
    (hs : s' ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q') (hq : q' ≤ q) (hq1 : q ≤ 1) (hu0 : 0 ≤ u') (hu : u' ≤ u) (hu1 : u ≤ 1)
    (hk : k ≤ k') :
    (Substitutes (fun γ s => charge γ s q u k) γ γ' s s' ∧ Substitutes (fun γ q => charge γ s q u k) γ γ' q q' ∧
        Substitutes (fun γ u => charge γ s q u k) γ γ' u u' ∧ Substitutes (fun γ k => charge γ s q u k) γ γ' k k') ∧
      (Complements (fun s q => charge γ s q u k) s s' q q' ∧ Complements (fun s u => charge γ s q u k) s s' u u' ∧
        Complements (fun s k => charge γ s q u k) s s' k k') := by
  have hρ0 : 0 ≤ oplus q u := oplus_nonneg (hq0.trans hq) hq1 (hu0.trans hu)
  have hρ1 : oplus q u ≤ 1 := oplus_le_one hq1 hu1
  have hpq : panel k q' u ≤ panel k q u :=
    pow_le_pow_left₀ (oplus_nonneg hq0 (hq.trans hq1) (hu0.trans hu)) (oplus_mono hq le_rfl hq1 hu1) k
  have hpu : panel k q u' ≤ panel k q u :=
    pow_le_pow_left₀ (oplus_nonneg (hq0.trans hq) hq1 hu0) (oplus_mono le_rfl hu hq1 (hu.trans hu1)) k
  have hpk : panel k' q u ≤ panel k q u := pow_le_pow_of_le_one hρ0 hρ1 hk
  have hp1 : panel k q u ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hps : oplus s' (panel k q u) ≤ oplus s (panel k q u) := oplus_mono hs le_rfl hs1 hp1
  have hg := sub_nonneg.2 hγ
  have hss := sub_nonneg.2 hs
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have := cross_factor (fun s => oplus s (panel k q u)) γ γ' s s'
    unfold Substitutes charge; rw [this]; exact mul_nonneg hg (sub_nonneg.2 hps)
  · have := cross_factor (fun q => oplus s (panel k q u)) γ γ' q q'
    unfold Substitutes charge; rw [this]; exact mul_nonneg hg (sub_nonneg.2 (floor_mono hs1 hpq))
  · have := cross_factor (fun u => oplus s (panel k q u)) γ γ' u u'
    unfold Substitutes charge; rw [this]; exact mul_nonneg hg (sub_nonneg.2 (floor_mono hs1 hpu))
  · have := cross_factor (fun k => oplus s (panel k q u)) γ γ' k k'
    unfold Substitutes charge; rw [this]; exact mul_nonneg hg (sub_nonneg.2 (floor_mono hs1 hpk))
  · have := cross_floor (fun q => panel k q u) γ s s' q q'
    unfold Complements charge; rw [this]
    exact neg_nonpos.2 (mul_nonneg hγ0 (mul_nonneg hss (sub_nonneg.2 hpq)))
  · have := cross_floor (fun u => panel k q u) γ s s' u u'
    unfold Complements charge; rw [this]
    exact neg_nonpos.2 (mul_nonneg hγ0 (mul_nonneg hss (sub_nonneg.2 hpu)))
  · have := cross_floor (fun k => panel k q u) γ s s' k k'
    unfold Complements charge; rw [this]
    exact neg_nonpos.2 (mul_nonneg hγ0 (mul_nonneg hss (sub_nonneg.2 hpk)))

/-! ### 6. A better pass chance and more seats -/

/-- (helper) The cross-difference of `ρ ^ k` in the pass chance and `m` more seats is the change of the gain. -/
theorem cross_seats_gain (ρ ρ' : ℝ) (k m : ℕ) :
    cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' k (k + m) = gain k m ρ - gain k m ρ' := by
  unfold cross gain; ring

/-- **A better pass chance and `m` more seats: strictly substitutes below their turn,** `ρ ^ m ≤ k/(k + m)` before the
improvement, written without the division. With `m = 1` it is version 4's `ρ ≤ k/(k + 1)`. -/
theorem cap_seat_substitutes {k m : ℕ} (hm : 1 ≤ m) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (hρ : ρ' < ρ)
    (h : (k + m : ℝ) * ρ ^ m ≤ k) : 0 < cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' k (k + m) := by
  rw [cross_seats_gain]; exact sub_pos.2 (gain_lt_of_le hm h0 hρ h)

/-- **A better pass chance and `m` more seats: strictly complements above their turn,** `k/(k + m) ≤ ρ' ^ m` after the
improvement. With `m = 1` it is version 4's `ρ' ≥ k/(k + 1)`. -/
theorem cap_seat_complements {k m : ℕ} (hm : 1 ≤ m) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (hρ : ρ' < ρ)
    (h : (k : ℝ) ≤ (k + m) * ρ' ^ m) : cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' k (k + m) < 0 := by
  rw [cross_seats_gain]; exact sub_neg.2 (gain_lt_of_ge hm h0 hρ h)

/-- (helper) Below `k/(k + 1)`, every number of added seats is below its turn. -/
theorem seats_below {k : ℕ} {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (hρ : ρ' ≤ ρ) (h : (k + 1 : ℝ) * ρ ≤ k) (m : ℕ) :
    0 ≤ cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' k (k + m) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · rw [cross_self_left]
  induction m with
  | zero => rw [Nat.add_zero, cross_self_right]
  | succ m ih =>
    have hstep : 0 < cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' (k + m) (k + m + 1) := by
      refine cap_seat_substitutes le_rfl h0 hρ ?_
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hρ1 : ρ ≤ 1 := by nlinarith
      push_cast
      rw [pow_one]
      nlinarith
    have e : cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' k (k + (m + 1)) =
        cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' k (k + m) +
          cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' (k + m) (k + m + 1) := by
      unfold cross; rw [← Nat.add_assoc]; ring
    rw [e]; linarith

/-- (helper) Above `(k + m - 1)/(k + m)`, each of the `m` added seats is above its turn. -/
theorem seats_above {k : ℕ} {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (hρ : ρ' ≤ ρ) (hρ1 : ρ' ≤ 1) (m : ℕ)
    (h : (k + m : ℝ) - 1 ≤ (k + m) * ρ') : cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' k (k + m) ≤ 0 := by
  rcases hρ.eq_or_lt with rfl | hρ
  · rw [cross_self_left]
  induction m with
  | zero => rw [Nat.add_zero, cross_self_right]
  | succ m ih =>
    push_cast at h
    have hstep : cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' (k + m) (k + m + 1) < 0 := by
      refine cap_seat_complements le_rfl h0 hρ ?_
      push_cast
      rw [pow_one]
      linarith
    have ih' := ih (by linarith)
    have e : cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' k (k + (m + 1)) =
        cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' k (k + m) +
          cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) ρ ρ' (k + m) (k + m + 1) := by
      unfold cross; rw [← Nat.add_assoc]; ring
    rw [e]; linarith

/-- (helper) The charge's cross-difference in the caps and the seats is `γ (1 - s)` times that of `ρ ^ k`. -/
theorem cross_charge_cap_seat (γ s q q' u : ℝ) (k k' : ℕ) :
    cross (fun q k => charge γ s q u k) q q' k k' =
      γ * (1 - s) * cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) (oplus q u) (oplus q' u) k k' := by
  unfold cross charge panel; simp only [oplus]; ring

/-- (helper) The charge's cross-difference in the plants and the seats is `γ (1 - s)` times that of `ρ ^ k`. -/
theorem cross_charge_plant_seat (γ s q u u' : ℝ) (k k' : ℕ) :
    cross (fun u k => charge γ s q u k) u u' k k' =
      γ * (1 - s) * cross (fun (ρ : ℝ) (k : ℕ) => ρ ^ k) (oplus q u) (oplus q u') k k' := by
  unfold cross charge panel; simp only [oplus]; ring

/-- **Inside the panel, below the turn: seats, caps, and plants are substitutes pairwise.** If `q ⊕ u ≤ (k - 1)/k`
before the improvements, with `k` the fewest seats, every two of the three are substitutes, for any number of added
seats. The premise passes to every better level of the others, so with `potency_and_checks` every pair but those with
the checks are substitutes, in every context. -/
theorem below_the_turn {γ s q q' u u' : ℝ} {k k' : ℕ} (hk : 1 ≤ k) (hkk : k ≤ k') (hγ : 0 ≤ γ) (hs1 : s ≤ 1)
    (hq0 : 0 ≤ q') (hq : q' ≤ q) (hq1 : q ≤ 1) (hu0 : 0 ≤ u') (hu : u' ≤ u) (hu1 : u ≤ 1)
    (h : oplus q u ≤ ((k : ℝ) - 1) / k) :
    Substitutes (fun q u => charge γ s q u k) q q' u u' ∧ Substitutes (fun q k => charge γ s q u k) q q' k k' ∧
      Substitutes (fun u k => charge γ s q u k) u u' k k' := by
  have hc : 0 ≤ γ * (1 - s) := mul_nonneg hγ (sub_nonneg.2 hs1)
  have hρ1 : oplus q u ≤ 1 := oplus_le_one hq1 hu1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h' : (k + 1 : ℝ) * oplus q u ≤ k := by
    rw [le_div_iff₀ (by linarith)] at h; linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk
  refine ⟨(charge_substitutes hk hγ hs1 hq0 hq hq1 hu0 hu hu1 h).1, ?_, ?_⟩
  · unfold Substitutes
    rw [cross_charge_cap_seat]
    exact mul_nonneg hc (seats_below (oplus_nonneg hq0 (hq.trans hq1) (hu0.trans hu)) (oplus_mono hq le_rfl hq1 hu1) h' m)
  · unfold Substitutes
    rw [cross_charge_plant_seat]
    exact mul_nonneg hc (seats_below (oplus_nonneg (hq0.trans hq) hq1 hu0) (oplus_mono le_rfl hu hq1 (hu.trans hu1)) h' m)

/-- **Inside the panel, above the turn: seats, caps, and plants are complements pairwise.** If
`(k' - 1)/k' ≤ q' ⊕ u'` after the improvements, with `k'` the most seats, every two of the three are complements. For
one added seat the premise is `k/(k + 1) ≤ q' ⊕ u'`. -/
theorem above_the_turn {γ s q q' u u' : ℝ} {k k' : ℕ} (hk : 1 ≤ k) (hkk : k ≤ k') (hγ : 0 ≤ γ) (hs1 : s ≤ 1)
    (hq0 : 0 ≤ q') (hq : q' ≤ q) (hq1 : q ≤ 1) (hu0 : 0 ≤ u') (hu : u' ≤ u) (hu1 : u ≤ 1)
    (h : ((k' : ℝ) - 1) / k' ≤ oplus q' u') :
    Complements (fun q u => charge γ s q u k) q q' u u' ∧ Complements (fun q k => charge γ s q u k) q q' k k' ∧
      Complements (fun u k => charge γ s q u k) u u' k k' := by
  have hc : 0 ≤ γ * (1 - s) := mul_nonneg hγ (sub_nonneg.2 hs1)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast hkk
  have hρ1 : oplus q' u' ≤ 1 := oplus_le_one (hq.trans hq1) (hu.trans hu1)
  have h' : (k' : ℝ) - 1 ≤ k' * oplus q' u' := by
    rw [div_le_iff₀ (by linarith)] at h; linarith
  have hkc : ((k : ℝ) - 1) / k ≤ oplus q' u' := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hkk') (sub_nonneg.2 hρ1)]
  have h1 : oplus q' u' ≤ oplus q' u := oplus_mono le_rfl hu (hq.trans hq1) (hu.trans hu1)
  have h2 : oplus q' u' ≤ oplus q u' := oplus_mono hq le_rfl hq1 (hu.trans hu1)
  have hk'0 : (0 : ℝ) ≤ k' := by linarith
  have h1' := mul_le_mul_of_nonneg_left h1 hk'0
  have h2' := mul_le_mul_of_nonneg_left h2 hk'0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk
  push_cast at h' h1' h2'
  refine ⟨(charge_complements hk hγ hs1 hq0 hq hq1 hu0 hu hu1 hkc).1, ?_, ?_⟩
  · unfold Complements
    rw [cross_charge_cap_seat]
    exact mul_nonpos_of_nonneg_of_nonpos hc (seats_above (oplus_nonneg hq0 (hq.trans hq1) (hu0.trans hu))
      (oplus_mono hq le_rfl hq1 hu1) (oplus_le_one (hq.trans hq1) hu1) m (by linarith))
  · unfold Complements
    rw [cross_charge_plant_seat]
    exact mul_nonpos_of_nonneg_of_nonpos hc (seats_above (oplus_nonneg (hq0.trans hq) hq1 hu0)
      (oplus_mono le_rfl hu hq1 (hu.trans hu1)) (oplus_le_one hq1 (hu.trans hu1)) m (by linarith))

/-- **Each added seat removes strictly less than the last** when `γ > 0`, `s < 1`, and `0 < ρ < 1`; at `ρ = 0` with a
seat installed, and at `ρ = 1`, added seats remove nothing, so "less" is then "no more". -/
theorem seat_returns_fall_strict {γ s ρ : ℝ} (hγ : 0 < γ) (hs : s < 1) (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℕ) :
    γ * oplus s (ρ ^ (k + 1)) - γ * oplus s (ρ ^ (k + 2)) < γ * oplus s (ρ ^ k) - γ * oplus s (ρ ^ (k + 1)) := by
  have e : (γ * oplus s (ρ ^ k) - γ * oplus s (ρ ^ (k + 1))) -
      (γ * oplus s (ρ ^ (k + 1)) - γ * oplus s (ρ ^ (k + 2))) = γ * (1 - s) * (ρ ^ k * (1 - ρ) ^ 2) := by
    unfold oplus; ring
  have := mul_pos (mul_pos hγ (sub_pos.2 hs)) (mul_pos (pow_pos h0 k) (pow_pos (sub_pos.2 h1) 2))
  linarith

/-! ### 7. What the wrong clause would have licensed -/

/-- (helper) The bound plus `υ` times the cost, two seats, no floor, potency `1`: a cap (`a`) takes `q` from `3/10` to
`1/10` at a cost of `1`, and a plant (`b`) takes `u` from `3/10` to `0` at a cost of `3/2`. -/
noncomputable def capPlantG (υ : ℝ) (a b : Bool) : ℝ :=
  charge 1 0 (if a then 1 / 10 else 3 / 10) (if b then 0 else 3 / 10) 2 +
    υ * ((if a then 1 else 0) + (if b then 3 / 2 else 0))

/-- **With two seats, a lower price can give up a cap for a plant.** At the price `1/10` the cap alone is the unique
least; at the lower price `17/200` the plant alone is. If caps and plants were complements for every number of seats,
Proposition 10.29(b) would rule this out. -/
theorem caps_plants_not_nested :
    (∀ a b, (a, b) ≠ (true, false) → capPlantG (1 / 10) true false < capPlantG (1 / 10) a b) ∧
      (∀ a b, (a, b) ≠ (false, true) → capPlantG (17 / 200) false true < capPlantG (17 / 200) a b) := by
  refine ⟨?_, ?_⟩ <;> intro a b h <;> cases a <;> cases b <;>
    first
      | exact absurd rfl h
      | (simp only [capPlantG, charge, panel, oplus, ite_true, ite_false, Bool.false_eq_true]; norm_num)

end Veil.CapsPlants
