import Mathlib
/-! What a climb costs once every term can be tested: isolation, two layers, and the copies for each step. -/
open Finset
namespace Gate.Climb

/-- **Isolation.** Each item is judged by a fresh instance that sees only that item. In a state of the world with
weight `w s` (a blind spot that all instances share is such a state), the candidate is missed with chance `c s` and each
copy with chance `p s`. If in every state the odds of missing the candidate are at most `Γ` times those of missing a
copy, then the records keep that ratio: this is the premise of `Gate.Odds.odds_examination`, for `k` other items missed
and `m` other items caught. Recognition is not excluded: it enters through `c`. In a state in which the instance passes the
candidate for certain and catches some copies, no finite `Γ` satisfies the hypothesis. -/
theorem isolation {S : Type*} [Fintype S] (w c p : S → ℝ) (Γ : ℝ) (hw : ∀ s, 0 ≤ w s)
    (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∀ s, p s ≤ 1)
    (h : ∀ s, c s * (1 - p s) ≤ Γ * ((1 - c s) * p s)) (k m : ℕ) :
    ∑ s, w s * (c s * p s ^ k * (1 - p s) ^ (m + 1))
      ≤ Γ * ∑ s, w s * ((1 - c s) * p s ^ (k + 1) * (1 - p s) ^ m) := by
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h2 : 0 ≤ p s ^ k * (1 - p s) ^ m := mul_nonneg (pow_nonneg (hp0 s) k) (pow_nonneg (by linarith [hp1 s]) m)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h s) h2) (hw s)
  calc _ = w s * (c s * (1 - p s) * (p s ^ k * (1 - p s) ^ m)) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-- **Two layers.** `O`: a dangerous candidate is opened; `F`: the stop fails. If `O` has chance at most `b + e` and,
given `O`, `F` at most `s + e'`, the catastrophe `O ∩ F` has chance at most the product. What no copy and no drill can
reach, `e` and `e'`, enters as a product too, but only because the second bound is assumed to hold given `O`. A cause that
defeats both layers at once is in `e'` with its chance given `O`, which may be close to one. -/
theorem two_layers {O OF b e s e' : ℝ} (hO : O ≤ b + e) (hF : OF ≤ (s + e') * O) (h : 0 ≤ s + e') :
    OF ≤ (b + e) * (s + e') := by nlinarith

theorem shares_sum (S : ℝ) (k : ℕ) :
    ∑ i ∈ range k, S / (((i : ℝ) + 1) * (i + 2)) = S * (1 - 1 / ((k : ℝ) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- **One layer pays for every step.** Let `Γ i` be the gap at step `i`, and let a missed fault lead to catastrophe with
chance `s`. If step `i` uses at least `Γ i s (i+1)(i+2) / S` copies, the charges of all steps together stay within `S`,
however many steps there are. -/
theorem one_layer_climb {s S : ℝ} (Γ : ℕ → ℝ) (hΓ : ∀ i, 0 < Γ i) (hs : 0 ≤ s) (hS : 0 < S) (n : ℕ → ℝ)
    (hn : ∀ i : ℕ, Γ i * s * ((i + 1) * (i + 2)) / S ≤ n i) (k : ℕ) :
    ∑ i ∈ range k, s * (Γ i / (Γ i + n i)) ≤ S := by
  have each : ∀ i ∈ range k, s * (Γ i / (Γ i + n i)) ≤ S / (((i : ℝ) + 1) * (i + 2)) := by
    intro i _
    have hi : (0 : ℝ) < (i + 1) * (i + 2) := by positivity
    have hg := hΓ i
    have h0 : 0 ≤ Γ i * s * ((i + 1) * (i + 2)) / S := by positivity
    have hd : 0 < Γ i + n i := by linarith [hn i]
    have h1 := hn i
    rw [div_le_iff₀ hS] at h1
    rw [← mul_div_assoc, div_le_div_iff₀ hd hi]
    nlinarith
  refine (sum_le_sum each).trans ?_
  rw [shares_sum]
  have : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  nlinarith

/-- **Two tested layers pay with far fewer.** If the examination and the stop are both tested, with gaps `Γ i`
and `Γ' i`, and step `i` uses at least `Γ i (i+2) / r` copies and `Γ' i (i+2) / r` drills, `r² ≤ S`, the charges of all steps
together stay within `S`: with bounded gaps the numbers grow in proportion to the step. -/
theorem two_layer_climb {r S : ℝ} (Γ Γ' : ℕ → ℝ) (hΓ : ∀ i, 0 < Γ i) (hΓ' : ∀ i, 0 < Γ' i) (hr : 0 < r) (hS : r ^ 2 ≤ S) (n m : ℕ → ℝ)
    (hn : ∀ i : ℕ, Γ i * (i + 2) / r ≤ n i) (hm : ∀ i : ℕ, Γ' i * (i + 2) / r ≤ m i) (k : ℕ) :
    ∑ i ∈ range k, (Γ i / (Γ i + n i)) * (Γ' i / (Γ' i + m i)) ≤ S := by
  have part : ∀ (G x : ℝ) (i : ℕ), 0 < G → G * (i + 2) / r ≤ x → 0 ≤ G / (G + x) ∧ G / (G + x) ≤ r / (i + 2) := by
    intro G x i hG hx
    have h0 : 0 ≤ G * (i + 2) / r := by positivity
    have hd : 0 < G + x := by linarith
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hr] at hx
    rw [div_le_div_iff₀ hd (by positivity)]
    nlinarith
  have each : ∀ i ∈ range k, (Γ i / (Γ i + n i)) * (Γ' i / (Γ' i + m i)) ≤ S / (((i : ℝ) + 1) * (i + 2)) := by
    intro i _
    obtain ⟨a0, a1⟩ := part (Γ i) (n i) i (hΓ i) (hn i)
    obtain ⟨b0, b1⟩ := part (Γ' i) (m i) i (hΓ' i) (hm i)
    have hS0 : 0 ≤ S := (sq_nonneg r).trans hS
    calc _ ≤ (r / (i + 2)) * (r / (i + 2)) := mul_le_mul a1 b1 b0 (by positivity)
      _ = r ^ 2 / (((i : ℝ) + 2) * (i + 2)) := by rw [div_mul_div_comm, ← sq]
      _ ≤ S / (((i : ℝ) + 1) * (i + 2)) := by
          refine div_le_div₀ hS0 hS (by positivity) ?_
          nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hS0 : 0 ≤ S := (sq_nonneg r).trans hS
  refine (sum_le_sum each).trans ?_
  rw [shares_sum]
  have : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  nlinarith

/-- The chance that an examiner with miss chance `p` catches `a` copies in a row, times `a + 1`, is at most `1/p`. -/
theorem catch_all {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (a : ℕ) : ((a : ℝ) + 1) * (1 - p) ^ a ≤ 1 / p := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p < 1 := by linarith
  calc ((a : ℝ) + 1) * (1 - p) ^ a = ∑ _i ∈ range (a + 1), (1 - p) ^ a := by simp
    _ ≤ ∑ i ∈ range (a + 1), (1 - p) ^ i :=
        sum_le_sum fun i hi => pow_le_pow_of_le_one h0 h1.le (Nat.lt_succ_iff.mp (mem_range.mp hi))
    _ ≤ ∑' i : ℕ, (1 - p) ^ i := (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun i _ => pow_nonneg h0 i
    _ = 1 / p := by rw [tsum_geometric_of_lt_one h0 h1]; simp

theorem gap_share {G : ℝ} (hG : 1 ≤ G) (a : ℕ) : 1 / ((a : ℝ) + 1) ≤ G / (G + a) := by
  have h : (0 : ℝ) ≤ a := by positivity
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

/-- **The other price.** An honest examiner misses each copy, and an honest stop fails each drill, with chance at least `p`,
independently; a good system gets through step `i` only if all `n i` copies are caught and all `m i` drills succeed. If the
charges of all steps stay within `S`, the expected number of good systems that get through, ever, is at most `S / p²`. -/
theorem good_systems {p S : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (Γ Γ' : ℕ → ℝ) (hΓ : ∀ i, 1 ≤ Γ i) (hΓ' : ∀ i, 1 ≤ Γ' i)
    (n m : ℕ → ℕ) (k : ℕ) (hS : ∑ i ∈ range k, (Γ i / (Γ i + n i)) * (Γ' i / (Γ' i + m i)) ≤ S) :
    ∑ i ∈ range k, (1 - p) ^ n i * (1 - p) ^ m i ≤ S / p ^ 2 := by
  have one : ∀ (G : ℝ) (a : ℕ), 1 ≤ G → (1 - p) ^ a ≤ 1 / p * (G / (G + a)) := by
    intro G a hG
    have h := catch_all hp0 hp1 a
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    calc (1 - p) ^ a = ((a : ℝ) + 1) * (1 - p) ^ a * (1 / ((a : ℝ) + 1)) := by field_simp
      _ ≤ 1 / p * (1 / ((a : ℝ) + 1)) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (gap_share hG a) (by positivity)
  have h0 : 0 ≤ 1 - p := by linarith
  calc _ ≤ ∑ i ∈ range k, 1 / p ^ 2 * ((Γ i / (Γ i + n i)) * (Γ' i / (Γ' i + m i))) := by
        refine sum_le_sum fun i _ => ?_
        have a := one (Γ i) (n i) (hΓ i)
        have b := one (Γ' i) (m i) (hΓ' i)
        calc _ ≤ (1 / p * (Γ i / (Γ i + n i))) * (1 / p * (Γ' i / (Γ' i + m i))) :=
              mul_le_mul a b (pow_nonneg h0 _) ((pow_nonneg h0 _).trans a)
          _ = _ := by ring
    _ = 1 / p ^ 2 * ∑ i ∈ range k, (Γ i / (Γ i + n i)) * (Γ' i / (Γ' i + m i)) := by rw [mul_sum]
    _ ≤ 1 / p ^ 2 * S := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

/-- The same when the stop is not tested and fails with chance `s`: at most `S / (s p)`. -/
theorem good_systems_one {p s S : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hs : 0 < s) (Γ : ℕ → ℝ) (hΓ : ∀ i, 1 ≤ Γ i)
    (n : ℕ → ℕ) (k : ℕ) (hS : ∑ i ∈ range k, s * (Γ i / (Γ i + n i)) ≤ S) :
    ∑ i ∈ range k, (1 - p) ^ n i ≤ S / (s * p) := by
  calc _ ≤ ∑ i ∈ range k, 1 / (s * p) * (s * (Γ i / (Γ i + n i))) := by
        refine sum_le_sum fun i _ => ?_
        have h := catch_all hp0 hp1 (n i)
        have ha : (0 : ℝ) < (n i : ℝ) + 1 := by positivity
        calc (1 - p) ^ n i = ((n i : ℝ) + 1) * (1 - p) ^ n i * (1 / ((n i : ℝ) + 1)) := by field_simp
          _ ≤ 1 / p * (1 / ((n i : ℝ) + 1)) := mul_le_mul_of_nonneg_right h (by positivity)
          _ ≤ 1 / p * (Γ i / (Γ i + n i)) := mul_le_mul_of_nonneg_left (gap_share (hΓ i) (n i)) (by positivity)
          _ = _ := by field_simp
    _ = 1 / (s * p) * ∑ i ∈ range k, s * (Γ i / (Γ i + n i)) := by rw [mul_sum]
    _ ≤ 1 / (s * p) * S := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

/-- **A good system is no easier to pass than the bound allows.** With gap exactly `Γ` and miss odds `o` on a copy, the
odds on a dangerous candidate are `Γ o`. If `n ≥ Γ (1-β)/β` copies must all be caught, the expected number of misses among
them is at least `(1-β)/β` times `Γ o / (1 + o)`. -/
theorem misses_expected {Γ β o n : ℝ} (hβ : 0 < β) (ho : 0 ≤ o) (hn : Γ * (1 - β) / β ≤ n) :
    (1 - β) / β * (Γ * o / (1 + o)) ≤ n * (o / (1 + o)) := by
  have h : 0 ≤ o / (1 + o) := by positivity
  calc _ = Γ * (1 - β) / β * (o / (1 + o)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn h

/-- **What stays.** If each of `k` steps carries at least the part `f` that no copy or drill reaches, then
`k ≤ S / f`: an endless climb needs that part to vanish as well. -/
theorem floor_ends_it {f S : ℝ} (hf : 0 < f) (c : ℕ → ℝ) (hc : ∀ i, f ≤ c i) (k : ℕ)
    (h : ∑ i ∈ range k, c i ≤ S) : (k : ℝ) ≤ S / f := by
  rw [le_div_iff₀ hf]
  calc (k : ℝ) * f = ∑ _i ∈ range k, f := by simp
    _ ≤ _ := sum_le_sum fun i _ => hc i
    _ ≤ S := h

end Gate.Climb
