/-
veil: release 55, harm that recovers: the exact order of the average work, constant work under uneven recovery, the
printed schedule, and exponential doses (Propositions 11.16, 11.18, and 11.19). PROOFS, 22 December 2026.
The statements are those of statements/RecoveringIII_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.RecoveringIII: harm that recovers: the printed schedule, the exact orders, and exponential doses

Version 5's numbers. It completes `Veil.Recovering`, does not import it, and restates the helpers it needs.

1. Proposition 11.19: `constant_work_iff_uniform`: some positive constant work stands forever exactly when recovery is
   uniform over windows. `largest_constant_work`: the largest is `x / (g · sup S)`. `constant_work_certified`: it stands
   also when recovery is only known to be at least the certified one.
2. After Proposition 11.18, the exact order: `renewal_order`: for residues that never increase, the renewal schedule
   holds the level at exactly the threshold, and no schedule does more than twice its total work.
3. Proposition 11.16(a) with the exact product as first factor: `product_bound`, `product_forever`. The printed schedule
   `θ x / (A + ln ((t + 1) (t + 2) / ε))`, rounds counted from 0: `printed_ratio_iff` (the exact condition on `A`),
   `printed_schedule` (from one moment `φ`), `product_schedule` (from the product), `exponential_schedule` (for doses
   with exponential tails), `printed_total_work` (the total work has no bound).
4. Exponential tails at the critical rate itself, as in the paper's example: `critical_tail`, `critical_schedule`.
5. Proposition 11.16(c), the exact order for exponential doses with a level that carries over: `one_series_decides`,
   `exact_order`, `any_tolerance_below`, `charge_finite_iff`. `exponential_doses_exist`: the premises are not empty.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Veil.RecoveringIII

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. Constant work when recovery varies over time (Proposition 11.19) -/

/-- (helper) The level is at least one round's dose. -/
theorem one_le_level (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) : ∀ t, 1 ≤ S t := by
  intro t
  induction t with
  | zero => exact hS0.ge
  | succ t ih =>
    rw [hS t]
    have := mul_nonneg (ha0 (t + 1)) (zero_le_one.trans ih)
    linarith

/-- (helper) If the level is at most `G`, the share left after any `n` rounds is at most `G · (1 − 1 / G) ^ n`. -/
theorem window_le_geometric (a S : ℕ → ℝ) (G : ℝ) (ha0 : ∀ j, 0 ≤ a j) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (hG : ∀ t, S t ≤ G) (s n : ℕ) :
    ∏ j ∈ range n, a (s + 1 + j) ≤ G * (1 - 1 / G) ^ n := by
  have h1 := one_le_level a S ha0 hS0 hS
  have hG1 : 1 ≤ G := (h1 0).trans (hG 0)
  have hGpos : 0 < G := by linarith
  have hr0 : 0 ≤ 1 - 1 / G := by
    rw [sub_nonneg, div_le_one hGpos]; exact hG1
  have key : ∀ n, (∏ j ∈ range n, a (s + 1 + j)) * S s ≤ (1 - 1 / G) ^ n * S (s + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : a (s + 1 + n) * S (s + n) = S (s + (n + 1)) - 1 := by
        have := hS (s + n)
        rw [show s + (n + 1) = s + n + 1 by ring, this, show s + 1 + n = s + n + 1 by ring]; ring
      have e2 : S (s + (n + 1)) - 1 ≤ (1 - 1 / G) * S (s + (n + 1)) := by
        have : S (s + (n + 1)) / G ≤ 1 := (div_le_one hGpos).2 (hG _)
        have e3 : (1 - 1 / G) * S (s + (n + 1)) = S (s + (n + 1)) - S (s + (n + 1)) / G := by ring
        rw [e3]; linarith
      calc (∏ j ∈ range (n + 1), a (s + 1 + j)) * S s
          = a (s + 1 + n) * ((∏ j ∈ range n, a (s + 1 + j)) * S s) := by
            rw [prod_range_succ]; ring
        _ ≤ a (s + 1 + n) * ((1 - 1 / G) ^ n * S (s + n)) :=
            mul_le_mul_of_nonneg_left ih (ha0 _)
        _ = (1 - 1 / G) ^ n * (a (s + 1 + n) * S (s + n)) := by ring
        _ ≤ (1 - 1 / G) ^ n * ((1 - 1 / G) * S (s + (n + 1))) := by
            rw [e1]; exact mul_le_mul_of_nonneg_left e2 (pow_nonneg hr0 n)
        _ = (1 - 1 / G) ^ (n + 1) * S (s + (n + 1)) := by ring
  have hP : 0 ≤ ∏ j ∈ range n, a (s + 1 + j) := prod_nonneg fun j _ => ha0 _
  calc ∏ j ∈ range n, a (s + 1 + j)
      ≤ (∏ j ∈ range n, a (s + 1 + j)) * S s := le_mul_of_one_le_right hP (h1 s)
    _ ≤ (1 - 1 / G) ^ n * S (s + n) := key n
    _ ≤ (1 - 1 / G) ^ n * G := mul_le_mul_of_nonneg_left (hG _) (pow_nonneg hr0 n)
    _ = G * (1 - 1 / G) ^ n := by ring

/-- (helper) The level `n` rounds later is at most `n` new doses and the share left of the level now. -/
theorem level_window (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (t n : ℕ) :
    S (t + n) ≤ n + (∏ j ∈ range n, a (t + 1 + j)) * S t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t + (n + 1) = t + n + 1 by ring, hS (t + n), prod_range_succ,
      show t + n + 1 = t + 1 + n by ring]
    have h1 := mul_le_mul_of_nonneg_left ih (ha0 (t + 1 + n))
    have h2 : a (t + 1 + n) * n ≤ 1 * n := mul_le_mul_of_nonneg_right (ha1 _) (Nat.cast_nonneg n)
    push_cast
    nlinarith [h1, h2]

/-- (helper) Uniform recovery bounds the level. If over every window of `N` rounds at most a share `q < 1` is left, the
level of unit work is at most `N / (1 − q)` forever. -/
theorem level_le_of_uniform (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (N : ℕ) (hN : 1 ≤ N) (q : ℝ)
    (hq : q < 1) (hw : ∀ s, ∏ j ∈ range N, a (s + 1 + j) ≤ q) :
    ∀ t, S t ≤ N / (1 - q) := by
  have hq0 : 0 ≤ q := le_trans (prod_nonneg fun j _ => ha0 _) (hw 0)
  have hq' : 0 < 1 - q := by linarith
  have h1 := one_le_level a S ha0 hS0 hS
  have hsmall : ∀ t : ℕ, S t ≤ t + 1 := by
    intro t
    induction t with
    | zero => simp [hS0]
    | succ t ih =>
      rw [hS t]
      have := mul_le_mul_of_nonneg_right (ha1 (t + 1)) (zero_le_one.trans (h1 t))
      push_cast; linarith
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases lt_or_ge t N with h | h
    · have h2 : (t : ℝ) + 1 ≤ N := by exact_mod_cast h
      refine ((hsmall t).trans h2).trans ?_
      rw [le_div_iff₀ hq']
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · have h3 := ih (t - N) (by omega)
      have h4 := level_window a S ha0 ha1 hS (t - N) N
      rw [Nat.sub_add_cancel h] at h4
      have h5 : (∏ j ∈ range N, a (t - N + 1 + j)) * S (t - N) ≤ q * (N / (1 - q)) :=
        mul_le_mul (hw _) h3 (zero_le_one.trans (h1 _)) hq0
      have h6 : (N : ℝ) + q * (N / (1 - q)) = N / (1 - q) := by field_simp; ring
      linarith

/-- (helper) The level is bounded exactly when recovery is uniform (`Veil.Recovering`, same name). Round `j` leaves a
share `a j ∈ [0, 1]` of the level and adds one dose. The level is bounded forever if and only if there are a length
`N ≥ 1` and a share `q < 1` such that every window of `N` consecutive rounds leaves at most `q`. -/
theorem bounded_iff_uniform (a S : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) :
    BddAbove (Set.range S) ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∃ q : ℝ, q < 1 ∧ ∀ s, ∏ j ∈ range N, a (s + j) ≤ q := by
  have ha0 : ∀ j, 0 ≤ a j := fun j => (ha j).1
  constructor
  · rintro ⟨G, hG⟩
    have hG' : ∀ t, S t ≤ G := fun t => hG ⟨t, rfl⟩
    have hG1 : 1 ≤ G := (one_le_level a S ha0 hS0 hS 0).trans (hG' 0)
    have hGpos : 0 < G := by linarith
    have hr0 : 0 ≤ 1 - 1 / G := by rw [sub_nonneg, div_le_one hGpos]; exact hG1
    have hr1 : 1 - 1 / G < 1 := by
      have : 0 < 1 / G := by positivity
      linarith
    have hlim : Tendsto (fun n : ℕ => G * (1 - 1 / G) ^ n) atTop (𝓝 (G * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul G
    rw [mul_zero] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine ⟨n + 1, by omega, 1 / 2, by norm_num, fun s => ?_⟩
    have h1 : ∏ j ∈ range (n + 1), a (s + j) = (∏ j ∈ range n, a (s + 1 + j)) * a s := by
      rw [prod_range_succ']
      simp [add_assoc, add_comm 1]
    rw [h1]
    have h2 := window_le_geometric a S G ha0 hS0 hS hG' s n
    have h3 : 0 ≤ ∏ j ∈ range n, a (s + 1 + j) := prod_nonneg fun j _ => ha0 _
    nlinarith [(ha s).2, mul_le_of_le_one_right h3 (ha s).2]
  · rintro ⟨N, hN, q, hq, hw⟩
    refine ⟨N / (1 - q), ?_⟩
    rintro _ ⟨t, rfl⟩
    exact level_le_of_uniform a S ha0 (fun j => (ha j).2) hS0 hS N hN q hq (fun s => hw (s + 1)) t

/-- (helper) Work that adds `d` in every round holds the level at `d` times the level of unit work. -/
theorem level_const (a S X : ℕ → ℝ) (d : ℝ) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (hX0 : X 0 = d)
    (hX : ∀ t, X (t + 1) = a (t + 1) * X t + d) : ∀ t, X t = d * S t := by
  intro t
  induction t with
  | zero => rw [hX0, hS0, mul_one]
  | succ t ih => rw [hX t, ih, hS t]; ring

/-- **Constant work and uniform recovery (Proposition 11.19).** Round `j` leaves a share `a j ∈ [0, 1]` of the level,
and one unit of work adds `g > 0`. Some positive constant work `w` keeps the level at most `x > 0` in every round if
and only if there are a length `N ≥ 1` and a share `q < 1` such that every window of `N` consecutive rounds leaves at
most `q`. -/
theorem constant_work_iff_uniform (a : ℕ → ℝ) (x g : ℝ) (hx : 0 < x) (hg : 0 < g)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    (∃ w, 0 < w ∧ ∀ X : ℕ → ℝ, X 0 = g * w → (∀ t, X (t + 1) = a (t + 1) * X t + g * w) →
        ∀ t, X t ≤ x) ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∃ q : ℝ, q < 1 ∧ ∀ s, ∏ j ∈ range N, a (s + j) ≤ q := by
  let S : ℕ → ℝ := fun t => Nat.rec 1 (fun t s => 1 + a (t + 1) * s) t
  have hS0 : S 0 = 1 := rfl
  have hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t := fun _ => rfl
  have h1 := one_le_level a S (fun j => (ha j).1) hS0 hS
  rw [← bounded_iff_uniform a S ha hS0 hS]
  constructor
  · rintro ⟨w, hw, h⟩
    have hgw : 0 < g * w := mul_pos hg hw
    refine ⟨x / (g * w), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h2 := h (fun t => g * w * S t) (by simp [hS0]) (fun t => by simp only [hS t]; ring) t
    rw [le_div_iff₀ hgw, mul_comm]
    exact h2
  · rintro ⟨G, hG⟩
    have hG' : ∀ t, S t ≤ G := fun t => hG ⟨t, rfl⟩
    have hGpos : 0 < G := lt_of_lt_of_le zero_lt_one ((h1 0).trans (hG' 0))
    refine ⟨x / (g * G), by positivity, fun X hX0 hX t => ?_⟩
    rw [level_const a S X _ hS0 hS hX0 hX t]
    calc g * (x / (g * G)) * S t ≤ g * (x / (g * G)) * G :=
          mul_le_mul_of_nonneg_left (hG' t) (by positivity)
      _ = x := by field_simp

/-- (helper) A multiple of a bounded level is at most `x` in every round exactly when it is at the supremum. -/
theorem mul_level_le_iff (S : ℕ → ℝ) (x g w : ℝ) (hg : 0 < g) (h1 : ∀ t, 1 ≤ S t)
    (hb : BddAbove (Set.range S)) (hw : 0 ≤ w) :
    (∀ t, g * w * S t ≤ x) ↔ w ≤ x / (g * ⨆ t, S t) := by
  have hle : ∀ t, S t ≤ ⨆ t, S t := fun t => le_ciSup hb t
  have hpos : 0 < ⨆ t, S t := lt_of_lt_of_le zero_lt_one ((h1 0).trans (hle 0))
  rw [le_div_iff₀ (mul_pos hg hpos)]
  constructor
  · intro h
    rcases hw.eq_or_lt with h0 | h0
    · have := h 0
      rw [← h0] at this ⊢
      simpa using this
    · have h2 : ⨆ t, S t ≤ x / (g * w) := ciSup_le fun t => by
        rw [le_div_iff₀ (mul_pos hg h0), mul_comm]; exact h t
      rw [le_div_iff₀ (mul_pos hg h0)] at h2
      linarith
  · intro h t
    have := mul_le_mul_of_nonneg_left (hle t) (mul_nonneg hg.le hw)
    linarith

/-- **The largest constant work (Proposition 11.19).** With `S` the level of unit work, bounded, constant work `w ≥ 0`
that adds `g > 0` a unit keeps the level at most `x` in every round if and only if `w ≤ x / (g · sup S)`. Boundedness
is asked because Lean gives an unbounded set of reals the supremum `0`. -/
theorem largest_constant_work (a S X : ℕ → ℝ) (x g w : ℝ) (hg : 0 < g) (ha0 : ∀ j, 0 ≤ a j)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t)
    (hb : BddAbove (Set.range S)) (hw : 0 ≤ w) (hX0 : X 0 = g * w)
    (hX : ∀ t, X (t + 1) = a (t + 1) * X t + g * w) :
    (∀ t, X t ≤ x) ↔ w ≤ x / (g * ⨆ t, S t) := by
  rw [← mul_level_le_iff S x g w hg (one_le_level a S ha0 hS0 hS) hb hw]
  exact forall_congr' fun t => by rw [level_const a S X _ hS0 hS hX0 hX t]

/-- **Certified recovery is enough.** If each round leaves at most the certified share `a j` of the level and adds at
most `g · w`, with `0 ≤ w ≤ x / (g · sup S)`, the level is at most `x` in every round. -/
theorem constant_work_certified (a S X : ℕ → ℝ) (x g w : ℝ) (hg : 0 < g) (ha0 : ∀ j, 0 ≤ a j)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t)
    (hb : BddAbove (Set.range S)) (hw : 0 ≤ w) (hwx : w ≤ x / (g * ⨆ t, S t)) (hX0 : X 0 ≤ g * w)
    (hX : ∀ t, X (t + 1) ≤ a (t + 1) * X t + g * w) : ∀ t, X t ≤ x := by
  have h1 : ∀ t, X t ≤ g * w * S t := by
    intro t
    induction t with
    | zero => rw [hS0, mul_one]; exact hX0
    | succ t ih =>
      have := mul_le_mul_of_nonneg_left ih (ha0 (t + 1))
      rw [hS t]
      linarith [hX t]
  exact fun t => (h1 t).trans
    ((mul_level_le_iff S x g w hg (one_le_level a S ha0 hS0 hS) hb hw).2 hwx t)

/-! ### 2. The exact order of the average work (after Proposition 11.18) -/

/-- The renewal schedule of the residues `h`: one unit in round 0, and in round `t + 1` exactly what the work of the
rounds before loses in that round, `∑ s ≤ t, (h (t − s) − h (t + 1 − s)) · (work of round s)`. -/
noncomputable def renewalWork (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => ∑ s : Fin (t + 1), (h (t - s) - h (t + 1 - s)) * renewalWork h s
  termination_by t => t
  decreasing_by exact s.2

/-- (helper) The recursion of the renewal schedule as a sum over `range`. -/
theorem renewalWork_succ (h : ℕ → ℝ) (t : ℕ) :
    renewalWork h (t + 1) = ∑ s ∈ range (t + 1), (h (t - s) - h (t + 1 - s)) * renewalWork h s := by
  rw [renewalWork]
  exact Fin.sum_univ_eq_sum_range (fun s => (h (t - s) - h (t + 1 - s)) * renewalWork h s) (t + 1)

/-- (helper) For residues that never increase, the renewal schedule asks for no negative work. -/
theorem renewalWork_nonneg (h : ℕ → ℝ) (hh : Antitone h) (t : ℕ) : 0 ≤ renewalWork h t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [renewalWork]; exact zero_le_one
    | succ t =>
      rw [renewalWork_succ]
      refine sum_nonneg fun s hs => mul_nonneg (sub_nonneg.2 (hh (by omega))) (ih s ?_)
      exact mem_range.1 hs

/-- (helper) The renewal schedule holds the level of its work at exactly 1. -/
theorem renewalWork_level (h : ℕ → ℝ) (h0 : h 0 = 1) (t : ℕ) :
    ∑ s ∈ range (t + 1), h (t - s) * renewalWork h s = 1 := by
  induction t with
  | zero => simp [h0, renewalWork]
  | succ t ih =>
    rw [sum_range_succ, Nat.sub_self, h0, one_mul, renewalWork_succ, ← sum_add_distrib, ← ih]
    exact sum_congr rfl fun s _ => by ring

/-- (helper) Summing the level over the rounds counts the work of round `s` once for every residue it has shown. -/
theorem sum_level_eq (h w : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, ∑ s ∈ range (t + 1), h (t - s) * w s
      = ∑ s ∈ range T, (∑ k ∈ range (T - s), h k) * w s := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun s => h (T - s) * w s),
      sum_range_succ (fun s => (∑ k ∈ range (T + 1 - s), h k) * w s), ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      have hs' : s < T := mem_range.1 hs
      rw [show T + 1 - s = T - s + 1 by omega, sum_range_succ]
      ring
    · simp

/-- **The exact order of the average work (after Proposition 11.18).** Let the residues `h` be at least `0`, never
increase, and start at `h 0 = 1`, and write `H t = h 0 + ... + h t`. The renewal schedule `x · renewalWork h` is at
least `0`, holds the level at exactly `x` in every round, and does at least `(t + 1) x / H t` of work through round
`t`. No work `w ≥ 0` that keeps the level at most `x` does more than `(2 t + 1) x / H t`. -/
theorem renewal_order (h : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) (hh : ∀ k, 0 ≤ h k) (hanti : Antitone h)
    (h0 : h 0 = 1) :
    (∀ s, 0 ≤ x * renewalWork h s) ∧
    (∀ t, ∑ s ∈ range (t + 1), h (t - s) * (x * renewalWork h s) = x) ∧
    (∀ t : ℕ, ((t : ℝ) + 1) * x / ∑ k ∈ range (t + 1), h k
      ≤ ∑ s ∈ range (t + 1), x * renewalWork h s) ∧
    ∀ w : ℕ → ℝ, (∀ s, 0 ≤ w s) → (∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) →
      ∀ t : ℕ, ∑ s ∈ range (t + 1), w s ≤ (2 * (t : ℝ) + 1) * x / ∑ k ∈ range (t + 1), h k := by
  have hH : ∀ t : ℕ, 0 < ∑ k ∈ range (t + 1), h k := fun t => by
    rw [sum_range_succ', h0]
    linarith [sum_nonneg fun k (_ : k ∈ range t) => hh (k + 1)]
  have hu : ∀ s, 0 ≤ x * renewalWork h s := fun s => mul_nonneg hx (renewalWork_nonneg h hanti s)
  have hlev : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * (x * renewalWork h s) = x := fun t => by
    calc ∑ s ∈ range (t + 1), h (t - s) * (x * renewalWork h s)
        = x * ∑ s ∈ range (t + 1), h (t - s) * renewalWork h s := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ = x := by rw [renewalWork_level h h0 t, mul_one]
  have hmono : ∀ {m n : ℕ}, m ≤ n → ∑ k ∈ range m, h k ≤ ∑ k ∈ range n, h k := fun hmn =>
    sum_le_sum_of_subset_of_nonneg (range_mono hmn) fun k _ _ => hh k
  refine ⟨hu, hlev, fun t => ?_, fun w hw hwx t => ?_⟩
  · have h1 := sum_level_eq h (fun s => x * renewalWork h s) (t + 1)
    simp only [hlev, sum_const, card_range, nsmul_eq_mul] at h1
    rw [div_le_iff₀ (hH t)]
    push_cast at h1
    rw [h1, sum_mul]
    refine sum_le_sum fun s _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hmono (by omega)) (hu s)
  · have h1 := sum_level_eq h w (2 * t + 1)
    have h2 : ∑ τ ∈ range (2 * t + 1), ∑ s ∈ range (τ + 1), h (τ - s) * w s
        ≤ (2 * (t : ℝ) + 1) * x := by
      refine (sum_le_sum fun τ _ => hwx τ).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    rw [le_div_iff₀ (hH t), sum_mul]
    calc ∑ s ∈ range (t + 1), w s * ∑ k ∈ range (t + 1), h k
        ≤ ∑ s ∈ range (t + 1), (∑ k ∈ range (2 * t + 1 - s), h k) * w s := by
          refine sum_le_sum fun s hs => ?_
          have hs' := mem_range.1 hs
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hmono (by omega)) (hw s)
      _ ≤ ∑ s ∈ range (2 * t + 1), (∑ k ∈ range (2 * t + 1 - s), h k) * w s :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s _ _ =>
            mul_nonneg (sum_nonneg fun k _ => hh k) (hw s)
      _ ≤ (2 * (t : ℝ) + 1) * x := h1 ▸ h2

/-! ### 3. Exponential moments given every past -/

/-- (helper) If `U` has mean at most `C` on every event of the past, then `E[G · U] ≤ C · E[G]` for every nonnegative
`G` fixed by the past. -/
theorem lintegral_mul_le_of_past {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hm : m ≤ mΩ) (U : Ω → ℝ≥0∞)
    (hU : Measurable U) (C : ℝ≥0∞)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, U ω ∂μ ≤ C * μ A) (G : Ω → ℝ≥0∞)
    (hG : Measurable[m] G) : ∫⁻ ω, G ω * U ω ∂μ ≤ C * ∫⁻ ω, G ω ∂μ := by
  have h1 : (μ.withDensity U).trim hm ≤ (C • μ).trim hm := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm A hA)]
    simpa using h A hA
  calc ∫⁻ ω, G ω * U ω ∂μ = ∫⁻ ω, G ω ∂(μ.withDensity U) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hU (hG.mono hm le_rfl)]
        exact lintegral_congr fun ω => by simp [mul_comm]
    _ = ∫⁻ ω, G ω ∂((μ.withDensity U).trim hm) := (lintegral_trim hm hG).symm
    _ ≤ ∫⁻ ω, G ω ∂((C • μ).trim hm) := lintegral_mono' h1 le_rfl
    _ = ∫⁻ ω, G ω ∂(C • μ) := lintegral_trim hm hG
    _ = C * ∫⁻ ω, G ω ∂μ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- (helper) A bound on Mathlib's conditional expectation of an integrable `f ≥ 0` is a bound on its mean over every
event of the past. -/
theorem past_of_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (f : Ω → ℝ) (C : ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ)
    (hcond : μ[f | m] ≤ᵐ[μ] fun _ => C) (A : Set Ω) (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal C * μ A := by
  have hC : 0 ≤ C := by
    obtain ⟨ω, h1, h2⟩ := ((condExp_nonneg (m := m) (Eventually.of_forall hf0 : 0 ≤ᵐ[μ] f)).and
      hcond).exists
    exact le_trans h1 h2
  have h1 : ∫ ω in A, f ω ∂μ ≤ C * μ.real A := by
    rw [← setIntegral_condExp hm hf hA]
    calc ∫ ω in A, (μ[f | m]) ω ∂μ ≤ ∫ _ω in A, C ∂μ :=
          setIntegral_mono_ae integrable_condExp.integrableOn (integrable_const _).integrableOn hcond
      _ = C * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Eventually.of_forall hf0)]
  calc ENNReal.ofReal (∫ ω in A, f ω ∂μ) ≤ ENNReal.ofReal (C * μ.real A) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal C * μ A := by rw [ENNReal.ofReal_mul hC, ofReal_measureReal]

/-- (helper) If `exp z` is integrable, so is `exp (l z)` for `l ∈ [0, 1]`. -/
theorem integrable_exp_mul [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZ : Measurable Z) (l : ℝ)
    (hl : l ∈ Set.Icc (0 : ℝ) 1) (hint : Integrable (fun ω => Real.exp (Z ω)) μ) :
    Integrable (fun ω => Real.exp (l * Z ω)) μ := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' (hZ.const_mul l).exp.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [Pi.add_apply]
  rcases le_total 0 (Z ω) with h | h
  · have : Real.exp (l * Z ω) ≤ Real.exp (Z ω) :=
      Real.exp_le_exp.2 (mul_le_of_le_one_left h hl.2)
    linarith
  · have : Real.exp (l * Z ω) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl.1 h)
    linarith [Real.exp_pos (Z ω)]

/-- (helper) `E[exp (θ V) | past] ≤ φ` gives `E[exp (l θ V) | past] ≤ φ ^ l` for `l ∈ [0, 1]` (Jensen's inequality,
conditionally), on every event of the past. -/
theorem past_tilt {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (Z : Ω → ℝ) (hZ : Measurable Z) (φ l : ℝ) (hφ : 1 ≤ φ)
    (hl : l ∈ Set.Icc (0 : ℝ) 1) (hint : Integrable (fun ω => Real.exp (Z ω)) μ)
    (hcond : μ[fun ω => Real.exp (Z ω) | m] ≤ᵐ[μ] fun _ => φ) (A : Set Ω)
    (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * Z ω)) ∂μ ≤ ENNReal.ofReal (φ ^ l) * μ A := by
  have hφ0 : 0 < φ := by linarith
  have h1l : 0 ≤ 1 - l := sub_nonneg.2 hl.2
  have hp : 0 ≤ φ ^ l := Real.rpow_nonneg hφ0.le l
  -- the chord of the exponential
  have hchord : ∀ y : ℝ, Real.exp (l * y) ≤ φ ^ l * (1 - l) + φ ^ l * (l / φ) * Real.exp y := by
    intro y
    have h1 := convexOn_exp.2 (Set.mem_univ (y - Real.log φ)) (Set.mem_univ (0 : ℝ)) hl.1 h1l (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h1
    rw [Real.exp_sub, Real.exp_log hφ0] at h1
    have h2 : Real.exp (l * y) = φ ^ l * Real.exp (l * (y - Real.log φ)) := by
      rw [Real.rpow_def_of_pos hφ0, ← Real.exp_add]
      congr 1; ring
    rw [h2]
    calc φ ^ l * Real.exp (l * (y - Real.log φ)) ≤ φ ^ l * (l * (Real.exp y / φ) + (1 - l)) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ = φ ^ l * (1 - l) + φ ^ l * (l / φ) * Real.exp y := by ring
  have h2 := past_of_condExp hm _ φ (fun ω => (Real.exp_pos (Z ω)).le) hint hcond A hA
  have hc : 0 ≤ φ ^ l * (l / φ) := mul_nonneg hp (div_nonneg hl.1 hφ0.le)
  calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * Z ω)) ∂μ
      ≤ ∫⁻ ω in A, (ENNReal.ofReal (φ ^ l * (1 - l))
          + ENNReal.ofReal (φ ^ l * (l / φ)) * ENNReal.ofReal (Real.exp (Z ω))) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (mul_nonneg hp h1l)
          (mul_nonneg hc (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hchord _)
    _ = ENNReal.ofReal (φ ^ l * (1 - l)) * μ A
          + ENNReal.ofReal (φ ^ l * (l / φ)) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z ω)) ∂μ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul _ hZ.exp.ennreal_ofReal]
    _ ≤ ENNReal.ofReal (φ ^ l * (1 - l)) * μ A
          + ENNReal.ofReal (φ ^ l * (l / φ)) * (ENNReal.ofReal φ * μ A) := by gcongr
    _ = ENNReal.ofReal (φ ^ l) * μ A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc, ← add_mul,
          ← ENNReal.ofReal_add (mul_nonneg hp h1l) (mul_nonneg hc hφ0.le)]
        congr 2
        field_simp
        ring

/-! ### 4. The product bound for a level that carries over -/

/-- The level that starts empty, keeps the share `r0` in each round, and gains `w t · W t` in round `t`. -/
def carried (r0 : ℝ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun ω => r0 * carried r0 w W t ω + w t * W t ω

/-- (helper) The level after round `t` is known once the doses of rounds `0, …, t − 1` are. -/
theorem carried_past (F : Filtration ℕ mΩ) (r0 : ℝ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (hWm : ∀ t, Measurable[F (t + 1)] (W t)) (t : ℕ) : Measurable[F t] (carried r0 w W t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    exact ((ih.mono (F.mono (Nat.le_succ t)) le_rfl).const_mul r0).add ((hWm t).const_mul (w t))

/-- (helper) A level that recovers at least the certified share and gains at most `w t · W t` is at most the level of
`carried`. -/
theorem le_carried (r0 : ℝ) (hr0 : 0 ≤ r0) (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + w t * W t ω) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω ≤ carried r0 w W t ω := by
  filter_upwards [hX0, ae_all_iff.2 hX] with ω h0 h1 t
  induction t with
  | zero => exact h0
  | succ t ih =>
    have := mul_le_mul_of_nonneg_left ih hr0
    have h2 : carried r0 w W (t + 1) ω = r0 * carried r0 w W t ω + w t * W t ω := rfl
    rw [h2]
    linarith [h1 t]

omit mΩ in
/-- (helper) One round of the level over its work: the old value keeps the factor `r0 · w t / w (t + 1)`. -/
theorem carried_div_succ (r0 : ℝ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ) (hw : ∀ t, 0 < w t) (t : ℕ) (ω : Ω) :
    carried r0 w W (t + 1 + 1) ω / w (t + 1)
      = r0 * w t / w (t + 1) * (carried r0 w W (t + 1) ω / w t) + W (t + 1) ω := by
  have h1 : carried r0 w W (t + 1 + 1) ω
      = r0 * carried r0 w W (t + 1) ω + w (t + 1) * W (t + 1) ω := rfl
  have h2 := (hw t).ne'
  have h3 := (hw (t + 1)).ne'
  rw [h1]
  field_simp

/-- (helper) A product of two numbers of which one is at most `1` and the other lies in `[0, 1]` is at most `1`. -/
theorem unit_mul_le {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  exact (mul_le_of_le_one_left hb0 ha).trans hb

/-- (helper) That factor lies between `0` and `r0 / β`. -/
theorem carry_factor (r0 β : ℝ) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hβ : 0 < β)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    0 ≤ r0 * w t / w (t + 1) ∧ r0 * w t / w (t + 1) ≤ r0 / β := by
  refine ⟨div_nonneg (mul_nonneg hr0 (hw t).le) (hw _).le, ?_⟩
  rw [div_le_div_iff₀ (hw _) hβ]
  nlinarith [mul_le_mul_of_nonneg_left (hβw t) hr0]

/-- (helper) **The exponential moment of the level over the work, at every tilt.** `Ψ l` bounds the mean of
`exp (l θ W t)` on every event of the past and does not fall in `l`. -/
theorem moment_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (r0 β θ : ℝ) (Ψ : ℝ → ℝ≥0∞) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hβ : 0 < β) (hrβ : r0 ≤ β)
    (hWm : ∀ t, Measurable[F (t + 1)] (W t)) (hΨ : MonotoneOn Ψ (Set.Icc 0 1))
    (hpast : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ Ψ l * μ A)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    ∀ l ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * (θ * (carried r0 w W (t + 1) ω / w t)))) ∂μ
        ≤ ∏ k ∈ range (t + 1), Ψ (l * (r0 / β) ^ k) := by
  have hr_nn : 0 ≤ r0 / β := div_nonneg hr0 hβ.le
  have hr_le : r0 / β ≤ 1 := (div_le_one hβ).2 hrβ
  induction t with
  | zero =>
    intro l hl
    have h1 := hpast 0 l hl Set.univ MeasurableSet.univ
    have h2 : ∀ ω, carried r0 w W (0 + 1) ω / w 0 = W 0 ω := fun ω => by
      have : carried r0 w W (0 + 1) ω = r0 * 0 + w 0 * W 0 ω := rfl
      rw [this, mul_zero, zero_add, mul_div_cancel_left₀ _ (hw 0).ne']
    simp only [h2]
    simpa using h1
  | succ t ih =>
    intro l hl
    set ρ : ℝ := r0 * w t / w (t + 1) with hρ
    obtain ⟨hρ0, hρr⟩ := carry_factor r0 β w hw hr0 hβ hβw t
    have hlρ : l * ρ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hl.1 hρ0, unit_mul_le hl.2 hρ0 (hρr.trans hr_le)⟩
    have hGm : Measurable[F (t + 1)] fun ω =>
        ENNReal.ofReal (Real.exp (l * ρ * (θ * (carried r0 w W (t + 1) ω / w t)))) :=
      ((((carried_past F r0 w W hWm (t + 1)).div_const (w t)).const_mul θ).const_mul
        (l * ρ)).exp.ennreal_ofReal
    have hUm : Measurable fun ω => ENNReal.ofReal (Real.exp (l * (θ * W (t + 1) ω))) :=
      ((((hWm (t + 1)).mono (F.le _) le_rfl).const_mul θ).const_mul l).exp.ennreal_ofReal
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (l * (θ * (carried r0 w W (t + 1 + 1) ω / w (t + 1))))) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ρ * (θ * (carried r0 w W (t + 1) ω / w t))))
            * ENNReal.ofReal (Real.exp (l * (θ * W (t + 1) ω))) ∂μ := by
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, carried_div_succ r0 w W hw]
          congr 2; ring
      _ ≤ Ψ l * ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ρ * (θ * (carried r0 w W (t + 1) ω / w t)))) ∂μ :=
          lintegral_mul_le_of_past (F.le (t + 1)) _ hUm _ (hpast (t + 1) l hl) _ hGm
      _ ≤ Ψ l * ∏ k ∈ range (t + 1), Ψ (l * ρ * (r0 / β) ^ k) := mul_le_mul' le_rfl (ih _ hlρ)
      _ ≤ Ψ l * ∏ k ∈ range (t + 1), Ψ (l * (r0 / β) ^ (k + 1)) := by
          refine mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => ?_)
          have hk0 : 0 ≤ (r0 / β) ^ k := pow_nonneg hr_nn k
          have hk1 : (r0 / β) ^ k ≤ 1 := pow_le_one₀ hr_nn hr_le
          refine hΨ ⟨mul_nonneg hlρ.1 hk0, unit_mul_le hlρ.2 hk0 hk1⟩
            ⟨mul_nonneg hl.1 (pow_nonneg hr_nn _), unit_mul_le hl.2 (pow_nonneg hr_nn _)
              (pow_le_one₀ hr_nn hr_le)⟩ ?_
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρr hk0) hl.1
      _ = ∏ k ∈ range (t + 1 + 1), Ψ (l * (r0 / β) ^ k) := by
          rw [prod_range_succ' _ (t + 1), pow_zero, mul_one, mul_comm]

/-- (helper) The moment at full tilt: either the doses are at least `0` or `Ψ` does not fall. For doses at least `0`,
`Ψ l` can be replaced by its least value on `[l, 1]`, which does not fall. -/
theorem full_moment_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (r0 β θ : ℝ) (Ψ : ℝ → ℝ≥0∞) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hβ : 0 < β) (hrβ : r0 ≤ β)
    (hθ : 0 < θ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hΨ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn Ψ (Set.Icc 0 1))
    (hpast : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ Ψ l * μ A)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (carried r0 w W (t + 1) ω / w t))) ∂μ
      ≤ ∏ k ∈ range (t + 1), Ψ ((r0 / β) ^ k) := by
  rcases hΨ with hW0 | hΨ
  · let Ψ' : ℝ → ℝ≥0∞ := fun l => ⨅ l' ∈ Set.Icc l 1, Ψ l'
    have h1 : MonotoneOn Ψ' (Set.Icc 0 1) := fun l1 _ l2 _ h12 =>
      le_iInf₂ fun l' hl' => iInf₂_le l' ⟨h12.trans hl'.1, hl'.2⟩
    have h2 : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ Ψ' l * μ A := by
      intro t l hl A hA
      rcases eq_or_ne (μ A) 0 with h0 | h0
      · rw [setLIntegral_measure_zero A _ h0]; exact zero_le
      · rw [← ENNReal.div_le_iff h0 (measure_ne_top μ A)]
        refine le_iInf₂ fun l' hl' => ?_
        rw [ENNReal.div_le_iff h0 (measure_ne_top μ A)]
        refine le_trans (lintegral_mono_ae (ae_restrict_of_ae ?_)) (hpast t l' ⟨hl.1.trans hl'.1, hl'.2⟩ A hA)
        filter_upwards [hW0 t] with ω hω
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right hl'.1 (mul_nonneg hθ.le hω)))
    have h3 := moment_le F w W r0 β θ Ψ' hw hr0 hβ hrβ hWm h1 h2 hβw t 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_mul] at h3
    refine h3.trans (Finset.prod_le_prod fun k _ => ?_)
    exact iInf₂_le _ ⟨le_rfl, pow_le_one₀ (div_nonneg hr0 hβ.le) ((div_le_one hβ).2 hrβ)⟩
  · have h3 := moment_le F w W r0 β θ Ψ hw hr0 hβ hrβ hWm hΨ hpast hβw t 1 ⟨zero_le_one, le_rfl⟩
    simpa only [one_mul] using h3

/-- (helper) The chance of being above `x` after round `t`, from the moment (Markov's inequality). -/
theorem round_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (x r0 β θ : ℝ) (Ψ : ℝ → ℝ≥0∞) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hβ : 0 < β) (hrβ : r0 ≤ β)
    (hθ : 0 < θ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hΨ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn Ψ (Set.Icc 0 1))
    (hpast : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ Ψ l * μ A)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    μ {ω | x < carried r0 w W (t + 1) ω}
      ≤ (∏ k ∈ range (t + 1), Ψ ((r0 / β) ^ k)) * ENNReal.ofReal (Real.exp (-(θ * x / w t))) := by
  have hmeas : Measurable fun ω => ENNReal.ofReal (Real.exp (θ * (carried r0 w W (t + 1) ω / w t))) :=
    ((((carried_past F r0 w W hWm (t + 1)).mono (F.le _) le_rfl).div_const (w t)).const_mul
      θ).exp.ennreal_ofReal
  have hε : ENNReal.ofReal (Real.exp (θ * x / w t)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  calc μ {ω | x < carried r0 w W (t + 1) ω}
      ≤ μ {ω | ENNReal.ofReal (Real.exp (θ * x / w t))
          ≤ ENNReal.ofReal (Real.exp (θ * (carried r0 w W (t + 1) ω / w t)))} := by
        refine measure_mono fun ω hω => ?_
        have hω' : x < carried r0 w W (t + 1) ω := hω
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hω'.le (hw t).le) hθ.le
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (carried r0 w W (t + 1) ω / w t))) ∂μ)
          / ENNReal.ofReal (Real.exp (θ * x / w t)) :=
        meas_ge_le_lintegral_div hmeas.aemeasurable hε ENNReal.ofReal_ne_top
    _ ≤ (∏ k ∈ range (t + 1), Ψ ((r0 / β) ^ k)) / ENNReal.ofReal (Real.exp (θ * x / w t)) :=
        ENNReal.div_le_div_right
          (full_moment_le F w W r0 β θ Ψ hw hr0 hβ hrβ hθ hWm hΨ hpast hβw t) _
    _ = _ := by rw [div_eq_mul_inv, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

/-- (helper) The chance that a dominated level is ever above `x ≥ 0` is at most the sum of the rounds' chances for
`carried`. -/
theorem ever_le (r0 : ℝ) (hr0 : 0 ≤ r0) (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + w t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ∑' t, μ {ω | x < carried r0 w W (t + 1) ω} := by
  refine (measure_mono_ae ?_).trans (measure_iUnion_le _)
  filter_upwards [le_carried r0 hr0 w W X hX0 hX] with ω hω h
  obtain ⟨t, ht⟩ := h
  have h1 := ht.trans_le (hω t)
  cases t with
  | zero => exact absurd h1 (not_lt.2 hx)
  | succ t => exact Set.mem_iUnion.2 ⟨t, h1⟩

/-- (helper) A bound on the conditional moment at every tilt, in the form the lemmas above use, with its sign. -/
theorem past_of_cond [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ) (θ : ℝ)
    (ψ : ℝ → ℝ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      μ[fun ω => Real.exp (l * (θ * W t ω)) | F t] ≤ᵐ[μ] fun _ => ψ l) :
    (∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ ENNReal.ofReal (ψ l) * μ A) ∧
    ∀ l ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ l := by
  refine ⟨fun t l hl A hA => ?_, fun l hl => ?_⟩
  · exact past_of_condExp (F.le t) _ (ψ l) (fun ω => (Real.exp_pos _).le)
      (integrable_exp_mul _ (((hWm t).mono (F.le _) le_rfl).const_mul θ) l hl (hint t))
      (hcond t l hl) A hA
  · obtain ⟨ω, h1, h2⟩ := ((condExp_nonneg (m := F 0) (Eventually.of_forall fun ω =>
      (Real.exp_pos (l * (θ * W 0 ω))).le : 0 ≤ᵐ[μ] fun ω => Real.exp (l * (θ * W 0 ω)))).and
      (hcond 0 l hl)).exists
    exact le_trans h1 h2

/-- **The product bound, one round (Proposition 11.16(a), with the exact product).** Each round leaves at most the
share `r0` of the level and adds at most `w t · W t`. The doses may depend on the past, with `E[exp (l θ W t) | past] ≤
ψ l` for every `l ∈ [0, 1]`, and either no dose is negative or `ψ` does not fall. The work falls no faster than by `β ≥
r0` a round. Then the chance that the level after round `t` passes `x` is at most `∏ k ≤ t, ψ ((r0 / β) ^ k) · exp (−θ
x / w t)`. -/
theorem product_bound [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x r0 β θ : ℝ) (ψ : ℝ → ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hβ : 0 < β)
    (hrβ : r0 ≤ β) (hθ : 0 < θ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hψ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn ψ (Set.Icc 0 1))
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      μ[fun ω => Real.exp (l * (θ * W t ω)) | F t] ≤ᵐ[μ] fun _ => ψ l)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    μ.real {ω | x < X (t + 1) ω}
      ≤ (∏ k ∈ range (t + 1), ψ ((r0 / β) ^ k)) * Real.exp (-(θ * x / w t)) := by
  obtain ⟨h1, h2⟩ := past_of_cond F W θ ψ hWm hint hcond
  have hk : ∀ k ∈ range (t + 1), 0 ≤ ψ ((r0 / β) ^ k) := fun k _ =>
    h2 _ ⟨pow_nonneg (div_nonneg hr0 hβ.le) k, pow_le_one₀ (div_nonneg hr0 hβ.le) ((div_le_one hβ).2 hrβ)⟩
  have h3 := round_le F w W x r0 β θ (fun l => ENNReal.ofReal (ψ l)) hw hr0 hβ hrβ hθ hWm
    (hψ.imp_right fun h l1 hl1 l2 hl2 h12 => ENNReal.ofReal_le_ofReal (h hl1 hl2 h12)) h1 hβw t
  rw [← ENNReal.ofReal_prod_of_nonneg hk, ← ENNReal.ofReal_mul (prod_nonneg hk)] at h3
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (prod_nonneg hk) (Real.exp_pos _).le)
    (le_trans (measure_mono_ae ?_) h3)
  filter_upwards [le_carried r0 hr0 w W X hX0 hX] with ω hω h
  exact lt_of_lt_of_le h (hω (t + 1))

/-- **The product bound, forever.** Under the premises of `product_bound`, the chance of ever passing `x ≥ 0` is at
most the sum of the rounds' bounds. -/
theorem product_forever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x r0 β θ : ℝ) (ψ : ℝ → ℝ) (hx : 0 ≤ x) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0)
    (hβ : 0 < β) (hrβ : r0 ≤ β) (hθ : 0 < θ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hψ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn ψ (Set.Icc 0 1))
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      μ[fun ω => Real.exp (l * (θ * W t ω)) | F t] ≤ᵐ[μ] fun _ => ψ l)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) :
    μ {ω | ∃ t, x < X t ω}
      ≤ ∑' t, ENNReal.ofReal ((∏ k ∈ range (t + 1), ψ ((r0 / β) ^ k)) * Real.exp (-(θ * x / w t))) := by
  refine (ever_le r0 hr0 w W X x hx hX0 hX).trans (tsum_le_tsum fun t => ?_)
  rw [← ofReal_measureReal (μ := μ)]
  exact ENNReal.ofReal_le_ofReal (product_bound F w W (carried r0 w W) x r0 β θ ψ hw hr0 hβ hrβ hθ hWm
    hψ hint hcond (Eventually.of_forall fun _ => le_rfl)
    (fun t => Eventually.of_forall fun _ => le_rfl) hβw t)

/-! ### 5. The printed schedule -/

/-- The schedule Proposition 11.16(a) prints, `θ x / (A + ln ((t + 1) (t + 2) / ε))`, rounds counted from 0. -/
noncomputable def printedWork (θ x A ε : ℝ) (t : ℕ) : ℝ :=
  θ * x / (A + Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε))

/-- (helper) The logarithm in the schedule rises by less in every later round, and rises. -/
theorem printed_log_step (ε : ℝ) (hε : 0 < ε) (t : ℕ) :
    Real.log (2 / ε) ≤ Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε) ∧
    Real.log ((((t + 1 : ℕ) : ℝ) + 1) * (((t + 1 : ℕ) : ℝ) + 2) / ε)
        - Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε)
      ≤ Real.log (6 / ε) - Real.log (2 / ε) := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  constructor
  · exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by nlinarith) hε.le)
  · rw [← Real.log_div (by positivity) (by positivity), ← Real.log_div (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    rw [div_div_div_cancel_right₀ hε.ne', div_div_div_cancel_right₀ hε.ne',
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- **The exact condition on `A`.** Let the schedule start positive. It falls no faster than by `β` in every round if
and only if it does so in the first, `β (A + ln (6 / ε)) ≤ A + ln (2 / ε)`; for `β < 1` this says
`A ≥ (β ln (6 / ε) − ln (2 / ε)) / (1 − β)`. -/
theorem printed_ratio_iff (θ x A ε β : ℝ) (hθx : 0 < θ * x) (hε : 0 < ε)
    (hpos : 0 < A + Real.log (2 / ε)) :
    ((∀ t, β * printedWork θ x A ε t ≤ printedWork θ x A ε (t + 1)) ↔
      β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε)) ∧
    (β < 1 → (β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε) ↔
      (β * Real.log (6 / ε) - Real.log (2 / ε)) / (1 - β) ≤ A)) := by
  have h26 : Real.log (2 / ε) < Real.log (6 / ε) :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) hε)
  have hL : ∀ t : ℕ, 0 < A + Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε) := fun t => by
    linarith [(printed_log_step ε hε t).1]
  have step : ∀ t : ℕ, β * printedWork θ x A ε t ≤ printedWork θ x A ε (t + 1) ↔
      β * (A + Real.log ((((t + 1 : ℕ) : ℝ) + 1) * (((t + 1 : ℕ) : ℝ) + 2) / ε))
        ≤ A + Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε) := by
    intro t
    rw [printedWork, printedWork, mul_div_assoc', div_le_div_iff₀ (hL t) (hL (t + 1)),
      show β * (θ * x) * (A + Real.log ((((t + 1 : ℕ) : ℝ) + 1) * (((t + 1 : ℕ) : ℝ) + 2) / ε))
        = θ * x * (β * (A + Real.log ((((t + 1 : ℕ) : ℝ) + 1) * (((t + 1 : ℕ) : ℝ) + 2) / ε))) by ring]
    exact mul_le_mul_iff_right₀ hθx
  refine ⟨⟨fun h => ?_, fun h t => (step t).2 ?_⟩, fun hβ1 => ?_⟩
  · have := (step 0).1 (h 0)
    norm_num at this
    exact this
  · obtain ⟨h1, h2⟩ := printed_log_step ε hε t
    rcases le_or_gt β 0 with hβ | hβ
    · exact (mul_nonpos_of_nonpos_of_nonneg hβ (hL (t + 1)).le).trans (hL t).le
    · have hβ1 : β ≤ 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hβ.le]
  · rw [div_le_iff₀ (by linarith)]
    constructor <;> intro h <;> nlinarith

/-- (helper) `∑ t, 1 / ((t + 1) (t + 2)) ≤ 1`, in partial sums. -/
theorem sum_telescope (T : ℕ) :
    ∑ t ∈ range T, 1 / (((t : ℝ) + 1) * ((t : ℝ) + 2)) = 1 - 1 / ((T : ℝ) + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih]
    have h1 : (T : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (T : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (T : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- (helper) If on the printed schedule every round's chance is at most `exp A · exp (−θ x / w t)`, the chances sum to
at most `ε`. -/
theorem printed_sum_le (θ x A ε : ℝ) (hθx : 0 < θ * x) (hε : 0 < ε) (hpos : 0 < A + Real.log (2 / ε))
    (p : ℕ → ℝ≥0∞)
    (hp : ∀ t, p t ≤ ENNReal.ofReal (Real.exp A)
      * ENNReal.ofReal (Real.exp (-(θ * x / printedWork θ x A ε t)))) :
    ∑' t, p t ≤ ENNReal.ofReal ε := by
  refine (tsum_le_tsum hp).trans (ENNReal.tsum_le_of_sum_range_le fun T => ?_)
  have h1 : ∀ t : ℕ, ENNReal.ofReal (Real.exp A)
      * ENNReal.ofReal (Real.exp (-(θ * x / printedWork θ x A ε t)))
      = ENNReal.ofReal (ε * (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2)))) := by
    intro t
    have hL : 0 < A + Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε) := by
      linarith [(printed_log_step ε hε t).1]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, printedWork, div_div_cancel₀ hθx.ne', ← Real.exp_add,
      show A + -(A + Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε))
        = -Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε) by ring, Real.exp_neg,
      Real.exp_log (by positivity), inv_div]
    congr 1; ring
  simp only [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity, ← mul_sum, sum_telescope]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ 1 / ((T : ℝ) + 1) := by positivity
  nlinarith

/-- (helper) The printed schedule, for any bound `Ψ` on the moments, with `exp A` above every partial product. -/
theorem schedule_core [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ)
    (x r0 β θ A ε : ℝ) (Ψ : ℝ → ℝ≥0∞) (hx : 0 < x) (hr0 : 0 ≤ r0) (hβ : 0 < β) (hrβ : r0 ≤ β)
    (hθ : 0 < θ) (hε : 0 < ε) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hΨ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn Ψ (Set.Icc 0 1))
    (hpast : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ Ψ l * μ A)
    (hA : ∀ n, ∏ k ∈ range n, Ψ ((r0 / β) ^ k) ≤ ENNReal.ofReal (Real.exp A))
    (hAβ : β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + printedWork θ x A ε t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal ε := by
  rcases le_or_gt 1 ε with h1 | h1
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 h1)
  have hA0 : 0 ≤ A := by
    have := hA 0
    rw [prod_range_zero, ENNReal.one_le_ofReal, Real.one_le_exp_iff] at this
    exact this
  have hpos : 0 < A + Real.log (2 / ε) := by
    have : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
    linarith
  have hθx : 0 < θ * x := mul_pos hθ hx
  have hw : ∀ t, 0 < printedWork θ x A ε t := fun t =>
    div_pos hθx (by linarith [(printed_log_step ε hε t).1])
  refine (ever_le r0 hr0 _ W X x hx.le hX0 hX).trans
    (printed_sum_le θ x A ε hθx hε hpos _ fun t => ?_)
  exact (round_le F _ W x r0 β θ Ψ hw hr0 hβ hrβ hθ hWm hΨ hpast
    ((printed_ratio_iff θ x A ε β hθx hε hpos).1.2 hAβ) t).trans (mul_le_mul' (hA _) le_rfl)

/-- **The printed schedule, with the exact product (Proposition 11.16(a)).** If `exp A` is at least every partial
product of `ψ ((r0 / β) ^ k)` and `β (A + ln (6 / ε)) ≤ A + ln (2 / ε)`, then work `θ x / (A + ln ((t + 1) (t + 2) /
ε))` keeps the chance of ever passing `x` at most `ε`. -/
theorem product_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ)
    (x r0 β θ A ε : ℝ) (ψ : ℝ → ℝ) (hx : 0 < x) (hr0 : 0 ≤ r0) (hβ : 0 < β) (hrβ : r0 ≤ β)
    (hθ : 0 < θ) (hε : 0 < ε) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hψ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn ψ (Set.Icc 0 1))
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      μ[fun ω => Real.exp (l * (θ * W t ω)) | F t] ≤ᵐ[μ] fun _ => ψ l)
    (hA : ∀ n, ∏ k ∈ range n, ψ ((r0 / β) ^ k) ≤ Real.exp A)
    (hAβ : β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + printedWork θ x A ε t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal ε := by
  obtain ⟨h1, h2⟩ := past_of_cond F W θ ψ hWm hint hcond
  refine schedule_core F W X x r0 β θ A ε (fun l => ENNReal.ofReal (ψ l)) hx hr0 hβ hrβ hθ hε hWm
    (hψ.imp_right fun h l1 hl1 l2 hl2 h12 => ENNReal.ofReal_le_ofReal (h hl1 hl2 h12)) h1
    (fun n => ?_) hAβ hX0 hX
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => h2 _ ⟨pow_nonneg (div_nonneg hr0 hβ.le) k,
    pow_le_one₀ (div_nonneg hr0 hβ.le) ((div_le_one hβ).2 hrβ)⟩]
  exact ENNReal.ofReal_le_ofReal (hA n)

/-- **The printed schedule (Proposition 11.16(a)).** Each round leaves at most the share `r0 < β` of the level and adds
at most `w t · W t`, where `E[exp (θ W t) | past] ≤ φ` with `φ ≥ 1`. If `A ≥ ln φ / (1 − r0 / β)`, the logarithm of the
first factor, and `β (A + ln (6 / ε)) ≤ A + ln (2 / ε)`, then work `w t = θ x / (A + ln ((t + 1) (t + 2) / ε))` keeps
the chance of ever passing `x` at most `ε`. A dose may be negative. -/
theorem printed_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ)
    (x r0 β θ φ A ε : ℝ) (hx : 0 < x) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ : 0 < θ) (hφ : 1 ≤ φ)
    (hε : 0 < ε) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, μ[fun ω => Real.exp (θ * W t ω) | F t] ≤ᵐ[μ] fun _ => φ)
    (hA : Real.log φ / (1 - r0 / β) ≤ A)
    (hAβ : β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + printedWork θ x A ε t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal ε := by
  have hβ : 0 < β := lt_of_le_of_lt hr0 hrβ
  have hφ0 : 0 < φ := by linarith
  have hr_nn : 0 ≤ r0 / β := div_nonneg hr0 hβ.le
  have hr_lt : r0 / β < 1 := (div_lt_one hβ).2 hrβ
  refine schedule_core F W X x r0 β θ A ε (fun l => ENNReal.ofReal (φ ^ l)) hx hr0 hβ hrβ.le hθ hε hWm
    (Or.inr fun l1 _ l2 _ h12 => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hφ h12))
    (fun t l hl A hA => past_tilt (F.le t) _ (((hWm t).mono (F.le _) le_rfl).const_mul θ) φ l hφ hl
      (hint t) (hcond t) A hA) (fun n => ?_) hAβ hX0 hX
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => Real.rpow_nonneg hφ0.le _,
    ← Real.rpow_sum_of_pos hφ0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hS : ∑ k ∈ range n, (r0 / β) ^ k ≤ 1 / (1 - r0 / β) := by
    rw [one_div, ← tsum_geometric_of_lt_one hr_nn hr_lt]
    exact (summable_geometric_of_lt_one hr_nn hr_lt).sum_le_tsum _ fun k _ => pow_nonneg hr_nn k
  calc φ ^ (∑ k ∈ range n, (r0 / β) ^ k) ≤ φ ^ (1 / (1 - r0 / β)) :=
        Real.rpow_le_rpow_of_exponent_le hφ hS
    _ = Real.exp (Real.log φ / (1 - r0 / β)) := by
        rw [Real.rpow_def_of_pos hφ0, mul_one_div]
    _ ≤ Real.exp A := Real.exp_le_exp.2 hA

/-- **The total work has no bound** on the printed schedule, though each round's work falls to zero. -/
theorem printed_total_work (θ x A ε : ℝ) (hθx : 0 < θ * x) (hε : 0 < ε)
    (hpos : 0 < A + Real.log (2 / ε)) :
    Tendsto (fun T => ∑ t ∈ range T, printedWork θ x A ε t) atTop atTop ∧
    Tendsto (printedWork θ x A ε) atTop (𝓝 0) := by
  have hL : ∀ t : ℕ, 0 < A + Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε) := fun t => by
    linarith [(printed_log_step ε hε t).1]
  have hw : ∀ t, 0 < printedWork θ x A ε t := fun t => div_pos hθx (hL t)
  have hsplit : ∀ t : ℕ, Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε)
      = Real.log ((t : ℝ) + 1) + Real.log ((t : ℝ) + 2) - Real.log ε := fun t => by
    rw [Real.log_div (by positivity) hε.ne', Real.log_mul (by positivity) (by positivity)]
  constructor
  · refine (not_summable_iff_tendsto_nat_atTop_of_nonneg fun t => (hw t).le).1 fun h => ?_
    set K : ℝ := |A - Real.log ε| + 2 with hK
    have hK0 : 0 < K := by positivity
    have h1 : Summable fun t : ℕ => θ * x / K * (1 / ((t : ℝ) + 2)) := by
      refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) h
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      rw [div_mul_div_comm, mul_one, printedWork]
      refine div_le_div_of_nonneg_left hθx.le (hL t) ?_
      rw [hsplit t]
      have h2 : Real.log ((t : ℝ) + 1) ≤ (t : ℝ) + 2 := by
        linarith [Real.log_le_self (by linarith : (0 : ℝ) ≤ (t : ℝ) + 1)]
      have h3 : Real.log ((t : ℝ) + 2) ≤ (t : ℝ) + 2 := Real.log_le_self (by linarith)
      have h4 : A - Real.log ε ≤ |A - Real.log ε| * ((t : ℝ) + 2) :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
      rw [hK]; nlinarith
    have h2 := (summable_mul_left_iff (div_pos hθx hK0).ne').1 h1
    have h3 : Summable fun t : ℕ => 1 / ((t + 2 : ℕ) : ℝ) := by simpa using h2
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 h3)
  · refine Tendsto.const_div_atTop ?_ (θ * x)
    simp only [hsplit]
    have h1 : Tendsto (fun t : ℕ => Real.log ((t : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_left atTop (A - Real.log ε) h1)
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (t : ℝ) + 2)]

/-! ### 6. Doses with exponential tails -/

/-- (helper) The layer-cake formula for the exponential moment of the positive part. -/
theorem layer_cake_exp (ν : Measure Ω) (V : Ω → ℝ) (hV : Measurable V) (s : ℝ) (hs : 0 ≤ s) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * max (V ω) 0)) ∂ν
      = ν Set.univ + ∫⁻ u in Set.Ioi 0, ν {ω | u < V ω} * ENNReal.ofReal (s * Real.exp (s * u)) := by
  have hint : ∀ b : ℝ, ∫ u in (0 : ℝ)..b, s * Real.exp (s * u) = Real.exp (s * b) - 1 := by
    intro b
    have h1 : ∀ u ∈ Set.uIcc 0 b, HasDerivAt (fun u => Real.exp (s * u)) (s * Real.exp (s * u)) u := by
      intro u _
      have := ((hasDerivAt_id u).const_mul s).exp
      simpa [mul_comm] using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((by fun_prop : Continuous fun u => s * Real.exp (s * u)).intervalIntegrable 0 b)]
    simp
  have h2 := lintegral_comp_eq_lintegral_meas_lt_mul ν (f := fun ω => max (V ω) 0)
    (g := fun u => s * Real.exp (s * u)) (Eventually.of_forall fun ω => le_max_right _ _)
    (hV.max measurable_const).aemeasurable
    (fun t _ => (by fun_prop : Continuous fun u => s * Real.exp (s * u)).intervalIntegrable 0 t)
    (Eventually.of_forall fun u => mul_nonneg hs (Real.exp_pos _).le)
  simp only [hint] at h2
  have h3 : ∫⁻ u in Set.Ioi (0 : ℝ), ν {ω | u < max (V ω) 0} * ENNReal.ofReal (s * Real.exp (s * u))
      = ∫⁻ u in Set.Ioi 0, ν {ω | u < V ω} * ENNReal.ofReal (s * Real.exp (s * u)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : (0 : ℝ) < u := hu
    have : {ω | u < max (V ω) 0} = {ω | u < V ω} := by
      ext ω; simp [lt_max_iff, not_lt.2 hu'.le]
    simp only [this]
  rw [← h3, ← h2]
  have h4 : ∀ ω, ENNReal.ofReal (Real.exp (s * max (V ω) 0))
      = 1 + ENNReal.ofReal (Real.exp (s * max (V ω) 0) - 1) := by
    intro ω
    have : 1 ≤ Real.exp (s * max (V ω) 0) := Real.one_le_exp (mul_nonneg hs (le_max_right _ _))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
    congr 1; ring
  simp only [h4]
  rw [lintegral_add_left measurable_const, lintegral_one]

/-- (helper) The tail integral of an exponential law against `s exp (s u)`. -/
theorem lintegral_exp_tail (θ0 s : ℝ) (hs : 0 ≤ s) (hs0 : s < θ0) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(θ0 * u))) * ENNReal.ofReal (s * Real.exp (s * u))
      = ENNReal.ofReal (s / (θ0 - s)) := by
  have ha : s - θ0 < 0 := by linarith
  have h1 : ∀ u : ℝ, ENNReal.ofReal (Real.exp (-(θ0 * u))) * ENNReal.ofReal (s * Real.exp (s * u))
      = ENNReal.ofReal (s * Real.exp ((s - θ0) * u)) := by
    intro u
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [show (s - θ0) * u = -(θ0 * u) + s * u by ring, Real.exp_add]; ring
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi ha 0).const_mul s)
    (Eventually.of_forall fun u => mul_nonneg hs (Real.exp_pos _).le), integral_const_mul,
    integral_exp_mul_Ioi ha 0]
  congr 1
  have h2 : s - θ0 ≠ 0 := ha.ne
  have h3 : θ0 - s ≠ 0 := by linarith
  rw [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- (helper) The exponential moment under an exponential tail bound, at any tilt `s ≤ θ0`; at `s = θ0` the bound is
infinite and says nothing. -/
theorem exp_moment_le (ν : Measure Ω) (V : Ω → ℝ) (hV : Measurable V) (θ0 s : ℝ) (hs : 0 ≤ s)
    (hs0 : s ≤ θ0) (hθ0 : 0 < θ0)
    (h : ∀ y, 0 ≤ y → ν {ω | y < V ω} ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * ν Set.univ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * V ω)) ∂ν
      ≤ (ENNReal.ofReal (1 - s / θ0))⁻¹ * ν Set.univ := by
  rcases eq_or_ne (ν Set.univ) 0 with h0 | h0
  · rw [Measure.measure_univ_eq_zero.1 h0]; simp
  rcases hs0.eq_or_lt with h1 | h1
  · rw [h1, div_self hθ0.ne', sub_self, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.top_mul h0]
    exact le_top
  have hd : 0 < θ0 - s := by linarith
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * V ω)) ∂ν
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (s * max (V ω) 0)) ∂ν := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hs
    _ = ν Set.univ + ∫⁻ u in Set.Ioi 0, ν {ω | u < V ω} * ENNReal.ofReal (s * Real.exp (s * u)) :=
        layer_cake_exp ν V hV s hs
    _ ≤ ν Set.univ + ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(θ0 * u)))
          * ENNReal.ofReal (s * Real.exp (s * u)) * ν Set.univ := by
        refine add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioi fun u hu => ?_)
        rw [mul_right_comm]
        exact mul_le_mul' (h u (le_of_lt (Set.mem_Ioi.1 hu))) le_rfl
    _ = ν Set.univ + ENNReal.ofReal (s / (θ0 - s)) * ν Set.univ := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_exp_tail θ0 s hs h1]
    _ = (ENNReal.ofReal (1 - s / θ0))⁻¹ * ν Set.univ := by
        have h2 : 0 < 1 - s / θ0 := by rw [sub_pos, div_lt_one hθ0]; exact h1
        rw [← ENNReal.ofReal_inv_of_pos h2]
        nth_rewrite 1 [← one_mul (ν Set.univ)]
        rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (div_nonneg hs hd.le)]
        congr 2
        field_simp
        ring

/-- **The moment of an exponential dose.** If `P(V > y) = exp (−θ0 y)` for every `y ≥ 0`, then
`E[exp (s V)] = 1 / (1 − s / θ0) = θ0 / (θ0 − s)` for `0 ≤ s < θ0`. -/
theorem exponential_moment [IsProbabilityMeasure μ] (V : Ω → ℝ) (hV : Measurable V) (θ0 s : ℝ)
    (hs : 0 ≤ s) (hs0 : s < θ0)
    (htail : ∀ y, 0 ≤ y → μ.real {ω | y < V ω} = Real.exp (-(θ0 * y))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * V ω)) ∂μ = ENNReal.ofReal (1 / (1 - s / θ0)) ∧
    1 / (1 - s / θ0) = θ0 / (θ0 - s) := by
  have hθ0 : 0 < θ0 := by linarith
  have hd : θ0 - s ≠ 0 := by linarith
  have hpos : ∀ᵐ ω ∂μ, 0 < V ω := by
    have h1 := htail 0 le_rfl
    rw [mul_zero, neg_zero, Real.exp_zero] at h1
    refine (mem_ae_iff_prob_eq_one (measurableSet_lt (measurable_const (a := (0 : ℝ))) hV)).2 ?_
    rw [← ofReal_measureReal (μ := μ), h1, ENNReal.ofReal_one]
  have hform : 1 / (1 - s / θ0) = θ0 / (θ0 - s) := by
    have : 1 - s / θ0 ≠ 0 := by
      have : s / θ0 < 1 := (div_lt_one hθ0).2 hs0
      linarith
    field_simp
  refine ⟨?_, hform⟩
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * V ω)) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (s * max (V ω) 0)) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hpos] with ω hω
        rw [max_eq_left hω.le]
    _ = μ Set.univ + ∫⁻ u in Set.Ioi 0, μ {ω | u < V ω} * ENNReal.ofReal (s * Real.exp (s * u)) :=
        layer_cake_exp μ V hV s hs
    _ = 1 + ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(θ0 * u)))
          * ENNReal.ofReal (s * Real.exp (s * u)) := by
        rw [measure_univ]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        rw [← htail u (le_of_lt (Set.mem_Ioi.1 hu)), ofReal_measureReal]
    _ = ENNReal.ofReal (1 / (1 - s / θ0)) := by
        rw [lintegral_exp_tail θ0 s hs hs0, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (div_nonneg hs (by linarith)), hform]
        congr 1
        field_simp
        ring

/-- (helper) A bound on Mathlib's conditional probability of `{y < V}` is a bound on every event of the past. -/
theorem past_of_condProb {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (V : Ω → ℝ) (hV : Measurable V) (y c : ℝ)
    (h : μ⟦{ω | y < V ω} | m⟧ ≤ᵐ[μ] fun _ => c) (A : Set Ω) (hA : MeasurableSet[m] A) :
    μ ({ω | y < V ω} ∩ A) ≤ ENNReal.ofReal c * μ A := by
  have hS : MeasurableSet {ω | y < V ω} := measurableSet_lt measurable_const hV
  have h1 := past_of_condExp hm _ c (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    ((integrable_const (1 : ℝ)).indicator hS) h A hA
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∀ ω, ENNReal.ofReal (Set.indicator {ω | y < V ω} (fun _ => (1 : ℝ)) ω)
      = Set.indicator {ω | y < V ω} 1 ω := by
    intro ω
    by_cases hω : ω ∈ {ω | y < V ω}
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  simp only [h2]
  rw [lintegral_indicator_one hS, Measure.restrict_apply hS]

/-- (helper) The bound on the moments that exponential tails give: `1 / (1 − l θ / θ0)`, infinite at `l θ = θ0`. -/
theorem past_of_tail [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ) (θ θ0 : ℝ)
    (hθ : 0 ≤ θ) (hθ0 : 0 < θ0) (hle : θ ≤ θ0) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → ∀ A, MeasurableSet[F t] A →
      μ ({ω | y < W t ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A)
    (t : ℕ) (l : ℝ) (hl : l ∈ Set.Icc (0 : ℝ) 1) (A : Set Ω) (hA : MeasurableSet[F t] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ
      ≤ (ENNReal.ofReal (1 - θ / θ0 * l))⁻¹ * μ A := by
  have hV : Measurable (W t) := (hWm t).mono (F.le _) le_rfl
  have h1 := exp_moment_le (μ.restrict A) (W t) hV θ0 (l * θ) (mul_nonneg hl.1 hθ)
    ((mul_le_of_le_one_left hθ hl.2).trans hle) hθ0 (fun y hy => by
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hV), Measure.restrict_apply_univ]
      exact htail t y hy A hA)
  rw [Measure.restrict_apply_univ, show l * θ / θ0 = θ / θ0 * l by ring] at h1
  simpa only [mul_assoc] using h1

/-- (helper) That bound does not fall in the tilt. -/
theorem tail_moment_mono (q : ℝ) (hq : 0 ≤ q) :
    MonotoneOn (fun l : ℝ => (ENNReal.ofReal (1 - q * l))⁻¹) (Set.Icc 0 1) := by
  intro l1 _ l2 _ h12
  refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
  linarith [mul_le_mul_of_nonneg_left h12 hq]

/-- (helper) Products of `1 / (1 − q r ^ k)` in `[0, ∞]` and in the reals agree. -/
theorem prod_inv_ofReal (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    ∏ k ∈ range n, (ENNReal.ofReal (1 - q * r ^ k))⁻¹
      = ENNReal.ofReal (∏ k ∈ range n, (1 - q * r ^ k)⁻¹) := by
  have h1 : ∀ k : ℕ, 0 < 1 - q * r ^ k := fun k => by
    have := mul_le_of_le_one_right hq0 (pow_le_one₀ hr0 hr1 (n := k))
    linarith
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ => (inv_pos.2 (h1 k)).le]
  exact prod_congr rfl fun k _ => (ENNReal.ofReal_inv_of_pos (h1 k)).symm

/-- **The first factor by finite arithmetic.** For `0 ≤ q < 1` and `0 ≤ r < 1`, every partial product of
`1 / (1 − q r ^ k)` is at most its first `K` factors times `exp (q r ^ K / ((1 − q r ^ K) (1 − r)))`. -/
theorem first_factor_le (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (K n : ℕ) :
    ∏ k ∈ range n, (1 - q * r ^ k)⁻¹
      ≤ (∏ k ∈ range K, (1 - q * r ^ k)⁻¹)
        * Real.exp (q * r ^ K / ((1 - q * r ^ K) * (1 - r))) := by
  have hz : ∀ k : ℕ, q * r ^ k < 1 := fun k =>
    lt_of_le_of_lt (mul_le_of_le_one_right hq0 (pow_le_one₀ hr0 hr1.le)) hq1
  have hz0 : ∀ k : ℕ, 0 ≤ q * r ^ k := fun k => mul_nonneg hq0 (pow_nonneg hr0 k)
  have h1 : ∀ k : ℕ, 1 ≤ (1 - q * r ^ k)⁻¹ := fun k =>
    (one_le_inv₀ (by linarith [hz k])).2 (by linarith [hz0 k])
  have hd : 0 < 1 - q * r ^ K := by linarith [hz K]
  have hmono : Monotone fun n => ∏ k ∈ range n, (1 - q * r ^ k)⁻¹ :=
    monotone_nat_of_le_succ fun n => by
      rw [prod_range_succ]
      exact le_mul_of_one_le_right (prod_nonneg fun k _ => zero_le_one.trans (h1 k)) (h1 n)
  refine (hmono (Nat.le_add_left n K)).trans ?_
  simp only [prod_range_add]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ => zero_le_one.trans (h1 k))
  calc ∏ j ∈ range n, (1 - q * r ^ (K + j))⁻¹
      ≤ ∏ j ∈ range n, Real.exp (q * r ^ K / (1 - q * r ^ K) * r ^ j) := by
        refine prod_le_prod₀ (fun j _ => zero_le_one.trans (h1 _)) fun j _ => ?_
        have hj : 0 < 1 - q * r ^ (K + j) := by linarith [hz (K + j)]
        have hle : q * r ^ (K + j) ≤ q * r ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le (Nat.le_add_right K j)) hq0
        calc (1 - q * r ^ (K + j))⁻¹
            = q * r ^ (K + j) / (1 - q * r ^ (K + j)) + 1 := by
              rw [inv_eq_one_div]; field_simp; ring
          _ ≤ q * r ^ (K + j) / (1 - q * r ^ K) + 1 := by
              have := div_le_div_of_nonneg_left (hz0 (K + j)) hd
                (by linarith : 1 - q * r ^ K ≤ 1 - q * r ^ (K + j))
              linarith
          _ = q * r ^ K / (1 - q * r ^ K) * r ^ j + 1 := by rw [pow_add]; ring
          _ ≤ Real.exp (q * r ^ K / (1 - q * r ^ K) * r ^ j) := Real.add_one_le_exp _
    _ = Real.exp (q * r ^ K / (1 - q * r ^ K) * ∑ j ∈ range n, r ^ j) := by
        rw [← Real.exp_sum, mul_sum]
    _ ≤ Real.exp (q * r ^ K / ((1 - q * r ^ K) * (1 - r))) := by
        refine Real.exp_le_exp.2 ?_
        rw [← div_div, div_eq_mul_one_div _ (1 - r)]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hz0 K) hd.le)
        rw [one_div, ← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun k _ => pow_nonneg hr0 k

/-- (helper) If `A` is at least the finite sum a script computes, `exp A` is above every partial product. -/
theorem first_factor_le_exp (q r A : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (K : ℕ) (hA : ∑ k ∈ range K, -Real.log (1 - q * r ^ k)
      + q * r ^ K / ((1 - q * r ^ K) * (1 - r)) ≤ A) (n : ℕ) :
    ∏ k ∈ range n, (1 - q * r ^ k)⁻¹ ≤ Real.exp A := by
  refine (first_factor_le q r hq0 hq1 hr0 hr1 K n).trans ?_
  refine le_trans (le_of_eq ?_) (Real.exp_le_exp.2 hA)
  rw [Real.exp_add, Real.exp_sum]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  have : 0 < 1 - q * r ^ k := by
    linarith [mul_le_of_le_one_right hq0 (pow_le_one₀ hr0 hr1.le (n := k))]
  rw [Real.exp_neg, Real.exp_log this]

/-- **The printed schedule for doses with exponential tails (Proposition 11.16(a)).** Given every past, a dose
passes `y` with chance at most `exp (−θ0 y)`, for every `y ≥ 0`. Take `0 < θ < θ0`, `r0 < β`, and write `q = θ / θ0`
and `r = r0 / β`. If `A` is at least `∑ k < K, −ln (1 − q r ^ k) + q r ^ K / ((1 − q r ^ K) (1 − r))` for some `K`, and
`β (A + ln (6 / ε)) ≤ A + ln (2 / ε)`, then work `θ x / (A + ln ((t + 1) (t + 2) / ε))` keeps the chance of ever passing
`x` at most `ε`. -/
theorem exponential_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ)
    (x r0 β θ θ0 A ε : ℝ) (K : ℕ) (hx : 0 < x) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ : 0 < θ)
    (hθ0 : θ < θ0) (hε : 0 < ε) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω} | F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ0 * y)))
    (hA : ∑ k ∈ range K, -Real.log (1 - θ / θ0 * (r0 / β) ^ k)
      + θ / θ0 * (r0 / β) ^ K / ((1 - θ / θ0 * (r0 / β) ^ K) * (1 - r0 / β)) ≤ A)
    (hAβ : β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + printedWork θ x A ε t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal ε := by
  have hβ : 0 < β := lt_of_le_of_lt hr0 hrβ
  have hθ0' : 0 < θ0 := hθ.trans hθ0
  have hq0 : 0 ≤ θ / θ0 := (div_pos hθ hθ0').le
  have hq1 : θ / θ0 < 1 := (div_lt_one hθ0').2 hθ0
  have hr_nn : 0 ≤ r0 / β := div_nonneg hr0 hβ.le
  have hr_lt : r0 / β < 1 := (div_lt_one hβ).2 hrβ
  refine schedule_core F W X x r0 β θ A ε (fun l => (ENNReal.ofReal (1 - θ / θ0 * l))⁻¹) hx hr0 hβ
    hrβ.le hθ hε hWm (Or.inr (tail_moment_mono _ hq0))
    (past_of_tail F W θ θ0 hθ.le hθ0' hθ0.le hWm fun t y hy A hA => past_of_condProb (F.le t) (W t)
      ((hWm t).mono (F.le _) le_rfl) y _ (htail t y hy) A hA) (fun n => ?_) hAβ hX0 hX
  rw [prod_inv_ofReal _ _ hq0 hq1 hr_nn hr_lt.le]
  exact ENNReal.ofReal_le_ofReal (first_factor_le_exp _ _ A hq0 hq1 hr_nn hr_lt K hA n)

/-! ### 7. Exponential tails at the critical rate -/

/-- (helper) A tail bound given every past holds at a threshold `G` fixed by the past:
`P(V > G) ≤ E[exp (−θ0 G)]`. -/
theorem tail_at_past {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (V : Ω → ℝ) (θ0 : ℝ) (hθ0 : 0 < θ0)
    (h : ∀ y, 0 ≤ y → ∀ A, MeasurableSet[m] A →
      μ ({ω | y < V ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A)
    (G : Ω → ℝ) (hG : Measurable[m] G) :
    μ {ω | G ω < V ω} ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(θ0 * G ω))) ∂μ := by
  set I : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp (-(θ0 * G ω))) ∂μ with hI
  have hGm : Measurable fun ω => ENNReal.ofReal (Real.exp (-(θ0 * G ω))) :=
    (Real.measurable_exp.comp ((hG.mono hm le_rfl).const_mul θ0).neg).ennreal_ofReal
  -- round the threshold down to a multiple of `δ`
  have key : ∀ δ : ℝ, 0 < δ → μ {ω | G ω < V ω} ≤ ENNReal.ofReal (Real.exp (θ0 * δ)) * I := by
    intro δ hδ
    let B : ℤ → Set Ω := fun j => {ω | ⌊G ω / δ⌋ = j}
    have hB : ∀ j, MeasurableSet[m] (B j) := fun j =>
      (Int.measurable_floor.comp (hG.div_const δ)) (measurableSet_singleton j)
    have hBd : Pairwise (Function.onFun Disjoint B) := fun i j hij =>
      Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
    have hBu : ⋃ j, B j = Set.univ := Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨_, rfl⟩
    have h1 : ∀ j : ℤ, μ ({ω | (j : ℝ) * δ < V ω} ∩ B j)
        ≤ ENNReal.ofReal (Real.exp (-(θ0 * (j * δ)))) * μ (B j) := by
      intro j
      rcases le_or_gt 0 ((j : ℝ) * δ) with hj | hj
      · exact h _ hj _ (hB j)
      · refine (measure_mono Set.inter_subset_right).trans (le_mul_of_one_le_left zero_le ?_)
        rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
        nlinarith
    calc μ {ω | G ω < V ω} ≤ μ (⋃ j : ℤ, {ω | (j : ℝ) * δ < V ω} ∩ B j) := by
          refine measure_mono fun ω hω => Set.mem_iUnion.2 ⟨⌊G ω / δ⌋, ?_, rfl⟩
          have h2 : (⌊G ω / δ⌋ : ℝ) * δ ≤ G ω := (le_div_iff₀ hδ).1 (Int.floor_le _)
          exact lt_of_le_of_lt h2 hω
      _ ≤ ∑' j : ℤ, μ ({ω | (j : ℝ) * δ < V ω} ∩ B j) := measure_iUnion_le _
      _ ≤ ∑' j : ℤ, ∫⁻ ω in B j, ENNReal.ofReal (Real.exp (θ0 * δ))
            * ENNReal.ofReal (Real.exp (-(θ0 * G ω))) ∂μ := by
          refine tsum_le_tsum fun j => (h1 j).trans ?_
          rw [← setLIntegral_const]
          refine setLIntegral_mono' (hm _ (hB j)) fun ω hω => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h3 : G ω < ((j : ℝ) + 1) * δ := by
            have h4 := Int.lt_floor_add_one (G ω / δ)
            have h5 : ⌊G ω / δ⌋ = j := hω
            rw [h5, div_lt_iff₀ hδ] at h4
            exact h4
          nlinarith [mul_lt_mul_of_pos_left h3 hθ0]
      _ = ENNReal.ofReal (Real.exp (θ0 * δ)) * I := by
          rw [← lintegral_iUnion (fun j => hm _ (hB j)) hBd, hBu, Measure.restrict_univ,
            lintegral_const_mul _ hGm]
  have h2 : Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.exp (θ0 * δ)) * I) (𝓝[>] 0) (𝓝 (1 * I)) := by
    refine ENNReal.Tendsto.mul_const (tendsto_nhdsWithin_of_tendsto_nhds ?_) (Or.inl one_ne_zero)
    have h3 : Continuous fun δ : ℝ => ENNReal.ofReal (Real.exp (θ0 * δ)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using h3.tendsto 0
  rw [one_mul] at h2
  exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun δ hδ => key δ hδ)

/-- (helper) The bound of `critical_tail`, with the tail given on every event of the past. -/
theorem critical_core [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (r0 β θ0 : ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ0 : 0 < θ0)
    (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → ∀ A, MeasurableSet[F t] A →
      μ ({ω | y < W t ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (z : ℝ) (t : ℕ) :
    μ {ω | z < carried r0 w W (t + 1) ω / w t}
      ≤ ENNReal.ofReal (∏ k ∈ range t, (1 - r0 / β * (r0 / β) ^ k)⁻¹)
        * ENNReal.ofReal (Real.exp (-(θ0 * z))) := by
  have hβ : 0 < β := lt_of_le_of_lt hr0 hrβ
  have hr_nn : 0 ≤ r0 / β := div_nonneg hr0 hβ.le
  have hr_lt : r0 / β < 1 := (div_lt_one hβ).2 hrβ
  cases t with
  | zero =>
    have h1 := tail_at_past (F.le 0) (W 0) θ0 hθ0 (htail 0) (fun _ => z) measurable_const
    have h2 : ∀ ω, carried r0 w W (0 + 1) ω / w 0 = W 0 ω := fun ω => by
      have : carried r0 w W (0 + 1) ω = r0 * 0 + w 0 * W 0 ω := rfl
      rw [this, mul_zero, zero_add, mul_div_cancel_left₀ _ (hw 0).ne']
    simp only [h2]
    simpa using h1
  | succ t =>
    set ρ : ℝ := r0 * w t / w (t + 1) with hρ
    obtain ⟨hρ0, hρr⟩ := carry_factor r0 β w hw hr0 hβ hβw t
    have hZm : Measurable[F (t + 1)] fun ω => carried r0 w W (t + 1) ω / w t :=
      (carried_past F r0 w W hWm (t + 1)).div_const (w t)
    have h1 := tail_at_past (F.le (t + 1)) (W (t + 1)) θ0 hθ0 (htail (t + 1))
      (fun ω => z - ρ * (carried r0 w W (t + 1) ω / w t)) (measurable_const.sub (hZm.const_mul ρ))
    have h2 := moment_le F w W r0 β θ0 (fun l => (ENNReal.ofReal (1 - θ0 / θ0 * l))⁻¹) hw hr0 hβ hrβ.le
      hWm (tail_moment_mono _ (by rw [div_self hθ0.ne']; exact zero_le_one))
      (past_of_tail F W θ0 θ0 hθ0.le hθ0 le_rfl hWm htail) hβw t ρ ⟨hρ0, hρr.trans hr_lt.le⟩
    calc μ {ω | z < carried r0 w W (t + 1 + 1) ω / w (t + 1)}
        = μ {ω | z - ρ * (carried r0 w W (t + 1) ω / w t) < W (t + 1) ω} := by
          congr 1; ext ω
          rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, carried_div_succ r0 w W hw, sub_lt_iff_lt_add']
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(θ0 * (z - ρ * (carried r0 w W (t + 1) ω / w t))))) ∂μ := h1
      _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (ρ * (θ0 * (carried r0 w W (t + 1) ω / w t)))) ∂μ)
            * ENNReal.ofReal (Real.exp (-(θ0 * z))) := by
          rw [← lintegral_mul_const _ (((((hZm.mono (F.le _) le_rfl).const_mul θ0).const_mul
            ρ).exp).ennreal_ofReal)]
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
      _ ≤ (∏ k ∈ range (t + 1), (ENNReal.ofReal (1 - θ0 / θ0 * (ρ * (r0 / β) ^ k)))⁻¹)
            * ENNReal.ofReal (Real.exp (-(θ0 * z))) := mul_le_mul' h2 le_rfl
      _ ≤ (∏ k ∈ range (t + 1), (ENNReal.ofReal (1 - r0 / β * (r0 / β) ^ k))⁻¹)
            * ENNReal.ofReal (Real.exp (-(θ0 * z))) := by
          refine mul_le_mul' (Finset.prod_le_prod fun k _ => ?_) le_rfl
          refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
          rw [div_self hθ0.ne', one_mul]
          linarith [mul_le_mul_of_nonneg_right hρr (pow_nonneg hr_nn k)]
      _ = _ := by rw [prod_inv_ofReal _ _ hr_nn hr_lt hr_nn hr_lt.le]

/-- **The tail of the level at the critical rate.** Given every past, a dose passes `y` with chance at most
`exp (−θ0 y)`. The work falls no faster than by `β > r0` a round, and `r = r0 / β`. Then the level over the work passes
`z` with chance at most `∏ (1 ≤ k ≤ t), 1 / (1 − r ^ k) · exp (−θ0 z)`: the same rate `θ0` as a single dose. -/
theorem critical_tail [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (r0 β θ0 : ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ0 : 0 < θ0)
    (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω} | F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ0 * y)))
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (z : ℝ) (t : ℕ) :
    μ.real {ω | z < carried r0 w W (t + 1) ω / w t}
      ≤ (∏ k ∈ range t, (1 - (r0 / β) ^ (k + 1))⁻¹) * Real.exp (-(θ0 * z)) := by
  have hβ : 0 < β := lt_of_le_of_lt hr0 hrβ
  have hP : 0 ≤ ∏ k ∈ range t, (1 - (r0 / β) ^ (k + 1))⁻¹ := prod_nonneg fun k _ =>
    inv_nonneg.2 (sub_nonneg.2 (pow_le_one₀ (div_nonneg hr0 hβ.le) ((div_le_one hβ).2 hrβ.le)))
  have h1 := critical_core F w W r0 β θ0 hw hr0 hrβ hθ0 hWm (fun t y hy A hA =>
    past_of_condProb (F.le t) (W t) ((hWm t).mono (F.le _) le_rfl) y _ (htail t y hy) A hA) hβw z t
  simp only [← pow_succ'] at h1
  rw [← ENNReal.ofReal_mul hP] at h1
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hP (Real.exp_pos _).le) h1

/-- (helper) `critical_core` for the level itself, with the threshold `x`. -/
theorem critical_round [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (x r0 β θ0 : ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ0 : 0 < θ0)
    (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → ∀ A, MeasurableSet[F t] A →
      μ ({ω | y < W t ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    μ {ω | x < carried r0 w W (t + 1) ω}
      ≤ ENNReal.ofReal (∏ k ∈ range t, (1 - r0 / β * (r0 / β) ^ k)⁻¹)
        * ENNReal.ofReal (Real.exp (-(θ0 * x / w t))) := by
  have h1 := critical_core F w W r0 β θ0 hw hr0 hrβ hθ0 hWm htail hβw (x / w t) t
  rw [← mul_div_assoc] at h1
  refine le_trans (measure_mono fun ω hω => ?_) h1
  exact div_lt_div_of_pos_right hω (hw t)

/-- **The printed schedule at the critical rate (the example after Proposition 11.16).** As in `exponential_schedule`,
with `θ = θ0` itself: with `r = r0 / β`, if `A` is at least `∑ (1 ≤ k ≤ K), −ln (1 − r ^ k) + r ^ (K + 1) / ((1 − r ^
(K + 1)) (1 − r))` for some `K`, and `β (A + ln (6 / ε)) ≤ A + ln (2 / ε)`, then work `θ0 x / (A + ln ((t + 1) (t + 2)
/ ε))` keeps the chance of ever passing `x` at most `ε`. -/
theorem critical_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ)
    (x r0 β θ0 A ε : ℝ) (K : ℕ) (hx : 0 < x) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ0 : 0 < θ0)
    (hε : 0 < ε) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω} | F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ0 * y)))
    (hA : ∑ k ∈ range K, -Real.log (1 - (r0 / β) ^ (k + 1))
      + (r0 / β) ^ (K + 1) / ((1 - (r0 / β) ^ (K + 1)) * (1 - r0 / β)) ≤ A)
    (hAβ : β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + printedWork θ0 x A ε t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal ε := by
  rcases le_or_gt 1 ε with h1 | h1
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 h1)
  have hβ : 0 < β := lt_of_le_of_lt hr0 hrβ
  have hr_nn : 0 ≤ r0 / β := div_nonneg hr0 hβ.le
  have hr_lt : r0 / β < 1 := (div_lt_one hβ).2 hrβ
  simp only [pow_succ'] at hA
  have hA' := first_factor_le_exp _ _ A hr_nn hr_lt hr_nn hr_lt K hA
  have hA0 : 0 ≤ A := by
    have := hA' 0
    rwa [prod_range_zero, Real.one_le_exp_iff] at this
  have hpos : 0 < A + Real.log (2 / ε) := by
    have : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
    linarith
  have hθx : 0 < θ0 * x := mul_pos hθ0 hx
  have hw : ∀ t, 0 < printedWork θ0 x A ε t := fun t =>
    div_pos hθx (by linarith [(printed_log_step ε hε t).1])
  refine (ever_le r0 hr0 _ W X x hx.le hX0 hX).trans
    (printed_sum_le θ0 x A ε hθx hε hpos _ fun t => ?_)
  exact (critical_round F _ W x r0 β θ0 hw hr0 hrβ hθ0 hWm (fun t y hy A hA =>
    past_of_condProb (F.le t) (W t) ((hWm t).mono (F.le _) le_rfl) y _ (htail t y hy) A hA)
    ((printed_ratio_iff θ0 x A ε β hθx hε hpos).1.2 hAβ) t).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (hA' t)) le_rfl)

/-- **The chance of ever passing `x`, at the critical rate.** Each round leaves at most the share `r0` of the level and
adds at most `w t · W t`. Under the premises of `critical_tail`, the chance of ever passing `x ≥ 0` is at most the sum
over the rounds of `∏ (1 ≤ k ≤ t), 1 / (1 − r ^ k) · exp (−θ0 x / w t)`. -/
theorem critical_forever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x r0 β θ0 : ℝ) (hx : 0 ≤ x) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β)
    (hθ0 : 0 < θ0) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω} | F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ0 * y)))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) :
    μ {ω | ∃ t, x < X t ω} ≤ ∑' t, ENNReal.ofReal
      ((∏ k ∈ range t, (1 - (r0 / β) ^ (k + 1))⁻¹) * Real.exp (-(θ0 * x / w t))) := by
  refine (ever_le r0 hr0 w W X x hx hX0 hX).trans (tsum_le_tsum fun t => ?_)
  have h1 := critical_round F w W x r0 β θ0 hw hr0 hrβ hθ0 hWm (fun t y hy A hA =>
    past_of_condProb (F.le t) (W t) ((hWm t).mono (F.le _) le_rfl) y _ (htail t y hy) A hA) hβw t
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le] at h1
  simpa only [← pow_succ'] using h1

/-! ### 8. One series decides: the exact order with a level that carries over -/

/-- (helper) What is known before round `t` when only the doses are seen: the doses of rounds `0, …, t − 1`. -/
def doseFiltration (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) : Filtration ℕ mΩ where
  seq t := ⨆ s ∈ Set.Iio t, MeasurableSpace.comap (W s) inferInstance
  mono' := fun _ _ h => biSup_mono fun _ hs => lt_of_lt_of_le hs h
  le' := fun _ => iSup₂_le fun s _ => (hWm s).comap_le

/-- (helper) The dose of round `t` is known after round `t`. -/
theorem dose_known (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) (t : ℕ) :
    Measurable[doseFiltration W hWm (t + 1)] (W t) := by
  exact (comap_measurable (W t)).mono (le_iSup₂_of_le (f := fun s (_ : s ∈ Set.Iio (t + 1)) =>
    MeasurableSpace.comap (W s) inferInstance) t (Set.mem_Iio.2 (Nat.lt_succ_self t)) le_rfl) le_rfl

/-- (helper) For independent doses a bound on each tail is a bound given every past. -/
theorem tail_of_indep (W : ℕ → Ω → ℝ) (θ0 : ℝ) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (htail : ∀ t y, 0 ≤ y → μ.real {ω | y < W t ω} ≤ Real.exp (-(θ0 * y)))
    (t : ℕ) (y : ℝ) (hy : 0 ≤ y) (A : Set Ω) (hA : MeasurableSet[doseFiltration W hWm t] A) :
    μ ({ω | y < W t ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have h1 := indep_iSup_of_disjoint (fun i => (hWm i).comap_le) hind.iIndep
    (S := Set.Iio t) (T := {t}) (by simp)
  have h2 : MeasurableSet[⨆ i ∈ ({t} : Set ℕ), MeasurableSpace.comap (W i) inferInstance]
      {ω | y < W t ω} := by
    rw [_root_.iSup_singleton]; exact ⟨Set.Ioi y, measurableSet_Ioi, rfl⟩
  rw [Set.inter_comm, (Indep_iff _ _ μ).1 h1 A _ hA h2, mul_comm]
  refine mul_le_mul' ?_ le_rfl
  rw [← ofReal_measureReal (μ := μ)]
  exact ENNReal.ofReal_le_ofReal (htail t y hy)

/-- (helper) Independent doses at works `w t`: if the chances that a single round's dose alone passes `x` sum to
infinity, a level at least as high as the round's own dose passes `x` in infinitely many rounds, almost surely. -/
theorem exceeds_of_tsum_eq_top (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ) (x : ℝ) (hw : ∀ t, 0 < w t)
    (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (hXW : ∀ t, ∀ᵐ ω ∂μ, w t * W t ω ≤ X t ω)
    (hsum : ∑' t, μ {ω | x / w t < W t ω} = ∞) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let A : ℕ → Set Ω := fun t => W t ⁻¹' Set.Ioi (x / w t)
  have hA : ∀ t, MeasurableSet (A t) := fun t => hWm t measurableSet_Ioi
  have hAind : iIndepSet A μ := by
    rw [iIndepSet_iff_meas_biInter hA]
    intro J
    exact hind.meas_biInter fun i _ => ⟨Set.Ioi (x / w i), measurableSet_Ioi, rfl⟩
  have h1 := measure_limsup_eq_one hA hAind hsum
  have h2 : ∀ᵐ ω ∂μ, ω ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hA)).2 h1
  filter_upwards [h2, ae_all_iff.2 hXW] with ω hω hX
  rw [mem_limsup_iff_frequently_mem] at hω
  refine hω.mono fun t ht => lt_of_lt_of_le ?_ (hX t)
  have h3 : x / w t < W t ω := ht
  rwa [div_lt_iff₀ (hw t), mul_comm] at h3

/-- (helper) An exponential dose is positive. -/
theorem doses_pos [IsProbabilityMeasure μ] (W : ℕ → Ω → ℝ) (θ0 : ℝ) (hWm : ∀ t, Measurable (W t))
    (htail : ∀ t y, 0 ≤ y → μ.real {ω | y < W t ω} = Real.exp (-(θ0 * y))) :
    ∀ᵐ ω ∂μ, ∀ t, 0 < W t ω := by
  refine ae_all_iff.2 fun t => ?_
  have h1 := htail t 0 le_rfl
  rw [mul_zero, neg_zero, Real.exp_zero] at h1
  refine (mem_ae_iff_prob_eq_one (measurableSet_lt (measurable_const (a := (0 : ℝ))) (hWm t))).2 ?_
  rw [← ofReal_measureReal (μ := μ), h1, ENNReal.ofReal_one]

/-- (helper) The least schedule at least `w` that falls by no more than `β` in any round. -/
noncomputable def envelope (β : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | t + 1 => max (w (t + 1)) (β * envelope β w t)

/-- (helper) The envelope is at least the schedule. -/
theorem le_envelope (β : ℝ) (w : ℕ → ℝ) (t : ℕ) : w t ≤ envelope β w t := by
  cases t with
  | zero => exact le_rfl
  | succ t => exact le_max_left _ _

/-- (helper) Once the schedule falls by no more than `β`, the envelope is at most the schedule or a geometric rest. -/
theorem envelope_le (β : ℝ) (hβ : 0 < β) (w : ℕ → ℝ) (S : ℕ)
    (hS : ∀ t, S ≤ t → β * w t ≤ w (t + 1)) (j : ℕ) :
    envelope β w (j + S) ≤ max (w (j + S)) (β ^ j * envelope β w S) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : envelope β w (j + 1 + S) = max (w (j + S + 1)) (β * envelope β w (j + S)) := by
      rw [show j + 1 + S = j + S + 1 by ring]; rfl
    rw [h1, show j + 1 + S = j + S + 1 by ring]
    refine max_le (le_max_left _ _) ?_
    refine (mul_le_mul_of_nonneg_left ih hβ.le).trans ?_
    rw [mul_max_of_nonneg _ _ hβ.le]
    refine max_le ((hS _ (Nat.le_add_left S j)).trans (le_max_left _ _)) (le_trans (le_of_eq ?_) (le_max_right _ _))
    ring

/-- (helper) The series of the envelope is finite when the series of the schedule is. -/
theorem envelope_series (β a : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (w : ℕ → ℝ)
    (hw : ∀ t, 0 < w t) (S : ℕ) (hS : ∀ t, S ≤ t → β * w t ≤ w (t + 1))
    (hsum : ∑' t, ENNReal.ofReal (Real.exp (-(a / w t))) ≠ ∞) :
    ∑' t, ENNReal.ofReal (Real.exp (-(a / envelope β w t))) ≠ ∞ := by
  set v := envelope β w with hv
  have hvpos : ∀ t, 0 < v t := fun t => (hw t).trans_le (le_envelope β w t)
  have hterm : ∀ j : ℕ, ENNReal.ofReal (Real.exp (-(a / v (j + S))))
      ≤ ENNReal.ofReal (Real.exp (-(a / w (j + S))))
        + ENNReal.ofReal (v S / a) * ENNReal.ofReal β ^ j := by
    intro j
    have h1 := envelope_le β hβ w S hS j
    rw [← hv] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (le_add_right le_rfl)
      exact neg_le_neg (div_le_div_of_nonneg_left ha.le (hvpos _) h2)
    · refine le_trans ?_ (le_add_left le_rfl)
      rw [← ENNReal.ofReal_pow hβ.le, ← ENNReal.ofReal_mul (div_nonneg (hvpos S).le ha.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 0 < a / v (j + S) := div_pos ha (hvpos _)
      calc Real.exp (-(a / v (j + S))) ≤ (a / v (j + S))⁻¹ := by
            rw [Real.exp_neg]
            exact inv_anti₀ h3 ((lt_add_one _).le.trans (Real.add_one_le_exp _))
        _ = v (j + S) / a := inv_div _ _
        _ ≤ β ^ j * v S / a := div_le_div_of_nonneg_right h2 ha.le
        _ = v S / a * β ^ j := by ring
  rw [← Summable.sum_add_tsum_nat_add' (k := S) CompleteLattice.summable]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top, ?_⟩
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm)
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hsum ?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
  · rw [← Summable.sum_add_tsum_nat_add' (f := fun t => ENNReal.ofReal (Real.exp (-(a / w t)))) (k := S)
      CompleteLattice.summable]
    exact le_add_self
  · rw [Ne, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hβ1

/-- (helper) A schedule that in the end never falls has an infinite series. -/
theorem series_top_of_rising (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (S : ℕ)
    (hS : ∀ t, S ≤ t → w t ≤ w (t + 1)) : ∑' t, ENNReal.ofReal (Real.exp (-(a / w t))) = ∞ := by
  by_contra hcon
  have h1 : ∀ t, S ≤ t → w S ≤ w t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact ih.trans (hS t ht)
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hcon
  have h3 : ENNReal.ofReal (Real.exp (-(a / w S))) ≤ 0 :=
    ge_of_tendsto h2 ((eventually_ge_atTop S).mono fun t ht =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg
        (div_le_div_of_nonneg_left ha.le (hw S) (h1 t ht)))))
  exact absurd (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (not_lt.2 h3)

/-- **One series decides, for a level that carries over (Proposition 11.16(c)).** The doses are independent with `P(W t
> y) = exp (−θ0 y)`, each round leaves the share `r0` of the level, round `t` does work `w t > 0`, and from some round
on the work falls by no more than a factor `β > r0` in a round. If `∑ t, exp (−θ0 x / w t)` is infinite, the level
passes `x` in infinitely many rounds, almost surely. If it is finite, the chances of being above `x` have a finite sum,
and almost surely the level is above `x` in only finitely many rounds. -/
theorem one_series_decides (w : ℕ → ℝ) (W : ℕ → Ω → ℝ) (x r0 β θ0 : ℝ) (hx : 0 < x)
    (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ0 : 0 < θ0) (hWm : ∀ t, Measurable (W t))
    (hind : iIndepFun W μ)
    (htail : ∀ t y, 0 ≤ y → μ.real {ω | y < W t ω} = Real.exp (-(θ0 * y)))
    (hβw : ∀ᶠ t in atTop, β * w t ≤ w (t + 1)) :
    (∑' t, ENNReal.ofReal (Real.exp (-(θ0 * x / w t))) = ∞ →
      ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < carried r0 w W t ω) ∧
    (∑' t, ENNReal.ofReal (Real.exp (-(θ0 * x / w t))) ≠ ∞ →
      ∑' t, μ {ω | x < carried r0 w W t ω} ≠ ∞ ∧
      ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, carried r0 w W t ω ≤ x) := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hβ : 0 < β := lt_of_le_of_lt hr0 hrβ
  have ha : 0 < θ0 * x := mul_pos hθ0 hx
  have hpos := doses_pos W θ0 hWm htail
  constructor
  · intro hsum
    have hnn : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ carried r0 w W t ω := by
      filter_upwards [hpos] with ω hω t
      induction t with
      | zero => exact le_rfl
      | succ t ih => exact add_nonneg (mul_nonneg hr0 ih) (mul_nonneg (hw t).le (hω t).le)
    have h1 := exceeds_of_tsum_eq_top w W (fun t => carried r0 w W (t + 1)) x hw hWm hind
      (fun t => hnn.mono fun ω hω => le_add_of_nonneg_left (mul_nonneg hr0 (hω t))) (by
        rw [← hsum]
        refine tsum_congr fun t => ?_
        rw [← ofReal_measureReal (μ := μ), htail t _ (div_pos hx (hw t)).le, mul_div_assoc])
    exact h1.mono fun ω hω => (tendsto_add_atTop_nat 1).frequently hω
  · intro hsum
    obtain ⟨S, hS⟩ := eventually_atTop.1 hβw
    have hβ1 : β < 1 := by
      by_contra hcon
      push Not at hcon
      exact hsum (series_top_of_rising _ ha w hw S fun t ht =>
        (le_mul_of_one_le_left (hw t).le hcon).trans (hS t ht))
    set v := envelope β w with hv
    have hvpos : ∀ t, 0 < v t := fun t => (hw t).trans_le (le_envelope β w t)
    have hr_nn : 0 ≤ r0 / β := div_nonneg hr0 hβ.le
    have hr_lt : r0 / β < 1 := (div_lt_one hβ).2 hrβ
    have hdom : ∀ᵐ ω ∂μ, ∀ t, carried r0 w W t ω ≤ carried r0 v W t ω :=
      le_carried r0 hr0 v W _ (Eventually.of_forall fun _ => le_rfl) fun t => by
        filter_upwards [hpos] with ω hω
        exact add_le_add_right (mul_le_mul_of_nonneg_right (le_envelope β w t) (hω t).le) _
    set C : ℝ := Real.exp (r0 / β * (r0 / β) ^ 0 / ((1 - r0 / β * (r0 / β) ^ 0) * (1 - r0 / β))) with hC
    have hround : ∀ t, μ {ω | x < carried r0 w W (t + 1) ω}
        ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(θ0 * x / v t))) := by
      intro t
      refine le_trans (measure_mono_ae ?_) ((critical_round (doseFiltration W hWm) v W x r0 β θ0 hvpos
        hr0 hrβ hθ0 (dose_known W hWm) (tail_of_indep W θ0 hWm hind fun t y hy => (htail t y hy).le)
        (fun t => le_max_right _ _) t).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
      · filter_upwards [hdom] with ω hω h
        exact lt_of_lt_of_le h (hω (t + 1))
      · have := first_factor_le (r0 / β) (r0 / β) hr_nn hr_lt hr_nn hr_lt 0 t
        rwa [prod_range_zero, one_mul] at this
    have hfin : ∑' t, μ {ω | x < carried r0 w W t ω} ≠ ∞ := by
      rw [← Summable.sum_add_tsum_nat_add' (k := 1) CompleteLattice.summable]
      refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top μ _, ?_⟩
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hround)
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (envelope_series β _ hβ hβ1 ha w hw S hS hsum)
    refine ⟨hfin, (ae_eventually_notMem hfin).mono fun ω hω => hω.mono fun t ht => ?_⟩
    exact not_lt.1 ht

/-- **The finite sum.** For every start `n`, `∑ t, (t + n) ^ (−θ x / c)` is finite exactly when `c < θ x`. It is the sum
of `exp (−θ x / w t)` for work `w t = c / ln (t + n)`. -/
theorem charge_finite_iff (θ x c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∑' t : ℕ, ENNReal.ofReal (((t : ℝ) + n) ^ (-(θ * x / c))) ≠ ∞ ↔ c < θ * x := by
  rw [← one_lt_div hc]
  have h1 := summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ (-(θ * x / c))) n
  rw [Real.summable_nat_rpow, neg_lt_neg_iff] at h1
  rw [← h1]
  have h2 : ∀ t : ℕ, 0 ≤ ((t : ℝ) + n) ^ (-(θ * x / c)) := fun t => Real.rpow_nonneg (by positivity) _
  constructor
  · intro h
    refine (ENNReal.summable_toReal h).congr fun t => ?_
    rw [ENNReal.toReal_ofReal (h2 t)]; push_cast; rfl
  · intro h
    refine Summable.tsum_ofReal_ne_top (h.congr fun t => ?_)
    push_cast; rfl

/-- (helper) On the schedule `c / ln (t + n)` the chance of a round is a power of `t + n`. -/
theorem log_charge (θ x c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    Real.exp (-(θ * x / (c / Real.log ((t : ℝ) + n)))) = ((t : ℝ) + n) ^ (-(θ * x / c)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hL := (Real.log_pos (by linarith : (1 : ℝ) < (t : ℝ) + n)).ne'
  rw [Real.rpow_def_of_pos (by linarith)]
  congr 1
  field_simp

/-- (helper) In the end `β · ln (m + 1) ≤ ln m`, for `0 ≤ β < 1`. -/
theorem log_ratio_eventually (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∀ᶠ m : ℕ in atTop, β * Real.log ((m : ℝ) + 1) ≤ Real.log m := by
  have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually_ge_atTop (β * Real.log 2 / (1 - β)), eventually_ge_atTop 1]
    with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h3 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rw [div_le_iff₀ (by linarith)] at hn
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ0]

/-- (helper) One step of the schedule `c / ln (t + n)`. -/
theorem log_step (β c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 2 ≤ n) (t : ℕ)
    (h : β * Real.log (((t + n : ℕ) : ℝ) + 1) ≤ Real.log ((t + n : ℕ) : ℝ)) :
    β * (c / Real.log ((t : ℝ) + n)) ≤ c / Real.log (((t + 1 : ℕ) : ℝ) + n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have e : (((t + 1 : ℕ) : ℝ) + n) = (t : ℝ) + n + 1 := by push_cast; ring
  push_cast at h
  rw [e, mul_div_assoc', div_le_div_iff₀ (Real.log_pos (by linarith)) (Real.log_pos (by linarith))]
  nlinarith [mul_le_mul_of_nonneg_left h hc.le]

/-- (helper) `any_tolerance_below`, with the tail given on every event of the past. -/
theorem tolerance_core (x r0 θ0 c : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ 0) (hx : 0 < x) (hc : 0 < c)
    (hr0 : 0 ≤ r0) (hr1 : r0 < 1) (hθ0 : 0 < θ0) (hcx : c < θ0 * x) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ), (∀ t, Measurable[F (t + 1)] (W t)) →
        (∀ t y, 0 ≤ y → ∀ A, MeasurableSet[F t] A →
          μ ({ω | y < W t ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A) →
        (∀ᵐ ω ∂μ, X 0 ω ≤ 0) →
        (∀ t : ℕ, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + c / Real.log ((t : ℝ) + n) * W t ω) →
        μ {ω | ∃ t, x < X t ω} ≤ ε := by
  obtain ⟨β, hβ0, hβ1⟩ := exists_between hr1
  have hβ : 0 < β := lt_of_le_of_lt hr0 hβ0
  have hr_nn : 0 ≤ r0 / β := div_nonneg hr0 hβ.le
  have hr_lt : r0 / β < 1 := (div_lt_one hβ).2 hβ0
  set C : ℝ := Real.exp (r0 / β * (r0 / β) ^ 0 / ((1 - r0 / β * (r0 / β) ^ 0) * (1 - r0 / β))) with hC
  -- the tails of the series fall to zero
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal C
      * ∑' t : ℕ, ENNReal.ofReal (((t : ℝ) + n) ^ (-(θ0 * x / c)))) atTop (𝓝 0) := by
    have h3 := (charge_finite_iff θ0 x c hc 0).2 hcx
    have h4 := ENNReal.tendsto_sum_nat_add
      (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + (0 : ℕ)) ^ (-(θ0 * x / c)))) h3
    have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h4 (Or.inr ENNReal.ofReal_ne_top)
    simpa using h5
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((log_ratio_eventually β hβ.le hβ1).and
    (h2.eventually_lt_const (pos_iff_ne_zero.2 hε)))
  refine ⟨max N 2, le_max_right _ _, fun n hn Ω mΩ μ _ F W X hWm htail hX0 hX => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hw : ∀ t : ℕ, 0 < c / Real.log ((t : ℝ) + n) := fun t =>
    div_pos hc (Real.log_pos (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]))
  refine (ever_le r0 hr0 (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W X x hx.le hX0 hX).trans
    (le_trans ?_ (hN n hnN).2.le)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun t => ?_
  refine (critical_round F (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W x r0 β θ0 hw hr0 hβ0 hθ0 hWm
    htail (fun t => log_step β c hc n hn2 t (hN (t + n) (by omega)).1) t).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (le_of_eq ?_))
  · have := first_factor_le (r0 / β) (r0 / β) hr_nn hr_lt hr_nn hr_lt 0 t
    rwa [prod_range_zero, one_mul] at this
  · rw [log_charge θ0 x c hc n hn2 t]

/-- **Any tolerance is met below the critical constant.** Given every past, a dose passes `y` with chance at most
`exp (−θ0 y)`, and each round leaves at most the share `r0 < 1` of the level. If `c < θ0 x`, then for every `ε > 0`
there is a start `N`, fixed by the numbers alone, such that work `c / ln (t + n)` with `n ≥ N` keeps the chance of ever
passing `x` at most `ε`, for every such process of doses. -/
theorem any_tolerance_below (x r0 θ0 c : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ 0) (hx : 0 < x) (hc : 0 < c)
    (hr0 : 0 ≤ r0) (hr1 : r0 < 1) (hθ0 : 0 < θ0) (hcx : c < θ0 * x) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ), (∀ t, Measurable[F (t + 1)] (W t)) →
        (∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω} | F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ0 * y))) →
        (∀ᵐ ω ∂μ, X 0 ω ≤ 0) →
        (∀ t : ℕ, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + c / Real.log ((t : ℝ) + n) * W t ω) →
        μ {ω | ∃ t, x < X t ω} ≤ ε := by
  obtain ⟨N, hN2, hN⟩ := tolerance_core x r0 θ0 c ε hε hx hc hr0 hr1 hθ0 hcx
  refine ⟨N, hN2, fun n hn Ω mΩ μ _ F W X hWm htail hX0 hX => hN n hn Ω μ F W X hWm ?_ hX0 hX⟩
  exact fun t y hy A hA =>
    past_of_condProb (F.le t) (W t) ((hWm t).mono (F.le _) le_rfl) y _ (htail t y hy) A hA

/-- **The exact order with a level that carries over (Proposition 11.16(c)).** The doses are independent with
`P(W t > y) = exp (−θ0 y)`, each round leaves the share `r0 < 1` of the level, and round `t` does work `c / ln (t + n)`.
(a) If `c ≥ θ0 x`, then for every start `n ≥ 2` the level passes `x` in infinitely many rounds, almost surely.
(b) If `c < θ0 x`, then for every start `n ≥ 2` the chances of being above `x` have a finite sum, and almost surely the
level is above `x` in only finitely many rounds. (c) If `c < θ0 x`, every tolerance `ε > 0` on the chance of ever
passing `x` is met from some start on. -/
theorem exact_order (W : ℕ → Ω → ℝ) (x r0 θ0 c : ℝ) (hx : 0 < x) (hc : 0 < c) (hr0 : 0 ≤ r0)
    (hr1 : r0 < 1) (hθ0 : 0 < θ0) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (htail : ∀ t y, 0 ≤ y → μ.real {ω | y < W t ω} = Real.exp (-(θ0 * y))) :
    (θ0 * x ≤ c → ∀ n : ℕ, 2 ≤ n →
      ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < carried r0 (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W t ω) ∧
    (c < θ0 * x → ∀ n : ℕ, 2 ≤ n →
      ∑' t, μ {ω | x < carried r0 (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W t ω} ≠ ∞ ∧
      ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, carried r0 (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W t ω ≤ x) ∧
    (c < θ0 * x → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      μ {ω | ∃ t, x < carried r0 (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W t ω} ≤ ε) := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  obtain ⟨β, hβ0, hβ1⟩ := exists_between hr1
  have hβ : 0 < β := lt_of_le_of_lt hr0 hβ0
  have key := fun (n : ℕ) (hn : 2 ≤ n) =>
    one_series_decides (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W x r0 β θ0 hx (fun t => by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_pos hc (Real.log_pos (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])))
      hr0 hβ0 hθ0 hWm hind htail
      (((tendsto_add_atTop_nat n).eventually (log_ratio_eventually β hβ.le hβ1)).mono fun t ht =>
        log_step β c hc n hn t ht)
  have hser : ∀ n : ℕ, 2 ≤ n →
      ∑' t : ℕ, ENNReal.ofReal (Real.exp (-(θ0 * x / (c / Real.log ((t : ℝ) + n)))))
        = ∑' t : ℕ, ENNReal.ofReal (((t : ℝ) + n) ^ (-(θ0 * x / c))) := fun n hn =>
    tsum_congr fun t => by rw [log_charge θ0 x c hc n hn t]
  refine ⟨fun h n hn => (key n hn).1 ?_, fun h n hn => (key n hn).2 ?_, fun h ε hε => ?_⟩
  · rw [hser n hn]
    by_contra hcon
    exact absurd ((charge_finite_iff θ0 x c hc n).1 hcon) (not_lt.2 h)
  · rw [hser n hn]
    exact (charge_finite_iff θ0 x c hc n).2 h
  · obtain ⟨N, hN2, hN⟩ := tolerance_core x r0 θ0 c ε hε hx hc hr0 hr1 hθ0 h
    exact ⟨N, hN2, fun n hn => hN n hn Ω μ (doseFiltration W hWm) W _ (dose_known W hWm)
      (tail_of_indep W θ0 hWm hind fun t y hy => (htail t y hy).le)
      (Eventually.of_forall fun _ => le_rfl) fun t => Eventually.of_forall fun _ => le_rfl⟩

/-- **Such doses exist.** On the space of all sequences of doses, with the product of exponential laws of rate `θ0`, the
coordinates are independent and each passes `y ≥ 0` with chance `exp (−θ0 y)`: the premises of `one_series_decides` and
`exact_order` are not empty. -/
theorem exponential_doses_exist (θ0 : ℝ) (hθ0 : 0 < θ0) :
    (∀ t : ℕ, Measurable fun ω : ℕ → ℝ => ω t) ∧
    iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ) => ω t) (Measure.infinitePi fun _ : ℕ => expMeasure θ0) ∧
    ∀ (t : ℕ) (y : ℝ), 0 ≤ y →
      (Measure.infinitePi fun _ : ℕ => expMeasure θ0).real {ω | y < ω t} = Real.exp (-(θ0 * y)) := by
  have hprob : IsProbabilityMeasure (expMeasure θ0) := isProbabilityMeasure_expMeasure hθ0
  refine ⟨fun t => measurable_pi_apply t, iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure θ0)
    (X := fun _ : ℕ => id) fun _ => measurable_id, fun t y hy => ?_⟩
  have h1 : (Measure.infinitePi fun _ : ℕ => expMeasure θ0).real {ω | y < ω t}
      = (expMeasure θ0).real (Set.Ioi y) := by
    have e := congrArg (fun ρ : Measure ℝ => ρ (Set.Ioi y))
      (Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure θ0) t)
    rw [Measure.map_apply (measurable_pi_apply t) measurableSet_Ioi] at e
    exact congrArg ENNReal.toReal e
  have h2 := cdf_expMeasure_eq hθ0 y
  rw [cdf_eq_real, ite_eq_left hy] at h2
  have h3 := probReal_compl_eq_one_sub (μ := expMeasure θ0) (measurableSet_Iic (a := y))
  rw [Set.compl_Iic, h2] at h3
  rw [h1, h3]; ring

end Veil.RecoveringIII
