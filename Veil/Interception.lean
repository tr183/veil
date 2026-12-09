/-
veil: release 47, Section 7 of the paper ("Interception and findings") in Lean. PROOFS, 9 December 2026.
The statements are those of statements/Interception_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Veil.Leftovers
import Veil.Rest
import Veil.Findings

/-!
# Veil.Interception: Section 7 of the paper ("Interception and findings"), release 47

Claims of Section 7 that no earlier release states, proved here.

## What plants certify

* The share per seat in Section 12's pool is `32/95` (`worked_seat_share`).

## Why moments and seats, and not a share

* Two laws of pass chances with the same moments up to the order of the test give every record the same chance and
  put masses above a line `c` that differ by `C(n, ⌊n/2⌋)/2^n`, `0.080` at `n = 100` and `0.056` at `200`
  (`mixture_tail_gap`, `mixture_records_same`, `worked_tail_gap`).

## Seats drawn by weight, one for a unit (after Proposition 7.6)

* The exact chance of the draw (`unitDrawQ`): `1.65 × 10⁻³` against the plain share's `9.0 × 10⁻⁴`
  (`worked_skewed_draw`); five authorizers in Section 12's pool with all seats eligible (`worked_pool_five`); with a
  requester's five seats excluded and blind rounds at `1/100`, six by the exact draws and seven by the bound of
  Proposition 7.6(b) (`pool_six_and_seven`).

## Panels that act on `k − r` of `k` (after Proposition 7.7)

* Markov's refusal bound at the panel of `60` (`worked_thr_markov_sixty`).

## A seat's own rate, party by party (after Proposition 7.8)

* A seat that refuses one party's requests, and the test run party by party (`one_party_unseen`, `per_party_tests`).

## What can be certified

* A bound at the truth is certified with chance at most the level (`certify_at_truth`, `worked_certify_at_truth`).

## Configurations re-drawn by batch

* The battery's sensitivity, `0.883`, and the bounds `0.0833` and `0.0944` (`zero_event_least`, `worked_battery`).

## Plants that hold their batch (after Proposition 7.17)

* Seats that pass only with their own side, and plant panels drawn from distinct units (`worked_own_side`,
  `worked_unit_halts`); dividing by `P + 1` needs an event a batch does not show (`hold_needs_unseen_event`).

## Wrongful findings

* Any nonnegative charges summing to at most one serve (`any_charges_serve`).

## Terms for checks (after Proposition 7.16)

* No record of the checks bounds the leak chance (`leak_not_in_records`); exposure set as the term proceeds, `6.9`
  times the charge (`worked_term_signal`).
-/
open scoped BigOperators

namespace Veil.Interception

open Veil

/-! ## What plants certify (Section 7) -/

/-- **The share per seat in Section 12's pool (Section 7, "What plants certify").** With the caps of Section 12's
example, six units of five seats and a room of two, the adversary holds at most `6·5 + 2 = 32` seats; with a
requester's five seats excluded from the `100`, `N' = 95` remain, and the share per seat
`q̄ = (Σ_j m_j·c_j + R_N)/N'` (`Veil.PanelsII.seat_share_from_caps`) is `32/95`. -/
theorem worked_seat_share : ((6 * 5 + 2 : ℕ) : ℝ) / ((100 - 5 : ℕ) : ℝ) = 32 / 95 := by
  norm_num

/-! ## Why moments and seats, and not a share (Section 7) -/

/-- The point `x_j = c + (j − μ)·h` of the construction after Proposition 7.2, with `μ = ⌊n/2⌋ + 1` and
`h = min(c, 1 − c)/(n + 2)`. -/
noncomputable def mixPoint (n : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  c + ((j : ℝ) - ((n / 2 + 1 : ℕ) : ℝ)) * (min c (1 - c) / ((n : ℝ) + 2))

/-- The weight of the first law of the construction: `C(n + 1, j)/2^n` at even `j`, and `0` at odd `j`. -/
noncomputable def mixEven (n j : ℕ) : ℝ := if Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0

/-- The weight of the second law of the construction: `C(n + 1, j)/2^n` at odd `j`, and `0` at even `j`. -/
noncomputable def mixOdd (n j : ℕ) : ℝ := if Even j then 0 else ((n + 1).choose j : ℝ) / 2 ^ n

/-- (helper) The alternating binomial sum of a power vanishes below its order: for `i < N`,
`Σ_{j ≤ N} (−1)^j·C(N, j)·j^i = 0`, the `N`-th forward difference of `x ↦ x^i` at `0`. -/
theorem alt_sum_pow (N i : ℕ) (hi : i < N) :
    ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * (N.choose j : ℝ) * (j : ℝ) ^ i = 0 := by
  have h := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun r : ℝ => r ^ i) N 0
  rw [fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hi] at h
  simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast] at h
  have key : ∀ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * (N.choose j : ℝ) * (j : ℝ) ^ i =
      (-1) ^ N * ((-1) ^ (N - j) * (N.choose j : ℝ) * (j : ℝ) ^ i) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : (-1 : ℝ) ^ N * (-1) ^ (N - j) = (-1) ^ j := by
      rw [← pow_add, show N + (N - j) = j + 2 * (N - j) by omega, pow_add, pow_mul]
      norm_num
    rw [← e]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← h, mul_zero]

/-- (helper) The alternating binomial sum of a polynomial of degree below its order vanishes: for `k < N`,
`Σ_{j ≤ N} (−1)^j·C(N, j)·(a + b·j)^k = 0`. -/
theorem alt_sum_poly (N k : ℕ) (hk : k < N) (a b : ℝ) :
    ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * (N.choose j : ℝ) * (a + b * j) ^ k = 0 := by
  have e : ∀ j : ℕ, (a + b * j) ^ k =
      ∑ m ∈ Finset.range (k + 1), (b ^ m * a ^ (k - m) * (k.choose m : ℝ)) * (j : ℝ) ^ m := by
    intro j
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow]
    ring
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm' : m < N := by
    have := Finset.mem_range.mp hm
    omega
  have h0 := alt_sum_pow N m hm'
  calc ∑ j ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ j * (N.choose j : ℝ) * (b ^ m * a ^ (k - m) * (k.choose m : ℝ) * (j : ℝ) ^ m)
      = (b ^ m * a ^ (k - m) * (k.choose m : ℝ)) *
          ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * (N.choose j : ℝ) * (j : ℝ) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 0 := by rw [h0, mul_zero]

/-- (helper) The two weights at `j` add to `C(n + 1, j)/2^n`. -/
theorem mix_add (n j : ℕ) : mixEven n j + mixOdd n j = ((n + 1).choose j : ℝ) / 2 ^ n := by
  unfold mixEven mixOdd
  split_ifs <;> ring

/-- (helper) The two weights at `j` differ by `(−1)^j·C(n + 1, j)/2^n`. -/
theorem mix_sub (n j : ℕ) : mixEven n j - mixOdd n j = (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) / 2 ^ n := by
  unfold mixEven mixOdd
  split_ifs with h
  · rw [h.neg_one_pow]
    ring
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]
    ring

/-- (helper) The weights of each law sum to `1` over `j ≤ n + 1`. -/
theorem mix_sums (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), mixEven n j = 1 ∧ ∑ j ∈ Finset.range (n + 2), mixOdd n j = 1 := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hsum : ∑ j ∈ Finset.range (n + 2), (mixEven n j + mixOdd n j) = 2 := by
    simp_rw [mix_add]
    rw [← Finset.sum_div]
    have h2 : ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℝ) = 2 ^ (n + 1) := by
      have := Nat.sum_range_choose (n + 1)
      exact_mod_cast this
    rw [h2, pow_succ, mul_comm, mul_div_assoc, div_self (by positivity), mul_one]
  have hdiff : ∑ j ∈ Finset.range (n + 2), (mixEven n j - mixOdd n j) = 0 := by
    simp_rw [mix_sub]
    rw [← Finset.sum_div]
    have h0 : ∑ j ∈ Finset.range (n + 2), ((-1 : ℤ) ^ j * ((n + 1).choose j : ℤ)) = 0 :=
      Int.alternating_sum_range_choose_of_ne (by omega)
    have h0' : ∑ j ∈ Finset.range (n + 2), ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) = 0 := by
      exact_mod_cast h0
    rw [h0', zero_div]
  rw [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_sub_distrib] at hdiff
  constructor <;> linarith

/-- (helper) The alternating tail from `μ = ⌊n/2⌋ + 1`:
`Σ_{μ ≤ j ≤ n + 1} (−1)^j·C(n + 1, j) = −(−1)^⌊n/2⌋·C(n, ⌊n/2⌋)`. -/
theorem alt_tail (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), (if n / 2 + 1 ≤ j then (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) else 0) =
      -((-1 : ℝ) ^ (n / 2) * (n.choose (n / 2) : ℝ)) := by
  have hμ : n / 2 + 1 ≤ n + 2 := by omega
  have hfull0 : ∑ j ∈ Finset.range (n + 2), ((-1 : ℤ) ^ j * ((n + 1).choose j : ℤ)) = 0 :=
    Int.alternating_sum_range_choose_of_ne (n := n + 1) (by omega)
  have hfull : ∑ j ∈ Finset.range (n + 2), ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) = 0 := by
    exact_mod_cast hfull0
  have hhead : ∑ j ∈ Finset.range (n / 2 + 1), ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) =
      (-1 : ℝ) ^ (n / 2) * (n.choose (n / 2) : ℝ) := by
    exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := n / 2))
  have hsplit : ∑ j ∈ Finset.range (n / 2 + 1), ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) +
      ∑ j ∈ Finset.Ico (n / 2 + 1) (n + 2), ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) =
      ∑ j ∈ Finset.range (n + 2), ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) :=
    Finset.sum_range_add_sum_Ico _ hμ
  have hsplit' : ∑ j ∈ Finset.range (n / 2 + 1),
      (if n / 2 + 1 ≤ j then (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) else 0) +
      ∑ j ∈ Finset.Ico (n / 2 + 1) (n + 2),
        (if n / 2 + 1 ≤ j then (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) else 0) =
      ∑ j ∈ Finset.range (n + 2), (if n / 2 + 1 ≤ j then (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) else 0) :=
    Finset.sum_range_add_sum_Ico _ hμ
  have hz : ∑ j ∈ Finset.range (n / 2 + 1),
      (if n / 2 + 1 ≤ j then (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.mp hj
    simp only [show ¬(n / 2 + 1 ≤ j) by omega, ↓reduceIte]
  have hI : ∑ j ∈ Finset.Ico (n / 2 + 1) (n + 2),
      (if n / 2 + 1 ≤ j then (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) else 0) =
      ∑ j ∈ Finset.Ico (n / 2 + 1) (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [(Finset.mem_Ico.mp hj).1, ↓reduceIte]
  rw [← hsplit', hz, zero_add, hI]
  linarith

/-- **Moments do not fix the share above a line, and by how much (Section 7, "Why moments and seats, and not a
share").** For every `n` and every line `c ∈ (0, 1)`, put weight `C(n + 1, j)/2^n` on the points
`x_j = c + (j − μ)·h`, `j = 0, …, n + 1`, with `μ = ⌊n/2⌋ + 1` and `h = min(c, 1 − c)/(n + 2)`, at even `j` for one
law (`mixEven`) and at odd `j` for the other (`mixOdd`). The points lie in `(0, 1)`; each set of weights is
nonnegative and sums to one; the two laws have the same moments of orders `0` to `n`, so every record of `n` plants
an authorizer has the same law under both (`mixture_records_same`); `x_j ≥ c` exactly when `j ≥ μ`; and their masses
at or above `c` differ by `C(n, ⌊n/2⌋)/2^n`. -/
theorem mixture_tail_gap (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (∀ j : Fin (n + 2), 0 < mixPoint n c j ∧ mixPoint n c j < 1) ∧
      (∀ j : Fin (n + 2), 0 ≤ mixEven n j ∧ 0 ≤ mixOdd n j) ∧
      ∑ j : Fin (n + 2), mixEven n j = 1 ∧ ∑ j : Fin (n + 2), mixOdd n j = 1 ∧
      (∀ k ≤ n, ∑ j : Fin (n + 2), mixEven n j * mixPoint n c j ^ k =
        ∑ j : Fin (n + 2), mixOdd n j * mixPoint n c j ^ k) ∧
      (∀ j : Fin (n + 2), c ≤ mixPoint n c j ↔ n / 2 + 1 ≤ (j : ℕ)) ∧
      |(∑ j : Fin (n + 2), if c ≤ mixPoint n c j then mixEven n j else 0) -
          ∑ j : Fin (n + 2), if c ≤ mixPoint n c j then mixOdd n j else 0| =
        (n.choose (n / 2) : ℝ) / 2 ^ n := by
  set δ : ℝ := min c (1 - c) with hδ
  have hδ0 : 0 < δ := lt_min hc0 (by linarith)
  have hδc : δ ≤ c := min_le_left _ _
  have hδc' : δ ≤ 1 - c := min_le_right _ _
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set hh : ℝ := δ / ((n : ℝ) + 2) with hhh
  have hh0 : 0 < hh := div_pos hδ0 hn2
  have hhδ : ((n : ℝ) + 2) * hh = δ := by rw [hhh]; field_simp
  have hpt : ∀ j : ℕ, mixPoint n c j = c + ((j : ℝ) - ((n / 2 + 1 : ℕ) : ℝ)) * hh := fun j => rfl
  have hμle : ((n / 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have : n / 2 + 1 ≤ n + 1 := by omega
    exact_mod_cast this
  have hμ0 : (0 : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hge : ∀ j : Fin (n + 2), c ≤ mixPoint n c j ↔ n / 2 + 1 ≤ (j : ℕ) := by
    intro j
    rw [hpt]
    constructor
    · intro h
      have h1 : 0 ≤ ((j : ℕ) : ℝ) - ((n / 2 + 1 : ℕ) : ℝ) := by
        by_contra hneg
        push Not at hneg
        have : ((j : ℕ) - ((n / 2 + 1 : ℕ) : ℝ)) * hh < 0 := mul_neg_of_neg_of_pos hneg hh0
        linarith
      have : ((n / 2 + 1 : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    · intro h
      have h' : ((n / 2 + 1 : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      have : 0 ≤ (((j : ℕ) : ℝ) - ((n / 2 + 1 : ℕ) : ℝ)) * hh := mul_nonneg (by linarith) hh0.le
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, hge, ?_⟩
  · intro j
    rw [hpt]
    have hj : ((j : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      have := j.isLt
      have : (j : ℕ) ≤ n + 1 := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlo : -((n : ℝ) + 1) * hh ≤ (((j : ℕ) : ℝ) - ((n / 2 + 1 : ℕ) : ℝ)) * hh :=
      mul_le_mul_of_nonneg_right (by linarith) hh0.le
    have hhi : (((j : ℕ) : ℝ) - ((n / 2 + 1 : ℕ) : ℝ)) * hh ≤ (n : ℝ) * hh := by
      have hμ1 : (1 : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) := by
        have : 1 ≤ n / 2 + 1 := by omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right (by linarith) hh0.le
    constructor
    · nlinarith
    · nlinarith
  · intro j
    unfold mixEven mixOdd
    constructor <;> split_ifs <;> positivity
  · rw [Fin.sum_univ_eq_sum_range (fun j => mixEven n j) (n + 2)]
    exact (mix_sums n).1
  · rw [Fin.sum_univ_eq_sum_range (fun j => mixOdd n j) (n + 2)]
    exact (mix_sums n).2
  · intro k hk
    rw [Fin.sum_univ_eq_sum_range (fun j => mixEven n j * mixPoint n c j ^ k) (n + 2),
      Fin.sum_univ_eq_sum_range (fun j => mixOdd n j * mixPoint n c j ^ k) (n + 2)]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have e : ∀ j ∈ Finset.range (n + 2), mixEven n j * mixPoint n c j ^ k - mixOdd n j * mixPoint n c j ^ k =
        (1 / 2 ^ n) * ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) *
          ((c - ((n / 2 + 1 : ℕ) : ℝ) * hh) + hh * (j : ℝ)) ^ k) := by
      intro j _
      rw [← sub_mul, mix_sub, hpt]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have := alt_sum_poly (n + 1) k (by omega) (c - ((n / 2 + 1 : ℕ) : ℝ) * hh) hh
    rw [show (n + 2 : ℕ) = n + 1 + 1 by omega, this, mul_zero]
  · have e : (∑ j : Fin (n + 2), if c ≤ mixPoint n c j then mixEven n j else 0) -
        ∑ j : Fin (n + 2), (if c ≤ mixPoint n c j then mixOdd n j else 0) =
        (∑ j ∈ Finset.range (n + 2),
          (if n / 2 + 1 ≤ j then (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) else 0)) / 2 ^ n := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      rw [Fin.sum_univ_eq_sum_range
        (fun j => (if c ≤ mixPoint n c j then mixEven n j else 0) -
          (if c ≤ mixPoint n c j then mixOdd n j else 0)) (n + 2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < n + 2 := Finset.mem_range.mp hj
      have hg : c ≤ mixPoint n c j ↔ n / 2 + 1 ≤ j := hge ⟨j, hjlt⟩
      by_cases hc : n / 2 + 1 ≤ j
      · simp only [hg.mpr hc, hc, ↓reduceIte]
        exact mix_sub n j
      · have hn : ¬(c ≤ mixPoint n c j) := fun h => hc (hg.mp h)
        simp [hn, hc]
    rw [e, alt_tail]
    simp [abs_div, abs_mul, abs_pow]

/-- **Equal moments, equal records, for the construction (Section 7, "Why moments and seats, and not a share").** For
the two laws of `mixture_tail_gap`, if `N` authorizers' pass chances are drawn independently from the law and each
sees `n` plants, every record (authorizer `a` passing `r a` of its plants) has the same chance under both laws, while
their masses above the line differ by `C(n, ⌊n/2⌋)/2^n`. -/
theorem mixture_records_same (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (N : ℕ) (r : Fin N → ℕ) :
    ∏ a, ∑ j : Fin (n + 2), mixEven n j *
        ((n.choose (r a) : ℝ) * mixPoint n c j ^ r a * (1 - mixPoint n c j) ^ (n - r a)) =
      ∏ a, ∑ j : Fin (n + 2), mixOdd n j *
        ((n.choose (r a) : ℝ) * mixPoint n c j ^ r a * (1 - mixPoint n c j) ^ (n - r a)) := by
  exact Mixtures.records_same_law (fun j : Fin (n + 2) => mixEven n j) (fun j => mixPoint n c j)
    (fun j : Fin (n + 2) => mixOdd n j) (fun j => mixPoint n c j) n (mixture_tail_gap n c hc0 hc1).2.2.2.2.1 N r

/-- **The size of the gap at `100` and `200` plants (Section 7, "Why moments and seats, and not a share").** The gap
`C(n, ⌊n/2⌋)/2^n` is `0.080` at `n = 100` and `0.056` at `n = 200` (to three decimals; `0.0796` and `0.0563`). -/
theorem worked_tail_gap :
    |(Nat.choose 100 50 : ℝ) / 2 ^ 100 - 80 / 1000| ≤ 1 / 2000 ∧
      |(Nat.choose 200 100 : ℝ) / 2 ^ 200 - 56 / 1000| ≤ 1 / 2000 := by
  have h1 : Nat.choose 100 50 = 100891344545564193334812497256 := by
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
    decide +kernel
  have h2 : Nat.choose 200 100 = 90548514656103281165404177077484163874504589675413336841320 := by
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
    decide +kernel
  rw [h1, h2]
  norm_num [abs_le]

/-! ## Seats drawn by weight, one for a unit (Section 7, after Proposition 7.6) -/

/-- The exact chance, a rational number, that all `k` members of a panel pass an attempt outside blind rounds under
the draw of Proposition 7.6. The pool is a list of kinds of unit `(c, adv, n)`: `n` units of `c` seats each, the
adversary's when `adv`. Each member is drawn as a seat uniformly among the seats of the units not yet on the panel, and
its unit joins the panel and leaves the pool; an adversarial member passes, and an honest one passes with chance `t`,
independently of the others. -/
def unitDrawQ (t : ℚ) : ℕ → List (ℕ × Bool × ℕ) → ℚ
  | 0, _ => 1
  | k + 1, us =>
    ((List.range us.length).map fun i =>
      match us[i]? with
      | some (c, adv, n) =>
        if n = 0 then 0 else
          ((c * n : ℕ) : ℚ) / (((us.map fun u => u.1 * u.2.2).sum : ℕ) : ℚ) * (if adv then 1 else t) *
            unitDrawQ t k (us.set i (c, adv, n - 1))
      | none => 0).sum

/-- The pool of the example after Proposition 7.6: eleven honest units of `7,476` seats (`84%` of `97,900`) and `89`
adversarial units of `176` seats (`16%`). -/
def poolSkew : List (ℕ × Bool × ℕ) := [(7476, false, 11), (176, true, 89)]

/-- The pool of Section 12's example with all `100` seats eligible: the adversary's six units of five seats and the
room's two seats (units of one), and honest units, twelve of five seats and two of four. -/
def poolS12 : List (ℕ × Bool × ℕ) := [(5, true, 6), (1, true, 2), (5, false, 12), (4, false, 2)]

/-- The same pool with a requester's unit of five seats excluded (`95` seats, eleven honest units of five). -/
def poolS12Req : List (ℕ × Bool × ℕ) := [(5, true, 6), (1, true, 2), (5, false, 11), (4, false, 2)]

/-- **The plain share is not a bound for the draw by weight (Section 7, after Proposition 7.6).** Eleven honest units
of equal size holding `84%` of the seats and `89` adversarial units sharing `16%`, `k = 10`, honest units passing an
attempt with chance `2/5`: independent draws at the share `0.16` give `9.0 × 10⁻⁴`, below a target of `10⁻³`, while
the exact chance under the draw of Proposition 7.6 is `1.65 × 10⁻³` (to three figures), above it. -/
theorem worked_skewed_draw :
    (16 / 100 + (1 - 16 / 100) * (2 / 5) : ℝ) ^ 10 < 1 / 1000 ∧
      (1645 / 1000000 : ℝ) ≤ (unitDrawQ (2 / 5) 10 poolSkew : ℝ) ∧
      (unitDrawQ (2 / 5) 10 poolSkew : ℝ) < 1655 / 1000000 ∧
      (1 / 1000 : ℝ) < (unitDrawQ (2 / 5) 10 poolSkew : ℝ) := by
  have h1 : (1645 / 1000000 : ℚ) ≤ unitDrawQ (2 / 5) 10 poolSkew := by decide +kernel
  have h2 : unitDrawQ (2 / 5) 10 poolSkew < 1655 / 1000000 := by decide +kernel
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_lt (K := ℝ)).mpr h2
  push_cast at h1' h2'
  exact ⟨by norm_num, by linarith, by linarith, by linarith⟩

/-- **Five authorizers in Section 12's pool with every seat eligible (Section 7, after Proposition 7.6).** With the
adversary's six units of five seats and the room's two seats, honest units of five and four seats, all `100` seats
eligible, honest units passing with chance `1/10` and no blind rounds: the exact chance under the draw of Proposition
7.6 is above the target `0.015` for fewer than five authorizers and within it at five, where it is `0.0046` (to two
figures); and so is the uniform draw of seats (`Veil.Panels.panelEscape`, `68` honest and `32` adversarial seats). -/
theorem worked_pool_five :
    (∀ k < 5, (15 / 1000 : ℝ) < (unitDrawQ (1 / 10) k poolS12 : ℝ)) ∧
      (unitDrawQ (1 / 10) 5 poolS12 : ℝ) ≤ 15 / 1000 ∧
      (455 / 100000 : ℝ) ≤ (unitDrawQ (1 / 10) 5 poolS12 : ℝ) ∧ (unitDrawQ (1 / 10) 5 poolS12 : ℝ) < 465 / 100000 ∧
      (∀ k < 5, (15 / 1000 : ℝ) < Panels.panelEscape 0 (1 / 10) 68 32 k) ∧
      Panels.panelEscape 0 (1 / 10) 68 32 5 ≤ 15 / 1000 := by
  have hq : ∀ k < 5, (15 / 1000 : ℚ) < unitDrawQ (1 / 10) k poolS12 := by decide +kernel
  have h5 : unitDrawQ (1 / 10) 5 poolS12 ≤ 15 / 1000 := by decide +kernel
  have h6 : (455 / 100000 : ℚ) ≤ unitDrawQ (1 / 10) 5 poolS12 := by decide +kernel
  have h7 : unitDrawQ (1 / 10) 5 poolS12 < 465 / 100000 := by decide +kernel
  have h5' := (Rat.cast_le (K := ℝ)).mpr h5
  have h6' := (Rat.cast_le (K := ℝ)).mpr h6
  have h7' := (Rat.cast_lt (K := ℝ)).mpr h7
  push_cast at h5' h6' h7'
  refine ⟨fun k hk => ?_, by linarith, by linarith, by linarith, fun k hk => ?_, ?_⟩
  · have := (Rat.cast_lt (K := ℝ)).mpr (hq k hk)
    push_cast at this
    linarith
  · interval_cases k <;>
    simp only [Panels.panelEscape, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.choose_eq_descFactorial_div_factorial] <;> norm_num
  · simp only [Panels.panelEscape, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.choose_eq_descFactorial_div_factorial]
    norm_num

/-- **Section 12's pool needs six authorizers by the draws, seven by Proposition 7.6(b) (Section 7, after
Proposition 7.6).** With a requester's unit of five seats excluded (`N' = 95`, `32` seats the adversary's, units of at
most five seats), honest units passing an attempt with chance `1/10`, and blind rounds of chance `s = 1/100`, against
the target `0.015`: the bound `s + (1 − s)·Π_j [q_j + (1 − q_j)·t]` of Proposition 7.6(b) is above the target for
fewer than seven authorizers and within it at seven; the exact chance under the draw of Proposition 7.6 is above it
for fewer than six and within it at six; and so is the uniform draw of seats (`63` honest and `32` adversarial). -/
theorem pool_six_and_seven :
    ((∀ k < 7, (15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * Panels3.p716Bound 95 32 5 (1 / 10) k) ∧
      1 / 100 + (1 - 1 / 100) * Panels3.p716Bound 95 32 5 (1 / 10) 7 ≤ (15 / 1000 : ℝ)) ∧
    ((∀ k < 6, (15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * (unitDrawQ (1 / 10) k poolS12Req : ℝ)) ∧
      1 / 100 + (1 - 1 / 100) * (unitDrawQ (1 / 10) 6 poolS12Req : ℝ) ≤ (15 / 1000 : ℝ)) ∧
    ((∀ k < 6, (15 / 1000 : ℝ) < Panels.panelEscape (1 / 100) (1 / 10) 63 32 k) ∧
      Panels.panelEscape (1 / 100) (1 / 10) 63 32 6 ≤ 15 / 1000) := by
  have hq : ∀ k < 6, (15 / 1000 : ℚ) < 1 / 100 + (1 - 1 / 100) * unitDrawQ (1 / 10) k poolS12Req := by
    decide +kernel
  have h6 : (1 / 100 : ℚ) + (1 - 1 / 100) * unitDrawQ (1 / 10) 6 poolS12Req ≤ 15 / 1000 := by decide +kernel
  have h6' := (Rat.cast_le (K := ℝ)).mpr h6
  push_cast at h6'
  refine ⟨⟨fun k hk => ?_, ?_⟩, ⟨fun k hk => ?_, by linarith⟩, fun k hk => ?_, ?_⟩
  · interval_cases k <;>
    simp only [Panels3.p716Bound, Finset.prod_range_succ, Finset.prod_range_zero] <;> norm_num [min_def]
  · simp only [Panels3.p716Bound, Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num [min_def]
  · have := (Rat.cast_lt (K := ℝ)).mpr (hq k hk)
    push_cast at this
    linarith
  · interval_cases k <;>
    simp only [Panels.panelEscape, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.choose_eq_descFactorial_div_factorial] <;> norm_num
  · simp only [Panels.panelEscape, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.choose_eq_descFactorial_div_factorial]
    norm_num

/-! ## Panels that act on `k − r` of `k` (Section 7, after Proposition 7.7) -/

/-- **Markov's bound at the panel of `60` (Section 7, after Proposition 7.7).** In Section 12's pool, `k·f_A/(r + 1)`
with `k = 60`, `r = 28` (a panel that acts when `32` pass) and `f_A = 32/95 + (1 − 32/95)/100` lies in
`[0.705, 0.715)` (printed `0.71`). -/
theorem worked_thr_markov_sixty :
    (705 / 1000 : ℝ) ≤ (60 : ℝ) * ((32 : ℝ) / 95 + (1 - (32 : ℝ) / 95) * (1 / 100)) / (28 + 1) ∧
      (60 : ℝ) * ((32 : ℝ) / 95 + (1 - (32 : ℝ) / 95) * (1 / 100)) / (28 + 1) < 715 / 1000 := by
  norm_num

/-! ## A seat's own rate, party by party (Section 7, after Proposition 7.8) -/

/-- **A seat that refuses one party's requests passes the pooled test (Section 7, after Proposition 7.8).** If party
`1`'s plants are the share `σ ≤ f̄` of the plants a seat sees, a seat that refuses all of them and none of the others
refuses a plant with chance `σ`, within the rate `f̄` of Proposition 7.8(a), while it refuses party `1`'s plants with
chance `1 > f̄`. -/
theorem one_party_unseen (σ fbar : ℝ) (hσ : σ ≤ fbar) (hf : fbar < 1) :
    σ * 1 + (1 - σ) * 0 ≤ fbar ∧ fbar < 1 := by
  exact ⟨by linarith, hf⟩

/-- **The test run party by party keeps the seat's failure chance (Section 7, after Proposition 7.8).** Outcomes `ω`
have chances `P ω ≥ 0`; `fail p ω` says that the test on party `p`'s plants fails the seat. If each party's test fails
an honest seat with chance at most `ε p` (`Veil.Panels3.seat_fail_le` at the level `ε p`) and the levels sum to at most
`ε_S`, some party's test fails it with chance at most `ε_S`. -/
theorem per_party_tests {Ω : Type*} [Fintype Ω] (n : ℕ) (P : Ω → ℝ) (fail : Fin n → Ω → Bool) (ε : Fin n → ℝ)
    (εS : ℝ) (hP : ∀ ω, 0 ≤ P ω) (hfail : ∀ p, ∑ ω, (if fail p ω = true then P ω else 0) ≤ ε p)
    (hsum : ∑ p, ε p ≤ εS) :
    ∑ ω, (if ∃ p, fail p ω = true then P ω else 0) ≤ εS := by
  calc ∑ ω, (if ∃ p, fail p ω = true then P ω else 0)
      ≤ ∑ ω, ∑ p, (if fail p ω = true then P ω else 0) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        split_ifs with h
        · obtain ⟨p, hp⟩ := h
          calc P ω = (if fail p ω = true then P ω else 0) := by simp [hp]
            _ ≤ ∑ p', (if fail p' ω = true then P ω else 0) :=
                Finset.single_le_sum (f := fun p' => if fail p' ω = true then P ω else 0)
                  (fun p' _ => by split_ifs <;> simp [hP ω]) (Finset.mem_univ p)
        · exact Finset.sum_nonneg fun p' _ => by split_ifs <;> simp [hP ω]
    _ = ∑ p, ∑ ω, (if fail p ω = true then P ω else 0) := Finset.sum_comm
    _ ≤ ∑ p, ε p := Finset.sum_le_sum fun p _ => hfail p
    _ ≤ εS := hsum

/-! ## What can be certified (Section 7) -/

/-- **A bound at the truth is certified with chance at most the level (Section 7, "What can be certified").** If plants
are passed jointly with chance exactly `x₀ ∈ (0, 1)`, the exact test of `Veil.MeasuredIII.testPower`, which certifies
the rate below `x₀` when the binomial tail at the count is at most `δ ∈ [0, 1]`, certifies with chance at most `δ`,
whatever the number `n` of plants. -/
theorem certify_at_truth (n : ℕ) {x0 δ : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    MeasuredIII.testPower n x0 δ x0 ≤ δ := by
  obtain ⟨c, _, γ, _, _, hsize, _, hpow⟩ := Leftovers.np_test n hx0.le le_rfl hx0 hx1 hδ0 hδ1
  calc MeasuredIII.testPower n x0 δ x0 ≤ Leftovers.npPower n x0 δ x0 :=
        Leftovers.testPower_le_npPower n hx0.le le_rfl hx0 hx1 hδ0 hδ1
    _ = δ := by rw [hpow, hsize]

/-- **The worked case (Section 7, "What can be certified").** If plants are passed jointly with chance `1/100`, a bound
of `1/100` is certified at `δ_s = 1/6000` with chance at most `δ_s`, at every number of plants. -/
theorem worked_certify_at_truth (n : ℕ) :
    MeasuredIII.testPower n (1 / 100) (1 / 6000) (1 / 100) ≤ 1 / 6000 := by
  exact certify_at_truth n (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## Configurations re-drawn by batch (Section 7) -/

/-- **The least valid bound from rounds with no joint pass (Section 7, "Configurations re-drawn by batch").** If a
round shows a joint pass with chance at least `κ·x` when its chance of being blind is `x` (`κ > 0`, `κ·x ≤ 1`), then
`n ≥ 1` rounds with none have chance `(1 − κ·x)^n` at most `δ > 0` exactly when `x ≥ (1 − δ^(1/n))/κ`: the least
value of the blind-round chance that the record rejects at level `δ` is the zero-event bound divided by `κ`. -/
theorem zero_event_least (κ δ x : ℝ) (n : ℕ) (hn : n ≠ 0) (hκ : 0 < κ) (hδ : 0 < δ) (hx : 0 ≤ 1 - κ * x) :
    (1 - κ * x) ^ n ≤ δ ↔ (1 - δ ^ ((1 : ℝ) / n)) / κ ≤ x := by
  have hr : 0 ≤ δ ^ ((1 : ℝ) / n) := Real.rpow_nonneg hδ.le _
  have hpow : (δ ^ ((1 : ℝ) / n)) ^ n = δ := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hδ.le hn
  have e1 : (1 - κ * x) ^ n ≤ δ ↔ 1 - κ * x ≤ δ ^ ((1 : ℝ) / n) := by
    conv_lhs => rw [← hpow]
    exact pow_le_pow_iff_left₀ hx hr hn
  rw [e1, div_le_iff₀ hκ]
  constructor <;> intro h <;> linarith

/-- **The battery's sensitivity and the bounds it gives (Section 7, "Configurations re-drawn by batch").** A plant on a
panel of two drawn from `100` seats of which six are the adversary's meets no adversarial seat with chance
`C(94, 2)/C(100, 2) = 1457/1650`, `0.883`; ten such panels drawn apart all meet one with chance
`(1 − 1457/1650)^10 < 10⁻⁹`. After `100` rounds with no joint pass at `δ_s = 1/6000`, the least valid bound on `s̄` is
`(1 − δ_s^(1/100))/κ`: `0.0833` with ten panels drawn apart (`κ = 1 − (193/1650)^10`) and `0.0944` with one panel
shared by the round's ten plants (`κ = 1457/1650`), to four decimals. -/
theorem worked_battery :
    (Nat.choose 94 2 : ℝ) / Nat.choose 100 2 = 1457 / 1650 ∧ |(1457 / 1650 : ℝ) - 883 / 1000| ≤ 1 / 2000 ∧
      (1 - 1457 / 1650 : ℝ) ^ 10 < 1 / 10 ^ 9 ∧
      |(1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100)) / (1 - (1 - 1457 / 1650) ^ 10) - 833 / 10000| ≤ 1 / 20000 ∧
      |(1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100)) / (1457 / 1650) - 944 / 10000| ≤ 1 / 20000 := by
  have hlo : (916681543 / 1000000000 : ℝ) ≤ (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [Panels.le_rpow_iff _ _ 100 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hhi : (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100) ≤ 114585193 / 125000000 := by
    rw [Panels.rpow_le_iff _ _ 100 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hk : (0 : ℝ) < 1 - (1 - 1457 / 1650) ^ 10 := by norm_num
  refine ⟨?_, by norm_num [abs_le], by norm_num, ?_, ?_⟩
  · simp only [Nat.choose_eq_descFactorial_div_factorial]
    norm_num
  · rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hk]
      norm_num
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hk]
      norm_num
      linarith
  · rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]
      linarith

/-! ## Plants that hold their batch (Section 7, after Proposition 7.17) -/

/-- **Seats that pass a plant only with their own side (Section 7, after Proposition 7.17).** In Section 12's pool
(`32` of `95` seats the adversary's), an adversarial seat on a plant's panel of three, passing it only when the two
other seats are its side's, passes `C(31, 2)/C(94, 2) = 5/47` of the plants it sees, `0.106` (to three decimals),
about as often as honest seats pass, which is `1/10`. -/
theorem worked_own_side :
    (Nat.choose 31 2 : ℝ) / Nat.choose 94 2 = 5 / 47 ∧ |(5 / 47 : ℝ) - 106 / 1000| ≤ 1 / 2000 := by
  refine ⟨?_, by norm_num [abs_le]⟩
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  norm_num

/-- **Plant panels drawn from distinct units (Section 7, after Proposition 7.17).** With panels of four seats for
`126` plants a batch, a batch is halted by adversarial seats alone when some plant's panel holds only adversarial
seats. Drawn from nineteen units of five seats, six of them the adversary's, one seat a unit, a panel is the
adversary's with chance `C(6, 4)/C(19, 4)`, and a batch is halted with chance `0.39` (to two decimals), against `0.66`
for seats drawn uniformly from those `95` seats, `30` of them the adversary's. In Section 12's pool drawn by weight as in
Proposition 7.6 (the room's two seats as units of one, `unitDrawQ` with honest units passing nothing), the chance is
`0.53`, against `0.76` for seats drawn uniformly (`Veil.Panels3.p719_hold_worked`). -/
theorem worked_unit_halts :
    |1 - (1 - (Nat.choose 6 4 : ℝ) / Nat.choose 19 4) ^ 126 - 39 / 100| ≤ 1 / 200 ∧
      |1 - (1 - (Nat.choose 30 4 : ℝ) / Nat.choose 95 4) ^ 126 - 66 / 100| ≤ 1 / 200 ∧
      |1 - (1 - (unitDrawQ 0 4 poolS12Req : ℝ)) ^ 126 - 53 / 100| ≤ 1 / 200 := by
  have h1 : (1 - (1 - unitDrawQ 0 4 poolS12Req) ^ 126 : ℚ) ≤ 53 / 100 + 1 / 200 := by decide +kernel
  have h2 : (53 / 100 - 1 / 200 : ℚ) ≤ 1 - (1 - unitDrawQ 0 4 poolS12Req) ^ 126 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · simp only [Nat.choose_eq_descFactorial_div_factorial]
    norm_num [abs_le]
  · simp only [Nat.choose_eq_descFactorial_div_factorial]
    norm_num [abs_le]
  · rw [abs_le]
    constructor
    · have : ((53 / 100 - 1 / 200 : ℚ) : ℝ) ≤ ((1 - (1 - unitDrawQ 0 4 poolS12Req) ^ 126 : ℚ) : ℝ) :=
        Rat.cast_le.mpr h2
      push_cast at this
      linarith
    · have : ((1 - (1 - unitDrawQ 0 4 poolS12Req) ^ 126 : ℚ) : ℝ) ≤ ((53 / 100 + 1 / 200 : ℚ) : ℝ) :=
        Rat.cast_le.mpr h1
      push_cast at this
      linarith

/-- The law of a batch's plant and a further plant drawn with it (first and second coordinate, `true` for a pass)
when plants pass independently with chance `1/2`. -/
noncomputable def lawIndep (_ω : Bool × Bool) : ℝ := 1 / 4

/-- The law of a batch's plant and a further plant when a batch passes all its plants or none, each with chance
`1/2`. -/
noncomputable def lawJoint (ω : Bool × Bool) : ℝ := if ω.1 = ω.2 then 1 / 2 else 0

/-- **Dividing by `P + 1` needs an event a batch does not show (Section 7, proof of Proposition 7.17(c)).** With one
plant a batch, a record is the list over batches of whether the batch's plant passed. Plants that pass independently
with chance `1/2` (`lawIndep`) and batches that pass all their plants or none (`lawJoint`) give every record of every
number of batches the same chance; yet the chance `π^(1)` that a plant passes and a further plant drawn with it does
not is `1/4` under the first and `0` under the second. -/
theorem hold_needs_unseen_event :
    (∀ (B : ℕ) (r : Fin B → Bool), ∏ b, (∑ ω : Bool × Bool, if ω.1 = r b then lawIndep ω else 0) =
        ∏ b, (∑ ω : Bool × Bool, if ω.1 = r b then lawJoint ω else 0)) ∧
      (∑ ω : Bool × Bool, if ω.1 = true ∧ ω.2 = false then lawIndep ω else 0) = 1 / 4 ∧
      (∑ ω : Bool × Bool, if ω.1 = true ∧ ω.2 = false then lawJoint ω else 0) = 0 := by
  refine ⟨fun B r => Finset.prod_congr rfl fun b _ => ?_, ?_, ?_⟩
  · generalize r b = x
    cases x <;> simp [Fintype.sum_prod_type, lawIndep, lawJoint] <;> norm_num
  · simp [Fintype.sum_prod_type, lawIndep]
  · simp [Fintype.sum_prod_type, lawJoint]

/-! ## Wrongful findings (Section 7) -/

/-- **Any nonnegative charges summing to at most one serve (Section 7, "Wrongful findings").** If the `j`-th trial of
a party is charged `ε_W·γ_j`, with `γ_j ≥ 0` summable and `Σ_j γ_j ≤ 1`, and each trial's chance `p_j` of a wrongful
finding is within its charge, then the first `J` trials have wrongful chances summing to at most `ε_W`, however many
trials there are. (The panel each trial needs is `Veil.panel_size_iff` with the charge `ε_W·γ_j`.) -/
theorem any_charges_serve (εW : ℝ) (hε : 0 ≤ εW) (γ p : ℕ → ℝ) (hγ0 : ∀ j, 0 ≤ γ j) (hγs : Summable γ)
    (hγ1 : ∑' j, γ j ≤ 1) (hp : ∀ j, p j ≤ εW * γ j) (J : ℕ) :
    ∑ j ∈ Finset.range J, p j ≤ εW := by
  calc ∑ j ∈ Finset.range J, p j ≤ ∑ j ∈ Finset.range J, εW * γ j := Finset.sum_le_sum fun j _ => hp j
    _ = εW * ∑ j ∈ Finset.range J, γ j := by rw [Finset.mul_sum]
    _ ≤ εW * ∑' j, γ j :=
        mul_le_mul_of_nonneg_left (Summable.sum_le_tsum (Finset.range J) (fun j _ => hγ0 j) hγs) hε
    _ ≤ εW * 1 := mul_le_mul_of_nonneg_left hγ1 hε
    _ = εW := mul_one _

/-! ## Terms for checks (Section 7, after Proposition 7.16) -/

/-- The chance of one round's outcome `(leaked, plant passed)` when the configuration has leaked with chance `ℓ` and a
plant passes with chance `θ` whether or not it has: the leak is the adversary's knowledge, not the authorizers'. -/
noncomputable def leakLaw (ℓ θ : ℝ) (ω : Bool × Bool) : ℝ := (if ω.1 then ℓ else 1 - ℓ) * (if ω.2 then θ else 1 - θ)

/-- The law of the round's record when the adversary submits nothing (it waits): the record is whether the plant
passed. -/
noncomputable def leakRecord (ℓ θ : ℝ) (b : Bool) : ℝ := ∑ ω : Bool × Bool, if ω.2 = b then leakLaw ℓ θ ω else 0

/-- **No record of the checks bounds the leak chance (Section 7, after Proposition 7.16).** In a round in which the
configuration has leaked with chance `ℓ` and the adversary, timing its submissions as in Proposition 7.16(c), submits
nothing, the record (whether the round's plant passed) has the same law for every `ℓ`. So a rule that turns the
record's law into a bound valid for every `ℓ ∈ [0, 1]` gives at least `1` whatever `ℓ` is: `ℓ` is a premise, as `γ`
is. -/
theorem leak_not_in_records (θ : ℝ) (bound : (Bool → ℝ) → ℝ)
    (hvalid : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 → ℓ ≤ bound (leakRecord ℓ θ)) :
    (∀ ℓ ℓ' : ℝ, leakRecord ℓ θ = leakRecord ℓ' θ) ∧ ∀ ℓ : ℝ, 1 ≤ bound (leakRecord ℓ θ) := by
  have hsame : ∀ ℓ ℓ' : ℝ, leakRecord ℓ θ = leakRecord ℓ' θ := by
    intro ℓ ℓ'
    funext b
    cases b <;> simp [leakRecord, leakLaw, Fintype.sum_prod_type] <;> ring
  refine ⟨hsame, fun ℓ => ?_⟩
  rw [hsame ℓ 1]
  exact hvalid 1 zero_le_one le_rfl

/-- The chance of a severe harm in the two-round term of the example after Proposition 7.16: a configuration that has
not leaked leaks before each round with chance `ℓ = 1/100`; an attempt meeting a leaked configuration harms with chance
`γ·e` and one meeting a configuration that has not leaked with chance `γ·ῑ·e` (`γ = 1/1000`,
`ῑ = 836971/25000000`); round 1 has exposure `1`, and round 2 exposure `100` if the configuration leaked before round 1
(it signals) and `1` otherwise. -/
noncomputable def termHarm : ℝ :=
  let ℓ : ℝ := 1 / 100
  let γ : ℝ := 1 / 1000
  let ι : ℝ := 836971 / 25000000
  ℓ * (1 - (1 - γ) * (1 - 100 * γ)) + (1 - ℓ) * ℓ * (1 - (1 - γ * ι) * (1 - γ)) +
    (1 - ℓ) * (1 - ℓ) * (1 - (1 - γ * ι) * (1 - γ * ι))

/-- The expected per-round charge on the exposure granted in that term: `γ·(p_ℓ + (1 − p_ℓ)·ῑ)` on the exposure each
round actually grants, with `p_ℓ = 1 − (1 − ℓ)^2`. -/
noncomputable def termCharge : ℝ :=
  let ℓ : ℝ := 1 / 100
  let γ : ℝ := 1 / 1000
  let ι : ℝ := 836971 / 25000000
  let pℓ : ℝ := 1 - (1 - ℓ) ^ 2
  γ * (pℓ + (1 - pℓ) * ι) * (ℓ * (1 + 100) + (1 - ℓ) * (1 + 1))

/-- **Exposure set as the term proceeds (Section 7, after Proposition 7.16).** In the two-round term of `termHarm`, an
adversary whose leaked configuration signals in round 1, under a rule that grants more exposure in round 2 after the
signal, harms with chance `6.9` times the per-round charge on the exposure granted (to one decimal); the second form
of Proposition 7.16(b), the leak charged once on the term's largest total `Ē = 101`, covers it. -/
theorem worked_term_signal :
    (685 / 100 : ℝ) * termCharge ≤ termHarm ∧ termHarm < (695 / 100 : ℝ) * termCharge ∧
      termHarm ≤ (1 / 1000 : ℝ) * (836971 / 25000000) *
          ((1 / 100) * (1 + 100) + (1 - 1 / 100) * (1 + 1)) +
        (1 / 1000) * (1 - 836971 / 25000000) * (1 - (1 - 1 / 100) ^ 2) * 101 := by
  unfold termHarm termCharge
  norm_num

end Veil.Interception
