/-
veil: what a falling floor allows, and what a falling charge sustains (Proposition 8.1(c)). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Sustain_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Proposition 8.1 takes certified hazards `h t ≥ φ t·W t`: the floor `φ` bounds the charge from below.
`Veil.geometric_work_sustained` sums the floors of the work `L(1 − ρ)/φ₀`, "certified at exactly its floor". A lower
bound on a charge cannot show that the charge fits an allowance. This module states the two halves apart. What the floor
rules out: constant work above `L(1 − ρ)/φ₀`, with a negative control in which work at that level overspends the
allowance because its charge is above its floor. What an upper bound on the charge allows: the charge the ledger debits
for a round is `γ·ῑ·Top_m(e) + Σ_p u_p·e_p`, which under the common cap (equal exposures) is a rate `κ = γ·ῑ·m/n + ū`
per unit of work; if `κ` falls geometrically and the other charges to the allowance have a bounded sum, constant work is
sustained forever. The charge equals the floor only when `ῑ = s` and the parties' own hazards vanish, which no finite
number of authorizers reaches. `topSum` is that of `Veil.TopSum`.
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil.Sustain

open Veil

/-! ## What the floor rules out -/

/-- (helper) The geometric sum without division: `(1 − ρ)·Σ_{t<T} ρ^t = 1 − ρ^T`. -/
theorem geom (ρ : ℝ) (T : ℕ) : (1 - ρ) * ∑ t ∈ Finset.range T, ρ ^ t = 1 - ρ ^ T := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- (helper) The total of a geometric charge: `Σ_{t<T} a·ρ^t·W = a·W·Σ_{t<T} ρ^t`. -/
theorem blind_factor (a ρ W : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, a * ρ ^ t * W = a * W * ∑ t ∈ Finset.range T, ρ ^ t := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- (helper) For `0 ≤ ρ < 1` and `a > 0` some power of `ρ` is below `a`. -/
theorem pow_lt (ρ a : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : 0 < a) : ∃ T : ℕ, ρ ^ T < a :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).eventually (gt_mem_nhds ha)).exists

/-- (helper) Sufficiency: for `0 ≤ ρ < 1` and `0 ≤ M`, if `x ≤ M·(1 − ρ)` then `x·Σ_{t<T} ρ^t ≤ M` for every `T`
(`x` of either sign). -/
theorem blind_within (x ρ M : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hM : 0 ≤ M) (hx : x ≤ M * (1 - ρ)) (T : ℕ) :
    x * ∑ t ∈ Finset.range T, ρ ^ t ≤ M := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hg := geom ρ T
  have hpow0 : 0 ≤ ρ ^ T := pow_nonneg hρ0 T
  have hS0 : 0 ≤ ∑ t ∈ Finset.range T, ρ ^ t := Finset.sum_nonneg fun t _ => pow_nonneg hρ0 t
  rcases le_or_gt 0 x with h0 | h0
  · have hmul : (1 - ρ) * (x * ∑ t ∈ Finset.range T, ρ ^ t) ≤ (1 - ρ) * M := by
      calc (1 - ρ) * (x * ∑ t ∈ Finset.range T, ρ ^ t) = x * (1 - ρ ^ T) := by rw [← hg]; ring
        _ ≤ x := by nlinarith [mul_nonneg h0 hpow0]
        _ ≤ (1 - ρ) * M := by linarith
    exact le_of_mul_le_mul_left hmul h1ρ
  · nlinarith [mul_nonneg (neg_nonneg.mpr h0.le) hS0]

/-- (helper) Necessity: for `0 ≤ ρ < 1`, if every partial sum of `a·ρ^t·W` is within `L`, then
`a·W ≤ L·(1 − ρ)`: the partial sums tend to `a·W/(1 − ρ)`. -/
theorem limit (a ρ L W : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ T : ℕ, ∑ t ∈ Finset.range T, a * ρ ^ t * W ≤ L) : a * W ≤ L * (1 - ρ) := by
  by_contra hcon
  rw [not_le] at hcon
  have h1ρ : 0 < 1 - ρ := by linarith
  have hL : 0 ≤ L := by simpa using h 0
  have hLρ : 0 ≤ L * (1 - ρ) := mul_nonneg hL h1ρ.le
  have haW : 0 < a * W := by linarith
  obtain ⟨T, hT⟩ := pow_lt ρ ((a * W - L * (1 - ρ)) / (a * W)) hρ0 hρ1 (div_pos (by linarith) haW)
  have hsum := h T
  rw [blind_factor] at hsum
  have h2 : a * W * (1 - ρ ^ T) ≤ L * (1 - ρ) := by
    calc a * W * (1 - ρ ^ T) = (1 - ρ) * (a * W * ∑ t ∈ Finset.range T, ρ ^ t) := by
          rw [← geom ρ T]; ring
      _ ≤ (1 - ρ) * L := mul_le_mul_of_nonneg_left hsum h1ρ.le
      _ = L * (1 - ρ) := by ring
  rw [lt_div_iff₀ haW] at hT
  nlinarith

/-- **Proposition 8.1(c), the arithmetic at the floor.** Let the floor fall geometrically, `φ t = φ₀·ρ^t` with `φ₀ > 0`
and `0 ≤ ρ < 1`, and let `L ≥ 0`. The floors of constant work `W` stay within `L` over every horizon exactly when
`W ≤ L(1 − ρ)/φ₀`. -/
theorem floor_total_le_iff (φ₀ ρ L W : ℝ) (hφ₀ : 0 < φ₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hL : 0 ≤ L) :
    (∀ T : ℕ, ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * W ≤ L) ↔ W ≤ L * (1 - ρ) / φ₀ := by
  constructor
  · intro h
    rw [le_div_iff₀ hφ₀]
    have h1 := limit φ₀ ρ L W hρ0 hρ1 h
    linarith
  · intro hW T
    rw [le_div_iff₀ hφ₀] at hW
    rw [blind_factor]
    exact blind_within (φ₀ * W) ρ L hρ0 hρ1 hL (by linarith) T

/-- **Proposition 8.1(c) with (a): no policy sustains more.** If every round's certified hazard is at least the floor
`φ₀·ρ^t` times its work, the certified hazards stay within `L` over every horizon, and every round's work is at least
`W`, then `W ≤ L(1 − ρ)/φ₀`. -/
theorem geometric_work_cap (φ₀ ρ L W : ℝ) (w h : ℕ → ℝ) (hφ₀ : 0 < φ₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hh : ∀ t, φ₀ * ρ ^ t * w t ≤ h t) (hL : ∀ T : ℕ, ∑ t ∈ Finset.range T, h t ≤ L)
    (hW : ∀ t, W ≤ w t) :
    W ≤ L * (1 - ρ) / φ₀ := by
  clear hρ0
  rw [le_div_iff₀ hφ₀]
  have hL0 : 0 ≤ L := by simpa using hL 0
  rcases le_or_gt 0 ρ with hρ | hρ
  · have hsum : ∀ T : ℕ, ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * W ≤ L := fun T =>
      le_trans (Finset.sum_le_sum fun t _ =>
        le_trans (mul_le_mul_of_nonneg_left (hW t) (mul_nonneg hφ₀.le (pow_nonneg hρ t))) (hh t)) (hL T)
    have h1 := limit φ₀ ρ L W hρ hρ1 hsum
    linarith
  · have h1 := hL 1
    have h0 := hh 0
    have hw0 := hW 0
    rw [Finset.sum_range_one] at h1
    rw [pow_zero, mul_one] at h0
    nlinarith [mul_le_mul_of_nonneg_left hw0 hφ₀.le, mul_nonneg hL0 (neg_nonneg.mpr hρ.le)]

/-- **Negative control: a floor under the charge does not certify the work.** With `L = 1/10`, `φ₀ = 1/20` and
`ρ = 1/2`, the work `L(1 − ρ)/φ₀` is `1`. The charges `h t = 2·φ t·1` meet the premise `h t ≥ φ t·W`, the floors of that
work stay within `L` over every horizon, and the charges of the first two rounds already exceed `L`. -/
theorem floor_not_sufficient :
    (1 / 10 : ℝ) * (1 - 1 / 2) / (1 / 20) = 1 ∧
      (∀ t : ℕ, (1 / 20 : ℝ) * (1 / 2) ^ t * 1 ≤ 2 * (1 / 20 * (1 / 2) ^ t * 1)) ∧
      (∀ T : ℕ, ∑ t ∈ Finset.range T, (1 / 20 : ℝ) * (1 / 2) ^ t * 1 ≤ 1 / 10) ∧
      (1 / 10 : ℝ) < ∑ t ∈ Finset.range 2, 2 * (1 / 20 * (1 / 2) ^ t * 1) := by
  refine ⟨by norm_num, fun t => ?_, fun T => ?_, by norm_num [Finset.sum_range_succ]⟩
  · have h0 : (0 : ℝ) ≤ 1 / 20 * (1 / 2) ^ t * 1 := by positivity
    linarith
  · rw [blind_factor]
    exact blind_within (1 / 20 * 1) (1 / 2) (1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) T

/-! ## What an upper bound on the charge allows -/

/-- **Proposition 8.1(c), repaired: sufficiency.** Let the charge `h t` that the ledger debits for a round's work be at
most `κ₀·ρ^t·W`, with `κ₀ > 0` and `0 ≤ ρ < 1`: an upper bound on the certified hazard per unit of work that falls
geometrically. Let the other charges `c t` to the same allowance have partial sums at most `C ≤ L`. If
`W ≤ (L − C)(1 − ρ)/κ₀`, the charges stay within `L` over every horizon. -/
theorem upper_charge_sustained (κ₀ ρ L C W : ℝ) (h c : ℕ → ℝ) (hκ₀ : 0 < κ₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : C ≤ L) (hW : W ≤ (L - C) * (1 - ρ) / κ₀) (hh : ∀ t, h t ≤ κ₀ * ρ ^ t * W)
    (hc : ∀ T : ℕ, ∑ t ∈ Finset.range T, c t ≤ C) (T : ℕ) :
    ∑ t ∈ Finset.range T, (h t + c t) ≤ L := by
  clear hρ1
  have hC0 : 0 ≤ L - C := by linarith
  have hsumc := hc T
  rw [Finset.sum_add_distrib]
  have hsumh : ∑ t ∈ Finset.range T, h t ≤ L - C := by
    rcases lt_or_ge ρ 1 with hρ1 | hρ1
    · calc ∑ t ∈ Finset.range T, h t ≤ ∑ t ∈ Finset.range T, κ₀ * ρ ^ t * W :=
            Finset.sum_le_sum fun t _ => hh t
        _ = κ₀ * W * ∑ t ∈ Finset.range T, ρ ^ t := blind_factor κ₀ ρ W T
        _ ≤ L - C := blind_within (κ₀ * W) ρ (L - C) hρ0 hρ1 hC0 (by
            rw [le_div_iff₀ hκ₀] at hW; linarith) T
    · have hWk : W * κ₀ ≤ 0 := by
        rw [le_div_iff₀ hκ₀] at hW
        nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hρ1)]
      have hW0 : W ≤ 0 := by
        by_contra hpos
        rw [not_le] at hpos
        nlinarith [mul_pos hpos hκ₀]
      have hneg : ∑ t ∈ Finset.range T, h t ≤ 0 := Finset.sum_nonpos fun t _ => by
        have h1 := hh t
        have h2 : 0 ≤ κ₀ * ρ ^ t := mul_nonneg hκ₀.le (pow_nonneg hρ0 t)
        nlinarith [mul_nonneg h2 (neg_nonneg.mpr hW0)]
      linarith
  linarith

/-- **The charge of the common cap (Section 8; Section 10's round).** With `m ≤ n` parties counted and every one of the
`n` parties served `θ`, the certified hazard `γ·ῑ·Top_m(e) + Σ_p u_p·e_p` is the rate `κ = γ·ῑ·m/n + (Σ_p u_p)/n` times
the round's work `W = Σ_p e_p = n·θ`. -/
theorem common_cap_charge {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (γ iota θ : ℝ) (u : ι → ℝ) :
    γ * iota * topSum m (fun _ : ι => θ) + ∑ p, u p * θ =
      (γ * iota * ((m : ℝ) / Fintype.card ι) + (∑ p, u p) / Fintype.card ι) * ∑ _p : ι, θ := by
  rw [topSum_const m θ hm, ← Finset.sum_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have hm0 : m = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp [hm0]
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    field_simp

/-- **When the charge is the floor.** With potency `γ > 0`, the adversary's share `r = m/n > 0`, a certified escape
chance `ῑ ≥ s` and a mean own hazard `ū ≥ 0`, the rate `κ = γ·ῑ·r + ū` is at least the floor `φ = γ·s·r`, and equals it
exactly when `ῑ = s` and `ū = 0`. -/
theorem charge_ge_floor (γ s iota ubar r : ℝ) (hγ : 0 < γ) (hr : 0 < r) (hs : s ≤ iota) (hu : 0 ≤ ubar) :
    γ * s * r ≤ γ * iota * r + ubar ∧ (γ * iota * r + ubar = γ * s * r ↔ iota = s ∧ ubar = 0) := by
  have hγr : 0 < γ * r := mul_pos hγ hr
  have hd : 0 ≤ γ * r * (iota - s) := mul_nonneg hγr.le (sub_nonneg.mpr hs)
  refine ⟨by nlinarith, fun h => ?_, fun h => by rw [h.1, h.2, add_zero]⟩
  have h1 : γ * r * (iota - s) = 0 := by linarith
  have h2 : ubar = 0 := by linarith
  have h3 := (mul_eq_zero.mp h1).resolve_left hγr.ne'
  exact ⟨by linarith, h2⟩

/-- **No finite number of authorizers reaches the floor (Proposition 7.1's form of `ῑ`).** For `s < 1` and
`ρ_A > 0`, the escape chance `s + (1 − s)·ρ_A^k` of `k` authorizers is above `s` for every `k`. -/
theorem finite_checks_above_floor (s ρA : ℝ) (k : ℕ) (hs : s < 1) (hρ : 0 < ρA) :
    s < s + (1 - s) * ρA ^ k := by
  have h0 : 0 < (1 - s) * ρA ^ k := mul_pos (by linarith) (pow_pos hρ k)
  linarith

/-! ## The worked example -/

/-- The charge per unit of work of the common cap in the round of Section 10 at two authorizers:
`κ = γ·ῑ·m/n + U/n` with `γ = 1/1000`, `ῑ = 1/100 + (99/100)·(77/500)²`, `m/n = 6/100` and
`U/n = (90·10⁻⁷ + 10·10⁻⁵)/100`. -/
noncomputable def kappa2 : ℝ :=
  1 / 1000 * (1 / 100 + 99 / 100 * (77 / 500) ^ 2) * (6 / 100) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) / 100

/-- **The worked example of Section 8, with the charge beside the floor.** With the floor `φ = 3/5000000` and the
allowance `9/1000`: the floor allows at most `150` a round forever when it falls by the factor `0.99` a round, and `15`
at `0.999`. The charge of the common cap at two authorizers is `κ = 3873413/1250000000000`, `5.16` times the floor; full
service of `100` a round at that charge lasts `29.04` rounds; a charge falling from `κ` by the factor `0.99` a round
sustains `29.04` a round forever, and by `0.999`, `2.904`. The work `150` a round, charged at `κ·0.99^t`, is within the
allowance after `21` rounds and has overspent it after `22`. -/
theorem worked_charge :
    (9 / 1000 : ℝ) * (1 - 99 / 100) / (3 / 5000000) = 150 ∧
      (9 / 1000 : ℝ) * (1 - 999 / 1000) / (3 / 5000000) = 15 ∧
      kappa2 = 3873413 / 1250000000000 ∧
      |kappa2 / (3 / 5000000) - 516 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) / (100 * kappa2) - 2904 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) * (1 - 99 / 100) / kappa2 - 2904 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) * (1 - 999 / 1000) / kappa2 - 2904 / 1000| ≤ 1 / 2000 ∧
      ∑ t ∈ Finset.range 21, 150 * kappa2 * (99 / 100 : ℝ) ^ t ≤ 9 / 1000 ∧
      (9 / 1000 : ℝ) < ∑ t ∈ Finset.range 22, 150 * kappa2 * (99 / 100 : ℝ) ^ t := by
  have hk : kappa2 = 3873413 / 1250000000000 := by
    unfold kappa2
    norm_num
  refine ⟨by norm_num, by norm_num, hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk, abs_le]
    constructor <;> norm_num
  · rw [hk, abs_le]
    constructor <;> norm_num
  · rw [hk, abs_le]
    constructor <;> norm_num
  · rw [hk, abs_le]
    constructor <;> norm_num
  · rw [hk]
    norm_num [Finset.sum_range_succ]
  · rw [hk]
    norm_num [Finset.sum_range_succ]

end Veil.Sustain
