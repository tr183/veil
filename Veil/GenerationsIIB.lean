import Veil.GenerationsII
import Veil.Mixtures
import Veil.Review12

/-!
veil: release 47, the worked numbers of Section 8 ("Generations") that need powers of large degree. PROOFS,
9 December 2026. Helper lemmas carry docstrings beginning `(helper)`. The second part of `Veil.GenerationsII`.
Efficiency (Section 8, "Potency that grows with efficiency"), with a round of a day and a year of `365.25` days, the
year of `examples/efficiency.py`: lasting full service needs the harm floor to fall `11.51`-fold a year, and with
potency per unit of compute growing `2.83` times a year (halving every `8` months) the other factors must fall `32.6`
times a year, `16.8` or `736.6` times at `22` and `2` months (`worked_efficiency_year`); the charge at two authorizers
falling by `0.99` a round sustains `20.85` and `26.07` a round at `8` and `22` months and nothing at `2`, where
`ζρ = 1.0013` (`worked_efficiency_charge`); a year reserved at its first day's potency meets `1.76` times the charge
reserved, and the `365`th day's potency is `2.82` times the first's (`worked_reservation_year`). With a year of `365`
days the floor's factor is `11.49`, not `11.51` (`year_of_365_days`). The trend at constant use (Section 8, "What
published evaluations show"): the harm floor times the work must fall `11.5` times a year with either year, and full
service lasts `35` rounds at `s = 0` (`worked_trend_constant_use`). The scale the ledger fits (Section 8, Table 8.1):
its cells, Appendix D's charge as a multiple of them, and the figures around it (`worked_scale_table`,
`worked_scale_text`, `worked_scale_draws`). A certificate on a lineage (Section 8): after lineages are cleared, the
adversary still controls at least `(m/n)·W + (1 − m/n)·q·W_U`, with `q = min(m_L, |U|)/|U|` (`cleared_share_ge`).
-/

open scoped BigOperators

namespace Veil.GenerationsIIB

open Veil

/-! ## Potency that grows with efficiency (Section 8) -/

/-- The daily factor by which the capability that one unit of compute buys grows when the compute for a fixed
capability halves every `D` months, a month being `365.25/12 = 1461/48` days: `ρ = 2^(1/(D·1461/48))`. -/
noncomputable def rhoDay (D : ℝ) : ℝ := (2 : ℝ) ^ (1 / (D * (1461 / 48)))

/-- (helper) Bracketing a root: for `x ≥ 0`, `q ≥ 1` and `hi ≥ 0`, if `lo^q ≤ x ≤ hi^q` then
`lo ≤ x^(1/q) ≤ hi`. -/
theorem root_bracket (x lo hi : ℝ) (q : ℕ) (hq : 0 < q) (hx : 0 ≤ x) (hhi : 0 ≤ hi)
    (h1 : lo ^ q ≤ x) (h2 : x ≤ hi ^ q) : lo ≤ x ^ ((1 : ℝ) / q) ∧ x ^ ((1 : ℝ) / q) ≤ hi := by
  have hr : (x ^ ((1 : ℝ) / q)) ^ q = x := by
    rw [one_div]; exact Real.rpow_inv_natCast_pow hx hq.ne'
  have hr0 : 0 ≤ x ^ ((1 : ℝ) / q) := Real.rpow_nonneg hx _
  constructor
  · exact le_of_pow_le_pow_left₀ hq.ne' hr0 (by rw [hr]; exact h1)
  · exact le_of_pow_le_pow_left₀ hq.ne' hhi (by rw [hr]; exact h2)

/-- (helper) A power of two with a rational exponent as a root: `2^(p/q) = (2^p)^(1/q)`. -/
theorem two_rpow_div (p q : ℕ) : (2 : ℝ) ^ ((p : ℝ) / q) = ((2 : ℝ) ^ p) ^ ((1 : ℝ) / q) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- (helper) The year factor of the floor's fall at `149/150` a day over `365.25` days, `(150/149)^(1461/4)`, lies
in `[11.5092, 11.5094]`. -/
theorem year_factor_bounds :
    (115092 / 10000 : ℝ) ≤ (150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) ∧ (150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) ≤ 115094 / 10000 := by
  have e : (150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) = ((150 / 149 : ℝ) ^ (1461 : ℕ)) ^ ((1 : ℝ) / (4 : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e]
  exact root_bracket _ _ _ 4 (by norm_num) (by positivity) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)

/-- (helper) `ρ^(365.25)` for a halving every `D > 0` months is `2^(12/D)`: the year's growth of potency per unit of
compute. -/
theorem rhoDay_year (D : ℝ) (hD : 0 < D) : rhoDay D ^ ((1461 : ℝ) / 4) = (2 : ℝ) ^ (12 / D) := by
  unfold rhoDay
  rw [← Real.rpow_mul (by norm_num)]
  congr 1
  rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (mul_pos hD (by norm_num)).ne' hD.ne']
  ring

/-- **Efficiency, the yearly factors (Section 8, "Potency that grows with efficiency").** With a round of a day and a
year of `365.25` days: a floor falling by `149/150` a day falls `11.51`-fold a year; halving the compute for a fixed
capability every `8` months grows potency per unit of compute `2.83` times a year, so the other factors must fall
`32.6` times a year, and at `22` and `2` months, `16.8` and `736.6` times (each to the digits shown). -/
theorem worked_efficiency_year :
    |(150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) - 1151 / 100| ≤ 1 / 200 ∧
      |rhoDay 8 ^ ((1461 : ℝ) / 4) - 283 / 100| ≤ 1 / 200 ∧
      |(150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) * rhoDay 8 ^ ((1461 : ℝ) / 4) - 326 / 10| ≤ 1 / 20 ∧
      |(150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) * rhoDay 22 ^ ((1461 : ℝ) / 4) - 168 / 10| ≤ 1 / 20 ∧
      |(150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) * rhoDay 2 ^ ((1461 : ℝ) / 4) - 7366 / 10| ≤ 1 / 20 := by
  obtain ⟨y1, y2⟩ := year_factor_bounds
  have h8 : rhoDay 8 ^ ((1461 : ℝ) / 4) = ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / (2 : ℕ)) := by
    rw [rhoDay_year 8 (by norm_num), ← two_rpow_div]; norm_num
  have h22 : rhoDay 22 ^ ((1461 : ℝ) / 4) = ((2 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / (11 : ℕ)) := by
    rw [rhoDay_year 22 (by norm_num), ← two_rpow_div]; norm_num
  have h2 : rhoDay 2 ^ ((1461 : ℝ) / 4) = 64 := by
    rw [rhoDay_year 2 (by norm_num), show (12 : ℝ) / 2 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  obtain ⟨s1, s2⟩ := root_bracket ((2 : ℝ) ^ (3 : ℕ)) (282842 / 100000) (282843 / 100000) 2 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t1, t2⟩ := root_bracket ((2 : ℝ) ^ (6 : ℕ)) (145947 / 100000) (145949 / 100000) 11 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h8, h22, h2]
  generalize (150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) = Y at y1 y2 ⊢
  generalize ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / (2 : ℕ)) = s at s1 s2 ⊢
  generalize ((2 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / (11 : ℕ)) = u at t1 t2 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- (helper) The daily factors `ρ` at halving times of `8`, `22` and `2` months, bracketed: `ρ_8 = 4^(1/487)`,
`ρ_22 = 256^(1/5357)` and `ρ_2 = 256^(1/487)`, each to `10⁻⁷`. -/
theorem rhoDay_bounds :
    ((10028506 / 10 ^ 7 : ℝ) ≤ rhoDay 8 ∧ rhoDay 8 ≤ 10028507 / 10 ^ 7) ∧
      ((10010356 / 10 ^ 7 : ℝ) ≤ rhoDay 22 ∧ rhoDay 22 ≤ 10010357 / 10 ^ 7) ∧
      ((10114514 / 10 ^ 7 : ℝ) ≤ rhoDay 2 ∧ rhoDay 2 ≤ 10114515 / 10 ^ 7) := by
  have e8 : rhoDay 8 = ((2 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / (487 : ℕ)) := by
    unfold rhoDay; rw [← two_rpow_div]; norm_num
  have e22 : rhoDay 22 = ((2 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / (5357 : ℕ)) := by
    unfold rhoDay; rw [← two_rpow_div]; norm_num
  have e2 : rhoDay 2 = ((2 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / (487 : ℕ)) := by
    unfold rhoDay; rw [← two_rpow_div]; norm_num
  rw [e8, e22, e2]
  refine ⟨root_bracket _ _ _ 487 (by norm_num) (by norm_num) (by norm_num)
      (by set_option exponentiation.threshold 6000 in norm_num)
      (by set_option exponentiation.threshold 6000 in norm_num),
    root_bracket _ _ _ 5357 (by norm_num) (by norm_num) (by norm_num)
      (by set_option exponentiation.threshold 6000 in norm_num)
      (by set_option exponentiation.threshold 6000 in norm_num),
    root_bracket _ _ _ 487 (by norm_num) (by norm_num) (by norm_num)
      (by set_option exponentiation.threshold 6000 in norm_num)
      (by set_option exponentiation.threshold 6000 in norm_num)⟩

/-- **Efficiency, the charge (Section 8, "Potency that grows with efficiency").** With every term of the charge at two
authorizers, `κ = 3873413/1250000000000`, growing with potency and the rest falling by `0.99` a round, the level
`L·(1 − 0.99·ρ)/κ` that Proposition 8.1(c) sustains, with `ζρ` for `ζ`, is `20.85` at the central estimate (halving
every `8` months) and `26.07` at the slow end (`22` months); at the fast end (`2` months) `ζρ = 1.0013 > 1` (each to the
digits shown), and no positive level lasts. -/
theorem worked_efficiency_charge :
    |(9 / 1000 : ℝ) * (1 - 99 / 100 * rhoDay 8) / Sustain.kappa2 - 2085 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) * (1 - 99 / 100 * rhoDay 22) / Sustain.kappa2 - 2607 / 100| ≤ 1 / 200 ∧
      1 < 99 / 100 * rhoDay 2 ∧ |99 / 100 * rhoDay 2 - 10013 / 10000| ≤ 1 / 20000 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := rhoDay_bounds
  rw [Sustain.worked_charge.2.2.1]
  generalize rhoDay 8 = r8 at a1 a2 ⊢
  generalize rhoDay 22 = r22 at b1 b2 ⊢
  generalize rhoDay 2 = r2 at c1 c2 ⊢
  refine ⟨?_, ?_, by linarith, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- **A year reserved at its first day's potency (Section 8, "Potency that grows with efficiency", Proposition
8.8(c)).** With potency per unit of compute growing by `ρ_8` a day (halving every `8` months), a decision of `365` days
reserved at its first day's potency meets `Σ_{k<365} ρ^k`, `1.76` times the `365` days of charge reserved, and the
potency of the `365`th day is `ρ^364`, `2.82` times the first day's (each to the digits shown). -/
theorem worked_reservation_year :
    |(∑ k ∈ Finset.range 365, rhoDay 8 ^ k) / 365 - 176 / 100| ≤ 1 / 200 ∧ |rhoDay 8 ^ 364 - 282 / 100| ≤ 1 / 200 := by
  obtain ⟨⟨a1, a2⟩, -, -⟩ := rhoDay_bounds
  have hr0 : 0 ≤ rhoDay 8 := le_trans (by norm_num) a1
  have hs1 : ∑ k ∈ Finset.range 365, (10028506 / 10 ^ 7 : ℝ) ^ k ≤ ∑ k ∈ Finset.range 365, rhoDay 8 ^ k :=
    Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by norm_num) a1 k
  have hs2 : ∑ k ∈ Finset.range 365, rhoDay 8 ^ k ≤ ∑ k ∈ Finset.range 365, (10028507 / 10 ^ 7 : ℝ) ^ k :=
    Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hr0 a2 k
  rw [geom_sum_eq (show (10028506 / 10 ^ 7 : ℝ) ≠ 1 by norm_num) 365] at hs1
  rw [geom_sum_eq (show (10028507 / 10 ^ 7 : ℝ) ≠ 1 by norm_num) 365] at hs2
  have hp1 : (10028506 / 10 ^ 7 : ℝ) ^ 364 ≤ rhoDay 8 ^ 364 := pow_le_pow_left₀ (by norm_num) a1 364
  have hp2 : rhoDay 8 ^ 364 ≤ (10028507 / 10 ^ 7 : ℝ) ^ 364 := pow_le_pow_left₀ hr0 a2 364
  generalize ∑ k ∈ Finset.range 365, rhoDay 8 ^ k = S at hs1 hs2 ⊢
  generalize rhoDay 8 ^ 364 = P at hp1 hp2 ⊢
  have l1 : (1755 / 1000 : ℝ) * 365 ≤ ((10028506 / 10 ^ 7 : ℝ) ^ 365 - 1) / (10028506 / 10 ^ 7 - 1) := by
    set_option exponentiation.threshold 2000 in norm_num
  have l2 : ((10028507 / 10 ^ 7 : ℝ) ^ 365 - 1) / (10028507 / 10 ^ 7 - 1) ≤ (1765 / 1000 : ℝ) * 365 := by
    set_option exponentiation.threshold 2000 in norm_num
  have l3 : (2815 / 1000 : ℝ) ≤ (10028506 / 10 ^ 7 : ℝ) ^ 364 := by
    set_option exponentiation.threshold 2000 in norm_num
  have l4 : (10028507 / 10 ^ 7 : ℝ) ^ 364 ≤ 2825 / 1000 := by
    set_option exponentiation.threshold 2000 in norm_num
  have hS1 : (1755 / 1000 : ℝ) * 365 ≤ S := le_trans l1 hs1
  have hS2 : S ≤ (1765 / 1000 : ℝ) * 365 := le_trans hs2 l2
  have hP1 : (2815 / 1000 : ℝ) ≤ P := le_trans l3 hp1
  have hP2 : P ≤ (2825 / 1000 : ℝ) := le_trans hp2 l4
  refine ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith only [hS1, hS2, hP1, hP2]

/-- **With a year of `365` days the floor's yearly factor is `11.49`, not `11.51` (Section 8, "Potency that grows
with efficiency", and Table 8.1's year).** `(150/149)^365` lies within `0.005` of `11.49`, more than `0.015` below
`11.51`, while `(150/149)^365.25` lies within `0.005` of `11.51`. -/
theorem year_of_365_days :
    |(150 / 149 : ℝ) ^ 365 - 1149 / 100| ≤ 1 / 200 ∧ (150 / 149 : ℝ) ^ 365 < 11495 / 1000 ∧
      (11505 / 1000 : ℝ) ≤ (150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) := by
  refine ⟨?_, by set_option exponentiation.threshold 2000 in norm_num, year_factor_bounds.1.trans' (by norm_num)⟩
  rw [abs_le]
  constructor <;> set_option exponentiation.threshold 2000 in norm_num

/-! ## The trend at constant use (Section 8, "What published evaluations show") -/

/-- The charge per unit of work of Section 10's round at two authorizers with the blind-round chance `s = 0`: the
escape chance is `ῑ = ρ_A² = (77/500)²`, so `κ₀ = γ·ρ_A²·m/n + U/n` with `γ = 1/1000`, `m/n = 6/100` and
`U/n = (90·10⁻⁷ + 10·10⁻⁵)/100`. -/
noncomputable def kappaZero : ℝ :=
  1 / 1000 * (77 / 500) ^ 2 * (6 / 100) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) / 100

/-- **The trend at constant use (Section 8, "What published evaluations show").** Lifting the cap of full service for
good needs the harm floor times the work to fall by `150/149` a day, which is `11.5` times a year (to the digits shown)
with a year of `365` days or of `365.25`; and with the blind-round chance `s = 0` from the first round, the charge
`κ₀ = 7853/3125000000` lets full service, `100` a round, last `35` rounds and not `36`. -/
theorem worked_trend_constant_use :
    (1145 / 100 : ℝ) ≤ (150 / 149 : ℝ) ^ 365 ∧ (150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) ≤ 1155 / 100 ∧
      kappaZero = 7853 / 3125000000 ∧
      35 * (100 * kappaZero) ≤ (9 / 1000 : ℝ) ∧ (9 / 1000 : ℝ) < 36 * (100 * kappaZero) := by
  have hk : kappaZero = 7853 / 3125000000 := by unfold kappaZero; norm_num
  refine ⟨by set_option exponentiation.threshold 2000 in norm_num, year_factor_bounds.2.trans (by norm_num), hk,
    by rw [hk]; norm_num, by rw [hk]; norm_num⟩

/-! ## The scale the ledger fits (Section 8, Table 8.1) -/

/-- **Table 8.1 (Section 8, "The scale the ledger fits").** With `L₀ = 9/1000`, a year of `365` rounds and Appendix
D's lowest charge per call `c + u_p = 3357884·10⁻¹⁵`: the most a constant charge per action can be, `L₀` over the
actions, for `10`, `1,000`, `24,831`, `10⁶` and `10⁹` actions a day over one year is `2.47·10⁻⁶`, `2.47·10⁻⁸`,
`9.93·10⁻¹⁰`, `2.47·10⁻¹¹` and `2.47·10⁻¹⁴` (to the digits shown), over `10` and `100` years one tenth and one
hundredth of these; and Appendix D's charge at ten years is `0.0136`, `1.36`, `33.8`, `1,360` and `1.36·10⁶` times the
most (to the digits shown). -/
theorem worked_scale_table :
    |(9 / 1000 : ℝ) / (10 * 365) - 247 / 10 ^ 8| ≤ 1 / (2 * 10 ^ 8) ∧
      |(9 / 1000 : ℝ) / (1000 * 365) - 247 / 10 ^ 10| ≤ 1 / (2 * 10 ^ 10) ∧
      |(9 / 1000 : ℝ) / (24831 * 365) - 993 / 10 ^ 12| ≤ 1 / (2 * 10 ^ 12) ∧
      |(9 / 1000 : ℝ) / (10 ^ 6 * 365) - 247 / 10 ^ 13| ≤ 1 / (2 * 10 ^ 13) ∧
      |(9 / 1000 : ℝ) / (10 ^ 9 * 365) - 247 / 10 ^ 16| ≤ 1 / (2 * 10 ^ 16) ∧
      (∀ a : ℝ, 0 < a → (9 / 1000 : ℝ) / (a * 365 * 10) = (9 / 1000) / (a * 365) / 10 ∧
        (9 / 1000 : ℝ) / (a * 365 * 100) = (9 / 1000) / (a * 365) / 100) ∧
      |(3357884 / 10 ^ 15 : ℝ) / ((9 / 1000) / (10 * 3650)) - 136 / 10000| ≤ 1 / 20000 ∧
      |(3357884 / 10 ^ 15 : ℝ) / ((9 / 1000) / (1000 * 3650)) - 136 / 100| ≤ 1 / 200 ∧
      |(3357884 / 10 ^ 15 : ℝ) / ((9 / 1000) / (24831 * 3650)) - 338 / 10| ≤ 1 / 20 ∧
      |(3357884 / 10 ^ 15 : ℝ) / ((9 / 1000) / (10 ^ 6 * 3650)) - 1360| ≤ 5 ∧
      |(3357884 / 10 ^ 15 : ℝ) / ((9 / 1000) / (10 ^ 9 * 3650)) - 136 * 10 ^ 4| ≤ 5000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a _ => ⟨by rw [div_div (9 / 1000 : ℝ) (a * 365) 10], by rw [div_div (9 / 1000 : ℝ) (a * 365) 100]⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [abs_le] <;> constructor <;> norm_num

/-- **The figures around Table 8.1 (Section 8, "The scale the ledger fits").** `L₀ = 9/1000` is `100` rounds of
`24,831` calls at round 0's charges, `2.48` million calls, and buys `2.68` million calls at the lowest charge per call
`3357884·10⁻¹⁵`; a billion charged actions a day for ten years leave `2.47·10⁻¹⁵` for each, `1.36` million times below
that charge, and `10⁻¹¹` a call is `4,056` times too large (each to the digits shown); at the potency `10⁻⁷` a call the
escape bound must be at most `2.47·10⁻⁸` (to the digits shown); and `m/n = 6/100` gives the deliberate term `50/3` times
more room than `m/n = 1`. -/
theorem worked_scale_text :
    (100 * 24831 : ℝ) = 2483100 ∧ |(100 * 24831 : ℝ) - 248 * 10 ^ 4| ≤ 5000 ∧
      |(9 / 1000 : ℝ) / (3357884 / 10 ^ 15) - 268 * 10 ^ 4| ≤ 5000 ∧
      |(9 / 1000 : ℝ) / (10 ^ 9 * 3650) - 247 / 10 ^ 17| ≤ 1 / (2 * 10 ^ 17) ∧
      |(3357884 / 10 ^ 15 : ℝ) / ((9 / 1000) / (10 ^ 9 * 3650)) - 136 * 10 ^ 4| ≤ 5000 ∧
      |(1 / 10 ^ 11 : ℝ) / ((9 / 1000) / (10 ^ 9 * 3650)) - 4056| ≤ 1 / 2 ∧
      |(9 / 1000 : ℝ) / (10 ^ 9 * 3650) / (1 / 10 ^ 7) - 247 / 10 ^ 10| ≤ 1 / (2 * 10 ^ 10) ∧
      (1 : ℝ) / (6 / 100) = 50 / 3 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **The draws that certify the escape bound Table 8.1 asks for (Section 8, "The scale the ledger fits", by
Proposition 8.3(a)).** For a billion charged actions a day over ten years at the potency `10⁻⁷` a call, the escape
bound must be at most `e = (9/1000)/(10⁹·3650)/10⁻⁷` (`2.47·10⁻⁸`). A count `N` of independent draws, none blind,
certifies it at `δ_s = 1/6000`, `1 − (1/6000)^(1/N) ≤ e`, only if `N ≥ 352,800,000`, and `352,900,000` draws do: the
least count is `3.53·10⁸` to the digits shown. -/
theorem worked_scale_draws :
    (∀ N : ℕ, 0 < N → 1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / N) ≤ (9 / 1000) / (10 ^ 9 * 3650) / (1 / 10 ^ 7) →
      352800000 ≤ N) ∧
      1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / (352900000 : ℕ)) ≤ (9 / 1000) / (10 ^ 9 * 3650) / (1 / 10 ^ 7) := by
  have he : (9 / 1000 : ℝ) / (10 ^ 9 * 3650) / (1 / 10 ^ 7) = 9 / 365000000 := by norm_num
  rw [he]
  obtain ⟨l1, l2⟩ := Mixtures.log_6000
  obtain ⟨n1, n2⟩ := Mixtures.neg_log_one_sub (9 / 365000000) (by norm_num) (by norm_num)
  constructor
  · intro N hN h
    rw [Mixtures.plants_log_iff 6000 (by norm_num) N hN _ (by norm_num)] at h
    by_contra hlt
    have hN1 : N ≤ 352799999 := by omega
    have hN' : (N : ℝ) ≤ 352799999 := by exact_mod_cast hN1
    generalize -Real.log (1 - 9 / 365000000) = g at n1 n2 h
    norm_num at n1 n2
    have hpos : 0 ≤ g := by linarith
    have hm := mul_le_mul_of_nonneg_right hN' hpos
    linarith
  · rw [Mixtures.plants_log_iff 6000 (by norm_num) _ (by norm_num) _ (by norm_num)]
    generalize -Real.log (1 - 9 / 365000000) = g at n1 n2 ⊢
    norm_num at n1 n2 ⊢
    linarith

/-! ## A certificate on a lineage (Section 8) -/

/-- **After a clearance, the averaged share still bounds the worst case from below (Section 8, "A certificate on a
lineage").** Parties `p` route work `x p l ≥ 0` to lineages `l`; an adversary holds at most `m ≤ n` of the `n` parties
and at most `m_L` of the lineages `U` not cleared (`Veil.Review12.clearedWorst`). Its worst case is at least
`(m/n)·W + (1 − m/n)·q·W_U`, with `W` the round's work, `W_U` the part routed to lineages in `U`, and
`q = min(m_L, |U|)/|U|`, which is `0` when `U` is empty. -/
theorem cleared_share_ge {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    (x : ι → Λ → ℝ) (hx : ∀ p l, 0 ≤ x p l) (m mL : ℕ) (hm : m ≤ Fintype.card ι) (U : Finset Λ) :
    (m : ℝ) / Fintype.card ι * ∑ p, ∑ l, x p l +
        (1 - (m : ℝ) / Fintype.card ι) * (((min mL U.card : ℕ) : ℝ) / U.card) * ∑ p, ∑ l ∈ U, x p l ≤
      Review12.clearedWorst x m mL U := by
  obtain ⟨B, hBU, hBc, hBavg⟩ := exists_subset_avg' (fun l => ∑ p, x p l) (min mL U.card) U.card U rfl
    (min_le_right _ _)
  have hBavg' : ((min mL U.card : ℕ) : ℝ) * ∑ l ∈ U, ∑ p, x p l ≤ (U.card : ℝ) * ∑ l ∈ B, ∑ p, x p l := hBavg
  have he0 : ∀ p, 0 ≤ ∑ l, x p l - ∑ l ∈ B, x p l := fun p =>
    sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun l _ _ => hx p l)
  obtain ⟨A, hAc, hAs⟩ := exists_topSum_eq m (fun p => ∑ l, x p l - ∑ l ∈ B, x p l) hm
  have hAs' : ∑ p ∈ A, (∑ l, x p l - ∑ l ∈ B, x p l) =
      topSum m (fun p => ∑ l, x p l - ∑ l ∈ B, x p l) := hAs
  have havg : (m : ℝ) / Fintype.card ι * ∑ p, (∑ l, x p l - ∑ l ∈ B, x p l) ≤
      topSum m (fun p => ∑ l, x p l - ∑ l ∈ B, x p l) := (Levels.topSum_avg m hm _ he0).2
  have hG : ∑ p, ∑ l ∈ B, x p l = ∑ l ∈ B, ∑ p, x p l := Finset.sum_comm
  have hE : ∑ p, (∑ l, x p l - ∑ l ∈ B, x p l) = ∑ p, ∑ l, x p l - ∑ l ∈ B, ∑ p, x p l := by
    rw [Finset.sum_sub_distrib, hG]
  have hwork : Review12.lineageWork x A B =
      ∑ l ∈ B, ∑ p, x p l + ∑ p ∈ A, (∑ l, x p l - ∑ l ∈ B, x p l) := by
    unfold Review12.lineageWork
    have h1 : ∑ l ∈ B, ∑ p ∈ Finset.univ \ A, x p l = ∑ p ∈ Finset.univ \ A, ∑ l ∈ B, x p l :=
      Finset.sum_comm
    have h2 : ∑ p ∈ Finset.univ \ A, ∑ l ∈ B, x p l + ∑ p ∈ A, ∑ l ∈ B, x p l = ∑ p, ∑ l ∈ B, x p l :=
      Finset.sum_sdiff (Finset.subset_univ A)
    have h3 : ∑ p ∈ A, (∑ l, x p l - ∑ l ∈ B, x p l) = ∑ p ∈ A, ∑ l, x p l - ∑ p ∈ A, ∑ l ∈ B, x p l := by
      rw [Finset.sum_sub_distrib]
    rw [h1]
    linarith [h2, h3, hG]
  have hle := Review12.le_clearedWorst x m mL U A B hAc.le hBU (by rw [hBc]; exact min_le_left _ _)
  have hWU : ∑ p, ∑ l ∈ U, x p l = ∑ l ∈ U, ∑ p, x p l := Finset.sum_comm
  have hG0 : 0 ≤ ∑ l ∈ B, ∑ p, x p l := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun p _ => hx p l
  have hq : ((min mL U.card : ℕ) : ℝ) / U.card * ∑ l ∈ U, ∑ p, x p l ≤ ∑ l ∈ B, ∑ p, x p l := by
    rcases Nat.eq_zero_or_pos U.card with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero, zero_mul]
      exact hG0
    · have hc : (0 : ℝ) < U.card := by exact_mod_cast h0
      rw [div_mul_eq_mul_div, div_le_iff₀ hc]
      linarith [hBavg']
  have hmn : (m : ℝ) / Fintype.card ι ≤ 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      norm_num
    · rw [div_le_one (by exact_mod_cast h0 : (0 : ℝ) < Fintype.card ι)]
      exact_mod_cast hm
  have h4 := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hmn)
  rw [hE] at havg
  rw [hWU, mul_assoc]
  linarith [hle, hwork, hAs', havg, h4]

end Veil.GenerationsIIB
