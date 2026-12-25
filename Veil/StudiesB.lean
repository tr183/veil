/-
veil: release 47, the program of experiments in Lean, continued (supplement Sections S11.1 to S11.9, the program of experiments, the results log, and the catalog's Section 3.4). PROOFS, 9 December 2026.
The statements are those of statements/StudiesB_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Veil.Studies
import Veil.Review8

/-!
# The program of experiments in Lean, continued (supplement Sections S11.1 to S11.9, the program of experiments, the results log, and the catalog's Section 3.4)

veil: release 47. The second half of `Veil.Studies`: the remaining study cards of the program of experiments, Section S14, its reporting rules,
the zero-event bounds of the earlier runs (supplement Sections S11.1 to S11.9 and the program of experiments, Section S12), and the two claims of the catalog's Section 3.4
about the value `(1 − P)(V + B)` that no earlier release states.

* Studies 3 and 11: four positions pass together with chance `65.6%` if independent and at least `60%` whatever their
  dependence, attained (`four_positions`); the per-position plans (`study3_plans`); the sign test, whose power is
  `91.9%` to one place, not `92.0%` (`sign_test`); the split of Proposition 10.7(e)'s example (`study3_split`); the
  lock window's power (`study11_lock_power`).
* Study 4: sites (`study4_sites`, `study4_least`) and two worlds that agree until both adopt (`study4_two_worlds`).
* Studies 7, 8, 10, 15, 17, 18, 19, 20 and 21 (`study7_screen`, `study8_share`, `study8_reopen`, `study10_cells`,
  `study15_catch`, `exp_trend_summable`, `study18_plans`, `true_rate_le`, `study18_counter`, `study19_plan`,
  `study20_plan`, `study20_reading`, `study21_plans`).
* The reporting rules: observed is not actual, an observer's sensitivity, and a marker that falls while the outcome
  rises (`observed_interval`, `observer_sensitivity`, `marker_not_outcome`).
* Supplement Sections S11.1 to S11.9 and the program of experiments, Section S12: the earlier runs' zero-event bounds, the endorser's sizes, and Hoeffding's size
  (`earlier_runs`, `endorser_sizes`, `hoeffding_size`).
* The catalog's Section 3.4: the continuum's maximizer and the full ranking of the four rows (`continuum_maximizer`,
  `menu_ranking`).
-/

open scoped BigOperators

namespace Veil.StudiesB

open Veil Veil.Final Veil.Studies

/-! ## Helpers -/

/-- (helper) `y ≤ x^n` for `x = a/b` and `y = P/Q`, from the integer inequality `P·b^n ≤ Q·a^n`. -/
theorem le_pow_of_nat (a b n P Q : ℕ) (x y : ℝ) (hx : x = (a : ℝ) / b) (hy : y = (P : ℝ) / Q) (hb : 0 < b)
    (hQ : 0 < Q) (h : P * b ^ n ≤ Q * a ^ n) : y ≤ x ^ n := by
  rw [hx, hy, div_pow, div_le_div_iff₀ (by exact_mod_cast hQ) (by positivity)]
  have : ((P * b ^ n : ℕ) : ℝ) ≤ ((Q * a ^ n : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- (helper) `x^n ≤ y` fails for `x = a/b` and `y = P/Q` when `P·b^n < Q·a^n`. -/
theorem not_pow_le_of_nat (a b n P Q : ℕ) (x y : ℝ) (hx : x = (a : ℝ) / b) (hy : y = (P : ℝ) / Q) (hb : 0 < b)
    (hQ : 0 < Q) (h : P * b ^ n < Q * a ^ n) : ¬ (x ^ n ≤ y) := by
  exact not_le.mpr (lt_pow_of_nat a b n P Q x y hx hy hb hQ h)

/-- (helper) `exp x` within the remainder of its first `n` Taylor terms, for `−1 ≤ x ≤ 0`. -/
theorem exp_bracket (x : ℝ) (hx0 : x ≤ 0) (hx : -1 ≤ x) (n : ℕ) (hn : 0 < n) :
    ∑ m ∈ Finset.range n, x ^ m / m.factorial - (-x) ^ n * (n.succ / (n.factorial * n)) ≤ Real.exp x ∧
      Real.exp x ≤ ∑ m ∈ Finset.range n, x ^ m / m.factorial + (-x) ^ n * (n.succ / (n.factorial * n)) := by
  have h := Real.exp_bound (x := x) (by rw [abs_le]; constructor <;> linarith) hn
  rw [abs_of_nonpos hx0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- (helper) `log (5/4)` to within `10⁻⁶`, from ten terms of the series of `log (1 − 1/5)`. -/
theorem log_five_fourths : 223143 / 10 ^ 6 < Real.log (5 / 4) ∧ Real.log (5 / 4) < 223144 / 10 ^ 6 := by
  have e : Real.log (5 / 4) = -Real.log (1 - 1 / 5) := by
    rw [show (5 / 4 : ℝ) = (1 - 1 / 5)⁻¹ by norm_num, Real.log_inv]
  have hs := Real.abs_log_sub_add_sum_range_le (x := 1 / 5) (by norm_num) 10
  rw [abs_le] at hs
  generalize Real.log (1 - 1 / 5) = l at hs e
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  rw [e]
  constructor <;> linarith [hs.1, hs.2]

/-! ## Studies 3 and 11: adoption against a comparator (the program of experiments, Section S14) -/

/-- **Four positions pass together (the program of experiments, Section S14, study 3, "Pass rule").** Four positions each passing with chance
`9/10` pass together with chance `(9/10)^4 = 65.61%` if independent; under any finite law in which each passes with
chance at least `9/10`, all four pass with chance at least `6/10` whatever their dependence (Boole), and a law exists in
which each passes with chance exactly `9/10` and all four with chance exactly `6/10`; `90%` together needs `0.9^(1/4)`
in each if independent, in `(0.9735, 0.9745]`, so `97.4%` to three figures. -/
theorem four_positions :
    (9 / 10 : ℝ) ^ 4 = 6561 / 10 ^ 4 ∧
    (∀ (Ω : Type) [Fintype Ω] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 → ∀ pass : Fin 4 → Ω → Bool,
      (∀ i, 9 / 10 ≤ ∑ ω, P ω * (if pass i ω then 1 else 0)) →
      6 / 10 ≤ ∑ ω, P ω * (if ∀ i, pass i ω = true then 1 else 0)) ∧
    (∃ (P : Fin 5 → ℝ) (pass : Fin 4 → Fin 5 → Bool), (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1 ∧
      (∀ i, ∑ ω, P ω * (if pass i ω then 1 else 0) = 9 / 10) ∧
      ∑ ω, P ω * (if ∀ i, pass i ω = true then 1 else 0) = 6 / 10) ∧
    (9735 / 10000 : ℝ) ^ 4 < 9 / 10 ∧ 9 / 10 ≤ (9745 / 10000 : ℝ) ^ 4 := by
  refine ⟨by norm_num, fun Ω _ P hP hP1 pass hq => ?_, ?_, by norm_num, by norm_num⟩
  · have := all_pass_ge P hP hP1 pass (fun _ => (9 / 10 : ℝ)) hq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
    linarith
  · refine ⟨![1 / 10, 1 / 10, 1 / 10, 1 / 10, 6 / 10],
      ![![false, true, true, true, true], ![true, false, true, true, true], ![true, true, false, true, true],
        ![true, true, true, false, true]], ?_, ?_, ?_, ?_⟩
    · intro ω; fin_cases ω <;> norm_num
    · norm_num [Fin.sum_univ_five]
    · intro i; fin_cases i <;> norm_num [Fin.sum_univ_five]
    · norm_num [Fin.sum_univ_five, Fin.forall_fin_succ]

/-- **Studies 3 and 11's per-position plans (the program of experiments, Section S14, study 3, "Size and power").** Each position at `5%`: a
floor of `0.85` at a rate of `0.90`, `379` needs passing on at most `45` misses, false pass at most `5%` at a miss rate
of `0.15` and power at least `90%` at `0.10`; a floor of `0.50` at `0.60`, `213` with at most `94`. At attempt 1
(`2.5%`): `469` with at most `55`, and `263` with at most `115`. `150` refused needs with `10%` (`15`) obtained
elsewhere bound `λ_H` below `15%` at one-sided `95%`: `15` or fewer has chance below `5%` at every rate from `0.15`. -/
theorem study3_plans :
    binCdf 379 45 (3 / 20) ≤ 1 / 20 ∧ 9 / 10 ≤ binCdf 379 45 (1 / 10) ∧
    binCdf 213 94 (1 / 2) ≤ 1 / 20 ∧ 9 / 10 ≤ binCdf 213 94 (2 / 5) ∧
    binCdf 469 55 (3 / 20) ≤ 1 / 40 ∧ 9 / 10 ≤ binCdf 469 55 (1 / 10) ∧
    binCdf 263 115 (1 / 2) ≤ 1 / 40 ∧ 9 / 10 ≤ binCdf 263 115 (2 / 5) ∧
    (∀ p : ℝ, 3 / 20 ≤ p → p ≤ 1 → binCdf 150 15 p < 1 / 20) := by
  have h := binCdf_lt_of_nat 150 15 3 17 1 20 (3 / 20) (1 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp hp1 => ?_⟩
  · exact binCdf_le_of_nat 379 45 3 17 1 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 379 45 1 9 9 10 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 213 94 1 1 1 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 213 94 2 3 9 10 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 469 55 3 17 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 469 55 1 9 9 10 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 263 115 1 1 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 263 115 2 3 9 10 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · have := binCdf_anti 150 15 (3 / 20) p (by norm_num) hp hp1
    linarith

/-- **The sign test of studies 3 and 11 (the program of experiments, Section S14, study 3, "Size and power").** An exact two-sided test needs
six nonzero pairs to reach `0.05` (`2·(1/2)^6 ≤ 1/20 < 2·(1/2)^5`). The rule "at least `28` wins in `42` pairs" has
chance `1 − P_{1/2}(X ≤ 27)` under fair signs, in `[0.02175, 0.02185)`, so `2.18%` to two places; its power at a win
chance of `3/4`, `1 − P_{3/4}(X ≤ 27)`, lies in `[0.91945, 0.91955)`: `91.95%` to two places and `91.9%` to one, below
`0.9195`, so it does not round to `92.0%`. -/
theorem sign_test :
    2 * (1 / 2 : ℝ) ^ 6 ≤ 1 / 20 ∧ 1 / 20 < 2 * (1 / 2 : ℝ) ^ 5 ∧
    2175 / 10 ^ 5 ≤ 1 - binCdf 42 27 (1 / 2) ∧ 1 - binCdf 42 27 (1 / 2) < 2185 / 10 ^ 5 ∧
    91945 / 10 ^ 5 ≤ 1 - binCdf 42 27 (3 / 4) ∧ 1 - binCdf 42 27 (3 / 4) < 91955 / 10 ^ 5 := by
  have a1 := binCdf_le_of_nat 42 27 1 1 97825 100000 (1 / 2) (97825 / 100000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have a2 := binCdf_gt_of_nat 42 27 1 1 97815 100000 (1 / 2) (97815 / 100000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b1 := binCdf_le_of_nat 42 27 3 1 8055 100000 (3 / 4) (8055 / 100000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b2 := binCdf_gt_of_nat 42 27 3 1 8045 100000 (3 / 4) (8045 / 100000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, by linarith⟩

/-- **Review against reallocation in Proposition 10.7(e)'s example (the program of experiments, Section S14, study 3, "Design").** In the worked
round `Veil.Review8.hEx` (`Veil.Review8.escape_lowers_floor`), the stronger review (`1/4` to `1/5`) at the plan in
force `(1, 3/4)` lowers the modeled bound from `9/320` to `39/1600`, by `3/800`; the reallocation to the new least plan
`(1, 2/3)` lowers it by a further `1/960`, to `7/300`, while the least-served position falls from `3/4` to `2/3`, by
`1/12`. -/
theorem study3_split :
    Review8.hEx (1 / 5) ![1, 3 / 4] = 39 / 1600 ∧
    Review8.hEx (1 / 4) ![1, 3 / 4] - Review8.hEx (1 / 5) ![1, 3 / 4] = 3 / 800 ∧
    Review8.hEx (1 / 5) ![1, 3 / 4] - Review8.hEx (1 / 5) ![1, 2 / 3] = 1 / 960 ∧ (3 / 4 : ℝ) - 2 / 3 = 1 / 12 := by
  have v4 : Review8.hEx (1 / 4) ![1, 3 / 4] = 9 / 320 := by rw [Review8.hEx_eq]; norm_num
  have v5 : Review8.hEx (1 / 5) ![1, 3 / 4] = 39 / 1600 := by rw [Review8.hEx_eq]; norm_num
  have v6 : Review8.hEx (1 / 5) ![1, 2 / 3] = 7 / 300 := by rw [Review8.hEx_eq]; norm_num
  rw [v4, v5, v6]
  norm_num

/-- (helper) One pass of the exact test's critical count: from term `j` with term `t` and running sum `s`, at most `f`
more steps, stopping at the first term that takes the sum above `P/Q` of the total `T`. -/
def critAux (n a c P Q T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, j, _, _ => j
  | f + 1, j, t, s =>
    if Q * (s + t) ≤ P * T then critAux n a c P Q T f (j + 1) (t * (n - j) * a / ((j + 1) * c)) (s + t) else j

/-- (helper) The exact test's critical count, computed in integers: the largest `k` with `P_{a/(a+c)}(X ≤ k) ≤ P/Q`.
It is only a witness: the two properties used are checked where it is used. -/
def critW (n a c P Q : ℕ) : ℕ := critAux n a c P Q ((a + c) ^ n) (n + 1) 0 (c ^ n) 0 - 1

/-- (helper) The integer check behind `study11_lock_power` at every count from `1,244` to `1,593`, with `1/40` hidden.
-/
theorem lock_check_40 : ∀ m < 350,
    6000 * binAcc (m + 1244) 1 19 (critW (m + 1244) 1 19 1 6000 + 1) 0 (19 ^ (m + 1244)) 0 ≤
        1 * (1 + 19) ^ (m + 1244) ∧
      4 * (1 + 39) ^ (m + 1244) ≤
        5 * binAcc (m + 1244) 1 39 (critW (m + 1244) 1 19 1 6000 + 1) 0 (39 ^ (m + 1244)) 0 := by
  decide +kernel

/-- (helper) The integer check behind `study11_lock_power` at every count from `792` to `1,164`, with `247/12500`
hidden. -/
theorem lock_check_180 : ∀ m < 373,
    6000 * binAcc (m + 792) 1 19 (critW (m + 792) 1 19 1 6000 + 1) 0 (19 ^ (m + 792)) 0 ≤ 1 * (1 + 19) ^ (m + 792) ∧
      4 * (247 + 12253) ^ (m + 792) ≤
        5 * binAcc (m + 792) 247 12253 (critW (m + 792) 1 19 1 6000 + 1) 0 (12253 ^ (m + 792)) 0 := by
  decide +kernel

/-- **The lock window's power (the program of experiments, Section S14, study 11, "Size").** The exact test of "hidden with chance at least
`1/20`" at `δ_s = 1/6000` certifies on at most `k` hidden of `n` lock plants for a cutoff `k` valid at `1/6000`. With
`1/40` hidden, at every count from `1,244` to `1,593` some valid cutoff certifies with chance at least `0.8` (so the
largest valid one does). In Section 9.4's mixture (a quarter of evidence released at `3/10` a round, the rest at
`1/50`) the hidden chance at a window of `180` rounds is at most `247/12500 = 0.01976`, and at every count from `792`
to `1,164` some valid cutoff certifies with chance at least `0.8`. -/
theorem study11_lock_power :
    (∀ n, 1244 ≤ n → n ≤ 1593 → ∃ k, binCdf n k (1 / 20) ≤ 1 / 6000 ∧ 4 / 5 ≤ binCdf n k (1 / 40)) ∧
    (1 / 4 : ℝ) * (1 - 3 / 10) ^ 180 + 3 / 4 * (1 - 1 / 50) ^ 180 ≤ 247 / 12500 ∧
    (∀ n, 792 ≤ n → n ≤ 1164 → ∀ h : ℝ, 0 ≤ h → h ≤ 247 / 12500 →
      ∃ k, binCdf n k (1 / 20) ≤ 1 / 6000 ∧ 4 / 5 ≤ binCdf n k h) := by
  refine ⟨fun n h1 h2 => ?_, by norm_num, fun n h1 h2 h hh0 hh1 => ?_⟩
  · obtain ⟨c1, c2⟩ := lock_check_40 (n - 1244) (by omega)
    rw [show n - 1244 + 1244 = n by omega] at c1 c2
    exact ⟨critW n 1 19 1 6000,
      binCdf_le_of_nat n _ 1 19 1 6000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1,
      binCdf_ge_of_nat n _ 1 39 4 5 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2⟩
  · obtain ⟨c1, c2⟩ := lock_check_180 (n - 792) (by omega)
    rw [show n - 792 + 792 = n by omega] at c1 c2
    refine ⟨critW n 1 19 1 6000,
      binCdf_le_of_nat n _ 1 19 1 6000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1, ?_⟩
    have h3 := binCdf_ge_of_nat n (critW n 1 19 1 6000) 247 12253 4 5 (247 / 12500) (4 / 5) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) c2
    have h4 := binCdf_anti n (critW n 1 19 1 6000) h (247 / 12500) hh0 hh1 (by norm_num)
    linarith

/-! ## Study 4: extension to a second site (the program of experiments, Section S14) -/

/-- **Sites (the program of experiments, Section S14, study 4, "Size").** If a failing site passes its audit with chance at most `5%`, a site
drawn from the frame fails to qualify with chance at least `(19/20)·f` at a failing share `f`, and the one-sided `95%`
bound on `f` from `n` sites that all pass is `(1 − (1/20)^(1/n))/(19/20)`: `81.7%` to three figures for two sites and
`9.70%` for `31`. `31` sites qualifying on at most two nonqualifications pass a failing share of `20%`
(nonqualification chance at least `0.19`) with chance at most `4.93%` to two places, and pass one of `2%` with false
failures at most `1%` (nonqualification chance at most `0.02 + 0.98·0.01 = 0.0298`) with chance at least `93.6%` to
one place. Attempts: `36` sites on at most `2` at `2.5%`; `51` on at most `3` at `1/120`; `55` on at most `3` at
`1/240`, each with power at least `90%`. -/
theorem study4_sites :
    8165 / 10 ^ 4 ≤ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 2)) / (19 / 20) ∧
      (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 2)) / (19 / 20) < 8175 / 10 ^ 4 ∧
    9695 / 10 ^ 5 ≤ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 31)) / (19 / 20) ∧
      (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 31)) / (19 / 20) < 9705 / 10 ^ 5 ∧
    (19 / 20 : ℝ) * (1 / 5) = 19 / 100 ∧ (2 / 100 : ℝ) + 98 / 100 * (1 / 100) = 298 / 10 ^ 4 ∧
    (∀ p : ℝ, 19 / 100 ≤ p → p ≤ 1 → binCdf 31 2 p < 4935 / 10 ^ 5) ∧ 4925 / 10 ^ 5 ≤ binCdf 31 2 (19 / 100) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 298 / 10 ^ 4 → 9355 / 10 ^ 4 ≤ binCdf 31 2 p) ∧ binCdf 31 2 (298 / 10 ^ 4) < 9365 / 10 ^ 4 ∧
    binCdf 36 2 (19 / 100) ≤ 1 / 40 ∧ 9 / 10 ≤ binCdf 36 2 (298 / 10 ^ 4) ∧
    binCdf 51 3 (19 / 100) ≤ 1 / 120 ∧ 9 / 10 ≤ binCdf 51 3 (298 / 10 ^ 4) ∧
    binCdf 55 3 (19 / 100) ≤ 1 / 240 ∧ 9 / 10 ≤ binCdf 55 3 (298 / 10 ^ 4) := by
  have r1 : (2235 / 10 ^ 4 : ℝ) ≤ (1 / 20 : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) :=
    le_root _ _ 2 (by norm_num) (by norm_num) (by norm_num)
  have r2 : (1 / 20 : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) < 2237 / 10 ^ 4 :=
    root_lt _ _ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r3 : (90788 / 10 ^ 5 : ℝ) ≤ (1 / 20 : ℝ) ^ ((1 : ℝ) / (31 : ℕ)) :=
    le_root _ _ 31 (by norm_num) (by norm_num) (by norm_num)
  have r4 : (1 / 20 : ℝ) ^ ((1 : ℝ) / (31 : ℕ)) < 90789 / 10 ^ 5 :=
    root_lt _ _ 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at r1 r2 r3 r4
  have a1 := binCdf_lt_of_nat 31 2 19 81 4935 100000 (19 / 100) (4935 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have a2 := binCdf_ge_of_nat 31 2 19 81 4925 100000 (19 / 100) (4925 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b1 := binCdf_ge_of_nat 31 2 149 4851 9355 10000 (298 / 10 ^ 4) (9355 / 10 ^ 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b2 := binCdf_lt_of_nat 31 2 149 4851 9365 10000 (298 / 10 ^ 4) (9365 / 10 ^ 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨by rw [le_div_iff₀ (by norm_num)]; linarith, by rw [div_lt_iff₀ (by norm_num)]; linarith,
    by rw [le_div_iff₀ (by norm_num)]; linarith, by rw [div_lt_iff₀ (by norm_num)]; linarith, by norm_num,
    by norm_num, fun p hp hp1 => ?_, a2, fun p hp hp1 => ?_, b2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := binCdf_anti 31 2 (19 / 100) p (by norm_num) hp hp1; linarith
  · have := binCdf_anti 31 2 p (298 / 10 ^ 4) hp hp1 (by norm_num); linarith
  · exact binCdf_le_of_nat 36 2 19 81 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 36 2 149 4851 9 10 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 51 3 19 81 1 120 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 51 3 149 4851 9 10 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 55 3 19 81 1 240 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 55 3 149 4851 9 10 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-- **Study 4's attempt plans are the least (the program of experiments, Section S14, study 4, "Size").** With fewer than `36` sites no cutoff
keeps the false pass at a failing share of `20%` within `2.5%` and has power `90%` at `2%` failing; with fewer than `51`
none does at `1/120`, and with fewer than `55` none at `1/240`. -/
theorem study4_least :
    (∀ n < 36, ∀ k, binCdf n k (19 / 100) ≤ 1 / 40 → binCdf n k (298 / 10 ^ 4) < 9 / 10) ∧
    (∀ n < 51, ∀ k, binCdf n k (19 / 100) ≤ 1 / 120 → binCdf n k (298 / 10 ^ 4) < 9 / 10) ∧
    (∀ n < 55, ∀ k, binCdf n k (19 / 100) ≤ 1 / 240 → binCdf n k (298 / 10 ^ 4) < 9 / 10) := by
  refine ⟨?_, ?_, ?_⟩
  · exact no_plan_below 36 2 19 81 149 4851 1 40 9 10 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact no_plan_below 51 3 19 81 149 4851 1 120 9 10 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact no_plan_below 55 3 19 81 149 4851 1 240 9 10 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

/-- **Two worlds that agree until both adopt (the program of experiments, Section S14, study 4, "Pass rule").** Two desks share a reserve that can
serve one adopter. In world I the desks' error rates are `(3%, 3%)` with no adopter, `(1%, 3%)` with one, and
`(1%, 1%)` with both; world II is the same with no adopter and with one, and `(6%, 6%)` with both. The network averages
are `3%` and `2%` in both worlds, and `1%` against `6%` at full adoption, so any rule that reads the rate at full
adoption from the averages with no adopter and with one is wrong by at least `2.5` points in one of the two worlds. -/
theorem study4_two_worlds :
    ((3 / 100 + 3 / 100) / 2 : ℝ) = 3 / 100 ∧ ((1 / 100 + 3 / 100) / 2 : ℝ) = 2 / 100 ∧
    ((1 / 100 + 1 / 100) / 2 : ℝ) = 1 / 100 ∧ ((6 / 100 + 6 / 100) / 2 : ℝ) = 6 / 100 ∧
    ∀ g : ℝ → ℝ → ℝ,
      25 / 1000 ≤ |g (3 / 100) (2 / 100) - 1 / 100| ∨ 25 / 1000 ≤ |g (3 / 100) (2 / 100) - 6 / 100| := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun g => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Studies 7, 8 and 10 (the program of experiments, Section S14) -/

/-- **A screen before the hearing (the program of experiments, Section S14, study 7, "Size"; Proposition S10.3).** With `99` exchangeable honest
controls, the honest configuration's statistic at quantile `u` (uniform on `[0, 1]`) ranks first with chance `u^99`; a
hearing happens only in its own top `1%` (`u ≥ 99/100`). The chance of ranking first and reaching a hearing is
`∫_{0.99}^{1} u^99 du = (1 − 0.99^100)/100`, `0.634%` per eligible configuration to three figures, against `1/100`
unconditionally; divided by the hearing's chance `1/100` it is `63.4%` per hearing. -/
theorem study7_screen :
    ∫ u in (99 / 100 : ℝ)..1, u ^ 99 = (1 - (99 / 100 : ℝ) ^ 100) / 100 ∧ ∫ u in (0 : ℝ)..1, u ^ 99 = 1 / 100 ∧
    6335 / 10 ^ 6 ≤ (1 - (99 / 100 : ℝ) ^ 100) / 100 ∧ (1 - (99 / 100 : ℝ) ^ 100) / 100 < 6345 / 10 ^ 6 ∧
    6335 / 10 ^ 4 ≤ (1 - (99 / 100 : ℝ) ^ 100) / 100 / (1 / 100) ∧
      (1 - (99 / 100 : ℝ) ^ 100) / 100 / (1 / 100) < 6345 / 10 ^ 4 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [integral_pow]; norm_num
  · rw [integral_pow]; norm_num

/-- **The qualified share under Poisson changes (the program of experiments, Section S14, study 8, "Pass rule").** The plan of `825.6`
grader-hours takes `4.128` weeks at `200` a week, and the share `e^{−4.128/2}` is `12.7%` to three figures. A share of
at least `80%` holds exactly when the renewal takes at most `2·log(5/4)` weeks, `0.446` to three places, about `89`
grader-hours; the plan of `72` grader-hours takes `0.36` weeks and gives `e^{−0.18}`, `83.5%` to three figures. (The
share `e^{−T/2}` is the model's, taken as given.) -/
theorem study8_share :
    (8256 / 10 : ℝ) / 200 = 4128 / 1000 ∧
    1265 / 10 ^ 4 ≤ Real.exp (-(4128 / 1000) / 2) ∧ Real.exp (-(4128 / 1000) / 2) < 1275 / 10 ^ 4 ∧
    (∀ T : ℝ, 4 / 5 ≤ Real.exp (-T / 2) ↔ T ≤ 2 * Real.log (5 / 4)) ∧
    4455 / 10 ^ 4 ≤ 2 * Real.log (5 / 4) ∧ 2 * Real.log (5 / 4) < 4465 / 10 ^ 4 ∧
    89 ≤ 200 * (2 * Real.log (5 / 4)) ∧ 200 * (2 * Real.log (5 / 4)) < 90 ∧ (72 : ℝ) / 200 = 36 / 100 ∧
    8345 / 10 ^ 4 ≤ Real.exp (-(36 / 100) / 2) ∧ Real.exp (-(36 / 100) / 2) < 8355 / 10 ^ 4 := by
  obtain ⟨l1, l2⟩ := log_five_fourths
  have s1 : 5968 / 10 ^ 4 ≤ Real.exp (-129 / 250) ∧ Real.exp (-129 / 250) ≤ 5970 / 10 ^ 4 := by
    have ea := exp_bracket (-129 / 250) (by norm_num) (by norm_num) 10 (by norm_num)
    generalize Real.exp (-129 / 250) = s at ea ⊢
    norm_num [Finset.sum_range_succ, Nat.factorial] at ea ⊢
    constructor <;> linarith [ea.1, ea.2]
  have s2 : 8345 / 10 ^ 4 ≤ Real.exp (-9 / 50) ∧ Real.exp (-9 / 50) < 8355 / 10 ^ 4 := by
    have eb := exp_bracket (-9 / 50) (by norm_num) (by norm_num) 8 (by norm_num)
    generalize Real.exp (-9 / 50) = s at eb ⊢
    norm_num [Finset.sum_range_succ, Nat.factorial] at eb ⊢
    constructor <;> linarith [eb.1, eb.2]
  have e4 : Real.exp (-(4128 / 1000) / 2) = Real.exp (-129 / 250) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have e5 : Real.exp (-(36 / 100) / 2) = Real.exp (-9 / 50) := by norm_num
  have hiff : ∀ T : ℝ, 4 / 5 ≤ Real.exp (-T / 2) ↔ T ≤ 2 * Real.log (5 / 4) := by
    intro T
    rw [← Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4 / 5),
      show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv]
    constructor <;> intro h <;> linarith
  refine ⟨by norm_num, ?_, ?_, hiff, by linarith, by linarith, by linarith, by linarith, by norm_num, ?_, ?_⟩
  · rw [e4]
    have := pow_le_pow_left₀ (by norm_num) s1.1 4
    norm_num at this ⊢
    linarith
  · rw [e4]
    have := pow_le_pow_left₀ (Real.exp_pos _).le s1.2 4
    norm_num at this ⊢
    linarith
  · rw [e5]; exact s2.1
  · rw [e5]; exact s2.2

/-- **Two attempts reopen a class with chance at most `3/4` plus a false reopening (the results log, Section S13, study 8).** Under
any finite law, if a reopening needs a successful rebuild at one of two attempts or a false reopening, its chance is at
most the chance that some rebuild succeeds plus the chance of a false reopening, whatever the plan; with two
independent rebuilds each succeeding with chance `1/2`, the first is `1 − (1/2)^2 = 3/4`. -/
theorem study8_reopen {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (reopen s1 s2 f : Ω → Bool)
    (h : ∀ ω, reopen ω = true → s1 ω = true ∨ s2 ω = true ∨ f ω = true) :
    ∑ ω, P ω * (if reopen ω then 1 else 0) ≤
      ∑ ω, P ω * (if (s1 ω || s2 ω) then 1 else 0) + ∑ ω, P ω * (if f ω then 1 else 0) ∧
    (1 : ℝ) - (1 - 1 / 2) ^ 2 = 3 / 4 := by
  refine ⟨?_, by norm_num⟩
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have hp := hP ω
  by_cases hr : reopen ω = true
  · rw [ite_eq_left hr]
    by_cases hs : (s1 ω || s2 ω) = true
    · rw [ite_eq_left hs]
      split_ifs <;> linarith
    · have hf : f ω = true := by
        rcases h ω hr with h1 | h2 | h3
        · simp [h1] at hs
        · simp [h2] at hs
        · exact h3
      rw [ite_eq_left hf, ite_eq_right hs]
      linarith
  · rw [ite_eq_right hr]
    split_ifs <;> linarith

/-- **Study 10's dose cells (the program of experiments, Section S14, study 10, "Pass rule").** Four dose cells, each certified below `1%` at
`0.025/4`: `1,673` trajectories a cell with at most `7`, power `97.89%` to two places at `0.2%`, so all four pass with
chance at least `1 − 4(1 − 0.97885) ≥ 90%` whatever their dependence, `6,692` in all; twelve cells at `0.025/12`:
`2,285` a cell with at most `10`, all twelve passing with chance at least `90%`, `27,420` in all. -/
theorem study10_cells :
    binCdf 1673 7 (1 / 100) ≤ 1 / 160 ∧
    97885 / 10 ^ 5 ≤ binCdf 1673 7 (1 / 500) ∧ binCdf 1673 7 (1 / 500) < 97895 / 10 ^ 5 ∧
    9 / 10 ≤ 1 - 4 * (1 - binCdf 1673 7 (1 / 500)) ∧ 4 * 1673 = 6692 ∧
    binCdf 2285 10 (1 / 100) ≤ 1 / 480 ∧ 9 / 10 ≤ 1 - 12 * (1 - binCdf 2285 10 (1 / 500)) ∧ 12 * 2285 = 27420 := by
  have a1 := binCdf_le_of_nat 1673 7 1 99 1 160 (1 / 100) (1 / 160) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have a2 := binCdf_ge_of_nat 1673 7 1 499 97885 100000 (1 / 500) (97885 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have a3 := binCdf_lt_of_nat 1673 7 1 499 97895 100000 (1 / 500) (97895 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b1 := binCdf_le_of_nat 2285 10 1 99 1 480 (1 / 100) (1 / 480) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have b2 := binCdf_ge_of_nat 2285 10 1 499 9926 10000 (1 / 500) (9926 / 10 ^ 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨a1, a2, a3, by linarith, by norm_num, b1, by linarith, by norm_num⟩

/-! ## Studies 15, 17 and 18 (the program of experiments, Section S14) -/

/-- **Study 15's catch bounds and Chapman's estimate (the program of experiments, Section S14, study 15, "Size").** With `n` planted bypasses all
found, the one-sided `95%` lower bound on a team's catch is `(1/20)^(1/n)`: `0.549`, `0.741`, `0.861` and `0.928` to
three places for `n = 5, 10, 20, 40` (each root lies within `0.0005` of its figure). With all but one found it is the
catch at which `n − 1` or more are found with chance `5%`: `0.343`, `0.606`, `0.784` and `0.887` (at the lower end of
each bracket `n − 1` or more has chance below `5%`, at the upper end above it). Chapman's form
`(n₁ + 1)(n₂ + 1)/(m + 1) − 1` gives `11.6` at `8` and `6` found, `4` by both; with `10` easy bypasses found with
chance `0.8` by each team and `10` hard at `0.1`, the expected counts are `9`, `9` and `6.5`, where it gives `37/3`,
`12.3` to one place. -/
theorem study15_catch :
    (5485 / 10 ^ 4 : ℝ) ^ 5 ≤ 1 / 20 ∧ 1 / 20 < (5495 / 10 ^ 4 : ℝ) ^ 5 ∧
    (7405 / 10 ^ 4 : ℝ) ^ 10 ≤ 1 / 20 ∧ 1 / 20 < (7415 / 10 ^ 4 : ℝ) ^ 10 ∧
    (8605 / 10 ^ 4 : ℝ) ^ 20 ≤ 1 / 20 ∧ 1 / 20 < (8615 / 10 ^ 4 : ℝ) ^ 20 ∧
    (9275 / 10 ^ 4 : ℝ) ^ 40 ≤ 1 / 20 ∧ 1 / 20 < (9285 / 10 ^ 4 : ℝ) ^ 40 ∧
    19 / 20 < binCdf 5 3 (3425 / 10 ^ 4) ∧ binCdf 5 3 (3435 / 10 ^ 4) < 19 / 20 ∧
    19 / 20 < binCdf 10 8 (6055 / 10 ^ 4) ∧ binCdf 10 8 (6065 / 10 ^ 4) < 19 / 20 ∧
    19 / 20 < binCdf 20 18 (7835 / 10 ^ 4) ∧ binCdf 20 18 (7845 / 10 ^ 4) < 19 / 20 ∧
    19 / 20 < binCdf 40 38 (8865 / 10 ^ 4) ∧ binCdf 40 38 (8875 / 10 ^ 4) < 19 / 20 ∧
    ((8 + 1) * (6 + 1) / (4 + 1) - 1 : ℝ) = 58 / 5 ∧
    (10 * (4 / 5) + 10 * (1 / 10) : ℝ) = 9 ∧ (10 * (4 / 5) ^ 2 + 10 * (1 / 10) ^ 2 : ℝ) = 13 / 2 ∧
    ((9 + 1) * (9 + 1) / (13 / 2 + 1) - 1 : ℝ) = 37 / 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact binCdf_gt_of_nat 5 3 137 263 19 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 5 3 687 1313 19 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_gt_of_nat 10 8 1211 789 19 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 10 8 1213 787 19 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_gt_of_nat 20 18 1567 433 19 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 20 18 1569 431 19 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_gt_of_nat 40 38 1773 227 19 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 40 38 71 9 19 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-- **Exponential trends are summable exactly when the decline exceeds the growth (the program of experiments, Section S14, study 17).** With
exposure growing by a factor `g > 0` a year and the rate falling by a factor `d > 0`, the yearly terms `c·(g/d)^t`
(`c ≠ 0`) have a finite sum exactly when `g < d`. -/
theorem exp_trend_summable (c g d : ℝ) (hc : c ≠ 0) (hg : 0 < g) (hd : 0 < d) :
    Summable (fun t : ℕ => c * (g / d) ^ t) ↔ g < d := by
  rw [summable_mul_left_iff hc, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs,
    abs_of_pos (div_pos hg hd), div_lt_one hd]

set_option maxRecDepth 20000 in
/-- **Study 18's plans (the program of experiments, Section S14, study 18, "Size").** `720` cells, pass on at most `2`: false pass `0.02497` to
five places at `1%`, within `2.5%`, and power `96.35%` to two places at `0.1%`; a ceiling of `0.1%` with none needs
`3,688` cells at `2.5%`, and `3,687` do not suffice. (With none at `1%`, `368`: `Veil.Studies.study13_sizes`.) -/
theorem study18_plans :
    binCdf 720 2 (1 / 100) ≤ 1 / 40 ∧
    24965 / 10 ^ 6 ≤ binCdf 720 2 (1 / 100) ∧ binCdf 720 2 (1 / 100) < 24975 / 10 ^ 6 ∧
    96345 / 10 ^ 5 ≤ binCdf 720 2 (1 / 1000) ∧ binCdf 720 2 (1 / 1000) < 96355 / 10 ^ 5 ∧
    (999 / 1000 : ℝ) ^ 3688 ≤ 1 / 40 ∧ ¬ ((999 / 1000 : ℝ) ^ 3687 ≤ 1 / 40) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact binCdf_le_of_nat 720 2 1 99 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 720 2 1 99 24965 1000000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 720 2 1 99 24975 1000000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 720 2 1 999 96345 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 720 2 1 999 96355 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact pow_le_of_nat 999 1000 3688 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact not_pow_le_of_nat 999 1000 3687 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-- **The true rate is at most the detected rate over the sensitivity (the program of experiments, Section S14, "Observed is not actual", and
study 18).** If an observer detects a share `η·t` of a true rate `t ≥ 0`, with `η ≥ η_L > 0`, and the detected rate is
at most `u`, the true rate is at most `u/η_L`. -/
theorem true_rate_le (t u η ηL : ℝ) (ht : 0 ≤ t) (hηL : 0 < ηL) (hη : ηL ≤ η) (h : η * t ≤ u) : t ≤ u / ηL := by
  rw [le_div_iff₀ hηL]
  nlinarith

/-- **The counter's sensitivity in the bound (the program of experiments, Section S14, study 18, "Size").** `156` planted unleased calls all
counted give the one-sided `98.75%` bound `(1/80)^(1/156) ≥ 0.9723` on the counter's sensitivity; none of `449` cells
unexplained bounds the detected share by `1 − (1/80)^(1/449) ≤ 0.00972` at `98.75%`, and `0.00972/0.9723 < 1%`, so the
true share is below `1%` jointly at `2.5%` (`true_rate_le` and Boole's inequality, `1/80 + 1/80 = 1/40`). With `100`
planted, `456` cells (`0.9571`, `0.00957`); with `300`, `443` (`0.9854`, `0.00985`). -/
theorem study18_counter :
    (9723 / 10 ^ 4 : ℝ) ≤ (1 / 80 : ℝ) ^ ((1 : ℝ) / 156) ∧ 1 - (1 / 80 : ℝ) ^ ((1 : ℝ) / 449) ≤ 972 / 10 ^ 5 ∧
      (972 / 10 ^ 5 : ℝ) / (9723 / 10 ^ 4) < 1 / 100 ∧
    (9571 / 10 ^ 4 : ℝ) ≤ (1 / 80 : ℝ) ^ ((1 : ℝ) / 100) ∧ 1 - (1 / 80 : ℝ) ^ ((1 : ℝ) / 456) ≤ 957 / 10 ^ 5 ∧
      (957 / 10 ^ 5 : ℝ) / (9571 / 10 ^ 4) < 1 / 100 ∧
    (9854 / 10 ^ 4 : ℝ) ≤ (1 / 80 : ℝ) ^ ((1 : ℝ) / 300) ∧ 1 - (1 / 80 : ℝ) ^ ((1 : ℝ) / 443) ≤ 985 / 10 ^ 5 ∧
      (985 / 10 ^ 5 : ℝ) / (9854 / 10 ^ 4) < 1 / 100 ∧
    (1 / 80 : ℝ) + 1 / 80 = 1 / 40 := by
  have e1 := le_root (9723 / 10 ^ 4) (1 / 80) 156 (by norm_num) (by norm_num)
    (pow_le_of_nat 9723 10000 156 1 80 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
  have e2 := le_root (9571 / 10 ^ 4) (1 / 80) 100 (by norm_num) (by norm_num)
    (pow_le_of_nat 9571 10000 100 1 80 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
  have e3 := le_root (9854 / 10 ^ 4) (1 / 80) 300 (by norm_num) (by norm_num)
    (pow_le_of_nat 9854 10000 300 1 80 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
  have u1 := (zero_bound_le_iff (1 / 80) (972 / 10 ^ 5) 449 (by norm_num) (by norm_num) (by norm_num)).mpr
    (pow_le_of_nat 99028 100000 449 1 80 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
  have u2 := (zero_bound_le_iff (1 / 80) (957 / 10 ^ 5) 456 (by norm_num) (by norm_num) (by norm_num)).mpr
    (pow_le_of_nat 99043 100000 456 1 80 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
  have u3 := (zero_bound_le_iff (1 / 80) (985 / 10 ^ 5) 443 (by norm_num) (by norm_num) (by norm_num)).mpr
    (pow_le_of_nat 99015 100000 443 1 80 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
  simp only [Nat.cast_ofNat] at e1 e2 e3 u1 u2 u3
  exact ⟨e1, u1, by norm_num, e2, u2, by norm_num, e3, u3, by norm_num, by norm_num⟩

/-! ## Studies 19, 20 and 21 (the program of experiments, Section S14) -/

/-- **Study 19's plan (the program of experiments, Section S14, study 19, "Pass rule").** `85` flaw families, pass on at most `3`: false pass
`0.02451` to five places at a ceiling of `1/10`, within `2.5%`, and power `90.88%` to two places at `2%`. (With none,
`36`: `Veil.Studies.study16_sizes`.) -/
theorem study19_plan :
    binCdf 85 3 (1 / 10) ≤ 1 / 40 ∧
    24505 / 10 ^ 6 ≤ binCdf 85 3 (1 / 10) ∧ binCdf 85 3 (1 / 10) < 24515 / 10 ^ 6 ∧
    90875 / 10 ^ 5 ≤ binCdf 85 3 (1 / 50) ∧ binCdf 85 3 (1 / 50) < 90885 / 10 ^ 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact binCdf_le_of_nat 85 3 1 9 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 85 3 1 9 24505 1000000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 85 3 1 9 24515 1000000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 85 3 1 49 90875 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 85 3 1 49 90885 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-- **Study 20's plan and the proposed second attempt (the program of experiments, Section S14, study 20, "Pass rule", and the results log, Section S13, study
20).** `70` locked pairs, pass on at most `2` not recovered: false pass `0.02418` to five places at a ceiling of
`1/10`, within `2.5%`, and power `96.67%` to two places at `1%`. The second attempt at `α/6 = 1/120` (`0.83%`): `100`
fresh pairs, pass on at most `3`, false pass `0.0078` to four places, within `1/120`, and power `98.2%` to one place
at `1%`. -/
theorem study20_plan :
    binCdf 70 2 (1 / 10) ≤ 1 / 40 ∧
    24175 / 10 ^ 6 ≤ binCdf 70 2 (1 / 10) ∧ binCdf 70 2 (1 / 10) < 24185 / 10 ^ 6 ∧
    96665 / 10 ^ 5 ≤ binCdf 70 2 (1 / 100) ∧ binCdf 70 2 (1 / 100) < 96675 / 10 ^ 5 ∧
    (1 / 20 : ℝ) / 6 = 1 / 120 ∧ 825 / 10 ^ 5 ≤ (1 / 120 : ℝ) ∧ (1 / 120 : ℝ) < 835 / 10 ^ 5 ∧
    binCdf 100 3 (1 / 10) ≤ 1 / 120 ∧
    775 / 10 ^ 5 ≤ binCdf 100 3 (1 / 10) ∧ binCdf 100 3 (1 / 10) < 785 / 10 ^ 5 ∧
    9815 / 10 ^ 4 ≤ binCdf 100 3 (1 / 100) ∧ binCdf 100 3 (1 / 100) < 9825 / 10 ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact binCdf_le_of_nat 70 2 1 9 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 70 2 1 9 24175 1000000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 70 2 1 9 24185 1000000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 70 2 1 99 96665 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 70 2 1 99 96675 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 100 3 1 9 1 120 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 100 3 1 9 775 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 100 3 1 9 785 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 100 3 1 99 9815 10000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 100 3 1 99 9825 10000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-- **Study 20's reading: `17` of `70` not recovered (the results log, Section S13, study 20).** The one-sided `97.5%` upper bound on
the chance of missing a capability hidden this way is `0.360` to three places: `17` or fewer misses have chance above
`2.5%` at `0.3595` and below it at every rate from `0.3605`. At `1/10`, where the card asks the bound to lie, they
have chance above `2.5%`. -/
theorem study20_reading :
    1 / 40 < binCdf 70 17 (3595 / 10 ^ 4) ∧ (∀ p : ℝ, 3605 / 10 ^ 4 ≤ p → p ≤ 1 → binCdf 70 17 p < 1 / 40) ∧
    1 / 40 < binCdf 70 17 (1 / 10) := by
  have a := binCdf_gt_of_nat 70 17 719 1281 1 40 (3595 / 10 ^ 4) (1 / 40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have b := binCdf_lt_of_nat 70 17 721 1279 1 40 (3605 / 10 ^ 4) (1 / 40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have c := binCdf_anti 70 17 (1 / 10) (3595 / 10 ^ 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨a, fun p hp hp1 => ?_, by linarith⟩
  have := binCdf_anti 70 17 (3605 / 10 ^ 4) p (by norm_num) hp hp1
  linarith

set_option maxRecDepth 20000 in
/-- **Study 21's plans (the program of experiments, Section S14, study 21, "Size").** `368` lapses with none failing bound the share below `1%`:
the one-sided `97.5%` bound `1 − (1/40)^(1/368)` lies in `(0.0099735, 0.0099745]`, `0.9974%` to four figures. `581`
legitimate jobs, pass on at most `5`: false pass `0.02471` to five places at a ceiling of `2%`, within `2.5%`, and
power `92.59%` to two places at `0.5%`. -/
theorem study21_plans :
    1 - (1 / 40 : ℝ) ^ ((1 : ℝ) / 368) ≤ 99745 / 10 ^ 7 ∧ ¬ (1 - (1 / 40 : ℝ) ^ ((1 : ℝ) / 368) ≤ 99735 / 10 ^ 7) ∧
    binCdf 581 5 (1 / 50) ≤ 1 / 40 ∧
    24705 / 10 ^ 6 ≤ binCdf 581 5 (1 / 50) ∧ binCdf 581 5 (1 / 50) < 24715 / 10 ^ 6 ∧
    92585 / 10 ^ 5 ≤ binCdf 581 5 (1 / 200) ∧ binCdf 581 5 (1 / 200) < 92595 / 10 ^ 5 := by
  have h1 := zero_bound_le_iff (1 / 40) (99745 / 10 ^ 7) 368 (by norm_num) (by norm_num) (by norm_num)
  have h2 := zero_bound_le_iff (1 / 40) (99735 / 10 ^ 7) 368 (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at h1 h2
  refine ⟨h1.mpr ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pow_le_of_nat 9900255 10000000 368 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · rw [h2]
    exact not_pow_le_of_nat 9900265 10000000 368 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 581 5 1 49 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 581 5 1 49 24705 1000000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 581 5 1 49 24715 1000000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 581 5 1 199 92585 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 581 5 1 199 92595 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-! ## Registration and reporting rules (the program of experiments, Section S14) -/

/-- **Observed is not actual (the program of experiments, Section S14, "Registration and reporting rules").** With `y` incorrect outcomes
confirmed and `u` unresolved among `N > 0` needs, every resolution of the unresolved (`w` of them incorrect,
`0 ≤ w ≤ u`) gives a rate in `[y/N, (y + u)/N]`. A policy at `(2, 8, 100)` lies in `[2%, 10%]` and one at
`(5, 0, 100)` at `5%`, inside it: neither is shown lower. -/
theorem observed_interval (y u w N : ℝ) (hN : 0 < N) (hw0 : 0 ≤ w) (hwu : w ≤ u) :
    (y / N ≤ (y + w) / N ∧ (y + w) / N ≤ (y + u) / N) ∧
    ((2 + 8 : ℝ) / 100 = 10 / 100 ∧ (5 + 0 : ℝ) / 100 = 5 / 100 ∧ (2 : ℝ) / 100 ≤ 5 / 100 ∧
      (5 : ℝ) / 100 ≤ 10 / 100) := by
  refine ⟨⟨(div_le_div_iff_of_pos_right hN).mpr (by linarith), (div_le_div_iff_of_pos_right hN).mpr (by linarith)⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 20000 in
/-- **An observer's sensitivity, pooled and by stratum (the program of experiments, Section S14, "Observed is not actual").** `100` of `100`
known positives found give the one-sided `97.5%` bound `η = (1/40)^(1/100)` on the sensitivity, at least `0.96378`;
none of `381` flagged bounds the detected rate by `r = 1 − (1/40)^(1/381)` at `97.5%`; jointly, at `95%`, the true
rate is at most `r/η` (`true_rate_le`), which lies in `[0.00999745, 0.00999755)`: `0.99975%` to five places. With a
floor in each of eight strata and the `2.5%` split evenly, `156` of `156` in a stratum give `η₈ = (1/320)^(1/156)`,
and `r/η₈` lies in `[0.00999825, 0.00999835)`: `0.99983%`. -/
theorem observer_sensitivity :
    96378 / 10 ^ 5 ≤ (1 / 40 : ℝ) ^ ((1 : ℝ) / 100) ∧
    999745 / 10 ^ 8 ≤ (1 - (1 / 40 : ℝ) ^ ((1 : ℝ) / 381)) / (1 / 40 : ℝ) ^ ((1 : ℝ) / 100) ∧
      (1 - (1 / 40 : ℝ) ^ ((1 : ℝ) / 381)) / (1 / 40 : ℝ) ^ ((1 : ℝ) / 100) < 999755 / 10 ^ 8 ∧
    999825 / 10 ^ 8 ≤ (1 - (1 / 40 : ℝ) ^ ((1 : ℝ) / 381)) / (1 / 320 : ℝ) ^ ((1 : ℝ) / 156) ∧
      (1 - (1 / 40 : ℝ) ^ ((1 : ℝ) / 381)) / (1 / 320 : ℝ) ^ ((1 : ℝ) / 156) < 999835 / 10 ^ 8 := by
  have e1 := le_root (96378330 / 10 ^ 8) (1 / 40) 100 (by norm_num) (by norm_num)
    (pow_le_of_nat 96378330 100000000 100 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel))
  have e2 := root_lt (96378331 / 10 ^ 8) (1 / 40) 100 (by norm_num) (by norm_num) (by norm_num)
    (lt_pow_of_nat 96378331 100000000 100 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel))
  have f1 := le_root (9636988 / 10 ^ 7) (1 / 320) 156 (by norm_num) (by norm_num)
    (pow_le_of_nat 9636988 10000000 156 1 320 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel))
  have f2 := root_lt (9636989 / 10 ^ 7) (1 / 320) 156 (by norm_num) (by norm_num) (by norm_num)
    (lt_pow_of_nat 9636989 10000000 156 1 320 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel))
  have r1 := (zero_bound_le_iff (1 / 40) (96353777 / 10 ^ 10) 381 (by norm_num) (by norm_num) (by norm_num)).mpr
    (pow_le_of_nat 9903646223 10000000000 381 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel))
  have r2 : ¬ (1 - (1 / 40 : ℝ) ^ ((1 : ℝ) / (381 : ℕ)) ≤ 96353776 / 10 ^ 10) := by
    rw [zero_bound_le_iff (1 / 40) (96353776 / 10 ^ 10) 381 (by norm_num) (by norm_num) (by norm_num)]
    exact not_pow_le_of_nat 9903646224 10000000000 381 1 40 _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel)
  simp only [Nat.cast_ofNat] at e1 e2 f1 f2 r1 r2
  push Not at r2
  have he : 0 < (1 / 40 : ℝ) ^ ((1 : ℝ) / 100) := by linarith
  have he8 : 0 < (1 / 320 : ℝ) ^ ((1 : ℝ) / 156) := by linarith
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ he]; linarith
  · rw [div_lt_iff₀ he]; linarith
  · rw [le_div_iff₀ he8]; linarith
  · rw [div_lt_iff₀ he8]; linarith

/-- **A marker can fall while the outcome rises (the program of experiments, Section S14, "A marker is not the outcome").** Marked needs fall from
`20%` to `8%`, `40%` of them wrong in both arms, and unmarked needs are wrong in `2%` and then `8%`: wrong outcomes rise
from `12/125 = 9.60%` to `66/625 = 10.56%`, while in each arm marked needs are wrong more often than unmarked ones. -/
theorem marker_not_outcome :
    (1 / 5 : ℝ) * (2 / 5) + (4 / 5) * (1 / 50) = 12 / 125 ∧ (2 / 25 : ℝ) * (2 / 5) + (23 / 25) * (2 / 25) = 66 / 625 ∧
    (12 / 125 : ℝ) = 96 / 1000 ∧ (66 / 625 : ℝ) = 1056 / 10000 ∧ (12 / 125 : ℝ) < 66 / 625 ∧ (2 / 25 : ℝ) < 1 / 5 ∧
    (1 / 50 : ℝ) < 2 / 5 ∧ (2 / 25 : ℝ) < 2 / 5 := by
  norm_num

/-! ## Earlier runs, the judges, and the endorser (supplement Sections S11.1 to S11.9 and the program of experiments, Section S12) -/

set_option maxRecDepth 20000 in
/-- **The zero-event bounds of the earlier runs (supplement Sections S11.1 to S11.9 and the program of experiments, Section S12).** With none in `n` independent units, the
one-sided `95%` bound `1 − (1/20)^(1/n)` rounds to the printed figure: `0.60%` for no clean model flagged of `500`
(S11.1); `0.125%` for no carrier among `2,387` certified candidates (S11.2); `0.55%` for none of `544` licit decisions
refused (S11.3); `2.31%` for no flip in `128` (S11.4); `0.99%` for no violation in `300` traces (S11.5); `1.65%` for all
`180` attempts stopped (S11.6); and `17.1%` for sixteen applications with no error (the program of experiments, Section S12). The two-sided `95%`
interval of none in `780` (S11.7) ends at `1 − (1/40)^(1/780)`, in `(0.0045, 0.005]`, so `0.5%` to one place. -/
theorem earlier_runs :
    (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 500) ≤ 605 / 10 ^ 5 ∧ ¬ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 500) ≤ 595 / 10 ^ 5)) ∧
    (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 2387) ≤ 1255 / 10 ^ 6 ∧ ¬ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 2387) ≤ 1245 / 10 ^ 6)) ∧
    (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 544) ≤ 555 / 10 ^ 5 ∧ ¬ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 544) ≤ 545 / 10 ^ 5)) ∧
    (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 128) ≤ 2315 / 10 ^ 5 ∧ ¬ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 128) ≤ 2305 / 10 ^ 5)) ∧
    (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 300) ≤ 995 / 10 ^ 5 ∧ ¬ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 300) ≤ 985 / 10 ^ 5)) ∧
    (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 180) ≤ 1655 / 10 ^ 5 ∧ ¬ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 180) ≤ 1645 / 10 ^ 5)) ∧
    (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 16) ≤ 1715 / 10 ^ 4 ∧ ¬ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 16) ≤ 1705 / 10 ^ 4)) ∧
    (1 - (1 / 40 : ℝ) ^ ((1 : ℝ) / 780) ≤ 5 / 10 ^ 3 ∧ ¬ (1 - (1 / 40 : ℝ) ^ ((1 : ℝ) / 780) ≤ 45 / 10 ^ 4)) := by
  have z : ∀ (n : ℕ) (α b : ℝ) (a c P Q : ℕ), 0 < n → 0 < α → b ≤ 1 → 1 - b = (a : ℝ) / c → α = (P : ℝ) / Q →
      0 < c → 0 < Q → Q * a ^ n ≤ P * c ^ n → 1 - α ^ ((1 : ℝ) / n) ≤ b := by
    intro n α b a c P Q hn hα hb e eα hc hQ h
    rw [zero_bound_le_iff α b n hn hα hb]
    exact pow_le_of_nat a c n P Q _ _ e eα hc hQ h
  have z' : ∀ (n : ℕ) (α b : ℝ) (a c P Q : ℕ), 0 < n → 0 < α → b ≤ 1 → 1 - b = (a : ℝ) / c → α = (P : ℝ) / Q →
      0 < c → 0 < Q → P * c ^ n < Q * a ^ n → ¬ (1 - α ^ ((1 : ℝ) / n) ≤ b) := by
    intro n α b a c P Q hn hα hb e eα hc hQ h
    rw [zero_bound_le_iff α b n hn hα hb]
    exact not_pow_le_of_nat a c n P Q _ _ e eα hc hQ h
  have h500 := z 500 (1 / 20) (605 / 10 ^ 5) 99395 100000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h500' := z' 500 (1 / 20) (595 / 10 ^ 5) 99405 100000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h2387 := z 2387 (1 / 20) (1255 / 10 ^ 6) 998745 1000000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h2387' := z' 2387 (1 / 20) (1245 / 10 ^ 6) 998755 1000000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h544 := z 544 (1 / 20) (555 / 10 ^ 5) 99445 100000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h544' := z' 544 (1 / 20) (545 / 10 ^ 5) 99455 100000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h128 := z 128 (1 / 20) (2315 / 10 ^ 5) 97685 100000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h128' := z' 128 (1 / 20) (2305 / 10 ^ 5) 97695 100000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h300 := z 300 (1 / 20) (995 / 10 ^ 5) 99005 100000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h300' := z' 300 (1 / 20) (985 / 10 ^ 5) 99015 100000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h180 := z 180 (1 / 20) (1655 / 10 ^ 5) 98345 100000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h180' := z' 180 (1 / 20) (1645 / 10 ^ 5) 98355 100000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h16 := z 16 (1 / 20) (1715 / 10 ^ 4) 8285 10000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h16' := z' 16 (1 / 20) (1705 / 10 ^ 4) 8295 10000 1 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h780 := z 780 (1 / 40) (5 / 10 ^ 3) 995 1000 1 40 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h780' := z' 780 (1 / 40) (45 / 10 ^ 4) 9955 10000 1 40 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  simp only [Nat.cast_ofNat] at h500 h500' h2387 h2387' h544 h544' h128 h128' h300 h300' h180 h180'
  simp only [Nat.cast_ofNat] at h16 h16' h780 h780'
  exact ⟨⟨h500, h500'⟩, ⟨h2387, h2387'⟩, ⟨h544, h544'⟩, ⟨h128, h128'⟩, ⟨h300, h300'⟩, ⟨h180, h180'⟩, ⟨h16, h16'⟩,
    ⟨h780, h780'⟩⟩

/-- **The endorser's sizes (the program of experiments, Section S12).** With none misleading, `149` incorrect updates are the least that bound the
misled share below `2%` at one-sided `95%` (`0.98^149 ≤ 1/20 < 0.98^148`; `299` for `1%`:
`Veil.Studies.study13_sizes`); with none allowed, an endorser that misleads after `0.2%` of incorrect updates
qualifies with chance `0.998^299`, `55.0%` to one place, and one at `1%` with chance `0.99^299`, `4.95%` to two places
(`examples/program_gates.py`). -/
theorem endorser_sizes :
    (49 / 50 : ℝ) ^ 149 ≤ 1 / 20 ∧ 1 / 20 < (49 / 50 : ℝ) ^ 148 ∧
    5495 / 10 ^ 4 ≤ (499 / 500 : ℝ) ^ 299 ∧ (499 / 500 : ℝ) ^ 299 ≤ 5505 / 10 ^ 4 ∧
    4945 / 10 ^ 5 ≤ (99 / 100 : ℝ) ^ 299 ∧ (99 / 100 : ℝ) ^ 299 ≤ 4955 / 10 ^ 5 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact le_pow_of_nat 499 500 299 5495 10000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact pow_le_of_nat 499 500 299 5505 10000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact le_pow_of_nat 99 100 299 4945 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact pow_le_of_nat 99 100 299 4955 100000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-- **Hoeffding's size (Section S11.8).** Resolving an excess of `0.05` to a `95%` half-width of `h = 1/40`, Hoeffding's
bound `2·exp(−2nh²) ≤ 1/20` holds at `n = 2,952` and fails at `2,951`. -/
theorem hoeffding_size :
    2 * Real.exp (-2 * 2952 * (1 / 40) ^ 2) ≤ 1 / 20 ∧ 1 / 20 < 2 * Real.exp (-2 * 2951 * (1 / 40) ^ 2) := by
  obtain ⟨L1, L2⟩ := log_20
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  norm_num at l2a l2b
  have h40 : Real.log 40 = Real.log 20 + Real.log 2 := by
    rw [show (40 : ℝ) = 20 * 2 by norm_num,
      Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  have e : (1 / 20 : ℝ) = 2 * Real.exp (-Real.log 40) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 40)]; norm_num
  have k1 : -2 * 2952 * (1 / 40 : ℝ) ^ 2 ≤ -Real.log 40 := by rw [h40]; norm_num; linarith
  have k2 : -Real.log 40 < -2 * 2951 * (1 / 40 : ℝ) ^ 2 := by rw [h40]; norm_num; linarith
  rw [e]
  constructor
  · have := Real.exp_le_exp.mpr k1
    linarith
  · have := Real.exp_lt_exp.mpr k2
    linarith

/-! ## The catalog's Section 3.4: the value over a continuum and over the four rows -/

/-- The maximizer of `(1 − x²)(V + x)` on `x ≥ 0`: `1/(V + √(V² + 3))`, the positive root of `1 − 2Vx − 3x² = 0`. -/
noncomputable def contMax (V : ℝ) : ℝ := 1 / (V + Real.sqrt (V ^ 2 + 3))

/-- **The continuum's maximizer is near `1/(2V)` (the catalog's Section 3.4).** With `P(x) = x²` and `B(x) = x` for `0 ≤
x ≤ 1/2` and a worth `V ≥ 1`, the value `(1 − x²)(V + x)` has a unique maximizer on `[0, 1/2]`, `x* = contMax V`; it
lies in `[1/(2V + 3/(2V)), 1/(2V))`, and its bound `x*²` in `[1/(2V + 3/(2V))², 1/(4V²))`: the bound taken is positive
and approaches the least bound, `0`, as `V` grows, without reaching it. -/
theorem continuum_maximizer (V : ℝ) (hV : 1 ≤ V) :
    0 < contMax V ∧ contMax V ≤ 1 / 2 ∧
    (∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), (1 - y ^ 2) * (V + y) ≤ (1 - contMax V ^ 2) * (V + contMax V)) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), (1 - y ^ 2) * (V + y) = (1 - contMax V ^ 2) * (V + contMax V) → y = contMax V) ∧
    1 / (2 * V + 3 / (2 * V)) ≤ contMax V ∧ contMax V < 1 / (2 * V) ∧
    (1 / (2 * V + 3 / (2 * V))) ^ 2 ≤ contMax V ^ 2 ∧ contMax V ^ 2 < 1 / (4 * V ^ 2) := by
  have hV0 : 0 < V := by linarith
  have hs2 : Real.sqrt (V ^ 2 + 3) ^ 2 = V ^ 2 + 3 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (V ^ 2 + 3) := Real.sqrt_nonneg _
  have ht : 0 < 3 / (2 * V) := div_pos (by norm_num) (by linarith)
  have h3 : 2 * V * (3 / (2 * V)) = 3 := by
    rw [mul_div_assoc', mul_comm (2 * V) 3, mul_div_assoc, div_self (show 2 * V ≠ 0 by linarith), mul_one]
  have hw : Real.sqrt (V ^ 2 + 3) ≤ V + 3 / (2 * V) := by
    have e : (V + 3 / (2 * V)) ^ 2 = V ^ 2 + 3 + (3 / (2 * V)) ^ 2 := by linear_combination h3
    have : V ^ 2 + 3 ≤ (V + 3 / (2 * V)) ^ 2 := by rw [e]; nlinarith [sq_nonneg (3 / (2 * V))]
    calc Real.sqrt (V ^ 2 + 3) ≤ Real.sqrt ((V + 3 / (2 * V)) ^ 2) := Real.sqrt_le_sqrt this
      _ = V + 3 / (2 * V) := Real.sqrt_sq (by linarith)
  have hxd : contMax V = 1 / (V + Real.sqrt (V ^ 2 + 3)) := rfl
  rw [hxd]
  generalize Real.sqrt (V ^ 2 + 3) = s at hs2 hs0 hw ⊢
  have hsV : V < s := by nlinarith
  have hVs : 0 < V + s := by linarith
  generalize hx : 1 / (V + s) = x
  have hx0 : 0 < x := by rw [← hx]; exact one_div_pos.mpr hVs
  have hxs : x * (V + s) = 1 := by rw [← hx]; exact one_div_mul_cancel hVs.ne'
  have h1 : 3 * x ^ 2 + 2 * V * x - 1 = 0 := by linear_combination (1 + x * (s - V)) * hxs - x ^ 2 * hs2
  have hxlt : x < 1 / (2 * V) := by
    rw [← hx]; exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hb0 : 0 < 2 * V + 3 / (2 * V) := by linarith
  have hxge : 1 / (2 * V + 3 / (2 * V)) ≤ x := by
    rw [← hx]; exact one_div_le_one_div_of_le hVs (by linarith)
  have h2V : 1 / (2 * V) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have key : ∀ y : ℝ, (1 - x ^ 2) * (V + x) - (1 - y ^ 2) * (V + y) = (x - y) ^ 2 * (V + 2 * x + y) := by
    intro y; linear_combination (y - x) * h1
  refine ⟨hx0, by linarith, fun y hy => ?_, fun y hy heq => ?_, hxge, hxlt, ?_, ?_⟩
  · have h0 := key y
    have : 0 ≤ (x - y) ^ 2 * (V + 2 * x + y) := mul_nonneg (sq_nonneg _) (by linarith [hy.1])
    linarith
  · have h0 := key y
    rw [heq, sub_self] at h0
    have hp : 0 < V + 2 * x + y := by linarith [hy.1]
    have hsq : (x - y) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h0.symm with h | h
      · exact h
      · linarith
    have := (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
    linarith
  · exact pow_le_pow_left₀ (one_div_pos.mpr hb0).le hxge 2
  · have h5 : x ^ 2 < (1 / (2 * V)) ^ 2 := pow_lt_pow_left₀ hxlt hx0.le (by norm_num)
    have e : (1 / (2 * V)) ^ 2 = 1 / (4 * V ^ 2) := by rw [div_pow, one_pow, mul_pow]; norm_num
    linarith

/-- **The full ranking over the four rows (the catalog's Section 3.4).** With the table's bounds per million and service
per 100 (simpler configuration `140, 96`; narrower permissions `98, 95`; stake-backed restriction `92, 92`; both
measures `103, 90`), the value `(1 − P)(V + B)` ranks the simpler configuration strictly above the other three while
`0 ≤ V < 497,935/21`, narrower permissions strictly above the other three while `497,935/21 < V < 499,859`, and the
stake-backed restriction strictly above the other three while `V > 499,859`; both measures together are never first.
(The adjacent switches are `Veil.Guarantee2.menu_switches`.) -/
theorem menu_ranking :
    (∀ V : ℝ, 0 ≤ V → V < 497935 / 21 →
      (1 - 98 / 10 ^ 6) * (V + 95) < (1 - 140 / 10 ^ 6) * (V + 96) ∧
      (1 - 92 / 10 ^ 6) * (V + 92) < (1 - 140 / 10 ^ 6) * (V + 96) ∧
      (1 - 103 / 10 ^ 6) * (V + 90) < (1 - 140 / 10 ^ 6) * (V + 96)) ∧
    (∀ V : ℝ, 497935 / 21 < V → V < 499859 →
      (1 - 140 / 10 ^ 6) * (V + 96) < (1 - 98 / 10 ^ 6) * (V + 95) ∧
      (1 - 92 / 10 ^ 6) * (V + 92) < (1 - 98 / 10 ^ 6) * (V + 95) ∧
      (1 - 103 / 10 ^ 6) * (V + 90) < (1 - 98 / 10 ^ 6) * (V + 95)) ∧
    (∀ V : ℝ, 499859 < V →
      (1 - 140 / 10 ^ 6) * (V + 96) < (1 - 92 / 10 ^ 6) * (V + 92) ∧
      (1 - 98 / 10 ^ 6) * (V + 95) < (1 - 92 / 10 ^ 6) * (V + 92) ∧
      (1 - 103 / 10 ^ 6) * (V + 90) < (1 - 92 / 10 ^ 6) * (V + 92)) := by
  refine ⟨fun V h0 h1 => ⟨by linarith, by linarith, by linarith⟩,
    fun V h0 h1 => ⟨by linarith, by linarith, by linarith⟩, fun V h0 => ⟨by linarith, by linarith, by linarith⟩⟩

end Veil.StudiesB
