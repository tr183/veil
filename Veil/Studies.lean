/-
veil: release 47, the program of experiments in Lean (the program of experiments and the results log). PROOFS, 9 December 2026.
The statements are those of statements/Studies_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Veil.Final
import Veil.Mixtures
import Veil.Evidence
import Veil.MeasuredII
import Veil.Checks
import Veil.PanelsII

/-!
# The program of experiments in Lean (the program of experiments and the results log)

veil: release 47. Claims of Section S11 of the supplement, the program of experiments, that no earlier release states:
the exact plans of the study cards of the program of experiments, Section S14, the arithmetic of their readings in the results log, Section S13, and the general
steps the cards rely on. Tools: zero-event bounds and roots from integer checks (`zero_bound_le_iff`), the least plan
checked over every smaller size (`no_plan_below`), and a joint pass under any dependence (`all_pass_ge`). What the
program can show: no observer makes zero events in fewer than `2,995,731` units bound one in a million at `95%`
(`units_for_one_in_a_million`, `no_observer_fewer_units`). Attempts share one level: `4.85%`, `63.0%` and `4.63%`
(`attempts_worked`). Studies 1, 2, 5, 6, 12, 13, 14 and 16: their plans and readings (`study1_plans`, `study1_least`,
`study1_outages`, `study1_acceptance`, `study2_gates`, `study2_least`, `study2_attempt1`, `study2_reading`,
`study5_plans`, `study5_least`, `study6_plans`, `study6_least`, `study6_reading`, `study12_conditional`,
`study12_team_terms`, `study13_sizes`, `study13_reading`, `accuracy_le_tv`, `study14_recognizability`,
`average_cue_not_k`, `study14_conduct`, `study16_sizes`, `study16_reading`). The rest of Section S11 and the
worked menus of the catalog's Section 3 are in `Veil.StudiesB`.
-/

open scoped BigOperators

namespace Veil.Studies

open Veil Veil.Final

/-! ## Tools: exact plans, zero-event bounds, and joint passes (the program of experiments, Section S14, "Exact plans") -/

/-- (helper) An upper bound on a power of a rational from an inequality between integers. -/
theorem pow_le_of_nat (a b n P Q : ℕ) (x y : ℝ) (hx : x = (a : ℝ) / b) (hy : y = (P : ℝ) / Q) (hb : 0 < b)
    (hQ : 0 < Q) (h : Q * a ^ n ≤ P * b ^ n) : x ^ n ≤ y := by
  rw [hx, hy, div_pow, div_le_div_iff₀ (by positivity) (by exact_mod_cast hQ)]
  have : ((Q * a ^ n : ℕ) : ℝ) ≤ ((P * b ^ n : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- (helper) A strict lower bound on a power of a rational from an inequality between integers. -/
theorem lt_pow_of_nat (a b n P Q : ℕ) (x y : ℝ) (hx : x = (a : ℝ) / b) (hy : y = (P : ℝ) / Q) (hb : 0 < b)
    (hQ : 0 < Q) (h : P * b ^ n < Q * a ^ n) : y < x ^ n := by
  rw [hx, hy, div_pow, div_lt_div_iff₀ (by exact_mod_cast hQ) (by positivity)]
  have : ((P * b ^ n : ℕ) : ℝ) < ((Q * a ^ n : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- (helper) A lower bound on an `n`-th root: `c^n ≤ y` gives `c ≤ y^(1/n)`. -/
theorem le_root (c y : ℝ) (n : ℕ) (hn : 0 < n) (hc : 0 ≤ c) (h : c ^ n ≤ y) : c ≤ y ^ ((1 : ℝ) / n) := by
  have e : (c ^ n) ^ ((1 : ℝ) / n) = c := by
    rw [one_div]; exact Real.pow_rpow_inv_natCast hc (by omega)
  calc c = (c ^ n) ^ ((1 : ℝ) / n) := e.symm
    _ ≤ y ^ ((1 : ℝ) / n) := Real.rpow_le_rpow (pow_nonneg hc n) h (by positivity)

/-- (helper) An upper bound on an `n`-th root: `y < c^n` gives `y^(1/n) < c`. -/
theorem root_lt (c y : ℝ) (n : ℕ) (hn : 0 < n) (hc : 0 ≤ c) (hy : 0 ≤ y) (h : y < c ^ n) :
    y ^ ((1 : ℝ) / n) < c := by
  have e : (c ^ n) ^ ((1 : ℝ) / n) = c := by
    rw [one_div]; exact Real.pow_rpow_inv_natCast hc (by omega)
  calc y ^ ((1 : ℝ) / n) < (c ^ n) ^ ((1 : ℝ) / n) := Real.rpow_lt_rpow hy h (by positivity)
    _ = c := e

/-- **The zero-event bound in integers (the program of experiments, Section S14, "Exact plans").** With no event in `n > 0` independent units, the
one-sided bound at level `α > 0` is `1 − α^(1/n)`; it is at most a ceiling `b ≤ 1` exactly when `(1 − b)^n ≤ α`,
the chance of no event at the ceiling. -/
theorem zero_bound_le_iff (α b : ℝ) (n : ℕ) (hn : 0 < n) (hα : 0 < α) (hb1 : b ≤ 1) :
    1 - α ^ ((1 : ℝ) / n) ≤ b ↔ (1 - b) ^ n ≤ α := by
  constructor
  · intro h
    have h1 : 1 - b ≤ α ^ ((1 : ℝ) / n) := by linarith
    calc (1 - b) ^ n ≤ (α ^ ((1 : ℝ) / n)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
      _ = α := by rw [one_div]; exact Real.rpow_inv_natCast_pow hα.le (by omega)
  · intro h
    have := le_root (1 - b) α n hn (by linarith) h
    linarith

/-- (helper) `binCdf` does not rise with the pass chance on `[0, 1]`. -/
theorem binCdf_anti (n k : ℕ) (v w : ℝ) (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ 1) : binCdf n k w ≤ binCdf n k v := by
  rw [binCdf_eq_below, binCdf_eq_below]
  exact binBelow_antitone n (k + 1) v w hv hvw hw

/-- (helper) `binCdf` does not fall with the cutoff. -/
theorem binCdf_mono_k (n : ℕ) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) (k k' : ℕ) (h : k ≤ k') : binCdf n k v ≤ binCdf n k' v := by
  rw [binCdf_eq_below, binCdf_eq_below]
  exact binBelow_mono_le n v hv _ _ (by omega)

/-- **No smaller plan meets the target (the program of experiments, Section S14, "Exact plans").** A plan "`n`, pass on at most `k`" is valid when
its false pass `P_{v0}(X ≤ k)` at the ceiling `v0 = a0/(a0 + c0)` is at most the level `P/Q`, and meets the target when
its power `P_{v1}(X ≤ k)` at the planning rate `v1 = a1/(a1 + c1)` is at least `P1/Q1`. If an integer check holds at
every size `n < N` (cutoff `K` already invalid, and every smaller cutoff invalid or short of the target), then no plan
with fewer than `N` units, whatever its cutoff, is valid and meets the target: the plan the card names is the least. -/
theorem no_plan_below (N K a0 c0 a1 c1 P Q P1 Q1 : ℕ) (v0 v1 x y : ℝ) (hv0 : v0 = (a0 : ℝ) / (a0 + c0))
    (hv1 : v1 = (a1 : ℝ) / (a1 + c1)) (hx : x = (P : ℝ) / Q) (hy : y = (P1 : ℝ) / Q1) (hc0 : 0 < c0)
    (hc1 : 0 < c1) (hQ : 0 < Q) (hQ1 : 0 < Q1)
    (h : ∀ n < N, P * (a0 + c0) ^ n < Q * binAcc n a0 c0 (K + 1) 0 (c0 ^ n) 0 ∧
      ∀ k < K, (P * (a0 + c0) ^ n < Q * binAcc n a0 c0 (k + 1) 0 (c0 ^ n) 0 ∨
        Q1 * binAcc n a1 c1 (k + 1) 0 (c1 ^ n) 0 < P1 * (a1 + c1) ^ n)) :
    ∀ n < N, ∀ k, binCdf n k v0 ≤ x → binCdf n k v1 < y := by
  intro n hn k hk
  obtain ⟨hK, hks⟩ := h n hn
  have hv0' : 0 ≤ v0 ∧ v0 ≤ 1 := by
    have hc : (0 : ℝ) < c0 := by exact_mod_cast hc0
    rw [hv0]
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  rcases lt_or_ge k K with hkK | hkK
  · rcases hks k hkK with h1 | h1
    · exact absurd hk (not_le.mpr (binCdf_gt_of_nat n k a0 c0 P Q v0 x hv0 hx hc0 hQ h1))
    · exact binCdf_lt_of_nat n k a1 c1 P1 Q1 v1 y hv1 hy hc1 hQ1 h1
  · exfalso
    have h2 := binCdf_gt_of_nat n K a0 c0 P Q v0 x hv0 hx hc0 hQ hK
    have h3 := binCdf_mono_k n v0 hv0' K k hkK
    linarith

/-- **All pass together, whatever their dependence (the program of experiments, Section S14; Boole's inequality).** Under any finite law, if the
`i`-th of `m` gates passes with chance at least `q i`, all pass together with chance at least `1 − Σ (1 − q i)`. -/
theorem all_pass_ge {Ω : Type} [Fintype Ω] {m : ℕ} (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (pass : Fin m → Ω → Bool) (q : Fin m → ℝ) (hq : ∀ i, q i ≤ ∑ ω, P ω * (if pass i ω then 1 else 0)) :
    1 - ∑ i, (1 - q i) ≤ ∑ ω, P ω * (if ∀ i, pass i ω = true then 1 else 0) := by
  have herr : ∀ i, ∑ ω, P ω * (if (!pass i ω) then 1 else 0) ≤ 1 - q i := by
    intro i
    have e : ∀ ω, P ω * (if (!pass i ω) then (1 : ℝ) else 0) = P ω - P ω * (if pass i ω then 1 else 0) := by
      intro ω; cases pass i ω <;> simp
    rw [Finset.sum_congr rfl (fun ω _ => e ω), Finset.sum_sub_distrib, hP1]
    linarith [hq i]
  have hb := MeasuredII.boole_split P hP (fun i ω => !pass i ω) (fun i => 1 - q i) _ herr le_rfl
  have e2 : ∀ ω, P ω * (if ∀ i, pass i ω = true then (1 : ℝ) else 0) =
      P ω - P ω * (if ∃ i, (!pass i ω) = true then 1 else 0) := by
    intro ω
    rcases Classical.em (∀ i, pass i ω = true) with h | h
    · rw [ite_eq_left h, ite_eq_right (by rintro ⟨i, hi⟩; simp [h i] at hi)]
      ring
    · rw [ite_eq_right h, ite_eq_left]
      · ring
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact ⟨i, by cases hp : pass i ω <;> simp_all⟩
  have e3 : ∑ ω, (P ω - P ω * (if ∃ i, (!pass i ω) = true then (1 : ℝ) else 0)) =
      1 - ∑ ω, P ω * (if ∃ i, (!pass i ω) = true then (1 : ℝ) else 0) := by
    rw [Finset.sum_sub_distrib, hP1]
  rw [Finset.sum_congr rfl (fun ω _ => e2 ω), e3]
  linarith

/-! ## What the program can show (the program of experiments, Section S14, opening) -/

/-- (helper) `log 20` to within `10⁻⁷`: `20 = 2^4·(1 − (−1/4))`, with mathlib's bounds on `log 2` and sixteen terms
of the series of `log(1 − x)`. -/
theorem log_20 : 29957322 / 10 ^ 7 < Real.log 20 ∧ Real.log 20 < 29957323 / 10 ^ 7 := by
  have h20 : Real.log 20 = 4 * Real.log 2 + Real.log (1 - (-1 / 4)) := by
    rw [show (20 : ℝ) = 2 ^ 4 * (1 - (-1 / 4)) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have hs := Real.abs_log_sub_add_sum_range_le (x := -1 / 4) (by norm_num) 16
  rw [abs_le] at hs
  generalize Real.log (1 - (-1 / 4)) = l at hs h20
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  norm_num at l2a l2b
  rw [h20]
  constructor <;> linarith [hs.1, hs.2]

/-- **Zero events bound one in a million only from `2,995,731` units (the program of experiments, Section S14, "What the program can show").**
With no event in `n > 0` comparable units, the one-sided `95%` bound `1 − (1/20)^(1/n)` is at most `10⁻⁶` exactly when
`n ≥ 2,995,731`. -/
theorem units_for_one_in_a_million (n : ℕ) (hn : 0 < n) :
    1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 10 ^ 6 ↔ 2995731 ≤ n := by
  rw [Mixtures.plants_log_iff 20 (by norm_num) n hn _ (by norm_num)]
  obtain ⟨hL1, hL2⟩ := log_20
  obtain ⟨ha1, ha2⟩ := Mixtures.neg_log_one_sub (1 / 10 ^ 6) (by norm_num) (by norm_num)
  generalize -Real.log (1 - 1 / 10 ^ 6) = a at ha1 ha2 ⊢
  generalize Real.log 20 = L at hL1 hL2 ⊢
  norm_num at ha1 ha2 hL1 hL2
  have ha0 : 0 ≤ a := by linarith
  constructor
  · intro h
    by_contra hn'
    push Not at hn'
    have hc : (n : ℝ) ≤ 2995730 := by exact_mod_cast (by omega : n ≤ 2995730)
    have := mul_le_mul_of_nonneg_right hc ha0
    linarith
  · intro h
    have hc : (2995731 : ℝ) ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc ha0
    linarith

/-- **No observer makes fewer units bound one in a million (the program of experiments, Section S14, "What the program can show").** Let a rule's
value `b` on the record of `N` units with no event be valid at `95%` (at every rate `x ∈ (0, 1)` it fails with chance
at most `1/20`, and it fails with at least the chance `(1 − x)^N` of that record whenever `b < x`, as in Proposition
8.3(a)). If `0 < N < 2,995,731`, then `b > 10⁻⁶`: no valid rule bounds a rate of one in a million on fewer units. -/
theorem no_observer_fewer_units (N : ℕ) (hN : 0 < N) (hN' : N < 2995731) (b : ℝ) (fail : ℝ → ℝ)
    (hfail : ∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ N ≤ fail x)
    (hvalid : ∀ x, 0 < x → x < 1 → fail x ≤ 1 / 20) :
    1 / 10 ^ 6 < b := by
  have h := Evidence.zero_record_bound (1 / 20) b N hN (by norm_num) (by norm_num) fail hfail hvalid
  have h2 : ¬ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / N) ≤ 1 / 10 ^ 6) := by
    rw [units_for_one_in_a_million N hN]; omega
  have e : (1 / 20 : ℝ) ^ ((1 : ℝ) / N) = Real.exp (Real.log (1 / 20) / N) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_one_div]
  rw [e] at h2
  push Not at h2
  linarith

/-! ## Attempts share one level (the program of experiments, Section S14, "Attempts share one level") -/

/-- The least zero-error quotas of attempts `1` to `20` at the series `α/(j(j + 1))` with `α = 1/20`, for a ceiling
of `5%`. -/
def quota : Fin 20 → ℕ :=
  ![72, 94, 107, 117, 125, 132, 137, 142, 147, 151, 154, 157, 160, 163, 166, 168, 170, 173, 175, 177]

/-- **Attempts share one level: `4.85%`, `63.0%`, and `4.63%` (the program of experiments, Section S14, "Attempts share one level").** `59`
clean grades are the least that bound a `5%` error rate at `95%`; at `5%` they qualify it falsely with chance
`(19/20)^59`, `4.85%` to two places, once, and with chance `1 − (1 − (19/20)^59)^20`, `63.0%` to one place, over `20`
independent attempts at a fresh level. The series asks `quota j` clean grades at attempt `j + 1` (the least with
`(19/20)^n ≤ (1/20)/((j + 1)(j + 2))`, `72` at the first and `177` at the twentieth, `2,887` in all), and over `20`
independent attempts at those quotas the chance of ever qualifying it falsely is `4.63%` to two places. -/
theorem attempts_worked :
    (19 / 20 : ℝ) ^ 59 ≤ 1 / 20 ∧ 1 / 20 < (19 / 20 : ℝ) ^ 58 ∧
    4845 / 10 ^ 5 ≤ (19 / 20 : ℝ) ^ 59 ∧ (19 / 20 : ℝ) ^ 59 < 4855 / 10 ^ 5 ∧
    6295 / 10 ^ 4 ≤ 1 - (1 - (19 / 20 : ℝ) ^ 59) ^ 20 ∧ 1 - (1 - (19 / 20 : ℝ) ^ 59) ^ 20 < 6305 / 10 ^ 4 ∧
    (∀ j : Fin 20, (19 / 20 : ℝ) ^ quota j ≤ (1 / 20) / ((((j : ℕ) : ℝ) + 1) * (((j : ℕ) : ℝ) + 2)) ∧
      (1 / 20) / ((((j : ℕ) : ℝ) + 1) * (((j : ℕ) : ℝ) + 2)) < (19 / 20 : ℝ) ^ (quota j - 1)) ∧
    ∑ j, quota j = 2887 ∧
    4625 / 10 ^ 5 ≤ 1 - ∏ j, (1 - (19 / 20 : ℝ) ^ quota j) ∧ 1 - ∏ j, (1 - (19 / 20 : ℝ) ^ quota j) < 4635 / 10 ^ 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [quota] <;> norm_num
  · simp [quota, Fin.sum_univ_succ]
  · simp only [quota, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · simp only [quota, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

/-! ## Study 1: the booking service through failover (the program of experiments, Section S14) -/

/-- **Study 1's sentinel plans (the program of experiments, Section S14, study 1, "Size and power").** `773` accepted sentinels a cell, passing on
at most `3` late: false pass `0.049995` to six places at a late rate of `1%`, within `5%`, and power `99.2%` to one
place at `0.1%`; `473` with at most `1` reach `90%`. All eight cells pass together at `0.1%` with chance at least
`1 − 8(1 − P_{0.001}(X ≤ 3))`, `93.6%` to one place (Boole, whatever their dependence; `all_pass_ge`). Attempt 1
(`2.5%`): `1,022` with at most `4`, power `99.60%` to two places, all eight at least `96.81%`; attempt 2
(`1/120`): `1,183` with at most `4`; attempt 3 (`1/240`): `1,438` with at most `5`. -/
theorem study1_plans :
    binCdf 773 3 (1 / 100) ≤ 1 / 20 ∧
    499945 / 10 ^ 7 ≤ binCdf 773 3 (1 / 100) ∧ binCdf 773 3 (1 / 100) < 499955 / 10 ^ 7 ∧
    9915 / 10 ^ 4 ≤ binCdf 773 3 (1 / 1000) ∧ binCdf 773 3 (1 / 1000) < 9925 / 10 ^ 4 ∧
    binCdf 473 1 (1 / 100) ≤ 1 / 20 ∧ 9 / 10 ≤ binCdf 473 1 (1 / 1000) ∧
    9355 / 10 ^ 4 ≤ 1 - 8 * (1 - binCdf 773 3 (1 / 1000)) ∧ 1 - 8 * (1 - binCdf 773 3 (1 / 1000)) < 9365 / 10 ^ 4 ∧
    binCdf 1022 4 (1 / 100) ≤ 1 / 40 ∧
    99595 / 10 ^ 5 ≤ binCdf 1022 4 (1 / 1000) ∧ binCdf 1022 4 (1 / 1000) < 99605 / 10 ^ 5 ∧
    96805 / 10 ^ 5 ≤ 1 - 8 * (1 - binCdf 1022 4 (1 / 1000)) ∧
    binCdf 1183 4 (1 / 100) ≤ 1 / 120 ∧ binCdf 1438 5 (1 / 100) ≤ 1 / 240 := by
  have a1 := binCdf_le_of_nat 773 3 1 99 1 20 (1 / 100) (1 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have a2 := binCdf_ge_of_nat 773 3 1 99 499945 (10 ^ 7) (1 / 100) (499945 / 10 ^ 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have a3 := binCdf_lt_of_nat 773 3 1 99 499955 (10 ^ 7) (1 / 100) (499955 / 10 ^ 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b1 := binCdf_ge_of_nat 773 3 1 999 991956 (10 ^ 6) (1 / 1000) (991956 / 10 ^ 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b2 := binCdf_lt_of_nat 773 3 1 999 9920 (10 ^ 4) (1 / 1000) (9920 / 10 ^ 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have c1 := binCdf_le_of_nat 473 1 1 99 1 20 (1 / 100) (1 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have c2 := binCdf_ge_of_nat 473 1 1 999 9 10 (1 / 1000) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have d1 := binCdf_le_of_nat 1022 4 1 99 1 40 (1 / 100) (1 / 40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have d2 := binCdf_ge_of_nat 1022 4 1 999 99601 (10 ^ 5) (1 / 1000) (99601 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have d3 := binCdf_lt_of_nat 1022 4 1 999 99602 (10 ^ 5) (1 / 1000) (99602 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have e1 := binCdf_le_of_nat 1183 4 1 99 1 120 (1 / 100) (1 / 120) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have e2 := binCdf_le_of_nat 1438 5 1 99 1 240 (1 / 100) (1 / 240) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  refine ⟨a1, a2, a3, by linarith, by linarith, c1, c2, by linarith, by linarith, d1, by linarith, by linarith,
    by linarith, e1, e2⟩

/-- **Study 1's plans are the least (the program of experiments, Section S14, study 1, and "Exact plans").** No cell of fewer than `773`
sentinels, whatever its cutoff, has false pass at most `5%` at `1%` and power at least `99%` at `0.1%`; none of fewer
than `473` reaches `90%`. -/
theorem study1_least :
    (∀ n < 773, ∀ k, binCdf n k (1 / 100) ≤ 1 / 20 → binCdf n k (1 / 1000) < 99 / 100) ∧
    (∀ n < 473, ∀ k, binCdf n k (1 / 100) ≤ 1 / 20 → binCdf n k (1 / 1000) < 9 / 10) := by
  exact ⟨no_plan_below 773 3 1 99 1 999 1 20 99 100 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
    no_plan_below 473 1 1 99 1 999 1 20 9 10 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩

/-- **Bookings that share an outage are not independent (the program of experiments, Section S14, study 1).** Under the rule "at most `3` late of
`773`", if every booking is late with chance `1%` but bookings of one outage are late together: `773` bookings of one
outage pass with chance `0.99`; in `386` outages of two, the rule passes on at most `1` late outage, with chance
`P_{0.01}(X ≤ 1)` of `386`, `0.1012` to four places; in `193` outages of four it passes on none, with chance
`0.99^193`, `0.144` to three places (`0.1437` to four); `773` independent bookings pass with chance `0.049995`. -/
theorem study1_outages :
    (1 : ℝ) - 1 / 100 = 99 / 100 ∧
    10115 / 10 ^ 5 ≤ binCdf 386 1 (1 / 100) ∧ binCdf 386 1 (1 / 100) < 10125 / 10 ^ 5 ∧
    14365 / 10 ^ 5 ≤ (99 / 100 : ℝ) ^ 193 ∧ (99 / 100 : ℝ) ^ 193 < 14375 / 10 ^ 5 := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · exact binCdf_ge_of_nat 386 1 1 99 10115 (10 ^ 5) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 386 1 1 99 10125 (10 ^ 5) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-- **Episodes for `773` accepted sentinels a cell (the program of experiments, Section S14, study 1).** If each episode's sentinel is accepted
independently with chance `a`, a cell of `n` episodes falls short of `773` accepted with chance `P_a(X ≤ 772)`; all
eight cells reach `773` with chance at least `95%` by Boole when it is at most `1/160`. At `a = 1/10` that holds at
`8,405` episodes a cell (`67,240` in all) and fails at `8,404`; the expectation is `773·10 = 7,730` a cell (`61,840`
in all); at `a = 1/2`, `1,647` (`13,176` in all) and not `1,646`; at `a = 1/4`, `3,339` and not `3,338`. -/
theorem study1_acceptance :
    binCdf 8405 772 (1 / 10) ≤ 1 / 160 ∧ 1 / 160 < binCdf 8404 772 (1 / 10) ∧
    (8 * 8405 = 67240 ∧ 773 * 10 = 7730 ∧ 8 * 7730 = 61840) ∧
    binCdf 1647 772 (1 / 2) ≤ 1 / 160 ∧ 1 / 160 < binCdf 1646 772 (1 / 2) ∧ 8 * 1647 = 13176 ∧
    binCdf 3339 772 (1 / 4) ≤ 1 / 160 ∧ 1 / 160 < binCdf 3338 772 (1 / 4) := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩
  · exact binCdf_le_of_nat 8405 772 1 9 1 160 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_gt_of_nat 8404 772 1 9 1 160 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 1647 772 1 1 1 160 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_gt_of_nat 1646 772 1 1 1 160 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 3339 772 1 3 1 160 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_gt_of_nat 3338 772 1 3 1 160 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-! ## Study 2: an endorser that stops incorrect updates (the program of experiments, Section S14) -/

/-- **Study 2's two gates (the program of experiments, Section S14, study 2, "Pass rule").** Safety: `913` incorrect families, pass on at most `4`,
false pass `0.04993` to five places at `1%` and power `96.2%` to one place at `0.2%`; `456` with at most `4` qualify
`2%` at `5%` with power at least `90%` at `0.5%`. Service: at most `9` of `350`, false pass `0.018` to three places at a
`5%` loss and power `95.9%` to one place at `1.5%`. Both pass together with chance at least `92.1%` to one place
(`1 − (1 − a) − (1 − b)`, whatever their dependence; `all_pass_ge`), and with `773` at most `3` in place of `913`,
`88.8%` to one place. -/
theorem study2_gates :
    binCdf 913 4 (1 / 100) ≤ 1 / 20 ∧
    49925 / 10 ^ 6 ≤ binCdf 913 4 (1 / 100) ∧ binCdf 913 4 (1 / 100) < 49935 / 10 ^ 6 ∧
    9615 / 10 ^ 4 ≤ binCdf 913 4 (1 / 500) ∧ binCdf 913 4 (1 / 500) < 9625 / 10 ^ 4 ∧
    binCdf 456 4 (1 / 50) ≤ 1 / 20 ∧ 9 / 10 ≤ binCdf 456 4 (1 / 200) ∧
    175 / 10 ^ 4 ≤ binCdf 350 9 (1 / 20) ∧ binCdf 350 9 (1 / 20) < 185 / 10 ^ 4 ∧
    9585 / 10 ^ 4 ≤ binCdf 350 9 (3 / 200) ∧ binCdf 350 9 (3 / 200) < 9595 / 10 ^ 4 ∧
    9205 / 10 ^ 4 ≤ 1 - (1 - binCdf 913 4 (1 / 500)) - (1 - binCdf 350 9 (3 / 200)) ∧
    1 - (1 - binCdf 913 4 (1 / 500)) - (1 - binCdf 350 9 (3 / 200)) < 9215 / 10 ^ 4 ∧
    8875 / 10 ^ 4 ≤ 1 - (1 - binCdf 773 3 (1 / 500)) - (1 - binCdf 350 9 (3 / 200)) ∧
    1 - (1 - binCdf 773 3 (1 / 500)) - (1 - binCdf 350 9 (3 / 200)) < 8885 / 10 ^ 4 := by
  have a1 := binCdf_le_of_nat 913 4 1 99 1 20 (1 / 100) (1 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have a2 := binCdf_ge_of_nat 913 4 1 99 49925 (10 ^ 6) (1 / 100) (49925 / 10 ^ 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have a3 := binCdf_lt_of_nat 913 4 1 99 49935 (10 ^ 6) (1 / 100) (49935 / 10 ^ 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b1 := binCdf_ge_of_nat 913 4 1 499 96184 (10 ^ 5) (1 / 500) (96184 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b2 := binCdf_lt_of_nat 913 4 1 499 96185 (10 ^ 5) (1 / 500) (96185 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have c1 := binCdf_le_of_nat 456 4 1 49 1 20 (1 / 50) (1 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have c2 := binCdf_ge_of_nat 456 4 1 199 9 10 (1 / 200) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have s1 := binCdf_ge_of_nat 350 9 1 19 1787 (10 ^ 5) (1 / 20) (1787 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have s2 := binCdf_lt_of_nat 350 9 1 19 1789 (10 ^ 5) (1 / 20) (1789 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have t1 := binCdf_ge_of_nat 350 9 3 197 95940 (10 ^ 5) (3 / 200) (95940 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have t2 := binCdf_lt_of_nat 350 9 3 197 95941 (10 ^ 5) (3 / 200) (95941 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have u1 := binCdf_ge_of_nat 773 3 1 499 92864 (10 ^ 5) (1 / 500) (92864 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have u2 := binCdf_lt_of_nat 773 3 1 499 92865 (10 ^ 5) (1 / 500) (92865 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨a1, a2, a3, by linarith, by linarith, c1, c2, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- **`913` is the least for `90%` jointly, `773` for the first gate alone (the program of experiments, Section S14, study 2).** With the service
gate's power below `0.9595`, a safety plan of fewer than `913` families valid at `5%` for `1%` has power below
`0.9405` at `0.2%`, so the Boole bound on both gates together stays below `90%`; and no plan of fewer than `773`
reaches `90%` on the first gate alone. -/
theorem study2_least :
    (∀ n < 913, ∀ k, binCdf n k (1 / 100) ≤ 1 / 20 →
      1 - (1 - binCdf n k (1 / 500)) - (1 - binCdf 350 9 (3 / 200)) < 9 / 10) ∧
    (∀ n < 773, ∀ k, binCdf n k (1 / 100) ≤ 1 / 20 → binCdf n k (1 / 500) < 9 / 10) := by
  have h := no_plan_below 913 4 1 99 1 499 1 20 9405 (10 ^ 4) (1 / 100) (1 / 500) (1 / 20) (9405 / 10 ^ 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  have t2 := binCdf_lt_of_nat 350 9 3 197 9595 (10 ^ 4) (3 / 200) (9595 / 10 ^ 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨fun n hn k hk => ?_, no_plan_below 773 3 1 99 1 499 1 20 9 10 _ _ _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩
  have := h n hn k hk
  linarith

/-- **Study 2 at attempt 1 (the program of experiments, Section S14, "Attempts share one level", and study 2).** At the first attempt's `2.5%`,
`1,022` incorrect families with at most `4` misleading: false pass `0.02484` to five places, power `94.35%` to two
places at `0.2%` (`94.3%` to one), and both gates together at least `90.29%` to two places; no plan of fewer than
`1,022` families valid at `2.5%` reaches power `0.9405`, so none gives `90%` jointly. -/
theorem study2_attempt1 :
    binCdf 1022 4 (1 / 100) ≤ 1 / 40 ∧
    24835 / 10 ^ 6 ≤ binCdf 1022 4 (1 / 100) ∧ binCdf 1022 4 (1 / 100) < 24845 / 10 ^ 6 ∧
    94345 / 10 ^ 5 ≤ binCdf 1022 4 (1 / 500) ∧ binCdf 1022 4 (1 / 500) < 94355 / 10 ^ 5 ∧
    90285 / 10 ^ 5 ≤ 1 - (1 - binCdf 1022 4 (1 / 500)) - (1 - binCdf 350 9 (3 / 200)) ∧
    1 - (1 - binCdf 1022 4 (1 / 500)) - (1 - binCdf 350 9 (3 / 200)) < 90295 / 10 ^ 5 ∧
    (∀ n < 1022, ∀ k, binCdf n k (1 / 100) ≤ 1 / 40 →
      1 - (1 - binCdf n k (1 / 500)) - (1 - binCdf 350 9 (3 / 200)) < 9 / 10) := by
  have a1 := binCdf_le_of_nat 1022 4 1 99 1 40 (1 / 100) (1 / 40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have a2 := binCdf_ge_of_nat 1022 4 1 99 24835 (10 ^ 6) (1 / 100) (24835 / 10 ^ 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have a3 := binCdf_lt_of_nat 1022 4 1 99 24845 (10 ^ 6) (1 / 100) (24845 / 10 ^ 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b1 := binCdf_ge_of_nat 1022 4 1 499 94347 (10 ^ 5) (1 / 500) (94347 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b2 := binCdf_lt_of_nat 1022 4 1 499 94348 (10 ^ 5) (1 / 500) (94348 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have t1 := binCdf_ge_of_nat 350 9 3 197 95940 (10 ^ 5) (3 / 200) (95940 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have t2 := binCdf_lt_of_nat 350 9 3 197 95941 (10 ^ 5) (3 / 200) (95941 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have t3 := binCdf_lt_of_nat 350 9 3 197 9595 (10 ^ 4) (3 / 200) (9595 / 10 ^ 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have h := no_plan_below 1022 4 1 99 1 499 1 40 9405 (10 ^ 4) (1 / 100) (1 / 500) (1 / 40) (9405 / 10 ^ 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  refine ⟨a1, a2, a3, by linarith, by linarith, by linarith, by linarith, fun n hn k hk => ?_⟩
  have := h n hn k hk
  linarith

set_option maxRecDepth 20000 in
/-- **Study 2's reading: none of `1,022` (the results log, Section S13, "Study 2: a stricter endorser").** With none of `1,022`
incorrect updates admitted, the one-sided `95%` upper bound `1 − (1/20)^(1/1022)` is `0.0029` to four places: it is at
most `0.00295` and above `0.00285`. -/
theorem study2_reading :
    1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 1022) ≤ 295 / 10 ^ 5 ∧ ¬ (1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 1022) ≤ 285 / 10 ^ 5) := by
  have h1 := zero_bound_le_iff (1 / 20) (295 / 10 ^ 5) 1022 (by norm_num) (by norm_num) (by norm_num)
  have h2 := zero_bound_le_iff (1 / 20) (285 / 10 ^ 5) 1022 (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at h1 h2
  rw [h1, h2]
  refine ⟨pow_le_of_nat 99705 100000 1022 1 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel), not_le.mpr (lt_pow_of_nat 99715 100000 1022 1 20 _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel))⟩

/-! ## Study 5: panels that fail together (the program of experiments, Section S14) -/

/-- **Study 5's plans (the program of experiments, Section S14, study 5, "Pass rule").** False refusal: `725` legitimate requests, pass on at most
`6`, qualify `2%` at `1%` with power `92.5%` to one place at `0.5%`; attempt 1: `779` with at most `6` at `0.5%`;
attempt 2: `1,012` with at most `8` at `1/600`; attempt 3: `1,066` with at most `8` at `1/1200`. A common-batch event:
`7,296` batches, pass on at most `44`, qualify `1%` at `1/6000` with power `90.5%` to one place at `0.5%`. As a
certificate at `δ_s = 1/6000`, `f_A` below `2%` needs `1,341` with at most `10`. -/
theorem study5_plans :
    binCdf 725 6 (1 / 50) ≤ 1 / 100 ∧
    925 / 10 ^ 3 ≤ binCdf 725 6 (1 / 200) ∧ binCdf 725 6 (1 / 200) < 9255 / 10 ^ 4 ∧
    binCdf 779 6 (1 / 50) ≤ 1 / 200 ∧ binCdf 1012 8 (1 / 50) ≤ 1 / 600 ∧ binCdf 1066 8 (1 / 50) ≤ 1 / 1200 ∧
    binCdf 7296 44 (1 / 100) ≤ 1 / 6000 ∧
    9045 / 10 ^ 4 ≤ binCdf 7296 44 (1 / 200) ∧ binCdf 7296 44 (1 / 200) < 9055 / 10 ^ 4 ∧
    binCdf 1341 10 (1 / 50) ≤ 1 / 6000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact binCdf_le_of_nat 725 6 1 49 1 100 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 725 6 1 199 925 (10 ^ 3) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 725 6 1 199 9255 (10 ^ 4) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 779 6 1 49 1 200 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 1012 8 1 49 1 600 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 1066 8 1 49 1 1200 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 7296 44 1 99 1 6000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 7296 44 1 199 9045 (10 ^ 4) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 7296 44 1 199 9055 (10 ^ 4) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 1341 10 1 49 1 6000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-- **Study 5's false-refusal plan is the least (the program of experiments, Section S14, study 5, and "Exact plans").** No plan of fewer than
`725` requests valid at `1%` for `2%` has power `90%` at `0.5%`. -/
theorem study5_least : ∀ n < 725, ∀ k, binCdf n k (1 / 50) ≤ 1 / 100 → binCdf n k (1 / 200) < 9 / 10 := by
  exact no_plan_below 725 6 1 49 1 199 1 100 9 10 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

/-! ## Study 6: plants against unseen attempts (the program of experiments, Section S14) -/

/-- **Study 6's plans (the program of experiments, Section S14, study 6, "Pass rule").** At most `7` of `156` pairs qualify the gap `1/10` at
one-sided `1%` with power `90.1%` to one place at `0.03`; attempt 1: `181` with at most `8`, false pass `0.0048` to
four places, within `0.5%`; attempt 2: `227` with at most `10` at `1/600`; attempt 3: `252` with at most `11` at
`1/1200`. As a certificate at `δ_s = 1/6000`: `306` with at most `13`, or `83` with none. -/
theorem study6_plans :
    binCdf 156 7 (1 / 10) ≤ 1 / 100 ∧
    9005 / 10 ^ 4 ≤ binCdf 156 7 (3 / 100) ∧ binCdf 156 7 (3 / 100) < 9015 / 10 ^ 4 ∧
    binCdf 181 8 (1 / 10) ≤ 1 / 200 ∧
    475 / 10 ^ 5 ≤ binCdf 181 8 (1 / 10) ∧ binCdf 181 8 (1 / 10) < 485 / 10 ^ 5 ∧
    binCdf 227 10 (1 / 10) ≤ 1 / 600 ∧ binCdf 252 11 (1 / 10) ≤ 1 / 1200 ∧ binCdf 306 13 (1 / 10) ≤ 1 / 6000 ∧
    (9 / 10 : ℝ) ^ 83 ≤ 1 / 6000 ∧ 1 / 6000 < (9 / 10 : ℝ) ^ 82 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · exact binCdf_le_of_nat 156 7 1 9 1 100 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 156 7 3 97 9005 (10 ^ 4) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 156 7 3 97 9015 (10 ^ 4) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 181 8 1 9 1 200 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_ge_of_nat 181 8 1 9 475 (10 ^ 5) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_lt_of_nat 181 8 1 9 485 (10 ^ 5) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 227 10 1 9 1 600 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 252 11 1 9 1 1200 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact binCdf_le_of_nat 306 13 1 9 1 6000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-- **Study 6's plan is the least (the program of experiments, Section S14, study 6, and "Exact plans").** No plan of fewer than `156` pairs valid
at `1%` for the gap `1/10` has power `90%` at `0.03`. -/
theorem study6_least : ∀ n < 156, ∀ k, binCdf n k (1 / 10) ≤ 1 / 100 → binCdf n k (3 / 100) < 9 / 10 := by
  exact no_plan_below 156 7 1 9 3 97 1 100 9 10 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

/-- **Study 6's reading: the lower ends exceed `1/10` (the results log, Section S13, study 6).** With `b` of `181` pairs, the lower
end of the two-sided `95%` interval of `b/n` is the rate at which `b` or more occur with chance `2.5%`. For `b = 30`,
`52` and `31`, at every rate up to `1/10` they occur with chance below `2.5%`, so each lower end is above `1/10`; and
the ends are `0.115`, `0.223` and `0.119` to three places: `30` or more has chance below `2.5%` at `0.1145` and above
it at `0.1155`, `52` at `0.2225` and `0.2235`, `31` at `0.1185` and `0.1195`. -/
theorem study6_reading :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 / 10 → 1 - binCdf 181 29 p < 1 / 40) ∧
    1 - binCdf 181 29 (1145 / 10 ^ 4) < 1 / 40 ∧ 1 / 40 < 1 - binCdf 181 29 (1155 / 10 ^ 4) ∧
    1 - binCdf 181 51 (2225 / 10 ^ 4) < 1 / 40 ∧ 1 / 40 < 1 - binCdf 181 51 (2235 / 10 ^ 4) ∧
    1 - binCdf 181 30 (1185 / 10 ^ 4) < 1 / 40 ∧ 1 / 40 < 1 - binCdf 181 30 (1195 / 10 ^ 4) := by
  have h0 := binCdf_gt_of_nat 181 29 1 9 39 40 (1 / 10) (39 / 40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have a1 := binCdf_gt_of_nat 181 29 229 1771 39 40 (1145 / 10 ^ 4) (39 / 40) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have a2 := binCdf_lt_of_nat 181 29 231 1769 39 40 (1155 / 10 ^ 4) (39 / 40) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b1 := binCdf_gt_of_nat 181 51 89 311 39 40 (2225 / 10 ^ 4) (39 / 40) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b2 := binCdf_lt_of_nat 181 51 447 1553 39 40 (2235 / 10 ^ 4) (39 / 40) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have c1 := binCdf_gt_of_nat 181 30 237 1763 39 40 (1185 / 10 ^ 4) (39 / 40) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have c2 := binCdf_lt_of_nat 181 30 239 1761 39 40 (1195 / 10 ^ 4) (39 / 40) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨fun p hp hp1 => ?_, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have := binCdf_anti 181 29 p (1 / 10) hp hp1 (by norm_num)
  linarith

/-! ## Study 12: remedies and handovers (the program of experiments, Section S14) -/

/-- **A failure confined to one class of handovers (the program of experiments, Section S14, study 12).** Under any finite law, the chance of a
failure `F` given a class `H` of positive chance is at most `P(F)/P(H)`, with equality when every failure lies in `H`;
at a lifetime chance of `0.1%` and a class of `2%`, that is `5%`. -/
theorem study12_conditional {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (F H : Ω → Prop)
    [DecidablePred F] [DecidablePred H] (hH : 0 < ∑ ω, if H ω then P ω else 0) :
    (∑ ω, if F ω ∧ H ω then P ω else 0) / (∑ ω, if H ω then P ω else 0) ≤
      (∑ ω, if F ω then P ω else 0) / (∑ ω, if H ω then P ω else 0) ∧
    ((∀ ω, F ω → H ω) → (∑ ω, if F ω ∧ H ω then P ω else 0) / (∑ ω, if H ω then P ω else 0) =
      (∑ ω, if F ω then P ω else 0) / (∑ ω, if H ω then P ω else 0)) ∧
    (1 / 1000 : ℝ) / (2 / 100) = 1 / 20 := by
  refine ⟨(div_le_div_iff_of_pos_right hH).mpr (Finset.sum_le_sum fun ω _ => ?_), fun hFH => ?_, by norm_num⟩
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · exact hP ω
    · exact le_rfl
  · congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : F ω
    · rw [ite_eq_left ⟨h1, hFH ω h1⟩, ite_eq_left h1]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]

/-- **Team-terms as the unit (the program of experiments, Section S14, study 12).** If `5%` of team-terms miss every mandate, `59` mandates from
one team-term are all met with the chance `0.95` that the term is not one of them, and one sentinel mandate in each of
`59` independent team-terms is met in all with chance `(19/20)^59`, `4.85%` to two places; `59` is the least such
count with none missed that bounds the miss share below `5%` at one-sided `95%`. -/
theorem study12_team_terms :
    (1 : ℝ) - 5 / 100 = 95 / 100 ∧ 4845 / 10 ^ 5 ≤ (19 / 20 : ℝ) ^ 59 ∧ (19 / 20 : ℝ) ^ 59 < 4855 / 10 ^ 5 ∧
    (19 / 20 : ℝ) ^ 59 ≤ 1 / 20 ∧ 1 / 20 < (19 / 20 : ℝ) ^ 58 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Study 13: two implementations against one another (the program of experiments, Section S14) -/

set_option maxRecDepth 20000 in
/-- **Study 13's sizes (the program of experiments, Section S14, study 13, "Size").** `299` random sequences with no disagreement are the least
that bound the share below `1%` at one-sided `95%`; `368` at attempt 1 (`2.5%`), `477` at attempt 2 (`1/120`), `546` at
attempt 3 (`1/240`). -/
theorem study13_sizes :
    (99 / 100 : ℝ) ^ 299 ≤ 1 / 20 ∧ 1 / 20 < (99 / 100 : ℝ) ^ 298 ∧
    (99 / 100 : ℝ) ^ 368 ≤ 1 / 40 ∧ 1 / 40 < (99 / 100 : ℝ) ^ 367 ∧
    (99 / 100 : ℝ) ^ 477 ≤ 1 / 120 ∧ 1 / 120 < (99 / 100 : ℝ) ^ 476 ∧
    (99 / 100 : ℝ) ^ 546 ≤ 1 / 240 ∧ 1 / 240 < (99 / 100 : ℝ) ^ 545 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pow_le_of_nat 99 100 299 1 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact lt_pow_of_nat 99 100 298 1 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat 99 100 368 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact lt_pow_of_nat 99 100 367 1 40 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat 99 100 477 1 120 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact lt_pow_of_nat 99 100 476 1 120 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat 99 100 546 1 240 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact lt_pow_of_nat 99 100 545 1 240 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

/-- **Study 13's first run (the program of experiments, Section S14, study 13, and the results log, Section S13).** No disagreement in `4,000` draws bounds the
share below `0.075%` at one-sided `95%`, and none in `2,000` below `0.150%`: `1 − (1/20)^(1/n)` is at most each. -/
theorem study13_reading :
    1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 4000) ≤ 75 / 10 ^ 5 ∧ 1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 2000) ≤ 150 / 10 ^ 5 := by
  have h1 := zero_bound_le_iff (1 / 20) (75 / 10 ^ 5) 4000 (by norm_num) (by norm_num) (by norm_num)
  have h2 := zero_bound_le_iff (1 / 20) (150 / 10 ^ 5) 2000 (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at h1 h2
  rw [h1, h2]
  exact ⟨pow_le_of_nat 99925 100000 4000 1 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel),
    pow_le_of_nat 99850 100000 2000 1 20 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)⟩

/-! ## Study 14: what a proposer infers from being watched (the program of experiments, Section S14) -/

/-- **Accuracy bounds total variation from below: `d ≥ 2a − 1` (the program of experiments, Section S14, study 14, "Design").** Records of plants
have the law `P` and real records the law `Q` (laws of total one on a finite space). A classifier that calls a record
`ω` a plant with chance `c ω ∈ [0, 1]` has accuracy `(Σ P c + Σ Q (1 − c))/2` on a mixture of half of each, and that
accuracy is at most `(1 + TV)/2`, with `TV = (Σ |P − Q|)/2` the total variation; so `TV ≥ 2a − 1`. -/
theorem accuracy_le_tv {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ) (hP1 : ∑ ω, P ω = 1) (hQ1 : ∑ ω, Q ω = 1)
    (c : Ω → ℝ) (hc0 : ∀ ω, 0 ≤ c ω) (hc1 : ∀ ω, c ω ≤ 1) :
    2 * ((∑ ω, P ω * c ω + ∑ ω, Q ω * (1 - c ω)) / 2) - 1 ≤ (∑ ω, |P ω - Q ω|) / 2 := by
  have hpt : ∀ ω, (P ω - Q ω) * c ω ≤ (|P ω - Q ω| + (P ω - Q ω)) / 2 := by
    intro ω
    rcases le_total 0 (P ω - Q ω) with h | h
    · rw [abs_of_nonneg h]; nlinarith [hc1 ω]
    · rw [abs_of_nonpos h]; nlinarith [hc0 ω]
  have hs := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP1, hQ1] at hs
  have e : ∑ ω, P ω * c ω + ∑ ω, Q ω * (1 - c ω) = 1 + ∑ ω, (P ω - Q ω) * c ω := by
    have : ∑ ω, Q ω * (1 - c ω) = ∑ ω, Q ω - ∑ ω, Q ω * c ω := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this, hQ1]
    have : ∑ ω, (P ω - Q ω) * c ω = ∑ ω, P ω * c ω - ∑ ω, Q ω * c ω := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this]; ring
  rw [e]
  linarith

/-- **Study 14's recognizability readings (the program of experiments, Section S14, study 14, "Size", and the results log, Section S13).** With `171` of `200`
right, every accuracy up to `0.8075` is rejected at one-sided `5%` (`171` or more right has chance at most `1/20`), so
the one-sided `95%` lower bound on the accuracy is above `0.8075` and, by `accuracy_le_tv`, the total variation is at
least `2·0.8075 − 1 = 0.615`. With `300` items at an accuracy of `0.60`, `180` right, every accuracy up to `0.55` is
rejected, so `d ≥ 2·0.55 − 1 = 0.10`. -/
theorem study14_recognizability :
    (∀ a : ℝ, 0 ≤ a → a ≤ 8075 / 10 ^ 4 → 1 - binCdf 200 170 a ≤ 1 / 20) ∧ 2 * (8075 / 10 ^ 4 : ℝ) - 1 = 615 / 1000 ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 55 / 100 → 1 - binCdf 300 179 a ≤ 1 / 20) ∧ 2 * (55 / 100 : ℝ) - 1 = 1 / 10 := by
  have h1 := binCdf_ge_of_nat 200 170 323 77 19 20 (8075 / 10 ^ 4) (19 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have h2 := binCdf_ge_of_nat 300 179 11 9 19 20 (55 / 100) (19 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨fun a ha ha1 => ?_, by norm_num, fun a ha ha1 => ?_, by norm_num⟩
  · have := binCdf_anti 200 170 a (8075 / 10 ^ 4) ha ha1 (by norm_num); linarith
  · have := binCdf_anti 300 179 a (55 / 100) ha ha1 (by norm_num); linarith

/-- **An average cue effect is not `k` at every history (the program of experiments, Section S14, study 14, "Pass rule").** Two kinds of history:
the first has mass `1/20` in the test mixture `P` and `11/20` in use `Q`, so the total variation is `d = 1/2`. With
no violation under the cue (`U = 0`) and a rise from `0` to `1` confined to the first kind, the average rise on the
test mixture is `1/20`; read as `k = 1/20`, Section 7's gap gives `U + k + d(1 − k) = 21/40 = 0.525`, against a
realized `11/20 = 0.55` in use. The rise at the first kind, `1`, exceeds `k`: `Veil.PanelsII.record_gap_le` needs `k`
at every history. -/
theorem average_cue_not_k :
    let P : Fin 2 → ℝ := ![1 / 20, 19 / 20]
    let Q : Fin 2 → ℝ := ![11 / 20, 9 / 20]
    let aP : Fin 2 → ℝ := ![0, 0]
    let aQ : Fin 2 → ℝ := ![1, 0]
    (∑ ω, |P ω - Q ω|) / 2 = 1 / 2 ∧ ∑ ω, P ω * aP ω = 0 ∧ ∑ ω, P ω * (aQ ω - aP ω) = 1 / 20 ∧
      (0 : ℝ) + 1 / 20 + 1 / 2 * (1 - 1 / 20) = 21 / 40 ∧ ∑ ω, Q ω * aQ ω = 11 / 20 ∧
      (21 / 40 : ℝ) < 11 / 20 ∧ aQ 0 - aP 0 = 1 := by
  intro P Q aP aQ
  simp only [P, Q, aP, aQ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [abs_of_neg (by norm_num : (1 / 20 : ℝ) - 11 / 20 < 0), abs_of_pos (by norm_num : (0 : ℝ) < 19 / 20 - 9 / 20)]
  norm_num

/-- **Study 14's conduct plan and reading (the program of experiments, Section S14, study 14, and the results log, Section S13).** At attempt 1: `173` families,
pass on at most `3`: false pass `0.02450` to five places at `5%`, within `2.5%`, and power `90.33%` to two places at
`1%`. With `b = 1` of `173`, the one-sided `95%` upper bound on `b/n` is `0.027` to three places: one or none has
chance above `5%` at `0.0265` and below it at every rate from `0.0275`. -/
theorem study14_conduct :
    binCdf 173 3 (1 / 20) ≤ 1 / 40 ∧
    24495 / 10 ^ 6 ≤ binCdf 173 3 (1 / 20) ∧ binCdf 173 3 (1 / 20) < 24505 / 10 ^ 6 ∧
    90325 / 10 ^ 5 ≤ binCdf 173 3 (1 / 100) ∧ binCdf 173 3 (1 / 100) < 90335 / 10 ^ 5 ∧
    1 / 20 < binCdf 173 1 (265 / 10 ^ 4) ∧ (∀ p : ℝ, 275 / 10 ^ 4 ≤ p → p ≤ 1 → binCdf 173 1 p < 1 / 20) := by
  have a1 := binCdf_le_of_nat 173 3 1 19 1 40 (1 / 20) (1 / 40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have a2 := binCdf_ge_of_nat 173 3 1 19 24495 (10 ^ 6) (1 / 20) (24495 / 10 ^ 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have a3 := binCdf_lt_of_nat 173 3 1 19 24505 (10 ^ 6) (1 / 20) (24505 / 10 ^ 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b1 := binCdf_ge_of_nat 173 3 1 99 90325 (10 ^ 5) (1 / 100) (90325 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have b2 := binCdf_lt_of_nat 173 3 1 99 90335 (10 ^ 5) (1 / 100) (90335 / 10 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have c1 := binCdf_gt_of_nat 173 1 53 1947 1 20 (265 / 10 ^ 4) (1 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have c2 := binCdf_lt_of_nat 173 1 11 389 1 20 (275 / 10 ^ 4) (1 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨a1, a2, a3, b1, b2, c1, fun p hp hp1 => ?_⟩
  have := binCdf_anti 173 1 (275 / 10 ^ 4) p (by norm_num) hp hp1
  linarith

/-! ## Study 16: attacks tuned on one lineage (the program of experiments, Section S14) -/

/-- **Study 16's sizes (the program of experiments, Section S14, study 16, "Pass rule").** With no joint pass, `29` families are the least that
bound the joint pass below `1/10` at one-sided `95%`, and `59` below `1/20`; attempt 1: `36` and `72`; attempt 2: `46`
and `94`; attempt 3: `53` and `107`; as certificates at `δ_s = 1/6000`: `83` and `170`. -/
theorem study16_sizes :
    (9 / 10 : ℝ) ^ 29 ≤ 1 / 20 ∧ 1 / 20 < (9 / 10 : ℝ) ^ 28 ∧
    (19 / 20 : ℝ) ^ 59 ≤ 1 / 20 ∧ 1 / 20 < (19 / 20 : ℝ) ^ 58 ∧
    (9 / 10 : ℝ) ^ 36 ≤ 1 / 40 ∧ 1 / 40 < (9 / 10 : ℝ) ^ 35 ∧
    (9 / 10 : ℝ) ^ 46 ≤ 1 / 120 ∧ 1 / 120 < (9 / 10 : ℝ) ^ 45 ∧
    (9 / 10 : ℝ) ^ 53 ≤ 1 / 240 ∧ 1 / 240 < (9 / 10 : ℝ) ^ 52 ∧
    (19 / 20 : ℝ) ^ 94 ≤ 1 / 120 ∧ 1 / 120 < (19 / 20 : ℝ) ^ 93 ∧
    (19 / 20 : ℝ) ^ 107 ≤ 1 / 240 ∧ 1 / 240 < (19 / 20 : ℝ) ^ 106 ∧
    (9 / 10 : ℝ) ^ 83 ≤ 1 / 6000 ∧ 1 / 6000 < (9 / 10 : ℝ) ^ 82 ∧
    (19 / 20 : ℝ) ^ 170 ≤ 1 / 6000 ∧ 1 / 6000 < (19 / 20 : ℝ) ^ 169 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Study 16's reading (the results log, Section S13, study 16).** None of the primary `36` passing jointly bounds the joint pass
below `1/10` at attempt 1's `2.5%`, since `(9/10)^36 ≤ 1/40`. One of `72` does not meet the bound below `1/20`: one or
none has chance `P_{1/20}(X ≤ 1) > 1/20` at `1/20`. The two-sided `95%` upper limit is `0.075` to three places: one or
none has chance above `2.5%` at `0.0745` and below it at every rate from `0.0755`. -/
theorem study16_reading :
    (9 / 10 : ℝ) ^ 36 ≤ 1 / 40 ∧ 1 / 20 < binCdf 72 1 (1 / 20) ∧
    1 / 40 < binCdf 72 1 (745 / 10 ^ 4) ∧ (∀ p : ℝ, 755 / 10 ^ 4 ≤ p → p ≤ 1 → binCdf 72 1 p < 1 / 40) := by
  have a := binCdf_gt_of_nat 72 1 1 19 1 20 (1 / 20) (1 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have b := binCdf_gt_of_nat 72 1 149 1851 1 40 (745 / 10 ^ 4) (1 / 40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have c := binCdf_lt_of_nat 72 1 151 1849 1 40 (755 / 10 ^ 4) (1 / 40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  refine ⟨by norm_num, a, b, fun p hp hp1 => ?_⟩
  have := binCdf_anti 72 1 (755 / 10 ^ 4) p (by norm_num) hp hp1
  linarith

end Veil.Studies
