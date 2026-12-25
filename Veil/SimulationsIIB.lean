/-
veil: release 47, the supplement's measurements and worked figures in Lean (second part of `Veil.SimulationsII`;
Section S7 and supplement Section S10). PROOFS, 9 December 2026.
Figures that Section S7 and Section S10 of the supplement computed by script or stated without proof, derived here. The
service floor is not concave in the allocation (Section S7, `service_floor_not_concave`). In Section S10: the served
share at the best number of authorizers is `0.961` at every certified plant-to-attack gap from `0.03` to `0.1`, against
`0.970` with none (`worked_gap_served`); a screen on the rank statistic gives `0.634 %` per eligible configuration and
`63.4 %` per hearing (`worked_screen`); shared controls, `0.135`, `0.0039` and `0.00016` (`worked_shared_controls`);
records from no severe harms, `1.5 × 10⁸` units for the fiftieth party (`worked_fiftieth_record`); `5.8` rounds of
honest window per planted case (`worked_case_window`); the lock's mixture, `0.049` hidden at `135` rounds and `0.020`
at `180` (`worked_lock_hidden`); a pass rate does not identify the blind-round chance (`pass_rate_not_identifying`);
summability of the harm floor's trend (`trend_summable_iff`, `power_fall_summable_iff`); what the published counts
could certify (`worked_published_counts`); and a tested load at `4/1000` qualifies loads six points away
(`worked_load_six_points`).
-/
import Veil.SimulationsII
import Veil.Final
import Veil.RoundII
import Veil.Mixtures

open scoped BigOperators

namespace Veil.SimulationsIIB

open Veil

/-! ## The round's program with finite demand (Section S7) -/

/-- The service floor `F(e)` of Section 10 for two parties with demands `D`: the greatest level `φ` to which every
party is served or fully served, `min (D p) φ ≤ e p` for each `p` (the supremum of the levels that qualify). -/
noncomputable def serviceFloor (D e : Fin 2 → ℝ) : ℝ := sSup {φ | ∀ p, min (D p) φ ≤ e p}

/-- (helper) With demands `1` and `10`, an allocation `(x, 5)` with `0 ≤ x < 1` has service floor `x`. -/
theorem serviceFloor_below (x : ℝ) (hx1 : x < 1) : serviceFloor ![1, 10] ![x, 5] = x := by
  unfold serviceFloor
  apply IsGreatest.csSup_eq
  constructor
  · show ∀ p, min (![1, 10] p) x ≤ ![x, 5] p
    rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨min_le_right _ _, min_le_iff.mpr (Or.inr (by linarith))⟩
  · intro y hy
    have h0 : min (![1, 10] 0) y ≤ ![x, 5] 0 := hy 0
    simp only [Matrix.cons_val_zero] at h0
    rcases min_le_iff.mp h0 with h | h
    · linarith
    · exact h

/-- (helper) With demands `1` and `10`, the allocation `(1, 5)` has service floor `5`: the first party is fully
served. -/
theorem serviceFloor_full : serviceFloor ![1, 10] ![1, 5] = 5 := by
  unfold serviceFloor
  apply IsGreatest.csSup_eq
  constructor
  · show ∀ p, min (![1, 10] p) 5 ≤ ![1, 5] p
    rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro y hy
    have h1 : min (![1, 10] 1) y ≤ ![1, 5] 1 := hy 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rcases min_le_iff.mp h1 with h | h
    · norm_num at h
    · exact h

/-- **The service floor is not concave in the allocation (Section S7).** With two parties demanding `1`
and `10`, the floor `F` of Section 10, the greatest level to which every party is served or fully served, is `5` at
the allocation `(1, 5)`, `0` at `(0, 5)`, and `1/2` at their midpoint `(1/2, 5)`, below the mean `5/2` of the two:
`F` is not concave on the allocations. -/
theorem service_floor_not_concave :
    serviceFloor ![1, 10] ![1, 5] = 5 ∧ serviceFloor ![1, 10] ![0, 5] = 0 ∧
      serviceFloor ![1, 10] ![1 / 2, 5] = 1 / 2 ∧ ¬ ConcaveOn ℝ (Set.Ici 0) (serviceFloor ![1, 10]) := by
  have h1 := serviceFloor_full
  have h0 := serviceFloor_below 0 (by norm_num)
  have hm := serviceFloor_below (1 / 2) (by norm_num)
  refine ⟨h1, h0, hm, fun hc => ?_⟩
  have hx : (![1, 5] : Fin 2 → ℝ) ∈ Set.Ici 0 := by
    rw [Set.mem_Ici, Pi.le_def, Fin.forall_fin_two]
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hy : (![0, 5] : Fin 2 → ℝ) ∈ Set.Ici 0 := by
    rw [Set.mem_Ici, Pi.le_def, Fin.forall_fin_two]
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hmid : (1 / 2 : ℝ) • (![1, 5] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![0, 5] = ![1 / 2, 5] := by
    funext i
    fin_cases i <;> norm_num
  have h := hc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, h1, h0, hm] at h
  norm_num at h

/-! ## What must be measured, and how (Section S10) -/

/-- The served share at `k` authorizers in the model of `examples/sample_sizes.py`, with the worked inputs (`s = 1/100`,
`q = 6/100`, `γ = 1/1000`, `m = 6`, `a = 9/100000`, unit demand, refusals `f = 1/100` per authorizer) and honest
authorizers that pass real attempts with chance `1/10 + Δ`, `Δ` the plant-to-attack gap:
`min(1, a/(γ ι_k m))·(1 − f)^k`, with `ι_k = s + (1 − s)(q + (1 − q)(1/10 + Δ))^k`. -/
noncomputable def gapServed (Δ : ℝ) (k : ℕ) : ℝ :=
  min 1 (9 / 100000 / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10 + Δ)) ^ k) * 6)) *
    (1 - 1 / 100) ^ k

/-- (helper) A share served at an escape chance `ι ≥ ι₀ > 0` is at most the cap at `ι₀` times the passes kept. -/
theorem served_le_of_iota {ι ι₀ w : ℝ} (h0 : 0 < ι₀) (h : ι₀ ≤ ι) (hw : 0 ≤ w) :
    min 1 (9 / 100000 / (1 / 1000 * ι * 6)) * w ≤ 9 / 100000 / (1 / 1000 * ι₀ * 6) * w := by
  apply mul_le_mul_of_nonneg_right _ hw
  refine le_trans (min_le_right _ _) ?_
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith

/-- (helper) With more than three authorizers the served share is at most `(99/100)^k ≤ (99/100)^4`. -/
theorem gapServed_le_of_four (Δ : ℝ) {k : ℕ} (hk : 4 ≤ k) : gapServed Δ k ≤ (99 / 100) ^ 4 := by
  unfold gapServed
  have e : (1 : ℝ) - 1 / 100 = 99 / 100 := by norm_num
  rw [e]
  calc min 1 _ * (99 / 100 : ℝ) ^ k ≤ 1 * (99 / 100) ^ k :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (by norm_num) k)
    _ ≤ (99 / 100) ^ 4 := by rw [one_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

/-- **The plant-to-attack gap (supplement Section S10, "The measurements, in order", item 4).** In the model of
`examples/sample_sizes.py`, at every certified gap `Δ` from `3/100` to `1/10` the best number of authorizers is four,
with full service and the share `(99/100)^4 = 0.96059601`, printed `0.961`; with no gap three authorizers give full
service and the share `(99/100)^3 = 0.970299`, printed `0.970`. -/
theorem worked_gap_served :
    (∀ Δ : ℝ, 3 / 100 ≤ Δ → Δ ≤ 1 / 10 →
      gapServed Δ 4 = (99 / 100) ^ 4 ∧ ∀ k, 1 ≤ k → gapServed Δ k ≤ (99 / 100) ^ 4) ∧
      gapServed 0 3 = (99 / 100) ^ 3 ∧ (∀ k, 1 ≤ k → gapServed 0 k ≤ (99 / 100) ^ 3) ∧
      (99 / 100 : ℝ) ^ 4 = 96059601 / 10 ^ 8 ∧ (99 / 100 : ℝ) ^ 3 = 970299 / 10 ^ 6 := by
  have e : (1 : ℝ) - 1 / 100 = 99 / 100 := by norm_num
  refine ⟨fun Δ hΔ0 hΔ1 => ⟨?_, fun k hk => ?_⟩, ?_, fun k hk => ?_, by norm_num, by norm_num⟩
  · unfold gapServed
    rw [e, min_eq_left, one_mul]
    generalize hρ : (6 / 100 + (1 - 6 / 100) * (1 / 10 + Δ) : ℝ) = ρ
    have hρ0 : 0 ≤ ρ := by rw [← hρ]; linarith
    have hρ1 : ρ ≤ 31 / 125 := by rw [← hρ]; linarith
    have h4 : ρ ^ 4 ≤ (31 / 125) ^ 4 := pow_le_pow_left₀ hρ0 hρ1 4
    have h4' : 0 ≤ ρ ^ 4 := pow_nonneg hρ0 4
    rw [le_div_iff₀ (by nlinarith)]
    norm_num at h4 ⊢
    nlinarith
  · have hρ : (1822 / 10000 : ℝ) ≤ 6 / 100 + (1 - 6 / 100) * (1 / 10 + Δ) := by linarith
    have key : ∀ j : ℕ, gapServed Δ j ≤
        9 / 100000 / (1 / 1000 * (1 / 100 + 99 / 100 * (1822 / 10000) ^ j) * 6) * (99 / 100) ^ j := by
      intro j
      unfold gapServed
      rw [e]
      exact served_le_of_iota (by positivity) (by gcongr) (by positivity)
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | hk4
    · exact le_trans (key 1) (by norm_num)
    · exact le_trans (key 2) (by norm_num)
    · exact le_trans (key 3) (by norm_num)
    · exact gapServed_le_of_four Δ hk4
  · unfold gapServed
    rw [e, min_eq_left, one_mul]
    norm_num
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | hk4
    · unfold gapServed
      rw [e, min_eq_right]
      all_goals norm_num
    · unfold gapServed
      rw [e, min_eq_right]
      all_goals norm_num
    · unfold gapServed
      rw [e, min_eq_left, one_mul]
      norm_num
    · exact le_trans (gapServed_le_of_four 0 hk4) (by norm_num)

/-- **A screen on the same statistic (supplement Section S10, after Proposition S10.3).** With the configuration's
statistic uniform and the largest of `99` honest controls having the law `u^99` (`Veil.Guarantee2.uniform_max_law`),
a hearing only for a configuration whose statistic lies in its own top `1 %` finds it wrongly with chance
`∫_{99/100}^1 u^99 du = (1 − (99/100)^100)/100`, `0.634 %` per eligible configuration, and `1 − (99/100)^100`,
`63.4 %`, per hearing (the hearing has chance `1/100`); each within half a unit of the last figure printed. -/
theorem worked_screen :
    (∫ u in (99 / 100 : ℝ)..1, u ^ 99) = (1 - (99 / 100) ^ 100) / 100 ∧
      |(1 - (99 / 100 : ℝ) ^ 100) / 100 - 634 / 100000| ≤ 5 / 10 ^ 6 ∧
      ((1 - (99 / 100 : ℝ) ^ 100) / 100) / (1 / 100) = 1 - (99 / 100) ^ 100 ∧
      |1 - (99 / 100 : ℝ) ^ 100 - 634 / 1000| ≤ 5 / 10 ^ 4 := by
  refine ⟨?_, ?_, by ring, ?_⟩
  · rw [integral_pow]
    norm_num
  · rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num

/-- **Shared controls (supplement Section S10, after Proposition S10.3).** With `199` shared controls, the chance that an
honest configuration carries more than twice the nominal chance `1/200`, that the largest control lies below
`1 − 2/200`, is `(99/100)^199 = 0.1353`, printed `0.135`; five or more of `100` honest parties tested together are
found against when the five largest of the `299` exchangeable statistics are all theirs, with chance
`∏_{i<5} (100 − i)/(299 − i) = 380240/97254833 = 0.00391`, printed `0.0039`; and with controls drawn afresh for each,
the chance is the binomial tail `P(Bin(100, 1/200) ≥ 5) = 0.0001586`, printed `0.00016`. -/
theorem worked_shared_controls :
    |(99 / 100 : ℝ) ^ 199 - 135 / 1000| ≤ 5 / 10 ^ 4 ∧
      ∏ i ∈ Finset.range 5, ((100 : ℝ) - i) / (299 - i) = 380240 / 97254833 ∧
      |(380240 / 97254833 : ℝ) - 39 / 10000| ≤ 5 / 10 ^ 5 ∧
      155 / 10 ^ 6 ≤ 1 - Final.binCdf 100 4 (1 / 200) ∧ 1 - Final.binCdf 100 4 (1 / 200) ≤ 165 / 10 ^ 6 := by
  refine ⟨by rw [abs_le]; constructor <;> norm_num, by norm_num [Finset.prod_range_succ],
    by rw [abs_le]; constructor <;> norm_num, ?_, ?_⟩
  · have := Final.binCdf_le_of_nat 100 4 1 199 999845 (10 ^ 6) (1 / 200) (999845 / 10 ^ 6) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    linarith
  · have := Final.binCdf_ge_of_nat 100 4 1 199 999835 (10 ^ 6) (1 / 200) (999835 / 10 ^ 6) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    linarith

/-- **Records from no severe harms, the fiftieth party (supplement Section S10, "Records").** The fiftieth party's
share of `δ = 1/1000` is `δ/(2·50·51) = 1/5100000`, and with none observed `u_p = 10⁻⁷` takes `ln(5100000)·10⁷`
units of exposure, between `1.544 × 10⁸` and `1.545 × 10⁸`, printed `1.5 × 10⁸` (the first party's `8.3 × 10⁷` and
the hundredth's are `Veil.RoundII.worked_record_exposure`). -/
theorem worked_fiftieth_record :
    (1 / 1000 : ℝ) / (2 * 50 * (50 + 1)) = 1 / 5100000 ∧
      (154400000 : ℝ) ≤ Real.log 5100000 / (1 / 10 ^ 7) ∧ Real.log 5100000 / (1 / 10 ^ 7) < 154500000 := by
  obtain ⟨l2, u2⟩ := RoundII.log_two_bounds
  have e : Real.log 5100000 = 22 * Real.log 2 + Real.log (1 - (-(905696 / 4194304))) := by
    rw [← Real.log_rpow two_pos, ← Real.log_mul (by positivity) (by norm_num)]
    norm_num
  obtain ⟨b1, b2⟩ := RoundII.log_one_sub_bounds (-(905696 / 4194304)) (by norm_num [abs_of_pos]) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at b1 b2
  norm_num [abs_of_pos] at b1 b2
  refine ⟨by norm_num, ?_, ?_⟩ <;>
    · rw [div_eq_mul_inv]; norm_num; rw [e]
      linarith

/-- **Rounds of honest window per planted case (supplement Section S10, "Measuring what the decision uses", item 5).**
With `ε_W = 1/100`, `δ_s = 1/6000`, `ψ = 1 − (99/100)^2` and `π_H = 1/100`, each planted honest case buys
`ε_W/(ln(1/δ_s)·ψ·π_H) = 5.776` rounds of honest window, within `0.05` of the printed `5.8`. -/
theorem worked_case_window :
    |(1 / 100 : ℝ) / (Real.log 6000 * (1 - (99 / 100) ^ 2) * (1 / 100)) - 58 / 10| ≤ 5 / 100 := by
  obtain ⟨l, u⟩ := Mixtures.log_6000
  have hL : 0 < Real.log 6000 := by linarith
  have e : (1 / 100 : ℝ) / (Real.log 6000 * (1 - (99 / 100) ^ 2) * (1 / 100)) = 10000 / (199 * Real.log 6000) := by
    rw [div_eq_div_iff (mul_pos (mul_pos hL (by norm_num)) (by norm_num)).ne' (mul_pos (by norm_num) hL).ne']
    ring
  rw [e, abs_le]
  constructor
  · have : (575 / 100 : ℝ) ≤ 10000 / (199 * Real.log 6000) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) hL)]
      linarith
    linarith
  · have : 10000 / (199 * Real.log 6000) ≤ 585 / 100 := by
      rw [div_le_iff₀ (mul_pos (by norm_num) hL)]
      linarith
    linarith

/-- **The lock's mixture, hidden after `135` and `180` rounds (supplement Section S10, "The measurements, in order",
item 8).** In Section 9.4's mixture, a quarter of delayed effects with chance `7/10` and three quarters with chance
`49/50` of staying hidden each round, `135` rounds leave `0.0490` hidden, printed `0.049`, and `180` leave `0.0198`,
printed `0.020` (that `135` is the least window meeting `1/20` is `Veil.Worked.worked_lock_numbers`). -/
theorem worked_lock_hidden :
    |(1 / 4 : ℝ) * (7 / 10) ^ 135 + 3 / 4 * (49 / 50) ^ 135 - 49 / 1000| ≤ 1 / 2000 ∧
      |(1 / 4 : ℝ) * (7 / 10) ^ 180 + 3 / 4 * (49 / 50) ^ 180 - 20 / 1000| ≤ 1 / 2000 := by
  constructor <;> (rw [abs_le]; constructor <;> norm_num)

/-- **A pass rate does not identify the blind-round chance (supplement Section S10, "The harm floor's trend").** Any
series of pass rates `p_t` in `[max(s₀, b₀), 1]` is fitted exactly by `p_t = s₀ + (1 − s₀)·b_t` with the blind-round
chance fixed at `s₀ < 1` and chances `b_t ∈ [0, 1]`, and equally by `p_t = s_t + (1 − s_t)·b₀` with the independent
pass chance fixed at `b₀ < 1` and blind-round chances `s_t ∈ [0, 1]`; a falling series is fitted by a falling `b`
and by a falling `s`. -/
theorem pass_rate_not_identifying (p : ℕ → ℝ) (s₀ b₀ : ℝ) (hs : s₀ < 1) (hb : b₀ < 1)
    (hp : ∀ t, s₀ ≤ p t ∧ b₀ ≤ p t ∧ p t ≤ 1) :
    (∃ b : ℕ → ℝ, (∀ t, 0 ≤ b t ∧ b t ≤ 1 ∧ p t = s₀ + (1 - s₀) * b t) ∧ (Antitone p → Antitone b)) ∧
      (∃ s : ℕ → ℝ, (∀ t, 0 ≤ s t ∧ s t ≤ 1 ∧ p t = s t + (1 - s t) * b₀) ∧ (Antitone p → Antitone s)) := by
  have h1 : 0 < 1 - s₀ := by linarith
  have h2 : 0 < 1 - b₀ := by linarith
  have h1' := h1.ne'
  have h2' := h2.ne'
  refine ⟨⟨fun t => (p t - s₀) / (1 - s₀), fun t => ⟨?_, ?_, ?_⟩, fun ha t u htu => ?_⟩,
    ⟨fun t => (p t - b₀) / (1 - b₀), fun t => ⟨?_, ?_, ?_⟩, fun ha t u htu => ?_⟩⟩
  · exact div_nonneg (by linarith [(hp t).1]) h1.le
  · rw [div_le_one h1]; linarith [(hp t).2.2]
  · field_simp
    ring
  · exact div_le_div_of_nonneg_right (by linarith [ha htu]) h1.le
  · exact div_nonneg (by linarith [(hp t).2.1]) h2.le
  · rw [div_le_one h2]; linarith [(hp t).2.2]
  · field_simp
    ring
  · exact div_le_div_of_nonneg_right (by linarith [ha htu]) h2.le

/-- **When the harm floor's trend is summable (supplement Section S10, "The harm floor's trend").** With the rate
falling by `D > 0` a year and use growing by `g > 0`, the harm floor times the work changes by `g/D` a year, and its
sum over the years is finite exactly when `D > g`; at constant use (`g = 1`) any fall `D > 1` is summable. -/
theorem trend_summable_iff (g D : ℝ) (hg : 0 < g) (hD : 0 < D) :
    Summable (fun t : ℕ => (g / D) ^ t) ↔ g < D := by
  rw [summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_pos (div_pos hg hD), div_lt_one hD]

/-- **A fall like `t^(−α)` (supplement Section S10, "The harm floor's trend").** At constant use, a harm floor that
falls like `t^(−α)` is summable exactly when `α > 1`. -/
theorem power_fall_summable_iff (α : ℝ) : Summable (fun t : ℕ => (t : ℝ) ^ (-α)) ↔ 1 < α := by
  rw [Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

/-- (helper) The chance of at most `k` successes in `n` trials does not rise with the chance of success. -/
theorem binCdf_antitone (n k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Final.binCdf n k b ≤ Final.binCdf n k a := by
  have e : ∀ v, Final.binCdf n k v =
      ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j) := fun v => by
    unfold Final.binCdf; rfl
  rw [e, e]
  exact Final.binom_cdf_antitoneOn n k ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab

/-- **What the published counts could certify (supplement Section S10, "The harm floor's trend").** At
`δ_s = 1/6000`, no success in `8,000` attempts certifies at best a rate between `1.085 × 10⁻³` and `1.09 × 10⁻³`,
printed `1.09 × 10⁻³`: `(1 − x)^8000 ≤ 1/6000` holds at `x = 1.09 × 10⁻³` and fails at `1.085 × 10⁻³`; two successes
in `2,800` certify at best a rate between `4.745 × 10⁻³` and `4.755 × 10⁻³`, printed `4.75 × 10⁻³`: the chance of at
most two is at most `1/6000` at every rate from `4.755 × 10⁻³` and above it at every rate up to `4.745 × 10⁻³`. -/
theorem worked_published_counts :
    (1 - 109 / 10 ^ 5 : ℝ) ^ 8000 ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (1 - 1085 / 10 ^ 6) ^ 8000 ∧
      (∀ v : ℝ, 4755 / 10 ^ 6 ≤ v → v ≤ 1 → Final.binCdf 2800 2 v ≤ 1 / 6000) ∧
      (∀ v : ℝ, 0 ≤ v → v ≤ 4745 / 10 ^ 6 → 1 / 6000 < Final.binCdf 2800 2 v) := by
  have hu : Final.binCdf 2800 2 (4755 / 10 ^ 6) ≤ 1 / 6000 :=
    Final.binCdf_le_of_nat 2800 2 4755 995245 1 6000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  have hl : 1 / 6000 < Final.binCdf 2800 2 (4745 / 10 ^ 6) :=
    Final.binCdf_gt_of_nat 2800 2 4745 995255 1 6000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  refine ⟨?_, ?_, fun v hv hv1 => le_trans (binCdf_antitone 2800 2 (by norm_num) hv hv1) hu,
    fun v hv0 hv => lt_of_lt_of_le hl (binCdf_antitone 2800 2 hv0 hv (by norm_num))⟩
  · set_option exponentiation.threshold 8100 in norm_num
  · set_option exponentiation.threshold 8100 in norm_num

/-- **A tested load at `4/1000` (supplement Section S10, Proposition S10.4).** With a target of `1/100` and
`ϑ = 1/1000` per point of load, a tested load whose bound is `4/1000` qualifies exactly the loads up to six points
away (the bound `8/1000`, two points, is `Veil.MeasuredII.worked_load_envelope`). -/
theorem worked_load_six_points : ∀ d : ℝ, 4 / 1000 + 1 / 1000 * d ≤ 1 / 100 ↔ d ≤ 6 := by
  intro d
  constructor <;> intro h <;> linarith

end Veil.SimulationsIIB
