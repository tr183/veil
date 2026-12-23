/-
veil: release 57, what the formulas of an installation left to paper (Propositions 7.24, 7.26, 8.9(b), 8.10(c), 8.11,
and 8.12). PROOFS, 23 December 2026.
The statements are those of statements/PanelRest_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Formulas
import Veil.Evidence

/-!
# Veil.PanelRest: seats, strata, the forecast, rates, elasticities, and draws

The escape chance is `ῑ(k) = s ⊕ ρ^k` (`Veil.Menu2.escape s ρ k`), with the floor `s` (`s̄`), the pass chance of a seat
`ρ` (`ρ_A = q ⊕ (1 − d)`), and `a ⊕ b = a + (1 − a) b` (`Veil.Advise.oplus`). The module completes `Veil.Formulas`.

1. Proposition 7.24: `crossover_iff` (`k_×`) and `crossover_removes` for (b); `bestSeats`, `bestSeats_cast`,
   `last_seat_worth_its_price`, `bestSeats_least`, and `doubling_adds_seats` for the closed form of (c).
2. Proposition 7.26 for any number of seats: `strata_general`, and `strata_pass` for the events themselves.
3. Proposition 8.9(b) in continuous time: `lasts_forever_continuous`.
4. Proposition 8.10(c): `each_term_falls`, `each_term_falls_fixed`, `draws_must_grow`, `seats_must_grow`,
   `seat_term_step`, `pass_chance_floor`.
5. Proposition 8.11: `HasElasticity`, `elasticities`, `elasticity_identity`, `elasticity_potency_exposure`,
   `margin_condition`, `cut_condition`, `cut_condition_limit`, `cut_condition_monotone`.
6. Proposition 8.12: `draws_attained`, `draws_none`, `draws_free` for (a); `targetFloor`, `target_optimum`,
   `target_least`, `target_share_limit`, and `target_cost_limit` for (b).

In (b) of Proposition 8.12 the seats `k` and the draws are real numbers, as the paper reads them.
-/

open Finset Filter MeasureTheory ProbabilityTheory
open Veil.Advise (oplus)
open Veil.Menu2 (escape)
open Veil.Formulas
open scoped Topology

namespace Veil.PanelRest

/-! ### 1. Proposition 7.24 -/

/-- **Where the seat term meets the floor (Proposition 7.24(b)).** For `0 < ρ < 1` and `0 < s̄ < 1`, the seat term is at
most the floor, `(1 − s̄) ρ^k ≤ s̄`, exactly from `k_× = ln(s̄/(1 − s̄))/ln ρ` on. -/
theorem crossover_iff {s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (1 - s) * r ^ k ≤ s ↔ Real.log (s / (1 - s)) / Real.log r ≤ k := by
  have h1 : 0 < 1 - s := by linarith
  have h2 : Real.log r < 0 := Real.log_neg hr0 hr1
  rw [div_le_iff_of_neg h2, ← Real.log_pow, Real.log_le_log_iff (pow_pos hr0 k) (div_pos hs0 h1), le_div_iff₀ h1,
    mul_comm]

/-- **From there on the seats remove at most the floor (Proposition 7.24(b)).** Once `(1 − s̄) ρ^k ≤ s̄`, `j` more seats
together lower the escape chance by at most `s̄`, and by less when `s̄` and `ρ` are positive. -/
theorem crossover_removes {s r : ℝ} {k : ℕ} (hs0 : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : (1 - s) * r ^ k ≤ s)
    (j : ℕ) : escape s r k - escape s r (k + j) ≤ s ∧ (0 < s → 0 < r → escape s r k - escape s r (k + j) < s) := by
  have h1 : escape s r k - escape s r (k + j) = (1 - s) * r ^ k * (1 - r ^ j) := by
    unfold Menu2.escape; rw [pow_add]; ring
  have h2 := mul_nonneg hs0 (pow_nonneg hr0 j)
  have h4 := mul_le_mul_of_nonneg_right hx (sub_nonneg.2 (pow_le_one₀ hr0 hr1 : r ^ j ≤ 1))
  refine ⟨by rw [h1]; linarith, fun h5 h6 => ?_⟩
  have h7 := mul_pos h5 (pow_pos h6 j)
  rw [h1]; linarith

/-- (definition) The closed form of `k̂` in Proposition 7.24(c): `max(0, ⌊1 + ln(V (1 − s̄)(1 − ρ)/κ)/ln(1/ρ)⌋)`, for
`V` the worth of a unit of escape chance and `κ` the price of a seat. -/
noncomputable def bestSeats (V κ s r : ℝ) : ℕ :=
  ⌊1 + Real.log (V * (1 - s) * (1 - r) / κ) / Real.log (1 / r)⌋.toNat

/-- **The closed form, as printed (Proposition 7.24(c)):** the larger of `0` and the whole part. -/
theorem bestSeats_cast (V κ s r : ℝ) :
    (bestSeats V κ s r : ℤ) = max 0 ⌊1 + Real.log (V * (1 - s) * (1 - r) / κ) / Real.log (1 / r)⌋ := by
  unfold bestSeats
  rw [Int.toNat_eq_max, max_comm]

/-- **`k̂` counts the seats whose gain is worth at least their price (Proposition 7.24(c)).** For `V, κ > 0`, `s̄ < 1`,
and `0 < ρ < 1`, the gain of seat `i + 1` is worth at least its price exactly when `i + 1 ≤ k̂`. -/
theorem last_seat_worth_its_price {V κ s r : ℝ} (hV : 0 < V) (hκ : 0 < κ) (hs : s < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (i : ℕ) : κ ≤ V * (escape s r i - escape s r (i + 1)) ↔ i + 1 ≤ bestSeats V κ s r := by
  have hG : 0 < V * (1 - s) * (1 - r) := mul_pos (mul_pos hV (by linarith)) (by linarith)
  have hl : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr0]; linarith)
  have h1 : κ ≤ V * (escape s r i - escape s r (i + 1)) ↔
      (i : ℝ) ≤ Real.log (V * (1 - s) * (1 - r) / κ) / Real.log (1 / r) := by
    rw [seat_gain, le_div_iff₀ hl, ← Real.log_pow, Real.log_le_log_iff (by positivity) (div_pos hG hκ),
      le_div_iff₀ hκ, one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hr0 i)]
    constructor <;> intro h <;> linarith
  rw [h1, bestSeats, ← Int.ofNat_le, Int.toNat_eq_max]
  constructor
  · intro h
    refine le_max_of_le_left (Int.le_floor.2 ?_)
    push_cast; linarith
  · intro h
    rcases le_max_iff.1 h with h2 | h2
    · have h3 := Int.le_floor.1 h2
      push_cast at h3; linarith
    · push_cast at h2; omega

/-- **The best number of seats, in closed form (Proposition 7.24(c)).** For `V, κ > 0`, `s̄ < 1`, and `0 < ρ < 1`,
`V ῑ(k) + κ k` is least over all `k` at `k = k̂`, and every larger number costs strictly more. -/
theorem bestSeats_least {V κ s r : ℝ} (hV : 0 < V) (hκ : 0 < κ) (hs : s < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ j : ℕ, V * escape s r (bestSeats V κ s r) + κ * (bestSeats V κ s r : ℝ) ≤ V * escape s r j + κ * (j : ℝ)) ∧
      ∀ j > bestSeats V κ s r,
        V * escape s r (bestSeats V κ s r) + κ * (bestSeats V κ s r : ℝ) < V * escape s r j + κ * (j : ℝ) := by
  have h1 := last_seat_worth_its_price hV hκ hs hr0 hr1
  have h0 : ∀ i, bestSeats V κ s r ≤ i → V * (escape s r i - escape s r (i + 1)) < κ := fun i hi =>
    not_le.1 fun h => by have := (h1 i).1 h; omega
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · refine best_seats hV.le hs.le hr0.le hr1.le ?_ (fun hk => ?_) j
    · rw [← seat_gain]; exact (h0 _ le_rfl).le
    · rw [← seat_gain]
      exact (h1 (bestSeats V κ s r - 1)).2 (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj
    clear hj
    induction d with
    | zero => have := h0 (bestSeats V κ s r) le_rfl; push_cast; nlinarith
    | succ d ih =>
      have := h0 (bestSeats V κ s r + d + 1) (by omega)
      push_cast at ih ⊢
      rw [show bestSeats V κ s r + (d + 1) + 1 = bestSeats V κ s r + d + 1 + 1 by ring]
      nlinarith

/-- **Each doubling adds `ln 2/ln(1/ρ)` seats (Proposition 7.24(c)),** before the rounding down and the maximum with
`0`: if `V'/κ'` is twice `V/κ`, the number inside the whole part grows by exactly that. -/
theorem doubling_adds_seats {V κ V' κ' s r : ℝ} (hV : 0 < V) (hκ : 0 < κ) (hs : s < 1) (hr1 : r < 1)
    (h2 : V' / κ' = 2 * (V / κ)) :
    1 + Real.log (V' * (1 - s) * (1 - r) / κ') / Real.log (1 / r) =
      1 + Real.log (V * (1 - s) * (1 - r) / κ) / Real.log (1 / r) + Real.log 2 / Real.log (1 / r) := by
  have hG : 0 < V * (1 - s) * (1 - r) / κ := div_pos (mul_pos (mul_pos hV (by linarith)) (by linarith)) hκ
  have h1 : V' * (1 - s) * (1 - r) / κ' = 2 * (V * (1 - s) * (1 - r) / κ) := by
    calc V' * (1 - s) * (1 - r) / κ' = V' / κ' * ((1 - s) * (1 - r)) := by ring
      _ = 2 * (V * (1 - s) * (1 - r) / κ) := by rw [h2]; ring
  rw [h1, Real.log_mul two_ne_zero hG.ne']
  ring

/-! ### 2. Proposition 7.26 -/

/-- **Strata do not help the adversary, for any number of seats (Proposition 7.26).** Let seat `i` come from a stratum
in which the adversary holds the share `q i ∈ [0, 1]`, and let an honest seat miss with chance `x = 1 − d ∈ [0, 1]`. The
product of the seats' pass chances is at most `(q̄ ⊕ x)^k`, with `q̄` the mean of the shares and `k` the number of
seats; where every share is `q̄` the two are equal. -/
theorem strata_general {κ : Type*} [Fintype κ] (q : κ → ℝ) (x : ℝ) (hq0 : ∀ i, 0 ≤ q i) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∏ i, oplus (q i) x ≤ oplus ((∑ i, q i) / Fintype.card κ) x ^ Fintype.card κ ∧
      ((∀ i, q i = (∑ j, q j) / Fintype.card κ) →
        ∏ i, oplus (q i) x = oplus ((∑ i, q i) / Fintype.card κ) x ^ Fintype.card κ) := by
  refine ⟨?_, fun h => ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
    · have := Fintype.card_eq_zero_iff.1 h0
      simp
    · have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast h0
      have hz : ∀ i, 0 ≤ oplus (q i) x := fun i => by
        unfold Advise.oplus; nlinarith [mul_nonneg (hq0 i) (sub_nonneg.2 hx1)]
      have h1 := Real.geom_mean_le_arith_mean univ (fun _ : κ => (1 : ℝ)) (fun i => oplus (q i) x)
        (fun _ _ => zero_le_one) (by simpa using hk) (fun i _ => hz i)
      simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
      have h2 : (∑ i, oplus (q i) x) / Fintype.card κ = oplus ((∑ i, q i) / Fintype.card κ) x := by
        unfold Advise.oplus
        rw [sum_add_distrib, ← sum_mul, sum_sub_distrib]
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
        field_simp
      rw [h2] at h1
      have h3 := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => hz i) _) h1 (Fintype.card κ)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (prod_nonneg fun i _ => hz i), inv_mul_cancel₀ hk.ne',
        Real.rpow_one] at h3
  · rw [prod_congr rfl fun i _ => by rw [h i], prod_const, card_univ]

/-- **All seats pass (Proposition 7.26), as an event.** On any probability space let the events `P i` that seat `i`
passes be independent, each with chance at most `q i ⊕ (1 − d)`: the seat is held with chance `q i`, and an honest one
misses with chance `1 − d`. Then all of them pass with chance at most `(q̄ ⊕ (1 − d))^k`. -/
theorem strata_pass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ]
    (P : κ → Set Ω) (hP : iIndepSet P μ) (q : κ → ℝ) (d : ℝ) (hq0 : ∀ i, 0 ≤ q i) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (h : ∀ i, μ.real (P i) ≤ oplus (q i) (1 - d)) :
    μ.real (⋂ i, P i) ≤ oplus ((∑ i, q i) / Fintype.card κ) (1 - d) ^ Fintype.card κ := by
  have h1 : μ.real (⋂ i, P i) = ∏ i, μ.real (P i) := by
    have h2 := hP.meas_biInter univ
    simp only [mem_univ, Set.iInter_true] at h2
    simp only [measureReal_def, h2, ENNReal.toReal_prod]
  rw [h1]
  exact (prod_le_prod₀ (fun i _ => measureReal_nonneg) fun i _ => h i).trans
    (strata_general q (1 - d) hq0 (by linarith) (by linarith)).1

/-! ### 3. Proposition 8.9(b) in continuous time -/

/-- (helper) The integral of a geometric charge with rate `l = ln ζ ≠ 0`. -/
theorem integral_charge (C z T : ℝ) (hz : 0 < z) (hz1 : Real.log z ≠ 0) :
    ∫ t in (0 : ℝ)..T, C * z ^ t = C * (z ^ T - 1) / Real.log z := by
  have h1 : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun t : ℝ => C * z ^ t / Real.log z) (C * z ^ t) t := by
    intro t _
    have h2 := ((Real.hasStrictDerivAt_const_rpow hz t).hasDerivAt.const_mul C).div_const (Real.log z)
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1]
  · rw [Real.rpow_zero]; ring
  · exact (continuous_const.mul (Real.continuous_const_rpow hz.ne')).intervalIntegrable _ _

/-- **Forever, in continuous time (Proposition 8.9(b)).** Let the charge at time `t` be `C ζ^t`, with `C > 0` and
`ζ > 0`, against an allowance `L ≥ 0`, and `T₀ = L/C`. What is charged up to time `T` stays within `L` for every
`T ≥ 0` exactly when `T₀ ln(1/ζ) ≥ 1`. That `ζ < 1`, which part (b) supposes, follows from either side. -/
theorem lasts_forever_continuous {C L z : ℝ} (hC : 0 < C) (hL : 0 ≤ L) (hz : 0 < z) :
    (∀ T : ℝ, 0 ≤ T → ∫ t in (0 : ℝ)..T, C * z ^ t ≤ L) ↔ 1 ≤ L / C * Real.log (1 / z) := by
  have hlog : Real.log (1 / z) = -Real.log z := by rw [one_div, Real.log_inv]
  rcases lt_or_ge z 1 with h1 | h1
  · have hl : Real.log z < 0 := Real.log_neg hz h1
    have hl' : 0 < Real.log (1 / z) := by rw [hlog]; linarith
    have h2 : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, C * z ^ t = C * (1 - z ^ T) / Real.log (1 / z) := by
      intro T
      rw [integral_charge C z T hz hl.ne, hlog]
      rw [div_neg, ← neg_div]; ring
    have h3 : 1 ≤ L / C * Real.log (1 / z) ↔ C / Real.log (1 / z) ≤ L := by
      rw [div_le_iff₀ hl', div_mul_eq_mul_div, le_div_iff₀ hC, one_mul]
    rw [h3]
    constructor
    · intro h
      have h4 : Tendsto (fun T : ℝ => C * (1 - z ^ T) / Real.log (1 / z)) atTop (𝓝 (C * (1 - 0) / Real.log (1 / z))) :=
        ((tendsto_const_nhds.sub (tendsto_rpow_atTop_of_base_lt_one z (by linarith) h1)).const_mul C).div_const _
      rw [sub_zero, mul_one] at h4
      exact le_of_tendsto h4 ((eventually_ge_atTop 0).mono fun T hT => (h2 T) ▸ h T hT)
    · intro h T hT
      rw [h2]
      refine le_trans (div_le_div_of_nonneg_right ?_ hl'.le) h
      exact mul_le_of_le_one_right hC.le (by linarith [Real.rpow_nonneg hz.le T])
  · have hl : Real.log (1 / z) ≤ 0 := by rw [hlog]; linarith [Real.log_nonneg h1]
    constructor
    · intro h
      exfalso
      have hT : 0 ≤ L / C + 1 := by positivity
      have h2 := h _ hT
      have h3 : ∫ t in (0 : ℝ)..(L / C + 1), C ≤ ∫ t in (0 : ℝ)..(L / C + 1), C * z ^ t := by
        refine intervalIntegral.integral_mono_on hT intervalIntegrable_const
          ((continuous_const.mul (Real.continuous_const_rpow hz.ne')).intervalIntegrable _ _) fun t ht => ?_
        exact le_mul_of_one_le_right hC.le (Real.one_le_rpow h1 ht.1)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, add_mul, div_mul_cancel₀ _ hC.ne'] at h3
      linarith
    · intro h
      exfalso
      linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hL hC.le) hl]

/-! ### 4. Proposition 8.10(c) -/

/-- **Each term meets the rate alone (Proposition 8.10(c)).** Where the charge `γ_t ῑ_t E_t` stays below `C ζ^t`, so do
the floor's part `γ_t E_t s̄_t` and the seats' `γ_t E_t ρ_t^{k_t}`, each at most the charge. Every term may change from
round to round. -/
theorem each_term_falls (g E s r : ℕ → ℝ) (k : ℕ → ℕ) (C z : ℝ) (hg : ∀ t, 0 ≤ g t) (hE : ∀ t, 0 ≤ E t)
    (hs0 : ∀ t, 0 ≤ s t) (hs1 : ∀ t, s t ≤ 1) (hr0 : ∀ t, 0 ≤ r t) (hr1 : ∀ t, r t ≤ 1)
    (h : ∀ t, g t * escape (s t) (r t) (k t) * E t ≤ C * z ^ t) (t : ℕ) :
    (g t * E t * s t ≤ g t * escape (s t) (r t) (k t) * E t ∧ g t * E t * s t ≤ C * z ^ t) ∧
      g t * E t * r t ^ k t ≤ g t * escape (s t) (r t) (k t) * E t ∧ g t * E t * r t ^ k t ≤ C * z ^ t := by
  have h1 : s t ≤ escape (s t) (r t) (k t) := le_oplus_left (hs1 t) (pow_nonneg (hr0 t) (k t))
  have h2 : r t ^ k t ≤ escape (s t) (r t) (k t) := le_oplus_right (hs0 t) (pow_le_one₀ (hr0 t) (hr1 t))
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hg t) (hE t))
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hg t) (hE t))
  have h5 := h t
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **With potency and exposure fixed (Proposition 8.10(c)),** `γ E > 0`, the floor and the seat term must themselves
each stay below a multiple of `ζ^t`. -/
theorem each_term_falls_fixed (g E : ℝ) (s r : ℕ → ℝ) (k : ℕ → ℕ) (C z : ℝ) (hg : 0 < g) (hE : 0 < E)
    (hs0 : ∀ t, 0 ≤ s t) (hs1 : ∀ t, s t ≤ 1) (hr0 : ∀ t, 0 ≤ r t) (hr1 : ∀ t, r t ≤ 1)
    (h : ∀ t, g * escape (s t) (r t) (k t) * E ≤ C * z ^ t) (t : ℕ) :
    s t ≤ C / (g * E) * z ^ t ∧ r t ^ k t ≤ C / (g * E) * z ^ t := by
  have h1 := each_term_falls (fun _ => g) (fun _ => E) s r k C z (fun _ => hg.le) (fun _ => hE.le) hs0 hs1 hr0 hr1 h t
  have h2 : 0 < g * E := mul_pos hg hE
  refine ⟨?_, ?_⟩ <;> rw [div_mul_eq_mul_div, le_div_iff₀ h2, mul_comm]
  · exact h1.1.2
  · exact h1.2.2

/-- **The draws must grow by about `1/ζ` a round (Proposition 8.10(c)).** A clean record of `N` draws certifies the
common cause at `1 − δ_c^(1/N)`, at the level `δ_c ∈ (0, 1)`, which is at least `a/(N + a)` with `a = ln(1/δ_c)`. If
that certified floor stays below `K ζ^t`, `K, ζ > 0`, then the draws number at least `a ((1/K)(1/ζ)^t − 1)` in round
`t`. -/
theorem draws_must_grow (δ K z : ℝ) (N : ℕ → ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K) (hz : 0 < z)
    (hN : ∀ t, 0 < N t) (h : ∀ t, 1 - Real.exp (Real.log δ / N t) ≤ K * z ^ t) (t : ℕ) :
    Real.log (1 / δ) * (1 / K * (1 / z) ^ t - 1) ≤ N t := by
  have ha : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have h1 := (Evidence.zero_record_bound_ge δ (N t) (hN t) hδ0 hδ1).trans (h t)
  have hN' : (0 : ℝ) < N t := by exact_mod_cast hN t
  have hz' : 0 < K * z ^ t := mul_pos hK (pow_pos hz t)
  rw [div_le_iff₀ (by linarith)] at h1
  have h2 : 1 / K * (1 / z) ^ t = 1 / (K * z ^ t) := by rw [one_div_pow]; field_simp
  rw [h2, mul_sub, mul_one, mul_one_div, sub_le_iff_le_add, div_le_iff₀ hz']
  linarith

/-- **The seats must grow by `ln(1/ζ)/ln(1/ρ_A)` a round (Proposition 8.10(c)).** At a fixed pass chance
`0 < ρ_A < 1`, a seat term `ρ_A^{k_t}` is below `K ζ^t`, `K, ζ > 0`, exactly when
`k_t ≥ t ln(1/ζ)/ln(1/ρ_A) − ln K/ln(1/ρ_A)`. -/
theorem seats_must_grow (r K z : ℝ) (k t : ℕ) (hr0 : 0 < r) (hr1 : r < 1) (hK : 0 < K) (hz : 0 < z) :
    r ^ k ≤ K * z ^ t ↔ t * (Real.log (1 / z) / Real.log (1 / r)) - Real.log K / Real.log (1 / r) ≤ k := by
  have hl : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr0]; linarith)
  rw [← Real.log_le_log_iff (pow_pos hr0 k) (mul_pos hK (pow_pos hz t)), Real.log_mul hK.ne' (pow_pos hz t).ne',
    Real.log_pow, Real.log_pow, mul_div_assoc', ← sub_div, div_le_iff₀ hl, one_div, one_div, Real.log_inv,
    Real.log_inv]
  constructor <;> intro h <;> linarith

/-- **A seat term that falls by `ζ`, and what it costs honest service (Proposition 8.10(c)).** With the seats read as a
real number, `0 < ρ_A < 1`, and `0 < ζ`: the seat term falls by the factor `ζ` exactly when `ln(1/ζ)/ln(1/ρ_A)` seats
are added. If honest seats refuse an honest action with chance `f < 1`, the chance `(1 − f)^k` that it passes them all
is then multiplied by `ζ^{ε_h}`, with `ε_h = ln(1 − f)/ln ρ_A` of Proposition 7.25. -/
theorem seat_term_step (r z f k k' : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hz : 0 < z) (hf : f < 1) :
    (r ^ k' = z * r ^ k ↔ k' = k + Real.log (1 / z) / Real.log (1 / r)) ∧
      (r ^ k' = z * r ^ k → (1 - f) ^ k' = z ^ (Real.log (1 - f) / Real.log r) * (1 - f) ^ k) := by
  have hl : Real.log r < 0 := Real.log_neg hr0 hr1
  have h1 : Real.log (1 / z) / Real.log (1 / r) = Real.log z / Real.log r := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_div_neg_eq]
  have h2 : r ^ k' = z * r ^ k ↔ k' = k + Real.log (1 / z) / Real.log (1 / r) := by
    rw [h1, ← Real.log_injOn_pos.eq_iff (Set.mem_Ioi.2 (Real.rpow_pos_of_pos hr0 k'))
      (Set.mem_Ioi.2 (mul_pos hz (Real.rpow_pos_of_pos hr0 k))),
      Real.log_mul hz.ne' (Real.rpow_pos_of_pos hr0 k).ne', Real.log_rpow hr0, Real.log_rpow hr0]
    constructor <;> intro h
    · have h3 : Real.log z = (k' - k) * Real.log r := by linarith
      rw [h3, mul_div_cancel_right₀ _ hl.ne]; ring
    · rw [h, add_mul, div_mul_cancel₀ _ hl.ne]; ring
  refine ⟨h2, fun h => ?_⟩
  have hf' : 0 < 1 - f := by linarith
  rw [h2.1 h, h1, Real.rpow_def_of_pos hf', Real.rpow_def_of_pos hf', Real.rpow_def_of_pos hz, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **What a lower `ρ_A` can do is bounded (Proposition 8.10(c)).** `ρ_A = q̄ ⊕ (1 − d)` is at least each of `q̄` and
`1 − d`, for chances. -/
theorem pass_chance_floor (q d : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    max q (1 - d) ≤ oplus q (1 - d) := by
  exact max_le (le_oplus_left hq1 (by linarith)) (le_oplus_right hq0 (by linarith))

/-! ### 5. Proposition 8.11 -/

/-- (definition) `f` has the elasticity `ε` at `x`: it is differentiable there, with `f'(x) = ε f(x)/x`. Where `x` and
`f x` are not zero, `ε` is `x f'(x)/f(x)`. -/
def HasElasticity (f : ℝ → ℝ) (ε x : ℝ) : Prop := HasDerivAt f (ε * f x / x) x

/-- **The definition is the usual one:** at `x ≠ 0` with `f x ≠ 0`, `f` has elasticity `ε` at `x` exactly when it is
differentiable there and `x f'(x)/f(x) = ε`. -/
theorem hasElasticity_iff (f : ℝ → ℝ) (ε x : ℝ) (hx : x ≠ 0) (hf : f x ≠ 0) :
    HasElasticity f ε x ↔ DifferentiableAt ℝ f x ∧ x * deriv f x / f x = ε := by
  unfold HasElasticity
  constructor
  · intro h
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv]; field_simp
  · rintro ⟨h, rfl⟩
    convert h.hasDerivAt using 1
    field_simp

/-- **The elasticities of the escape chance (Proposition 8.11).** For `s̄, q̄, d ∈ (0, 1)` and `k` seats, write
`ρ = q̄ ⊕ (1 − d)`, `x = ρ^k`, and `ῑ = s̄ ⊕ x`. The elasticity of `ῑ` in `s̄` is `s̄ (1 − x)/ῑ`; in `ρ_A` it is
`ε_ρ = k (1 − s̄) x/ῑ`; in `q̄` it is `ε_ρ q̄ d/ρ`; and in the honest miss `1 − d` it is `ε_ρ (1 − q̄)(1 − d)/ρ`. -/
theorem elasticities (s q d : ℝ) (k : ℕ) (hs0 : 0 < s) (hs1 : s < 1) (hq0 : 0 < q) (hq1 : q < 1) (_hd0 : 0 < d)
    (hd1 : d < 1) :
    let ρ : ℝ := oplus q (1 - d)
    let x : ℝ := ρ ^ k
    let i : ℝ := oplus s x
    let ερ : ℝ := k * (1 - s) * x / i
    HasElasticity (fun s => oplus s (ρ ^ k)) (s * (1 - x) / i) s ∧
      HasElasticity (fun r => oplus s (r ^ k)) ερ ρ ∧
      HasElasticity (fun q => oplus s (oplus q (1 - d) ^ k)) (ερ * (q * d / ρ)) q ∧
      HasElasticity (fun h => oplus s (oplus q h ^ k)) (ερ * ((1 - q) * (1 - d) / ρ)) (1 - d) := by
  intro ρ x i ερ
  have hd : 0 < 1 - d := by linarith
  have hρ : 0 < ρ := hq0.trans_le (le_oplus_left hq1.le hd.le)
  have hx : 0 < x := pow_pos hρ k
  have hi : 0 < i := by
    simp only [i, Advise.oplus]
    have := mul_pos (sub_pos.2 hs1) hx
    linarith
  have hpow : ∀ (f : ℝ → ℝ) (f' y : ℝ), HasDerivAt f f' y → f y = ρ →
      HasDerivAt (fun y => oplus s (f y ^ k)) ((1 - s) * (k * x / ρ * f')) y := by
    intro f f' y hf hy
    have h1 := ((hf.pow k).const_mul (1 - s)).const_add s
    refine h1.congr_deriv ?_
    rw [hy]
    rcases k with _ | k
    · simp
    · simp only [x, Nat.add_sub_cancel]
      field_simp
      ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s => oplus s (ρ ^ k)) (1 + (0 - 1) * ρ ^ k) s :=
      (hasDerivAt_id s).add (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (ρ ^ k))
    refine h1.congr_deriv ?_
    change _ = s * (1 - x) / i * i / s
    field_simp
    simp only [x]; ring
  · refine (hpow (fun r => r) 1 ρ (hasDerivAt_id ρ) rfl).congr_deriv ?_
    change _ = ερ * i / ρ
    simp only [ερ]
    field_simp
  · have h1 : HasDerivAt (fun q => oplus q (1 - d)) (1 + (0 - 1) * (1 - d)) q :=
      (hasDerivAt_id q).add (((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).mul_const (1 - d))
    refine (hpow _ _ q h1 rfl).congr_deriv ?_
    change _ = ερ * (q * d / ρ) * i / q
    simp only [ερ]
    field_simp
    ring
  · have h1 : HasDerivAt (fun h => oplus q h) ((1 - q) * 1) (1 - d) :=
      ((hasDerivAt_id (1 - d)).const_mul (1 - q)).const_add q
    refine (hpow _ _ (1 - d) h1 rfl).congr_deriv ?_
    change _ = ερ * ((1 - q) * (1 - d) / ρ) * i / (1 - d)
    simp only [ερ]
    field_simp

/-- **The identity (Proposition 8.11):** for `k ≥ 1` seats, `ε_s + ε_ρ/k = 1 − s̄ x/ῑ`. -/
theorem elasticity_identity (s x : ℝ) (k : ℕ) (hk : k ≠ 0) (hi : oplus s x ≠ 0) :
    s * (1 - x) / oplus s x + k * (1 - s) * x / oplus s x / k = 1 - s * x / oplus s x := by
  have h1 := share_identity s x
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  field_simp
  linear_combination h1

/-- **Potency and exposure have elasticity `1` in `γ ῑ E` (Proposition 8.11).** -/
theorem elasticity_potency_exposure (g i E : ℝ) (hg : g ≠ 0) (hE : E ≠ 0) :
    HasElasticity (fun g => g * i * E) 1 g ∧ HasElasticity (fun E => g * i * E) 1 E := by
  refine ⟨?_, ?_⟩
  · refine (((hasDerivAt_id g).mul_const i).mul_const E).congr_deriv ?_
    field_simp
  · refine ((hasDerivAt_id E).const_mul (g * i)).congr_deriv ?_
    field_simp

/-- **Which term to lower, at the margin (Proposition 8.11).** For `s̄ ∈ (0, 1)`, a seat term `x`, and `ῑ = s̄ ⊕ x > 0`,
a small proportional cut in `ρ_A` lowers `ῑ` more than the same cut in `s̄`, that is `ε_ρ > ε_s`, exactly when
`x > s̄/(k (1 − s̄) + s̄)`. -/
theorem margin_condition (s x : ℝ) (k : ℕ) (hs0 : 0 < s) (hs1 : s < 1) (hi : 0 < oplus s x) :
    s * (1 - x) / oplus s x < k * (1 - s) * x / oplus s x ↔ s / (k * (1 - s) + s) < x := by
  have h1 : 0 < k * (1 - s) + s := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg k) (by linarith)) hs0
  rw [div_lt_div_iff_of_pos_right hi, div_lt_iff₀ h1]
  constructor <;> intro h <;> linarith

/-- **Which term to lower, for a cut by the share `r` (Proposition 8.11).** Cutting `ρ_A` by the share `r` leaves a
smaller escape chance than cutting `s̄` by it exactly when `(1 − s̄) x (1 − (1 − r)^k) > r s̄ (1 − x)`, `x = ρ_A^k`. The
two falls are the two sides. -/
theorem cut_condition (s ρ r : ℝ) (k : ℕ) :
    (escape s ρ k - escape s ((1 - r) * ρ) k = (1 - s) * ρ ^ k * (1 - (1 - r) ^ k) ∧
        escape s ρ k - escape ((1 - r) * s) ρ k = r * s * (1 - ρ ^ k)) ∧
      (escape s ((1 - r) * ρ) k < escape ((1 - r) * s) ρ k ↔
        r * s * (1 - ρ ^ k) < (1 - s) * ρ ^ k * (1 - (1 - r) ^ k)) := by
  have h1 : escape s ρ k - escape s ((1 - r) * ρ) k = (1 - s) * ρ ^ k * (1 - (1 - r) ^ k) := by
    unfold Menu2.escape; rw [mul_pow]; ring
  have h2 : escape s ρ k - escape ((1 - r) * s) ρ k = r * s * (1 - ρ ^ k) := by unfold Menu2.escape; ring
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [← h1, ← h2]
  constructor <;> intro h <;> linarith

/-- (helper) `1 − (1 − r)^k` is `r` times a sum of `k` powers of `1 − r`. -/
theorem cut_sum (r : ℝ) (k : ℕ) : 1 - (1 - r) ^ k = r * ∑ i ∈ range k, (1 - r) ^ i := by
  have h := mul_neg_geom_sum (1 - r) k
  rw [← h]; ring

/-- **The condition for a cut tends to the condition at the margin (Proposition 8.11):** `(1 − (1 − r)^k)/r` tends to
`k` as `r` falls to `0`. -/
theorem cut_condition_limit (k : ℕ) :
    Tendsto (fun r : ℝ => (1 - (1 - r) ^ k) / r) (𝓝[>] 0) (𝓝 (k : ℝ)) := by
  have h1 : Tendsto (fun r : ℝ => ∑ i ∈ range k, (1 - r) ^ i) (𝓝[>] 0) (𝓝 (∑ i ∈ range k, (1 - (0 : ℝ)) ^ i)) :=
    ((continuous_finsetSum _ fun i _ => (continuous_const.sub continuous_id).pow i).tendsto 0).mono_left
      nhdsWithin_le_nhds
  simp only [sub_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [cut_sum, mul_div_cancel_left₀ _ (ne_of_gt hr)]

/-- **A larger cut asks no less of `x` (Proposition 8.11).** For cuts `r ≤ r'` in `(0, 1]` and `s̄ ∈ (0, 1)`, the
condition for a cut by `r` reads `x > s̄/(φ(r)(1 − s̄) + s̄)` with `φ(r) = (1 − (1 − r)^k)/r`; `φ` does not rise with
`r` and is at most `k`; so the bound on `x` never falls with `r`, and is never below that at the margin. -/
theorem cut_condition_monotone (s : ℝ) (k : ℕ) (hs0 : 0 < s) (hs1 : s < 1) :
    let φ : ℝ → ℝ := fun r => (1 - (1 - r) ^ k) / r
    (∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ,
        r * s * (1 - x) < (1 - s) * x * (1 - (1 - r) ^ k) ↔ s / (φ r * (1 - s) + s) < x) ∧
      AntitoneOn φ (Set.Ioc 0 1) ∧ (∀ r ∈ Set.Ioc (0 : ℝ) 1, φ r ≤ k) ∧
      MonotoneOn (fun r => s / (φ r * (1 - s) + s)) (Set.Ioc 0 1) ∧
        ∀ r ∈ Set.Ioc (0 : ℝ) 1, s / (k * (1 - s) + s) ≤ s / (φ r * (1 - s) + s) := by
  intro φ
  have hφ : ∀ r ∈ Set.Ioc (0 : ℝ) 1, φ r = ∑ i ∈ range k, (1 - r) ^ i := fun r hr => by
    simp only [φ]; rw [cut_sum, mul_div_cancel_left₀ _ (ne_of_gt hr.1)]
  have h0 : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ φ r := fun r hr => by
    rw [hφ r hr]; exact sum_nonneg fun i _ => pow_nonneg (by linarith [hr.2]) i
  have hpos : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 < φ r * (1 - s) + s := fun r hr =>
    add_pos_of_nonneg_of_pos (mul_nonneg (h0 r hr) (by linarith)) hs0
  have hanti : AntitoneOn φ (Set.Ioc 0 1) := fun r hr r' hr' hrr => by
    rw [hφ r hr, hφ r' hr']
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith [hr'.2]) (by linarith) i
  have hk : ∀ r ∈ Set.Ioc (0 : ℝ) 1, φ r ≤ k := fun r hr => by
    rw [hφ r hr]
    calc ∑ i ∈ range k, (1 - r) ^ i ≤ ∑ _i ∈ range k, (1 : ℝ) :=
          sum_le_sum fun i _ => pow_le_one₀ (by linarith [hr.2]) (by linarith [hr.1])
      _ = k := by simp
  refine ⟨fun r hr x => ?_, hanti, hk, fun r hr r' hr' hrr => ?_, fun r hr => ?_⟩
  · have h1 : 1 - (1 - r) ^ k = r * φ r := by simp only [φ]; field_simp [hr.1.ne']
    rw [div_lt_iff₀ (hpos r hr), h1]
    have hr0 := hr.1
    constructor <;> intro h
    · have h2 : r * (s * (1 - x)) < r * ((1 - s) * x * φ r) := by linarith
      have h3 := lt_of_mul_lt_mul_left h2 hr0.le
      linarith
    · have h3 : s * (1 - x) < (1 - s) * x * φ r := by linarith
      have h2 := mul_lt_mul_of_pos_left h3 hr0
      linarith
  · refine div_le_div_of_nonneg_left hs0.le (hpos r' hr') ?_
    have := mul_le_mul_of_nonneg_right (hanti hr hr' hrr) (by linarith : (0 : ℝ) ≤ 1 - s)
    linarith
  · refine div_le_div_of_nonneg_left hs0.le (hpos r hr) ?_
    have := mul_le_mul_of_nonneg_right (hk r hr) (by linarith : (0 : ℝ) ≤ 1 - s)
    linarith

/-! ### 6. Proposition 8.12 -/

/-- **Where the square-root law is attained (Proposition 8.12(a)).** With a price `π > 0` a draw, `V ≥ 0`, and `a > 0`,
if `√(V a/π) ≥ a` then `N = √(V a/π) − a ≥ 0` draws cost exactly the bound of `Veil.Formulas.draws_sqrt_law`, and so
no more than any other number `N' ≥ 0`. -/
theorem draws_attained {V a π : ℝ} (hV : 0 ≤ V) (ha : 0 < a) (hπ : 0 < π) (h : a ≤ Real.sqrt (V * a / π)) :
    let N : ℝ := Real.sqrt (V * a / π) - a
    0 ≤ N ∧ V * a / (N + a) + π * N = 2 * Real.sqrt (V * a * π) - π * a ∧
      ∀ N' : ℝ, 0 ≤ N' → V * a / (N + a) + π * N ≤ V * a / (N' + a) + π * N' := by
  intro N
  have h1 : 0 < Real.sqrt (V * a / π) := ha.trans_le h
  have h2 : Real.sqrt (V * a * π) = π * Real.sqrt (V * a / π) := by
    rw [show V * a * π = π ^ 2 * (V * a / π) by field_simp, Real.sqrt_mul (sq_nonneg π), Real.sqrt_sq hπ.le]
  have h3 : V * a / Real.sqrt (V * a / π) = π * Real.sqrt (V * a / π) := by
    rw [div_eq_iff h1.ne', mul_assoc, Real.mul_self_sqrt (div_nonneg (mul_nonneg hV ha.le) hπ.le)]
    field_simp
  have h4 : V * a / (N + a) + π * N = 2 * Real.sqrt (V * a * π) - π * a := by
    simp only [N, sub_add_cancel]
    rw [h3, h2]; ring
  exact ⟨sub_nonneg.2 h, h4, fun N' hN' => h4 ▸ draws_sqrt_law hV ha hπ.le hN'⟩

/-- **Otherwise no draw is worth its price (Proposition 8.12(a)).** If `√(V a/π) < a`, the least cost over `N ≥ 0` is at
`N = 0`, and any draws cost strictly more. -/
theorem draws_none {V a π : ℝ} (hV : 0 ≤ V) (ha : 0 < a) (hπ : 0 < π) (h : Real.sqrt (V * a / π) < a) {N : ℝ}
    (hN : 0 ≤ N) :
    V * a / (0 + a) + π * 0 ≤ V * a / (N + a) + π * N ∧
      (0 < N → V * a / (0 + a) + π * 0 < V * a / (N + a) + π * N) := by
  have h1 : V * a / π < a ^ 2 := by
    have h2 := Real.sq_sqrt (div_nonneg (mul_nonneg hV ha.le) hπ.le)
    nlinarith [Real.sqrt_nonneg (V * a / π)]
  have h3 : V < π * a := by
    rw [div_lt_iff₀ hπ] at h1
    have h4 : V * a < π * a * a := by nlinarith
    exact lt_of_mul_lt_mul_right h4 ha.le
  have hNa : 0 < N + a := by linarith
  have h5 : V * a / (N + a) + π * N - (V * a / (0 + a) + π * 0) = N * (π * (N + a) - V) / (N + a) := by
    field_simp; ring
  have h6 : 0 < π * (N + a) - V := by nlinarith [mul_nonneg hπ.le hN]
  refine ⟨?_, fun hN' => ?_⟩
  · have := div_nonneg (mul_nonneg hN h6.le) hNa.le
    linarith
  · have := div_pos (mul_pos hN' h6) hNa
    linarith

/-- **Draws that cost nothing (Proposition 8.12(a)).** At `π = 0` the bound is `0`, and some number `N ≥ 0` of draws
attains it only if `V = 0`. -/
theorem draws_free {V a : ℝ} (_hV : 0 ≤ V) (ha : 0 < a) :
    2 * Real.sqrt (V * a * 0) - 0 * a = 0 ∧ ∀ N : ℝ, 0 ≤ N → (V * a / (N + a) + 0 * N = 0 ↔ V = 0) := by
  refine ⟨by simp, fun N hN => ?_⟩
  have h1 : 0 < N + a := by linarith
  rw [zero_mul, add_zero, div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact h
    · exact absurd h ha.ne'
    · exact absurd h h1.ne'
  · exact fun h => Or.inl (Or.inl h)

/-- (definition) The floor `s̄* = (√(Υ² + 4 Υ ῑ*) − Υ)/2` of Proposition 8.12(b), for the target `t` (`ῑ*`). -/
noncomputable def targetFloor (Y t : ℝ) : ℝ := (Real.sqrt (Y ^ 2 + 4 * Y * t) - Y) / 2

/-- **The optimum of Proposition 8.12(b).** For `Υ > 0` and a target `ῑ* > 0`, `0 < s̄* < ῑ*`, and with
`x* = ῑ* − s̄*`, `s̄*² = Υ x*`. -/
theorem target_optimum {Y t : ℝ} (hY : 0 < Y) (ht : 0 < t) :
    0 < targetFloor Y t ∧ targetFloor Y t < t ∧ targetFloor Y t ^ 2 = Y * (t - targetFloor Y t) := by
  have h0 : 0 ≤ Y ^ 2 + 4 * Y * t := by positivity
  have h1 := Real.sq_sqrt h0
  have h2 := Real.sqrt_nonneg (Y ^ 2 + 4 * Y * t)
  have h3 : targetFloor Y t ^ 2 = Y * (t - targetFloor Y t) := by unfold targetFloor; nlinarith
  have h4 : 0 < targetFloor Y t := by
    have h5 : Y < Real.sqrt (Y ^ 2 + 4 * Y * t) := Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos hY ht])
    unfold targetFloor; linarith
  refine ⟨h4, ?_, h3⟩
  have h5 : 0 < Y * (t - targetFloor Y t) := h3 ▸ pow_pos h4 2
  linarith [(mul_pos_iff_of_pos_left hY).1 h5]

/-- (helper) The two convexity bounds behind Proposition 8.12(b): for positive numbers `1/s ≥ 1/s₀ − (s − s₀)/s₀²`, and
strictly unless `s = s₀`. -/
theorem inv_tangent {s s0 : ℝ} (hs : 0 < s) (hs0 : 0 < s0) :
    1 / s0 - (s - s0) / s0 ^ 2 ≤ 1 / s ∧ (s ≠ s0 → 1 / s0 - (s - s0) / s0 ^ 2 < 1 / s) := by
  have h1 : 1 / s - (1 / s0 - (s - s0) / s0 ^ 2) = (s - s0) ^ 2 / (s * s0 ^ 2) := by field_simp; ring
  have h2 : 0 < s * s0 ^ 2 := by positivity
  refine ⟨?_, fun h => ?_⟩
  · have := div_nonneg (sq_nonneg (s - s0)) h2.le; linarith
  · have := div_pos (pow_pos (abs_pos.2 (sub_ne_zero.2 h)) 2) h2
    rw [sq_abs] at this; linarith

/-- **The least cost of a target (Proposition 8.12(b)).** Seats cost `κ > 0` each and draws `π > 0` each, `0 < ρ < 1`,
`a > 0`, and `Υ = π a ln(1/ρ)/κ`. Among all real numbers `k` of seats and floors `s > 0` that meet the target,
`s + ρ^k ≤ ῑ*`, the cost `κ k + π a/s` is least at `s̄*` and `k* = ln(1/x*)/ln(1/ρ)`, `x* = ῑ* − s̄*`, where the target
is met exactly, and nowhere else. For `ῑ* ≤ 1` the optimal `k*` is positive. -/
theorem target_least {κ π a ρ t : ℝ} (hκ : 0 < κ) (hπ : 0 < π) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < t) :
    let Y : ℝ := π * a * Real.log (1 / ρ) / κ
    let s' : ℝ := targetFloor Y t
    let k' : ℝ := Real.log (1 / (t - s')) / Real.log (1 / ρ)
    (0 < s' ∧ s' + ρ ^ k' = t ∧ s' ^ 2 = Y * ρ ^ k' ∧ (t ≤ 1 → 0 < k')) ∧
      ∀ s k : ℝ, 0 < s → s + ρ ^ k ≤ t →
        κ * k' + π * (a / s') ≤ κ * k + π * (a / s) ∧
          ((s, k) ≠ (s', k') → κ * k' + π * (a / s') < κ * k + π * (a / s)) := by
  intro Y s' k'
  have hl : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  have hlρ : Real.log ρ = -Real.log (1 / ρ) := by rw [one_div, Real.log_inv, neg_neg]
  have hY : 0 < Y := by simp only [Y]; positivity
  obtain ⟨h1, h2, h3⟩ := target_optimum hY ht
  have hx : 0 < t - s' := sub_pos.2 h2
  have hk : ρ ^ k' = t - s' := by
    rw [Real.rpow_def_of_pos hρ0, hlρ]
    have h4 : -Real.log (1 / ρ) * k' = Real.log (t - s') := by
      simp only [k']; rw [one_div (t - s'), Real.log_inv]; field_simp
    rw [h4, Real.exp_log hx]
  refine ⟨⟨h1, by rw [hk]; ring, by rw [hk]; exact h3, fun h => ?_⟩, fun s k hs hst => ?_⟩
  · exact div_pos (Real.log_pos (by rw [lt_div_iff₀ hx]; linarith)) hl
  · set x := ρ ^ k with hxdef
    have hx0 : 0 < x := Real.rpow_pos_of_pos hρ0 k
    have hkx : k = Real.log (1 / x) / Real.log (1 / ρ) := by
      rw [hxdef, one_div (ρ ^ k), Real.log_inv, Real.log_rpow hρ0, hlρ]; field_simp
    set c := κ / Real.log (1 / ρ) with hc
    have hc0 : 0 < c := div_pos hκ hl
    have hb0 : 0 < π * a := mul_pos hπ ha
    have hfoc : π * a / s' ^ 2 = c / (t - s') := by
      rw [h3, div_eq_div_iff (mul_pos hY hx).ne' hx.ne']
      simp only [hc, Y]; field_simp
    have hdiff : κ * k + π * (a / s) - (κ * k' + π * (a / s')) =
        c * Real.log ((t - s') / x) + π * a * (1 / s - 1 / s') := by
      have h5 : κ * k = c * Real.log (1 / x) := by rw [hkx, hc]; ring
      have h6 : κ * k' = c * Real.log (1 / (t - s')) := by simp only [k', hc]; ring
      rw [h5, h6, one_div x, one_div (t - s'), Real.log_inv, Real.log_inv, Real.log_div hx.ne' hx0.ne']
      ring
    have hlog : 1 - x / (t - s') ≤ Real.log ((t - s') / x) := by
      have h5 := Real.one_sub_inv_le_log_of_pos (div_pos hx hx0)
      rwa [inv_div] at h5
    have hlin : π * a * ((s - s') / s' ^ 2) ≤ c * (1 - x / (t - s')) := by
      have h5 : s - s' ≤ (t - s') - x := by linarith
      calc π * a * ((s - s') / s' ^ 2) = c / (t - s') * (s - s') := by rw [← hfoc]; ring
        _ ≤ c / (t - s') * ((t - s') - x) := mul_le_mul_of_nonneg_left h5 (div_pos hc0 hx).le
        _ = c * (1 - x / (t - s')) := by field_simp
    obtain ⟨h7, h8⟩ := inv_tangent hs h1
    have h9 := mul_le_mul_of_nonneg_left hlog hc0.le
    have h10 := mul_le_mul_of_nonneg_left h7 hb0.le
    refine ⟨by nlinarith, fun hne => ?_⟩
    by_cases hss : s = s'
    · have hkk : k ≠ k' := fun h => hne (by rw [hss, h])
      have hxx : x < t - s' := by
        refine lt_of_le_of_ne (by linarith) fun h => hkk ?_
        rw [hkx, h]
      have h11 : 0 < Real.log ((t - s') / x) := Real.log_pos (by rwa [lt_div_iff₀ hx0, one_mul])
      have h12 := mul_pos hc0 h11
      rw [hss] at hdiff ⊢
      rw [sub_self, mul_zero, add_zero] at hdiff
      linarith
    · have h11 := mul_lt_mul_of_pos_left (h8 hss) hb0
      nlinarith

/-- (helper) `s̄*/ῑ*` tends to `1` as the target falls to `0`. -/
theorem targetFloor_ratio {Y : ℝ} (hY : 0 < Y) : Tendsto (fun t => targetFloor Y t / t) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => 2 * Y / (Real.sqrt (Y ^ 2 + 4 * Y * t) + Y)) (𝓝[>] 0)
      (𝓝 (2 * Y / (Real.sqrt (Y ^ 2 + 4 * Y * 0) + Y))) := by
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    refine continuousAt_const.div ?_ (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hY).ne'
    exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_id))).add
      continuous_const).continuousAt
  have h2 : 2 * Y / (Real.sqrt (Y ^ 2 + 4 * Y * 0) + Y) = 1 := by
    rw [mul_zero, add_zero, Real.sqrt_sq hY.le]; field_simp; norm_num
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h3 := Real.sq_sqrt (show 0 ≤ Y ^ 2 + 4 * Y * t by positivity)
  have h4 : 0 < Real.sqrt (Y ^ 2 + 4 * Y * t) + Y := by positivity
  unfold targetFloor
  rw [div_div, div_eq_div_iff h4.ne' (by positivity)]
  nlinarith

/-- **As the target falls, the seat term's share of it is about `ῑ*/Υ` (Proposition 8.12(b)):** the ratio of `x*/ῑ*` to
`ῑ*/Υ` tends to `1`. -/
theorem target_share_limit {Y : ℝ} (hY : 0 < Y) :
    Tendsto (fun t => (t - targetFloor Y t) / t / (t / Y)) (𝓝[>] 0) (𝓝 1) := by
  have h1 := (targetFloor_ratio hY).pow 2
  rw [one_pow] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h2 := (target_optimum hY ht').2.2
  rw [div_pow, h2]
  field_simp

/-- **As the target falls, the cost is about `π a/ῑ*` (Proposition 8.12(b)):** the ratio of the least cost to it tends
to `1`; the draws' part outgrows the seats'. -/
theorem target_cost_limit {κ π a ρ : ℝ} (hκ : 0 < κ) (hπ : 0 < π) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let Y : ℝ := π * a * Real.log (1 / ρ) / κ
    Tendsto (fun t => (κ * (Real.log (1 / (t - targetFloor Y t)) / Real.log (1 / ρ)) + π * (a / targetFloor Y t)) /
      (π * a / t)) (𝓝[>] 0) (𝓝 1) := by
  intro Y
  have hl : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  have hY : 0 < Y := by simp only [Y]; positivity
  have hR := targetFloor_ratio hY
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlt : Tendsto (fun t : ℝ => Real.log t * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h1 : Tendsto (fun t : ℝ => t * Real.log Y - 2 * (Real.log t * t) - 2 * (t * Real.log (targetFloor Y t / t)))
      (𝓝[>] 0) (𝓝 (0 * Real.log Y - 2 * 0 - 2 * (0 * Real.log 1))) :=
    ((hid.mul_const _).sub (hlt.const_mul 2)).sub
      ((hid.mul (hR.log one_ne_zero)).const_mul 2)
  have h2 : Tendsto (fun t : ℝ => κ / (Real.log (1 / ρ) * (π * a)) *
      (t * Real.log Y - 2 * (Real.log t * t) - 2 * (t * Real.log (targetFloor Y t / t))) + (targetFloor Y t / t)⁻¹)
      (𝓝[>] 0) (𝓝 (κ / (Real.log (1 / ρ) * (π * a)) * (0 * Real.log Y - 2 * 0 - 2 * (0 * Real.log 1)) + 1⁻¹)) :=
    (h1.const_mul _).add (hR.inv₀ one_ne_zero)
  simp only [zero_mul, mul_zero, sub_zero, zero_add, inv_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  obtain ⟨h3, h4, h5⟩ := target_optimum hY ht'
  have hx : 0 < t - targetFloor Y t := sub_pos.2 h4
  have h6 : Real.log (1 / (t - targetFloor Y t)) = Real.log Y - 2 * (Real.log t + Real.log (targetFloor Y t / t)) := by
    have h7 : 1 / (t - targetFloor Y t) = Y / targetFloor Y t ^ 2 := by rw [h5]; field_simp
    rw [h7, Real.log_div hY.ne' (pow_pos h3 2).ne', Real.log_pow, Real.log_div h3.ne' ht'.ne']
    push_cast; ring
  rw [h6]
  field_simp
  ring

end Veil.PanelRest
