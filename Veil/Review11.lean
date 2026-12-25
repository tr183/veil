/-
veil: W26, the claims a citation sweep found only partly checked (Sections 7, 10, 11, Appendix D and supplement
Section S10). PROOFS, 6 December 2026.
The statements are those of statements/Review11_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Part A: Proposition 10.7(e), the least hazard `H*` rises with every input `γ`, `ῑ`, `λ`, `u` and `u°`
(`Veil.Guarantee2.leastHazard`, from `Veil.riskHazard_mono` over the fixed box). Part B: Proposition 11.5(f) with one
stock, the most a sound gate sustains for every recovery rate `r_lo ≥ 0`, the rate `0` included
(`Veil.Stock3`'s gate). Part C: Proposition 10.17(2)'s worked recovery counts by a draw, not only at it
(`Veil.Guarantee3`). Part D: Section 7, the randomized Neyman–Pearson power is under `0.8` at the counts where
`examples/power_minima.py` starts its scans, `2,000` and `8,000`, so it is under `0.8` at every smaller count
(`Veil.Leftovers.np_below_stays_below`). Part E: supplement Section S10, measurement 6: at the true removal chance
`1/50` the KL test's power is below `0.8` at the `96` counts from `3,581` to `3,632`, `3,653` to `3,684` and `3,726`
to `3,737` and at least `0.8` at the other counts from `3,581` to `3,738` (`Veil.Leftovers.klPower`). Part F:
Appendix D's log has `60` kernel events (`Veil.BottleneckII.appBLog`).
-/
import Veil.Review8
import Veil.Stock3
import Veil.Guarantee3
import Veil.Leftovers
import Veil.BottleneckII

open scoped BigOperators
open Matrix Filter Topology

namespace Veil.Review11

open Veil

noncomputable section

/-! ## A. Proposition 10.7(e): the least hazard rises with every input -/

section LeastHazard

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 10.7(e), `H*` rises with every input.** With demands `D ≥ 0`, potency `0 ≤ γ ≤ γ'`, escape bound
`0 ≤ ῑ ≤ ῑ'`, chances `0 ≤ λ ≤ λ'` that refused work runs elsewhere, own hazards `u ≤ u'` and hazards elsewhere
`0 ≤ u° ≤ u°'`, the least worst-case total hazard over the plans `0 ≤ e ≤ D` at the first inputs is at most that at
the second: the infimum over a fixed box of functions each of which rises (`Veil.riskHazard_mono`). -/
theorem leastHazard_mono (m : ℕ) (g g' ib ib' : ℝ) (lam lam' u u' uo uo' D : ι → ℝ)
    (hg : 0 ≤ g) (hgg : g ≤ g') (hib : 0 ≤ ib) (hibb : ib ≤ ib')
    (hlam : ∀ p, 0 ≤ lam p) (hlaml : ∀ p, lam p ≤ lam' p) (huu : ∀ p, u p ≤ u' p)
    (huo : ∀ p, 0 ≤ uo p) (huouo : ∀ p, uo p ≤ uo' p) (hD : ∀ p, 0 ≤ D p) :
    Guarantee2.leastHazard m g ib lam u uo D ≤ Guarantee2.leastHazard m g' ib' lam' u' uo' D := by
  unfold Guarantee2.leastHazard
  have hne : (Set.Icc (0 : ι → ℝ) D).Nonempty := ⟨0, le_rfl, fun p => hD p⟩
  have hbdd : BddBelow ((fun e => riskHazard m g ib lam u uo D e) '' Set.Icc 0 D) :=
    (isCompact_Icc.image (Rule.riskHazard_continuous m g ib lam u uo D)).bddBelow
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨e, he, rfl⟩
  refine (csInf_le hbdd ⟨e, he, rfl⟩).trans ?_
  exact riskHazard_mono m g g' ib ib' lam lam' u u' uo uo' D e hg hgg hib hibb hlam hlaml huu huo huouo
    (fun p => he.1 p) (fun p => he.2 p)

end LeastHazard

/-! ## B. Proposition 11.5(f) with one stock, for every recovery rate `r_lo ≥ 0` -/

section Scalar

open Veil.Stock2 Veil.Stock3

/-- (helper) From empty with one stock at rate `0` and every delay `D`, the gate's bound is the admissions times
`g_hi`. -/
theorem scalar_bound_zero (g_hi : ℝ) (e : ℕ → ℝ) (D u : ℕ) :
    delayBound (Matrix.of fun _ _ : Unit => 1 - 0) (fun _ => g_hi) 0 e (fun _ => D) u ()
      = ∑ s ∈ Finset.range u, e s * g_hi := by
  rw [delayBound_empty]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [scalar_charge 0 g_hi le_rfl zero_le_one]
  simp

/-- (helper) The constant `e` admitted in the steps before `K`, at rate `0`, has bound `K e g_hi` at round `K`. -/
theorem scalar_bound_zero_const (g_hi e : ℝ) (D K : ℕ) (c : ℕ → Prop) [DecidablePred c] (hc : ∀ s < K, c s) :
    delayBound (Matrix.of fun _ _ : Unit => 1 - 0) (fun _ => g_hi) 0 (fun s => if c s then e else 0)
      (fun _ => D) K () = K * e * g_hi := by
  rw [scalar_bound_zero]
  rw [Finset.sum_congr rfl fun s hs => by rw [ite_eq_left (hc s (Finset.mem_range.mp hs))]]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- (helper) With one stock at a rate `r_lo > 0`, `N = 1/r_lo` inverts `1 − Abar`, and its weight is `1/r_lo`. -/
theorem scalar_inverse (r_lo : ℝ) (hr0 : 0 < r_lo) :
    (Matrix.of fun _ _ : Unit => 1 / r_lo) * (1 - Matrix.of fun _ _ : Unit => 1 - r_lo) = 1 ∧
      ∀ j, r_lo * coupledW (Matrix.of fun _ _ : Unit => 1 / r_lo) j ≤ 1 := by
  refine ⟨?_, fun j => ?_⟩
  · ext i j
    cases i; cases j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply, Fintype.sum_unique, Matrix.one_apply_eq]
    rw [show (1 : ℝ) - (1 - r_lo) = r_lo by ring, one_div, inv_mul_cancel₀ hr0.ne']
  · simp only [coupledW, Matrix.of_apply, Fintype.sum_unique]
    exact (mul_one_div_cancel hr0.ne').le

/-- **Proposition 11.5(f) with one stock, every rate `r_lo ≥ 0`: admitted forever.** With `0 ≤ r_lo ≤ 1`,
`g_hi > 0`, a threshold `xstar ≥ 0` and every delay `D`, a constant `e ≥ 0` is admitted forever from empty (with the
constant admitted in steps `0 … t` counted, the bound is at most `xstar` in every round, for every `t`) exactly when
`e ≤ r_lo · xstar / (g_hi (1 + r_lo D))`. At `r_lo = 0` the rate is `0`: no positive constant is admitted forever. -/
theorem scalar_admitted_iff (r_lo g_hi xstar e : ℝ) (D : ℕ) (hr0 : 0 ≤ r_lo) (hr1 : r_lo ≤ 1) (hg : 0 < g_hi)
    (hx : 0 ≤ xstar) (he : 0 ≤ e) :
    (∀ t u, delayBound (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) 0 (fun s => if s ≤ t then e else 0)
        (fun _ => D) u () ≤ xstar) ↔ e ≤ r_lo * xstar / (g_hi * (1 + r_lo * D)) := by
  rcases hr0.lt_or_eq with hr | hr
  · obtain ⟨hinv, hρw⟩ := scalar_inverse r_lo hr
    have h1 := delay_constant_iff (Matrix.of fun _ _ : Unit => 1 / r_lo) (Matrix.of fun _ _ : Unit => 1 - r_lo)
      (fun _ => g_hi) (fun _ => xstar) e r_lo D (fun _ _ => by simp only [Matrix.of_apply]; positivity)
      (fun _ _ => by simp only [Matrix.of_apply]; linarith) hinv hr hρw (fun _ => hg.le) he
    have hs := scalar_rate r_lo g_hi xstar D hr hr1 hg
    constructor
    · intro h
      have h2 := h1.mp (fun t u _ => h t u) ()
      rw [hs.1] at h2
      exact (hs.2 e).mp h2
    · intro h t u
      exact h1.mpr (fun i => by cases i; rw [hs.1]; exact (hs.2 e).mpr h) t u ()
  · subst hr
    simp only [zero_mul, zero_div]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      obtain ⟨K, hK⟩ := exists_nat_gt (xstar / (e * g_hi))
      have hpos : 0 < e * g_hi := mul_pos hc hg
      have h2 := h K K
      rw [scalar_bound_zero_const g_hi e D K (fun s => s ≤ K) (fun s hs => hs.le)] at h2
      rw [div_lt_iff₀ hpos] at hK
      nlinarith
    · intro h t u
      have he0 : e = 0 := le_antisymm h he
      subst he0
      rw [scalar_bound_zero]
      simp [hx]

/-- **Proposition 11.5(f) with one stock, every rate `r_lo ≥ 0`: no sound gate sustains more.** With
`0 ≤ r_lo ≤ 1`, `g_hi > 0` and every delay `D`, if a constant `e ≥ 0` exceeds `r_lo · xstar / (g_hi (1 + r_lo D))`,
there are a round `K` and landings within the windows of delay `D` (each of the admissions of `e` in steps
`0 … K − 1` landing `e · g_hi` in all) such that the path from empty with the rate at its bound takes the stock above
`xstar` in round `K`. So any gate sound for every path within the bounds refuses `e` by round `K`; at `r_lo = 0`
this holds for every `e > 0`. -/
theorem scalar_no_sound_gate (r_lo g_hi xstar e : ℝ) (D : ℕ) (hr0 : 0 ≤ r_lo) (hr1 : r_lo ≤ 1) (hg : 0 < g_hi)
    (he : 0 ≤ e) (hover : r_lo * xstar / (g_hi * (1 + r_lo * D)) < e) :
    ∃ (K : ℕ) (L : ℕ → ℕ → Unit → ℝ), (∀ s j m, 0 ≤ L s j m) ∧ (∀ s j, (j < s ∨ s + D < j) → L s j = 0) ∧
      (∀ s m, ∑ j ∈ Finset.Icc s (s + D), L s j m = (if s < K then e else 0) * g_hi) ∧
      ∀ X : ℕ → Unit → ℝ, X 0 = 0 →
        (∀ t, X (t + 1) = (Matrix.of fun _ _ : Unit => 1 - r_lo) *ᵥ X t + ∑ s ∈ Finset.range (t + 1), L s t) →
          xstar < X K () := by
  rcases hr0.lt_or_eq with hr | hr
  · obtain ⟨hinv, hρw⟩ := scalar_inverse r_lo hr
    have hs := scalar_rate r_lo g_hi xstar D hr hr1 hg
    have hover' : xstar < e * delayG (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) D () := by
      rw [hs.1]
      by_contra hc
      push Not at hc
      exact absurd ((hs.2 e).mp hc) (not_le.mpr hover)
    obtain ⟨K, L, h0, hw, hsum, hX⟩ := delay_no_sound_gate (Matrix.of fun _ _ : Unit => 1 / r_lo)
      (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) (fun _ => xstar) e r_lo D ()
      (fun _ _ => by simp only [Matrix.of_apply]; positivity) (fun _ _ => by simp only [Matrix.of_apply]; linarith)
      hinv hr hρw (fun _ => hg.le) he hover'
    exact ⟨K, L, h0, hw, hsum, hX⟩
  · subst hr
    simp only [zero_mul, zero_div] at hover
    obtain ⟨K, hK⟩ := exists_nat_gt (xstar / (e * g_hi))
    have hpos : 0 < e * g_hi := mul_pos hover hg
    have hover' : xstar < delayBound (Matrix.of fun _ _ : Unit => 1 - 0) (fun _ => g_hi) 0
        (fun s => if s < K then e else 0) (fun _ => D) K () := by
      rw [scalar_bound_zero_const g_hi e D K (fun s => s < K) (fun s hs => hs)]
      rw [div_lt_iff₀ hpos] at hK
      linarith
    obtain ⟨L, h0, hw, hsum, hX⟩ := delay_refusal_forced (Matrix.of fun _ _ : Unit => 1 - 0) (fun _ => g_hi) 0
      (fun _ => xstar) (fun s => if s < K then e else 0) (fun _ => D) K () (fun _ => hg.le)
      (fun s => by split_ifs <;> simp [he]) hover'
    exact ⟨K, L, h0, hw, hsum, hX⟩

end Scalar

/-! ## C. Proposition 10.17(2): the worked recovery counts by a draw -/

section Recovery

open Veil.Guarantee3

/-- (helper) A sequence valid for every `n` at once at level `1/1000` never lies below `1/1000` at draw `0`. -/
theorem not_below_at_zero (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (hV : AnytimeValid (1 / 1000) U)
    (r : ℕ → Bool) : ¬ U 0 r < 1 / 1000 := by
  intro hr
  have := hV 0 (1 / 1000) (by norm_num) (by norm_num)
  have hc : ∀ r' : Fin 0 → Bool, ∃ n ≤ 0, U n (ext r') < 1 / 1000 := fun r' =>
    ⟨0, le_rfl, by rw [hU 0 (ext r') r (fun i hi => absurd hi (Nat.not_lt_zero _))]; exact hr⟩
  simp only [hc, ite_true, recProb, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const,
    Finset.card_univ, Fintype.card_unique, one_smul] at this
  norm_num at this

/-- (helper) After an event at the first draw and none after it, the record holds one event by every draw `m > 0`. -/
theorem evCount_first (h : ℕ → Bool) (h0 : h 0 = true) (hrest : ∀ i, 0 < i → h i = false) (m : ℕ) (hm : 0 < m) :
    evCount h m = 1 := by
  simp only [evCount]
  rw [Finset.card_eq_one]
  refine ⟨0, Finset.ext fun i => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hi⟩
    by_contra hne
    rw [hrest i (Nat.pos_of_ne_zero hne)] at hi
    exact Bool.noConfusion hi
  · rintro rfl; exact ⟨hm, h0⟩

/-- (helper) Recovery by draw `m ≤ M` costs at least recovery at draw `M`: if the bound lies below `1/1000` at some
draw `m ≤ M` after an event at the first draw, then `(1 − x)^N ≤ δ − x (1 − x)^(M − 1)` at `x = δ = 1/1000`. -/
theorem recovery_by (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (hV : AnytimeValid (1 / 1000) U) (N : ℕ)
    (hclean : U N (fun _ => false) < 1 / 1000) (h : ℕ → Bool) (h0 : h 0 = true) (hrest : ∀ i, 0 < i → h i = false)
    (M m : ℕ) (hmM : m ≤ M) (hr : U m h < 1 / 1000) :
    (1 - (1 : ℝ) / 1000) ^ N ≤ 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (M - 1) := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hz | hz
    · subst hz; exact absurd hr (not_below_at_zero U hU hV h)
    · exact hz
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hz | hz
    · subst hz; exact absurd hclean (not_below_at_zero U hU hV _)
    · exact hz
  have := (recovery_price U hU (1 / 1000) (1 / 1000) (by norm_num) (by norm_num) hV N m h hclean hr
    ⟨0, hN, hm0, h0⟩).2
  rw [evCount_first h h0 hrest m hm0, pow_one] at this
  have h0' : (0 : ℝ) ≤ 1 - 1 / 1000 := by norm_num
  have h1' : (1 : ℝ) - 1 / 1000 ≤ 1 := by norm_num
  have hmono : (1 - (1 : ℝ) / 1000) ^ (M - 1) ≤ (1 - 1 / 1000) ^ (m - 1) :=
    pow_le_pow_of_le_one h0' h1' (by omega)
  linarith

set_option maxRecDepth 200000 in
/-- **Proposition 10.17(2) at the worked values, by a draw.** At `x = δ = 1/1000`, a sequence valid for every `n` at
once that lies below `x` on the clean record at `N` and, after an event at the first draw and none after it, lies
below `x` at some draw no later than `100` (resp. `2,000`) has `N ≥ 9,265` (resp. `N ≥ 7,050`). An earlier draw costs
at least as many clean draws as a later one. -/
theorem recovery_counts_by (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (hV : AnytimeValid (1 / 1000) U) (N : ℕ)
    (hclean : U N (fun _ => false) < 1 / 1000) (h : ℕ → Bool) (h0 : h 0 = true) (hrest : ∀ i, 0 < i → h i = false) :
    (∀ m ≤ 100, U m h < 1 / 1000 → 9265 ≤ N) ∧ (∀ m ≤ 2000, U m h < 1 / 1000 → 7050 ≤ N) := by
  obtain ⟨⟨-, a1⟩, -, -, ⟨-, a4⟩, -⟩ := Guarantee3.worked_recovery
  have h0' : (0 : ℝ) ≤ 1 - 1 / 1000 := by norm_num
  have h1' : (1 : ℝ) - 1 / 1000 ≤ 1 := by norm_num
  refine ⟨fun m hm hr => ?_, fun m hm hr => ?_⟩
  · have := recovery_by U hU hV N hclean h h0 hrest 100 m hm hr
    by_contra hlt
    push Not at hlt
    have hmono : (1 - (1 : ℝ) / 1000) ^ 9264 ≤ (1 - 1 / 1000) ^ N := pow_le_pow_of_le_one h0' h1' (by omega)
    exact (this.trans_lt (a1.trans_le hmono)).false
  · have := recovery_by U hU hV N hclean h h0 hrest 2000 m hm hr
    by_contra hlt
    push Not at hlt
    have hmono : (1 - (1 : ℝ) / 1000) ^ 7049 ≤ (1 - 1 / 1000) ^ N := pow_le_pow_of_le_one h0' h1' (by omega)
    exact (this.trans_lt (a4.trans_le hmono)).false

end Recovery

/-! ## D. Section 7: the Neyman–Pearson power where the scans start -/

section NeymanPearson

open Veil.Leftovers Veil.MeasuredIII

/-- (helper) The threshold test that certifies on at most `c` events has chance `P(Bin(n, x) ≤ c)` at every rate. -/
theorem threshold_exp_cdf (n c : ℕ) (hc : c < n) (x : ℝ) :
    npExp n x (npThreshold (c + 1) 0) = binCdf n x c := by
  rw [c_threshold_exp n (c + 1) (by omega) 0 x]
  simp [binCdf, npPmf]

/-- (helper) **The Neyman–Pearson power is at most a distribution function.** Let `0 ≤ p ≤ x₀`, `0 < x₀ < 1`,
`δ ≥ 0`, `c < n`. If `δ ≤ P(Bin(n, x₀) ≤ c)`, every randomized level-`δ` test of the count has power at most
`P(Bin(n, p) ≤ c)` at the rate `p`. -/
theorem npPower_le_cdf (n c : ℕ) (hc : c < n) {p x0 δ : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0)
    (hx1 : x0 < 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ binCdf n x0 c) : npPower n x0 δ p ≤ binCdf n p c := by
  unfold npPower
  apply csSup_le
  · refine ⟨_, ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩, rfl⟩⟩
    simp [npExp]
    exact hδ0
  · rintro _ ⟨φ, ⟨hφ, hφδ⟩, rfl⟩
    rw [← threshold_exp_cdf n c hc p]
    exact np_threshold_most_powerful n (c + 1) (by omega) 0 hp0 hpx hx0 hx1 φ hφ
      (by rw [threshold_exp_cdf n c hc x0]; linarith)

/-- (helper) A lower bound on `P(Bin(n, a/b) ≤ y)` checked in natural numbers. -/
theorem cdf_ge_of_nat (n a b y d : ℕ) (hab : a < b) (hd : 0 < d) (h : b ^ n ≤ d * (cdfIter n a (b - a) y).2) :
    1 / (d : ℝ) ≤ binCdf n ((a : ℝ) / b) y := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le a) hab)
  rw [binCdf_nat n a b y hab, div_le_div_iff₀ (by exact_mod_cast hd) (by positivity)]
  have := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at this
  linarith

/-- (helper) An upper bound on `P(Bin(n, a/b) ≤ y)` checked in natural numbers. -/
theorem cdf_lt_of_nat (n a b y wn wd : ℕ) (hab : a < b) (hwd : 0 < wd)
    (h : wd * (cdfIter n a (b - a) y).2 < wn * b ^ n) : binCdf n ((a : ℝ) / b) y < (wn : ℝ) / wd := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le a) hab)
  rw [binCdf_nat n a b y hab, div_lt_div_iff₀ (by positivity) (by exact_mod_cast hwd)]
  have := (Nat.cast_lt (α := ℝ)).mpr h
  push_cast at this
  linarith

set_option maxRecDepth 200000 in
/-- **Section 7, the Neyman–Pearson power where the scans start (`examples/power_minima.py`).** With the true rate
`p = 1/100` and level `δ_s = 1/6000`, the randomized Neyman–Pearson test of the count has power under `0.8` at
`2,000` plants for `x₀ = 2/100` (at most `P(Bin(2000, 1/100) ≤ 20)`, as `P(Bin(2000, 2/100) ≤ 20) ≥ δ_s`) and at
`8,000` plants for `x₀ = 15/1000` (at most `P(Bin(8000, 1/100) ≤ 83)`). -/
theorem np_power_at_start :
    npPower 2000 (2 / 100) (1 / 6000) (1 / 100) < 4 / 5 ∧ npPower 8000 (15 / 1000) (1 / 6000) (1 / 100) < 4 / 5 := by
  have e2 : (2 / 100 : ℝ) = ((1 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by norm_num
  have e15 : (15 / 1000 : ℝ) = ((3 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := by norm_num
  have ep : (1 / 100 : ℝ) = ((1 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) := by norm_num
  have ed : (1 / 6000 : ℝ) = 1 / ((6000 : ℕ) : ℝ) := by norm_num
  have ew : (4 / 5 : ℝ) = ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  constructor
  · have hlo : (1 / 6000 : ℝ) ≤ binCdf 2000 (2 / 100) 20 := by
      rw [ed, e2]; exact cdf_ge_of_nat 2000 1 50 20 6000 (by norm_num) (by norm_num) (by decide +kernel)
    have hhi : binCdf 2000 (1 / 100) 20 < 4 / 5 := by
      rw [ep, ew]; exact cdf_lt_of_nat 2000 1 100 20 4 5 (by norm_num) (by norm_num) (by decide +kernel)
    exact (npPower_le_cdf 2000 20 (p := 1 / 100) (x0 := 2 / 100) (δ := 1 / 6000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo).trans_lt hhi
  · have hlo : (1 / 6000 : ℝ) ≤ binCdf 8000 (15 / 1000) 83 := by
      rw [ed, e15]; exact cdf_ge_of_nat 8000 3 200 83 6000 (by norm_num) (by norm_num) (by decide +kernel)
    have hhi : binCdf 8000 (1 / 100) 83 < 4 / 5 := by
      rw [ep, ew]; exact cdf_lt_of_nat 8000 1 100 83 4 5 (by norm_num) (by norm_num) (by decide +kernel)
    exact (npPower_le_cdf 8000 83 (p := 1 / 100) (x0 := 15 / 1000) (δ := 1 / 6000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo).trans_lt hhi

/-- **Section 7, below the counts the scans check, the power stays under `0.8`.** At every count `n ≤ 2,000`
(for `x₀ = 2/100`) and every `n ≤ 8,000` (for `x₀ = 15/1000`), with `p = 1/100` and `δ_s = 1/6000`, both the
randomized Neyman–Pearson test and the exact test have power under `0.8` (`np_power_at_start` with
`Veil.Leftovers.np_below_stays_below`). -/
theorem np_stays_below_at_start :
    (∀ n ≤ 2000, npPower n (2 / 100) (1 / 6000) (1 / 100) < 4 / 5 ∧
      testPower n (2 / 100) (1 / 6000) (1 / 100) < 4 / 5) ∧
    (∀ n ≤ 8000, npPower n (15 / 1000) (1 / 6000) (1 / 100) < 4 / 5 ∧
      testPower n (15 / 1000) (1 / 6000) (1 / 100) < 4 / 5) := by
  obtain ⟨h2, h15⟩ := np_power_at_start
  exact ⟨np_below_stays_below (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      2000 h2,
    np_below_stays_below (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      8000 h15⟩

end NeymanPearson

/-! ## E. Supplement Section S10, measurement 6: where the power at `1/50` dips below `0.8` -/

section Dips

open Veil.Leftovers Veil.MeasuredIII

/-- (helper) The checks below `0.8` from `3,581` to `3,632` (`65` removals do not certify). -/
theorem dipScan_1 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 3581 (List.replicate 52 65) = true := by
  decide +kernel

/-- (helper) The checks below `0.8` from `3,653` to `3,684` (`66` removals do not certify). -/
theorem dipScan_2 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 3653 (List.replicate 32 66) = true := by
  decide +kernel

/-- (helper) The checks below `0.8` from `3,726` to `3,737` (`67` removals do not certify). -/
theorem dipScan_3 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 3726 (List.replicate 12 67) = true := by
  decide +kernel

/-- (helper) The checks at least `0.8` from `3,633` to `3,652` (`66` removals certify). -/
theorem dipHigh_1 :
    (List.range' 3633 20).all (fun n => highCheck 250000 24163029 6000 1 50 (2 ^ 700) n 66) = true := by
  decide +kernel

/-- (helper) The checks at least `0.8` from `3,685` to `3,725` (`67` removals certify). -/
theorem dipHigh_2 :
    (List.range' 3685 41).all (fun n => highCheck 250000 24163029 6000 1 50 (2 ^ 700) n 67) = true := by
  decide +kernel

/-- (helper) The check at least `0.8` at `3,738` (`68` removals certify). -/
theorem dipHigh_3 : highCheck 250000 24163029 6000 1 50 (2 ^ 700) 3738 68 = true := by
  decide +kernel

/-- (helper) A run of passing checks at least `0.8`. -/
theorem high_of_all (n0 k t n : ℕ)
    (h : (List.range' n0 k).all (fun n => highCheck 250000 24163029 6000 1 50 (2 ^ 700) n t) = true)
    (h1 : n0 ≤ n) (h2 : n < n0 + k) : 4 / 5 ≤ klPower n remNeed (1 / 6000) (1 / 50) := by
  have hn := List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨h1, h2⟩)
  have h50 : (1 / 50 : ℝ) = ((1 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by norm_num
  rw [h50]
  exact a_high 1 50 (by norm_num) n t hn

/-- (helper) A run of passing checks below `0.8`. -/
theorem low_of_scan (n0 n : ℕ) (L : List ℕ) (h0 : 0 < n0)
    (h : lowScan 250000 24163029 6000 1 50 (2 ^ 700) n0 L = true) (h1 : n0 ≤ n) (h2 : n < n0 + L.length) :
    klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5 := by
  have h50 : (1 / 50 : ℝ) = ((1 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by norm_num
  rw [h50]
  exact a_low 1 50 (by norm_num) L n0 h0 h n h1 h2

/-- **Measurement 6 of Section S10, where the power at `1/50` falls below `0.8` (`examples/extra_counts.py`).** With
the need `250000/24163029` certified by the KL lower confidence bound at `δ_s = 1/6000` and a true removal chance
`1/50`, the power is below `0.8` at every count from `3,581` to `3,632`, from `3,653` to `3,684` and from `3,726` to
`3,737` (`96` counts), and at least `0.8` at every count from `3,633` to `3,652` and from `3,685` to `3,725`, and at
`3,738`. -/
theorem worked_removal_dips :
    (∀ n, 3581 ≤ n → n ≤ 3632 → klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5) ∧
    (∀ n, 3633 ≤ n → n ≤ 3652 → 4 / 5 ≤ klPower n remNeed (1 / 6000) (1 / 50)) ∧
    (∀ n, 3653 ≤ n → n ≤ 3684 → klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5) ∧
    (∀ n, 3685 ≤ n → n ≤ 3725 → 4 / 5 ≤ klPower n remNeed (1 / 6000) (1 / 50)) ∧
    (∀ n, 3726 ≤ n → n ≤ 3737 → klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5) ∧
    4 / 5 ≤ klPower 3738 remNeed (1 / 6000) (1 / 50) := by
  refine ⟨fun n h1 h2 => ?_, fun n h1 h2 => ?_, fun n h1 h2 => ?_, fun n h1 h2 => ?_, fun n h1 h2 => ?_, ?_⟩
  · exact low_of_scan 3581 n _ (by norm_num) dipScan_1 h1 (by simp; omega)
  · exact high_of_all 3633 20 66 n dipHigh_1 h1 (by omega)
  · exact low_of_scan 3653 n _ (by norm_num) dipScan_2 h1 (by simp; omega)
  · exact high_of_all 3685 41 67 n dipHigh_2 h1 (by omega)
  · exact low_of_scan 3726 n _ (by norm_num) dipScan_3 h1 (by simp; omega)
  · have h50 : (1 / 50 : ℝ) = ((1 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by norm_num
    rw [h50]
    exact a_high 1 50 (by norm_num) 3738 68 dipHigh_3

end Dips

/-! ## F. Appendix D: the kernel events of the log -/

section AppB

open Veil.BottleneckII

/-- **Appendix D's log has `60` kernel events.** Of the `78` entries of `appBLog`, `60` are events of the kernel
(`kernelEvents`, the five round openings, `52` admissions and the referral, resolution and exit of T3's case), and the
other `18` (the eleven registrations, the desk's refusal, the certificate's failure, the forfeit and T3's four case
records) are not. -/
theorem appB_kernel_events :
    (kernelEvents appBLog).length = 60 ∧ appBLog.length - (kernelEvents appBLog).length = 18 ∧
    ((kernelEvents appBLog).filter (fun e => match e with | .newRound .. => true | _ => false)).length = 5 ∧
    ((kernelEvents appBLog).filter (fun e => match e with | .admit .. => true | _ => false)).length = 52 := by
  decide

end AppB

end

end Veil.Review11
