/-
veil: W23, the propositions of the eighth review (Sections 10 and 12, Appendix D, and the program of experiments, Section S14). PROOFS, 5 December 2026.
The statements are those of statements/Review8_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Part A: Proposition 10.17(2), the exact condition for recovery and its strict form at `x ≥ k/m` (`Veil.Guarantee3`'s
records and validity for every `n` at once). Part B: Proposition 10.7(e), the least hazard moves with the escape bound
and the least plans need not. Part C: Proposition 10.13(a), the slope of an affine hazard is a subgradient, and another
qualifying subgradient can price a floor lower. Part D: Proposition 10.17(5), the cap-only installations, the equal
share and the clipped rate `min(1, h + q̄)`. Part E: Proposition 12.2(5), admission against committed obligations.
Part F: the guarantee with removal with the lives counted over the horizon only (`Veil.Capstone`). Part G: the level
criterion, signed and clipped. Part H: Appendix D.4, a confirmation keyed on the case. Part I: the program of experiments, Section S14, rules of
reporting: attempts at one decision share one level (`Veil.Levers.telescope`), with the worked quotas.
-/
import Veil.Guarantee3
import Veil.Guarantee2
import Veil.Panels4
import Veil.Capstone
import Veil.BottleneckII
import Veil.Levers

open scoped BigOperators
open Filter Topology

namespace Veil.Review8

open Veil

noncomputable section

/-! ## A. Proposition 10.17(2): the exact condition for recovery -/

section Recovery

open Veil.Guarantee3

/-- **The chance at rate `p` that the draws begin with `N` clean ones or with a given record** of `m` draws holding
`k` events: `f_N(p) = (1 − p)^N + p^k (1 − p)^(m − k)`. -/
def fTwo (N m k : ℕ) (p : ℝ) : ℝ := (1 - p) ^ N + p ^ k * (1 - p) ^ (m - k)

/-- (helper) `f_N` is continuous. -/
theorem fTwo_continuous (N m k : ℕ) : Continuous (fTwo N m k) := by
  unfold fTwo; fun_prop

/-- (helper) `f_N` is nonnegative on `[0, 1]`. -/
theorem fTwo_nonneg (N m k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ fTwo N m k p := by
  unfold fTwo
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- (helper, as W22's `Veil.Review7.binom_antitoneOn`) `y^k (1 − y)^(m − k)` does not rise on `[k/m, 1]`. -/
theorem binom_antitoneOn (k m : ℕ) (hkm : k ≤ m) :
    AntitoneOn (fun y : ℝ => y ^ k * (1 - y) ^ (m - k)) (Set.Icc ((k : ℝ) / m) 1) := by
  rcases Nat.eq_zero_or_pos (m - k) with hj | hj
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · have hk : k = 0 := by omega
      subst hk; subst hm
      intro a _ b _ _
      simp
    · have hk : k = m := by omega
      subst hk
      intro a ha b hb _
      have hm' : (0 : ℝ) < k := by exact_mod_cast hm
      have h1 : (k : ℝ) / k = 1 := div_self hm'.ne'
      rw [h1] at ha hb
      have : a = b := by rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]
      rw [this]
  · have hm : 0 < m := by omega
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (by fun_prop : Continuous (fun y : ℝ => y ^ k * (1 - y) ^ (m - k))).continuousOn
    · exact (by fun_prop : Differentiable ℝ (fun y : ℝ => y ^ k * (1 - y) ^ (m - k))).differentiableOn
    · intro y hy
      rw [interior_Icc] at hy
      have hd : HasDerivAt (fun y : ℝ => y ^ k * (1 - y) ^ (m - k))
          ((k : ℝ) * y ^ (k - 1) * (1 - y) ^ (m - k) + y ^ k * (((m - k : ℕ) : ℝ) * (1 - y) ^ (m - k - 1) * (-1)))
          y := by
        have h1 := hasDerivAt_pow k y
        have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by
          simpa using (hasDerivAt_id y).const_sub 1
        have h3 := (hasDerivAt_pow (m - k) (1 - y)).comp y h2
        exact h1.mul h3
      rw [hd.deriv]
      have hy0 : 0 < y := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) hm'.le) hy.1
      have hy1 : 0 < 1 - y := by linarith [hy.2]
      have hky : (k : ℝ) < m * y := by have h1 := hy.1; rw [div_lt_iff₀ hm'] at h1; linarith
      obtain ⟨j, hjd⟩ : ∃ j, m - k = j + 1 := ⟨m - k - 1, by omega⟩
      have hjc : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := by rw [Nat.cast_sub hkm]
      rcases Nat.eq_zero_or_pos k with hk0 | hkp
      · subst hk0
        simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
        have : 0 ≤ ((m - 0 : ℕ) : ℝ) * (1 - y) ^ (m - 0 - 1) := by positivity
        linarith
      · obtain ⟨i, hid⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        have e1 : y ^ k = y * y ^ (k - 1) := by rw [hid, Nat.add_sub_cancel, pow_succ']
        have e2 : (1 - y) ^ (m - k) = (1 - y) * (1 - y) ^ (m - k - 1) := by
          rw [hjd, Nat.add_sub_cancel, pow_succ']
        rw [e1, e2, hjc]
        have ha : 0 ≤ y ^ (k - 1) * (1 - y) ^ (m - k - 1) := by positivity
        have key : (k : ℝ) * (y ^ (k - 1)) * ((1 - y) * (1 - y) ^ (m - k - 1)) +
            y * y ^ (k - 1) * (((m : ℝ) - k) * (1 - y) ^ (m - k - 1) * (-1)) =
            (y ^ (k - 1) * (1 - y) ^ (m - k - 1)) * ((k : ℝ) - m * y) := by ring
        rw [key]
        exact mul_nonpos_of_nonneg_of_nonpos ha (by linarith)

/-- (helper, as W22's `Veil.Review7.twoCyl_valid`) **Two cylinders.** A sequence of bounds that is at least `v`
everywhere and below `1` only on the clean cylinder of `N` draws (from draw `N` on) or on the cylinder of a record `g`'s
first `m` draws (from draw `m` on) is valid for every `n` at once at level `δ ≥ 0` when
`(1 − y)^N + y^k (1 − y)^(m − k) ≤ δ` for every rate `y ∈ (v, 1)`, `k` the events among `g`'s first `m` draws. -/
theorem twoCyl_valid (U : ℕ → (ℕ → Bool) → ℝ) (v δ : ℝ) (N m : ℕ) (g : ℕ → Bool) (hδ : 0 ≤ δ)
    (hlow : ∀ n r, v ≤ U n r)
    (htrig : ∀ n r, U n r < 1 → (N ≤ n ∧ ∀ i < N, r i = false) ∨ (m ≤ n ∧ ∀ i < m, r i = g i))
    (hf : ∀ y, v < y → y < 1 → (1 - y) ^ N + y ^ evCount g m * (1 - y) ^ (m - evCount g m) ≤ δ) :
    AnytimeValid δ U := by
  classical
  intro H y hy0 hy1
  have hp : ∀ r : Fin H → Bool, 0 ≤ recProb y r :=
    fun r => Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  by_cases hvy : y ≤ v
  · have : ∀ r : Fin H → Bool, (if ∃ n ≤ H, U n (ext r) < y then recProb y r else 0) = 0 := by
      intro r
      rw [if_neg]
      rintro ⟨n, -, hn⟩
      linarith [hlow n (ext r)]
    rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_const_zero]
    exact hδ
  push Not at hvy
  have hpt : ∀ r : Fin H → Bool, (if ∃ n ≤ H, U n (ext r) < y then recProb y r else 0) ≤
      (if N ≤ H ∧ ∀ i < N, ext r i = false then recProb y r else 0) +
        (if m ≤ H ∧ ∀ i < m, ext r i = g i then recProb y r else 0) := by
    intro r
    by_cases h1 : ∃ n ≤ H, U n (ext r) < y
    · obtain ⟨n, hnH, hn⟩ := h1
      rw [if_pos ⟨n, hnH, hn⟩]
      rcases htrig n (ext r) (by linarith) with ⟨hN, hc⟩ | ⟨hm, hc⟩
      · rw [if_pos (show N ≤ H ∧ ∀ i < N, ext r i = false from ⟨hN.trans hnH, hc⟩)]
        split_ifs <;> linarith [hp r]
      · rw [if_pos (show m ≤ H ∧ ∀ i < m, ext r i = g i from ⟨hm.trans hnH, hc⟩)]
        split_ifs <;> linarith [hp r]
    · rw [if_neg h1]; split_ifs <;> linarith [hp r]
  have hs1 : ∑ r : Fin H → Bool, (if N ≤ H ∧ ∀ i < N, ext r i = false then recProb y r else 0) ≤ (1 - y) ^ N := by
    by_cases hNH : N ≤ H
    · simp only [hNH, true_and]; rw [cyl_clean hNH y]
    · simp only [hNH, false_and, if_false, Finset.sum_const_zero]; exact pow_nonneg (by linarith) N
  have hs2 : ∑ r : Fin H → Bool, (if m ≤ H ∧ ∀ i < m, ext r i = g i then recProb y r else 0) ≤
      y ^ evCount g m * (1 - y) ^ (m - evCount g m) := by
    by_cases hmH : m ≤ H
    · simp only [hmH, true_and]; rw [cyl_record hmH g y]
    · simp only [hmH, false_and, if_false, Finset.sum_const_zero]
      exact mul_nonneg (pow_nonneg hy0.le _) (pow_nonneg (by linarith) _)
  calc ∑ r : Fin H → Bool, (if ∃ n ≤ H, U n (ext r) < y then recProb y r else 0)
      ≤ ∑ r : Fin H → Bool, ((if N ≤ H ∧ ∀ i < N, ext r i = false then recProb y r else 0) +
        (if m ≤ H ∧ ∀ i < m, ext r i = g i then recProb y r else 0)) := Finset.sum_le_sum fun r _ => hpt r
    _ ≤ (1 - y) ^ N + y ^ evCount g m * (1 - y) ^ (m - evCount g m) := by
        rw [Finset.sum_add_distrib]; exact add_le_add hs1 hs2
    _ ≤ δ := hf y hvy hy1

/-- (helper) The events of a record of `m` draws are at most `m`. -/
theorem evCount_le (r : ℕ → Bool) (m : ℕ) : evCount r m ≤ m := by
  unfold evCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range m).le

/-- (helper) The sequence that reports `v` once the record begins with `N` clean draws or with the first `m` draws of
`g`, and `1` until then, reads the record through its first `n` draws. -/
theorem twoCyl_adapted (v : ℝ) (N m : ℕ) (g : ℕ → Bool) :
    Adapted (fun n r => if (N ≤ n ∧ ∀ i < N, r i = false) ∨ (m ≤ n ∧ ∀ i < m, r i = g i) then v else 1) := by
  classical
  intro n r r' hr
  have key : ((N ≤ n ∧ ∀ i < N, r i = false) ∨ (m ≤ n ∧ ∀ i < m, r i = g i)) ↔
      ((N ≤ n ∧ ∀ i < N, r' i = false) ∨ (m ≤ n ∧ ∀ i < m, r' i = g i)) := by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, fun i hi => (hr i (by omega)) ▸ h2 i hi⟩
      · exact Or.inr ⟨h1, fun i hi => (hr i (by omega)) ▸ h2 i hi⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, fun i hi => (hr i (by omega)).symm ▸ h2 i hi⟩
      · exact Or.inr ⟨h1, fun i hi => (hr i (by omega)).symm ▸ h2 i hi⟩
  simp only [key]

/-- **Proposition 10.17(2), the exact condition for recovery.** Let `0 < x < 1` and let a record `r` of `m` draws have
its first event at an index `i < N` (so `k = evCount r m ≥ 1`). Some adapted sequence valid for every `n` at once at
level `δ` lies below `x` after `N` clean draws and after the record exactly when some `v < x` has
`f_N(p) = (1 − p)^N + p^k (1 − p)^(m − k) ≤ δ` at every rate `p ∈ (v, 1]`. -/
theorem recovery_iff_sup (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N m : ℕ) (r : ℕ → Bool)
    (hfirst : ∃ i < N, i < m ∧ r i = true) :
    (∃ U, Adapted U ∧ AnytimeValid δ U ∧ U N (fun _ => false) < x ∧ U m r < x) ↔
      ∃ v < x, ∀ p, v < p → p ≤ 1 → fTwo N m (evCount r m) p ≤ δ := by
  classical
  constructor
  · rintro ⟨U, hU, hV, hc, hr⟩
    set v := max (max (U N (fun _ => false)) (U m r)) 0 with hv
    have hvx : v < x := max_lt (max_lt hc hr) hx0
    have hv0 : 0 ≤ v := le_max_right _ _
    have hlt : ∀ p, v < p → p < 1 → fTwo N m (evCount r m) p ≤ δ := by
      intro p hvp hp1
      have h1 : U N (fun _ => false) < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hvp
      have h2 : U m r < p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hvp
      have := (recovery_price U hU δ p (lt_of_le_of_lt hv0 hvp) hp1 hV N m r h1 h2 hfirst).2
      unfold fTwo
      linarith
    refine ⟨v, hvx, fun p hvp hp1 => ?_⟩
    rcases hp1.lt_or_eq with hp1 | rfl
    · exact hlt p hvp hp1
    · have hv1 : v < 1 := hvx.trans hx1
      have ht : Tendsto (fTwo N m (evCount r m)) (𝓝[<] 1) (𝓝 (fTwo N m (evCount r m) 1)) :=
        ((fTwo_continuous N m _).tendsto 1).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT hv1] with y hy
      exact hlt y hy.1 hy.2
  · rintro ⟨v, hvx, hf⟩
    set v' := max v 0 with hv'
    have hv'x : v' < x := max_lt hvx hx0
    have hδ : 0 ≤ δ := (fTwo_nonneg N m (evCount r m) zero_le_one le_rfl).trans
      (hf 1 (hvx.trans hx1) le_rfl)
    refine ⟨fun n s => if (N ≤ n ∧ ∀ i < N, s i = false) ∨ (m ≤ n ∧ ∀ i < m, s i = r i) then v' else 1,
      twoCyl_adapted v' N m r, ?_, ?_, ?_⟩
    · refine twoCyl_valid _ v' δ N m r hδ (fun n s => ?_) (fun n s h => ?_) (fun y hy hy1 => ?_)
      · show v' ≤ (if (N ≤ n ∧ ∀ i < N, s i = false) ∨ (m ≤ n ∧ ∀ i < m, s i = r i) then v' else 1)
        split_ifs <;> linarith
      · by_contra hc
        simp only [if_neg hc] at h
        exact lt_irrefl _ h
      · exact hf y (lt_of_le_of_lt (le_max_left _ _) hy) hy1.le
    · show (if (N ≤ N ∧ ∀ i < N, (fun _ => false) i = false) ∨ (m ≤ N ∧ ∀ i < m, (fun _ => false) i = r i)
        then v' else 1) < x
      rw [if_pos (Or.inl ⟨le_rfl, fun _ _ => rfl⟩)]; exact hv'x
    · show (if (N ≤ m ∧ ∀ i < N, r i = false) ∨ (m ≤ m ∧ ∀ i < m, r i = r i) then v' else 1) < x
      rw [if_pos (Or.inr ⟨le_rfl, fun _ _ => rfl⟩)]; exact hv'x

/-- (helper) The slope of `f_N` at `x`: `−N(1 − x)^(N−1) + k x^(k−1)(1 − x)^(m−k) − (m − k) x^k (1 − x)^(m−k−1)`. -/
theorem fTwo_hasDerivAt (N m k : ℕ) (x : ℝ) :
    HasDerivAt (fTwo N m k)
      ((N : ℝ) * (1 - x) ^ (N - 1) * (-1) +
        ((k : ℝ) * x ^ (k - 1) * (1 - x) ^ (m - k) + x ^ k * (((m - k : ℕ) : ℝ) * (1 - x) ^ (m - k - 1) * (-1))))
      x := by
  have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hA := (hasDerivAt_pow N (1 - x)).comp x h2
  have hB := (hasDerivAt_pow k x).mul ((hasDerivAt_pow (m - k) (1 - x)).comp x h2)
  exact hA.add hB

/-- (helper) At `k/m ≤ x < 1` with `N ≥ 1` and `k ≥ 1`, the slope of `f_N` at `x` is negative. -/
theorem fTwo_slope_neg (N m k : ℕ) (x : ℝ) (hN : 1 ≤ N) (hk : 1 ≤ k) (hkm : k ≤ m) (hm : 0 < m)
    (hmode : (k : ℝ) / m ≤ x) (hx1 : x < 1) :
    (N : ℝ) * (1 - x) ^ (N - 1) * (-1) +
      ((k : ℝ) * x ^ (k - 1) * (1 - x) ^ (m - k) + x ^ k * (((m - k : ℕ) : ℝ) * (1 - x) ^ (m - k - 1) * (-1))) < 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hkx : (k : ℝ) ≤ m * x := by rw [div_le_iff₀ hm'] at hmode; linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx0 : 0 < x := by
    have : (0 : ℝ) < k / m := div_pos (by linarith) hm'
    linarith
  have hx1' : 0 < 1 - x := by linarith
  have hkm' : k < m := by
    by_contra h
    have : (m : ℝ) ≤ k := by exact_mod_cast not_lt.mp h
    nlinarith
  have hA : 0 < (N : ℝ) * (1 - x) ^ (N - 1) := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨j, hjd⟩ : ∃ j, m - k = j + 1 := ⟨m - k - 1, by omega⟩
  obtain ⟨i, hid⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hjc : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := by rw [Nat.cast_sub hkm]
  have e1 : x ^ k = x * x ^ (k - 1) := by rw [hid, Nat.add_sub_cancel, pow_succ']
  have e2 : (1 - x) ^ (m - k) = (1 - x) * (1 - x) ^ (m - k - 1) := by
    rw [hjd, Nat.add_sub_cancel, pow_succ']
  have hB : (k : ℝ) * x ^ (k - 1) * (1 - x) ^ (m - k) + x ^ k * (((m - k : ℕ) : ℝ) * (1 - x) ^ (m - k - 1) * (-1))
      ≤ 0 := by
    rw [e1, e2, hjc]
    have ha : 0 ≤ x ^ (k - 1) * (1 - x) ^ (m - k - 1) := by positivity
    have key : (k : ℝ) * (x ^ (k - 1)) * ((1 - x) * (1 - x) ^ (m - k - 1)) +
        x * x ^ (k - 1) * (((m : ℝ) - k) * (1 - x) ^ (m - k - 1) * (-1)) =
        (x ^ (k - 1) * (1 - x) ^ (m - k - 1)) * ((k : ℝ) - m * x) := by ring
    rw [key]
    exact mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
  linarith

/-- **Proposition 10.17(2), the strict form at `x ≥ k/m`.** Under the premises of `recovery_iff_sup`, with the events
`k` of the record at most `m·x`, some adapted sequence valid for every `n` at once at level `δ` lies below `x` after `N`
clean draws and after the record exactly when `f_N(x) < δ`, that is, `(1 − x)^N < δ − x^k (1 − x)^(m − k)`. The case of
equality is excluded, and `k = m·x` is included. -/
theorem recovery_iff_strict (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N m : ℕ) (r : ℕ → Bool)
    (hfirst : ∃ i < N, i < m ∧ r i = true) (hmode : (evCount r m : ℝ) / m ≤ x) :
    (∃ U, Adapted U ∧ AnytimeValid δ U ∧ U N (fun _ => false) < x ∧ U m r < x) ↔
      fTwo N m (evCount r m) x < δ := by
  classical
  obtain ⟨i0, hi0N, hi0m, hi0⟩ := hfirst
  set k := evCount r m with hkdef
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0m, hi0⟩⟩
  have hkm : k ≤ m := evCount_le r m
  have hm : 0 < m := by omega
  have hN : 1 ≤ N := by omega
  rw [recovery_iff_sup δ x hx0 hx1 N m r ⟨i0, hi0N, hi0m, hi0⟩]
  constructor
  · rintro ⟨v, hvx, hf⟩
    by_contra hge
    push Not at hge
    have hfx : fTwo N m k x ≤ δ := hf x hvx hx1.le
    have hmax : IsLocalMax (fTwo N m k) x := by
      filter_upwards [Ioo_mem_nhds hvx hx1] with y hy
      linarith [hf y hy.1 hy.2.le]
    have h0 := hmax.hasDerivAt_eq_zero (fTwo_hasDerivAt N m k x)
    have hneg := fTwo_slope_neg N m k x hN hk1 hkm hm hmode hx1
    linarith
  · intro hlt
    have hev : ∀ᶠ y in 𝓝 x, fTwo N m k y < δ :=
      (fTwo_continuous N m k).continuousAt.eventually_lt continuousAt_const hlt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨x - ε / 2, by linarith, fun p hvp hp1 => ?_⟩
    rcases lt_or_ge p x with hpx | hxp
    · refine (hball ?_).le
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · have h1 : (1 - p) ^ N ≤ (1 - x) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      have h2 := binom_antitoneOn k m hkm ⟨hmode, hx1.le⟩ ⟨hmode.trans hxp, hp1⟩ hxp
      have : fTwo N m k p ≤ fTwo N m k x := add_le_add h1 h2
      linarith

/-- **Recovery at a given clean count, spend against slack.** Under the premises of `recovery_iff_strict`, recovery
at the clean count `N` is possible exactly when the spend `x^k (1 − x)^(m − k)` is strictly less than the slack
`δ − (1 − x)^N` that `N` leaves; a spend at least the slack costs a clean draw. -/
theorem recovery_spend_lt_slack (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N m : ℕ) (r : ℕ → Bool)
    (hfirst : ∃ i < N, i < m ∧ r i = true) (hmode : (evCount r m : ℝ) / m ≤ x) :
    (∃ U, Adapted U ∧ AnytimeValid δ U ∧ U N (fun _ => false) < x ∧ U m r < x) ↔
      x ^ evCount r m * (1 - x) ^ (m - evCount r m) < δ - (1 - x) ^ N := by
  rw [recovery_iff_strict δ x hx0 hx1 N m r hfirst hmode, fTwo]
  constructor <;> intro h <;> linarith

/-- **A clean count below part 1's is never enough.** If an adapted sequence valid for every `n` at once lies below
`x ∈ (0, 1)` after `N ≥ 1` clean draws, then `(1 − x)^N < δ`: so a clean count that recovers is at least part 1's
count `N_x`, the least `N` with `(1 − x)^N < δ`. -/
theorem clean_count_strict (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hV : AnytimeValid δ U) (N : ℕ) (hN : 1 ≤ N) (hclean : U N (fun _ => false) < x) :
    (1 - x) ^ N < δ := by
  classical
  set v := max (U N (fun _ => false)) 0 with hv
  have hvx : v < x := max_lt hclean hx0
  set y := (v + x) / 2 with hy
  have hvy : v < y := by rw [hy]; linarith
  have hyx : y < x := by rw [hy]; linarith
  have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hvy
  have hcy : U N (fun _ => false) < y := lt_of_le_of_lt (le_max_left _ _) hvy
  have hpt : ∀ s : Fin N → Bool, (if ∀ i < N, ext s i = false then recProb y s else 0) ≤
      (if ∃ n ≤ N, U n (ext s) < y then recProb y s else 0) := by
    intro s
    by_cases hA : ∀ i < N, ext s i = false
    · rw [if_pos hA, if_pos ⟨N, le_rfl, by rw [hU N (ext s) (fun _ => false) hA]; exact hcy⟩]
    · rw [if_neg hA]
      split_ifs
      · exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
      · exact le_rfl
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s
  rw [cyl_clean le_rfl y] at hsum
  have h1 := hV N y hy0 (hyx.trans hx1)
  have h2 : (1 - x) ^ N < (1 - y) ^ N := pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  linarith

/-- **A spend equal to the slack costs a clean draw** (the paper's example): at `x = 1/2` and `δ = 3/8`, after an event
and two clean draws (`N = 2`, `m = 3`, `k = 1`), `f_2(1/2) = 3/8` exactly, and `f_2(p) > 3/8` at every rate
`p ∈ [0, 1/2)`. -/
theorem recovery_equality_fails :
    fTwo 2 3 1 (1 / 2) = 3 / 8 ∧ ∀ p : ℝ, 0 ≤ p → p < 1 / 2 → 3 / 8 < fTwo 2 3 1 p := by
  refine ⟨by norm_num [fTwo], fun p hp0 hp => ?_⟩
  simp only [fTwo, Nat.reduceSub, pow_one]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 / 2 - p) (by nlinarith : (0 : ℝ) < 5 / 4 + p / 2 - p ^ 2)]

/-- **Three clean draws recover** in the same example: `f_3(p) = (1 − p)^2 ≤ (11/20)^2 = 121/400 < 3/8` at every rate
`p ∈ (9/20, 1]`. -/
theorem recovery_three_draws : ∀ p : ℝ, 9 / 20 < p → p ≤ 1 → fTwo 3 3 1 p ≤ 121 / 400 := by
  intro p hp hp1
  simp only [fTwo, Nat.reduceSub]
  have e : (1 - p) ^ 3 + p ^ 1 * (1 - p) ^ 2 = (1 - p) ^ 2 := by ring
  rw [e]
  nlinarith

/-- **A third clean draw recovers** (the paper's example): at `δ = 3/8`, some adapted sequence valid for every `n` at
once lies below `1/2` after `3` clean draws and after the record of an event followed by two clean draws. -/
theorem recovery_third_draw :
    ∃ U, Adapted U ∧ AnytimeValid (3 / 8) U ∧ U 3 (fun _ => false) < 1 / 2 ∧ U 3 (fun i => decide (i = 0)) < 1 / 2 := by
  have hk : evCount (fun i => decide (i = 0)) 3 = 1 := by decide
  rw [recovery_iff_sup (3 / 8) (1 / 2) (by norm_num) (by norm_num) 3 3 _ ⟨0, by norm_num, by norm_num, rfl⟩, hk]
  exact ⟨9 / 20, by norm_num, fun p hp hp1 => (recovery_three_draws p hp hp1).trans (by norm_num)⟩

/-- **After a record of events only, no recovery**: `f_N(1) ≥ 1 > δ` for `δ < 1`, so no `v < 1` has `f_N ≤ δ` on
`(v, 1]`. -/
theorem recovery_all_events_never (N m : ℕ) (δ : ℝ) (hδ : δ < 1) :
    ∀ v < 1, ∃ p, v < p ∧ p ≤ 1 ∧ δ < fTwo N m m p := by
  intro v hv
  refine ⟨1, hv, le_rfl, ?_⟩
  simp only [fTwo, Nat.sub_self, pow_zero, one_pow, mul_one, sub_self]
  have : (0 : ℝ) ≤ 0 ^ N := pow_nonneg le_rfl N
  linarith

/-- (helper) The worked strict inequality from integers: with `y = 999/1000`, `y^N < 1/1000 − (1/1000) y^m'` when
`999^N·1000^(m'+1) + 999^m'·1000^N < 1000^(N+m')`. -/
theorem rec_lt_of_nat (N m' : ℕ) (h : 999 ^ N * 1000 ^ (m' + 1) + 999 ^ m' * 1000 ^ N < 1000 ^ (N + m')) :
    (1 - (1 : ℝ) / 1000) ^ N < 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ m' := by
  have hc : ((999 : ℝ) ^ N * 1000 ^ (m' + 1) + 999 ^ m' * 1000 ^ N) < 1000 ^ (N + m') := by exact_mod_cast h
  have e : (1 : ℝ) - 1 / 1000 = 999 / 1000 := by norm_num
  rw [e, div_pow, div_pow]
  have ha : (0 : ℝ) < 1000 ^ N := by positivity
  have hb : (0 : ℝ) < 1000 ^ m' := by positivity
  rw [pow_succ (1000 : ℝ) m', pow_add (1000 : ℝ) N m'] at hc
  rw [div_lt_iff₀ ha]
  have : (1 / 1000 - 1 / 1000 * (999 ^ m' / 1000 ^ m') : ℝ) * 1000 ^ N =
      (1000 ^ N * 1000 ^ m' - 999 ^ m' * 1000 ^ N) / (1000 * 1000 ^ m') := by
    field_simp
  rw [this, lt_div_iff₀ (by positivity)]
  nlinarith

set_option maxRecDepth 200000 in
/-- **The worked slack, strict** (`examples/recovery_slack.py`, part B): at `x = δ = 1/1000`, `N₁ = 6,905` clean draws
and an event at the first draw, `f_N(1/1000) < 1/1000` with the record of `7,263` draws, and `f_N(1/1000) ≥ 1/1000` with
`7,262`: recovery fits within the slack exactly from draw `7,263`, with strict inequality there. -/
theorem worked_recovery_slack_strict :
    fTwo 6905 7263 1 (1 / 1000) < 1 / 1000 ∧ 1 / 1000 ≤ fTwo 6905 7262 1 (1 / 1000) := by
  have h1 := rec_lt_of_nat 6905 7262 (by decide +kernel)
  have h2 := rec_gt_of_nat 6905 7261 (by decide +kernel)
  simp only [fTwo, Nat.reduceSub, pow_one]
  generalize (1 - (1 : ℝ) / 1000) = y at h1 h2 ⊢
  constructor <;> linarith

end Recovery

/-! ## B. Proposition 10.7(e): the least hazard moves with the escape bound, the least plans need not -/

section Escape

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 10.7(e), the least hazard rises with the escape bound.** With `γ ≥ 0`, `0 ≤ ι₁ ≤ ι₂`, `λ ≥ 0`,
`u° ≥ 0` and demands `D ≥ 0`, the least worst-case total hazard `H*` over the plans `0 ≤ e ≤ D` at `ι₁` is at most
that at `ι₂`. -/
theorem leastHazard_mono_iota (m : ℕ) (g ib₁ ib₂ : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib₁)
    (h : ib₁ ≤ ib₂) (hlam : ∀ p, 0 ≤ lam p) (huo : ∀ p, 0 ≤ uo p) (hD : ∀ p, 0 ≤ D p) :
    Guarantee2.leastHazard m g ib₁ lam u uo D ≤ Guarantee2.leastHazard m g ib₂ lam u uo D := by
  unfold Guarantee2.leastHazard
  have hne : (Set.Icc (0 : ι → ℝ) D).Nonempty := ⟨0, le_rfl, fun p => hD p⟩
  have hbdd : BddBelow ((fun e => riskHazard m g ib₁ lam u uo D e) '' Set.Icc 0 D) :=
    (isCompact_Icc.image (Rule.riskHazard_continuous m g ib₁ lam u uo D)).bddBelow
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨e, he, rfl⟩
  refine (csInf_le hbdd ⟨e, he, rfl⟩).trans ?_
  exact riskHazard_mono m g g ib₁ ib₂ lam lam u u uo uo D e hg le_rfl hib h hlam (fun _ => le_rfl)
    (fun _ => le_rfl) huo (fun _ => le_rfl) (fun p => he.1 p) (fun p => he.2 p)

/-- **Proposition 10.7(e), within a fixed bound the plans allowed only grow as the escape bound falls.** Under the
premises of `leastHazard_mono_iota`, every plan `0 ≤ e ≤ D` with `H_λ(e) ≤ τ` at `ι₂` has `H_λ(e) ≤ τ` at `ι₁ ≤ ι₂`. -/
theorem tolerance_set_grows (m : ℕ) (g ib₁ ib₂ τ : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib₁)
    (h : ib₁ ≤ ib₂) (hlam : ∀ p, 0 ≤ lam p) (huo : ∀ p, 0 ≤ uo p) :
    {e | e ∈ Set.Icc 0 D ∧ riskHazard m g ib₂ lam u uo D e ≤ τ} ⊆
      {e | e ∈ Set.Icc 0 D ∧ riskHazard m g ib₁ lam u uo D e ≤ τ} := by
  rintro e ⟨he, hτ⟩
  exact ⟨he, (riskHazard_mono m g g ib₁ ib₂ lam lam u u uo uo D e hg le_rfl hib h hlam (fun _ => le_rfl)
    (fun _ => le_rfl) huo (fun _ => le_rfl) (fun p => he.1 p) (fun p => he.2 p)).trans hτ⟩

/-- **Proposition 10.7(e), at a fixed allotment the common cap rises as the escape bound falls.** With an allotment
`a ≥ 0`, `m ≥ 0` parties held, `U` the sum of the own-hazard rates and `c₁ = γῑ₁ ≤ c₂ = γῑ₂` with `c₁ m + U > 0`, the
common cap `a/(c₂ m + U)` is at most `a/(c₁ m + U)`. -/
theorem common_cap_anti (a c₁ c₂ m U : ℝ) (ha : 0 ≤ a) (hm : 0 ≤ m) (hc : c₁ ≤ c₂) (hpos : 0 < c₁ * m + U) :
    a / (c₂ * m + U) ≤ a / (c₁ * m + U) := by
  apply div_le_div_of_nonneg_left ha hpos
  nlinarith

/-- The worked round of Proposition 10.7(e): `D = (1, 2)`, `m = 1`, `γ = 1/10`, `λ = (1/4, 1/20)`, `u = 0`,
`u° = (1/20, 1/20)`, at the escape bound `ι`. -/
def hEx (ib : ℝ) (e : Fin 2 → ℝ) : ℝ :=
  riskHazard 1 (1 / 10) ib ![1 / 4, 1 / 20] (fun _ => 0) ![1 / 20, 1 / 20] ![1, 2] e

/-- (helper) The worked round in closed form: the larger adversarial entry plus the outside terms. -/
theorem hEx_eq (ib : ℝ) (e : Fin 2 → ℝ) :
    hEx ib e = max (1 / 10 * (ib * e 0 + 1 / 4 * (1 - e 0))) (1 / 10 * (ib * e 1 + 1 / 20 * (2 - e 1))) +
      (1 / 4 * (1 / 20) * (1 - e 0) + 1 / 20 * (1 / 20) * (2 - e 1)) := by
  simp only [hEx, riskHazard, Rule.topSum_one_fin2, Fin.sum_univ_two]
  simp

/-- (helper) A plan of two parties other than `(a, b)` differs from it at one of them. -/
theorem fin2_ne {e : Fin 2 → ℝ} {a b : ℝ} (h : e ≠ ![a, b]) : e 0 ≠ a ∨ e 1 ≠ b := by
  by_contra hc
  push Not at hc
  apply h
  funext i
  fin_cases i
  · simpa using hc.1
  · simpa using hc.2

/-- **Proposition 10.7(e), the worked round (`examples/escape_floor.py`, part A).** The only least plan is `(1, 3/4)` at
`ῑ = 1/4`, with `H* = 9/320`, and `(1, 2/3)` at `ῑ = 1/5`, with `H* = 7/300`: the lower escape bound lowers the least
hazard and the second party's service, by `1/12`. -/
theorem escape_lowers_floor :
    (∀ e ∈ Set.Icc (0 : Fin 2 → ℝ) ![1, 2], e ≠ ![1, 3 / 4] → hEx (1 / 4) ![1, 3 / 4] < hEx (1 / 4) e) ∧
      hEx (1 / 4) ![1, 3 / 4] = 9 / 320 ∧
    (∀ e ∈ Set.Icc (0 : Fin 2 → ℝ) ![1, 2], e ≠ ![1, 2 / 3] → hEx (1 / 5) ![1, 2 / 3] < hEx (1 / 5) e) ∧
      hEx (1 / 5) ![1, 2 / 3] = 7 / 300 := by
  have v4 : hEx (1 / 4) ![1, 3 / 4] = 9 / 320 := by rw [hEx_eq]; norm_num
  have v5 : hEx (1 / 5) ![1, 2 / 3] = 7 / 300 := by rw [hEx_eq]; norm_num
  refine ⟨fun e he hne => ?_, v4, fun e he hne => ?_, v5⟩
  · rw [v4, hEx_eq]
    have h0 : e 0 ≤ 1 := by simpa using he.2 0
    have h1 := le_max_left (1 / 10 * (1 / 4 * e 0 + 1 / 4 * (1 - e 0))) (1 / 10 * (1 / 4 * e 1 + 1 / 20 * (2 - e 1)))
    have h2 := le_max_right (1 / 10 * (1 / 4 * e 0 + 1 / 4 * (1 - e 0))) (1 / 10 * (1 / 4 * e 1 + 1 / 20 * (2 - e 1)))
    rcases fin2_ne hne with h | h
    · have : e 0 < 1 := lt_of_le_of_ne h0 h
      rcases le_or_gt (e 1) (3 / 4) with hb | hb <;> linarith
    · rcases lt_or_gt_of_ne h with hb | hb <;> linarith
  · rw [v5, hEx_eq]
    have h0 : e 0 ≤ 1 := by simpa using he.2 0
    have h1 := le_max_left (1 / 10 * (1 / 5 * e 0 + 1 / 4 * (1 - e 0))) (1 / 10 * (1 / 5 * e 1 + 1 / 20 * (2 - e 1)))
    have h2 := le_max_right (1 / 10 * (1 / 5 * e 0 + 1 / 4 * (1 - e 0))) (1 / 10 * (1 / 5 * e 1 + 1 / 20 * (2 - e 1)))
    rcases fin2_ne hne with h | h
    · have : e 0 < 1 := lt_of_le_of_ne h0 h
      rcases le_or_gt (e 1) (2 / 3) with hb | hb <;> linarith
    · rcases lt_or_gt_of_ne h with hb | hb <;> linarith

/-- The one-party round of Proposition 10.7(e): `D = 1`, `m = 1`, `γ = 1`, `λ = 1/5`, no own hazard, at the escape
bound `ι` and service `e`. -/
def hOne (ib e : ℝ) : ℝ :=
  riskHazard 1 1 ib (fun _ : Fin 1 => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => e)

/-- (helper) The one-party round in closed form: `ι e + (1 − e)/5`. -/
theorem hOne_eq (ib e : ℝ) : hOne ib e = ib * e + 1 / 5 * (1 - e) := by
  simp only [hOne, riskHazard, Rule.topSum_one_fin1, Fin.sum_univ_one]
  ring

/-- **Proposition 10.7(e), the other direction (`examples/escape_floor.py`, part C).** With one party, the only least
plan refuses it at `ῑ = 1/4` and serves it in full at `ῑ = 1/10`: the floor of the least plans has no order in `ῑ`. -/
theorem escape_raises_floor_one_party :
    (∀ e ∈ Set.Icc (0 : ℝ) 1, e ≠ 0 → hOne (1 / 4) 0 < hOne (1 / 4) e) ∧
      (∀ e ∈ Set.Icc (0 : ℝ) 1, e ≠ 1 → hOne (1 / 10) 1 < hOne (1 / 10) e) := by
  refine ⟨fun e he hne => ?_, fun e he hne => ?_⟩
  · rw [hOne_eq, hOne_eq]
    have : 0 < e := lt_of_le_of_ne he.1 (Ne.symm hne)
    linarith
  · rw [hOne_eq, hOne_eq]
    have : e < 1 := lt_of_le_of_ne he.2 hne
    linarith

end Escape

/-! ## C. Proposition 10.13(a): the slope of an affine hazard is a subgradient -/

section Subgradient

open Veil.Guarantee3

variable {ι : Type} [Fintype ι]

/-- (helper) A convex function equal to an affine one on the box with every demand positive lies above it
everywhere. -/
theorem affine_below_convex (H : (ι → ℝ) → ℝ) (hH : ConvexOn ℝ Set.univ H) (D g : ι → ℝ) (hD : ∀ p, 0 < D p)
    (c : ℝ) (haff : ∀ e ∈ planBox D, H e = c + ∑ p, g p * e p) (e : ι → ℝ) : c + ∑ p, g p * e p ≤ H e := by
  set c0 : ι → ℝ := fun p => D p / 2 with hc0
  have hc0b : c0 ∈ planBox D := fun p => ⟨by simp only [hc0]; linarith [hD p], by simp only [hc0]; linarith [hD p]⟩
  set M : ℝ := ∑ p, |e p - c0 p| * 2 / D p with hM
  have hterm : ∀ p, 0 ≤ |e p - c0 p| * 2 / D p := fun p => div_nonneg (by positivity) (hD p).le
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun p _ => hterm p
  set t : ℝ := 1 / (1 + M) with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; linarith
  set z : ι → ℝ := (1 - t) • c0 + t • e with hz
  have hzp : ∀ p, z p = c0 p + t * (e p - c0 p) := fun p => by
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hzb : z ∈ planBox D := by
    intro p
    have hle : |e p - c0 p| * 2 / D p ≤ M :=
      Finset.single_le_sum (fun q _ => hterm q) (Finset.mem_univ p)
    have h1 : t * (|e p - c0 p| * 2 / D p) ≤ 1 := by
      calc t * (|e p - c0 p| * 2 / D p) ≤ t * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ = 1 := by rw [ht]; field_simp
    have h2 : t * |e p - c0 p| ≤ D p / 2 := by
      have hDp := hD p
      rw [show t * (|e p - c0 p| * 2 / D p) = (t * |e p - c0 p|) * 2 / D p by ring, div_le_iff₀ hDp] at h1
      linarith
    have h3 : |t * (e p - c0 p)| ≤ D p / 2 := by rw [abs_mul, abs_of_pos ht0]; exact h2
    rw [hzp p]
    have := abs_le.mp h3
    constructor <;> simp only [hc0] at this ⊢ <;> linarith
  have hconv := hH.2 (Set.mem_univ c0) (Set.mem_univ e) (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
  rw [← hz, haff z hzb, haff c0 hc0b, smul_eq_mul, smul_eq_mul] at hconv
  have hs : ∑ p, g p * z p = (1 - t) * ∑ p, g p * c0 p + t * ∑ p, g p * e p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hzp p]; ring
  rw [hs] at hconv
  have : t * (c + ∑ p, g p * e p) ≤ t * H e := by nlinarith
  exact le_of_mul_le_mul_left this ht0

/-- **Proposition 10.13(a), the slope of an affine hazard is a subgradient.** Let `H` be convex on `ℝⁿ` and affine on
the box `0 ≤ e ≤ D`, `H(e) = c + g·e` there, with every `D_p > 0`. Then `g` is a subgradient of `H` at every plan `e*`
of the box: `H(e*) + g·(e − e*) ≤ H(e)` for every `e`. -/
theorem affine_slope_subgrad (H : (ι → ℝ) → ℝ) (hH : ConvexOn ℝ Set.univ H) (D g : ι → ℝ) (hD : ∀ p, 0 < D p)
    (c : ℝ) (haff : ∀ e ∈ planBox D, H e = c + ∑ p, g p * e p) :
    ∀ e es, es ∈ planBox D → H es + ∑ p, g p * (e p - es p) ≤ H e := by
  intro e es hes
  rw [haff es hes]
  have h := affine_below_convex H hH D g hD c haff e
  have : ∑ p, g p * (e p - es p) = ∑ p, g p * e p - ∑ p, g p * es p := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
  linarith

/-- The round of the counterexample to Proposition 10.13(a)'s old reading: `m = 1`, `γ = 1`, `ῑ = 1/2`,
`λ = (1/4, 1/2)`, `D = (2, 1)` and no own hazard. -/
def hSub (e : Fin 2 → ℝ) : ℝ :=
  riskHazard 1 1 (1 / 2) ![1 / 4, 1 / 2] (fun _ => 0) (fun _ => 0) ![2, 1] e

/-- (helper) The counterexample's hazard in closed form. -/
theorem hSub_eq (e : Fin 2 → ℝ) : hSub e = max (1 / 2 * e 0 + 1 / 4 * (2 - e 0)) (1 / 2 * e 1 + 1 / 2 * (1 - e 1)) := by
  simp only [hSub, riskHazard, Rule.topSum_one_fin2, Fin.sum_univ_two]
  simp

/-- **Proposition 10.13(a), another qualifying subgradient prices less (`examples/statement_boundaries.py`, part A).**
In the round of `hSub`, `g = 0` is a subgradient at `e* = 0` (`H(0) ≤ H(e)` for every `e`, so `g·(e − e*) ≥ 0` on the box
trivially and its price of any floor is `0`), `H = 1/2 + e₁/4` on the box, and the floor `(1, 0)` costs `1/4`. -/
theorem floor_price_other_subgrad :
    (∀ e, hSub ![0, 0] ≤ hSub e) ∧ (∀ e ∈ planBox ![(2 : ℝ), 1], hSub e = 1 / 2 + e 0 / 4) ∧
      sInf (hSub '' {e | ![(1 : ℝ), 0] ≤ e ∧ e ∈ planBox ![(2 : ℝ), 1]}) - hSub ![0, 0] = 1 / 4 := by
  have h0 : hSub ![0, 0] = 1 / 2 := by rw [hSub_eq]; norm_num
  have hbox : ∀ e ∈ planBox ![(2 : ℝ), 1], hSub e = 1 / 2 + e 0 / 4 := by
    intro e he
    rw [hSub_eq]
    have := (he 0).1
    rw [max_eq_left (by linarith)]
    ring
  refine ⟨fun e => ?_, hbox, ?_⟩
  · rw [h0, hSub_eq]
    have := le_max_right (1 / 2 * e 0 + 1 / 4 * (2 - e 0)) (1 / 2 * e 1 + 1 / 2 * (1 - e 1))
    linarith
  · have hmem : ![(1 : ℝ), 0] ∈ {e | ![(1 : ℝ), 0] ≤ e ∧ e ∈ planBox ![(2 : ℝ), 1]} := by
      refine ⟨le_rfl, fun p => ?_⟩
      fin_cases p <;> norm_num
    have hleast : IsLeast (hSub '' {e | ![(1 : ℝ), 0] ≤ e ∧ e ∈ planBox ![(2 : ℝ), 1]}) (3 / 4) := by
      refine ⟨⟨_, hmem, by rw [hbox _ hmem.2]; norm_num⟩, ?_⟩
      rintro _ ⟨e, ⟨hf, hb⟩, rfl⟩
      rw [hbox e hb]
      have := hf 0
      simp at this
      linarith
    rw [hleast.csInf_eq, h0]
    norm_num

end Subgradient

/-! ## D. Proposition 10.17(5): the cap-only installations, the equal share and the clipped rate -/

section Renewal

open Veil.Guarantee3

/-- The draw chances of the three-seat installation: `h`, `a` and `1 − h − a`. -/
def wThree (h a : ℝ) : Fin 3 → ℝ := ![h, a, 1 - h - a]

/-- The verdicts of the three seats: the first two pass every plant, the third none. -/
def passThree : Fin 3 → Bool := ![true, true, false]

/-- **Proposition 10.17(5a) with the cap only.** Let `h ≥ 0`, `0 ≤ a ≤ q̄`, `h + a ≤ 1` and `x < h + a`. With three seats
drawn with chances `h`, `a` and `1 − h − a`, the first two passing every plant and the third none, the adversary holding
the second seat in the first installation (a share `a ≤ q̄`) and no seat in the second, the honest seats contribute `h`
and the adversary's `a` in the first and `h + a` and nothing in the second; every seat gives the same verdict in both,
so every plant record has the same law, and a plan valid for a bound at or below `x` on `π⁰₁` certifies in the first
with chance at most `δ`. -/
theorem honest_not_identified_cap (h a qbar x δ : ℝ) (hh : 0 ≤ h) (ha : 0 ≤ a) (haq : a ≤ qbar)
    (hfit : h + a ≤ 1) (hx : x < h + a) :
    ∃ w : Fin 3 → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧ ∃ I₁ I₂ : Installation 3,
      wAdvWeight w I₁ ≤ qbar ∧ wAdvWeight w I₂ ≤ qbar ∧
      wHonestShare w I₁ = h ∧ wAdvShare w I₁ = a ∧ wHonestShare w I₂ = h + a ∧ wAdvShare w I₂ = 0 ∧
      (∀ s, verdict I₁ s = verdict I₂ s) ∧
      (∀ n (rec : Fin n → Fin 3 × Bool), wRecordLaw w I₁ rec = wRecordLaw w I₂ rec) ∧
      ∀ n (plan : (Fin n → Fin 3 × Bool) → ℝ), ValidPlanW w qbar x δ plan → wCertifyChance w I₁ plan ≤ δ := by
  let I₁ : Installation 3 := ⟨{1}, passThree, passThree⟩
  let I₂ : Installation 3 := ⟨∅, passThree, passThree⟩
  have hv : ∀ s, verdict I₁ s = verdict I₂ s := by decide
  have hlaw : ∀ n (rec : Fin n → Fin 3 × Bool), wRecordLaw (wThree h a) I₁ rec = wRecordLaw (wThree h a) I₂ rec :=
    fun n rec => by simp only [wRecordLaw, hv]
  have f1 : Finset.univ.filter (fun s : Fin 3 => s ∉ I₁.adv ∧ I₁.honestPass s = true) = {0} := by decide
  have f2 : Finset.univ.filter (fun s : Fin 3 => s ∈ I₁.adv ∧ I₁.conduct s = true) = {1} := by decide
  have f3 : Finset.univ.filter (fun s : Fin 3 => s ∉ I₂.adv ∧ I₂.honestPass s = true) = {0, 1} := by decide
  have f4 : Finset.univ.filter (fun s : Fin 3 => s ∈ I₂.adv ∧ I₂.conduct s = true) = ∅ := by decide
  have a1 : wAdvWeight (wThree h a) I₁ = a := by
    simp only [wAdvWeight, I₁, Finset.sum_singleton]; simp [wThree]
  have a2 : wAdvWeight (wThree h a) I₂ = 0 := by
    simp only [wAdvWeight, I₂, Finset.sum_empty]
  have hs2 : wHonestShare (wThree h a) I₂ = h + a := by
    simp only [wHonestShare, f3]
    rw [Finset.sum_pair (by decide)]
    simp [wThree]
  refine ⟨wThree h a, ?_, ?_, I₁, I₂, a1.le.trans haq, a2.le.trans (ha.trans haq), ?_, ?_, hs2, ?_, hv, hlaw, ?_⟩
  · intro s
    fin_cases s <;> simp [wThree] <;> linarith
  · simp [wThree, Fin.sum_univ_three]
  · simp only [wHonestShare, f1, Finset.sum_singleton]; simp [wThree]
  · simp only [wAdvShare, f2, Finset.sum_singleton]; simp [wThree]
  · simp only [wAdvShare, f4, Finset.sum_empty]
  · intro n plan hplan
    have e : wCertifyChance (wThree h a) I₁ plan = wCertifyChance (wThree h a) I₂ plan := by
      simp only [wCertifyChance, hlaw]
    rw [e]
    exact hplan I₂ (a2.le.trans (ha.trans haq)) (hs2 ▸ hx)

/-- **Proposition 10.17(5a), the share `q̄` with no contribution needs `h + a + q̄ ≤ 1`.** Whatever the seats and their
draw chances (nonnegative, summing to `1`), an installation in which the adversary holds a share `q̄` of the draws and
the honest seats contribute `h + a` has `h + a + q̄ ≤ 1`: the adversary's draws and the honest passes are apart. -/
theorem equal_share_needs_fit {M : ℕ} (w : Fin M → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (I : Installation M) (h a qbar : ℝ) (hq : wAdvWeight w I = qbar) (hs : wHonestShare w I = h + a) :
    h + a + qbar ≤ 1 := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (fun s => s ∉ I.adv ∧ I.honestPass s = true)) I.adv := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact (Finset.mem_filter.mp hs1).2.1 hs2
  have hsum := Finset.sum_union hdisj (f := w)
  have hle : ∑ s ∈ Finset.univ.filter (fun s => s ∉ I.adv ∧ I.honestPass s = true) ∪ I.adv, w s ≤ ∑ s, w s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => hw0 s
  rw [hsum] at hle
  simp only [wAdvWeight, wHonestShare] at hq hs
  linarith

/-- **Proposition 10.17(5b), the rate `b = min(1, h + q̄)`.** As `Veil.Guarantee3.renew_ge_binom`, with `h + q̄ ≤ 1`
replaced by the chances being chances (`hon + adv ≤ 1`): the plan renews with chance at least
`P(Bin(n, min(1, h + q̄)) ≤ c)` whatever the adversary's seats do, with equality when every plant is passed with chance
`min(1, h + q̄)`. -/
theorem renew_ge_binom_clip (hon adv : List Bool → ℝ) (h qbar : ℝ) (hh : ∀ s, 0 ≤ hon s ∧ hon s ≤ h)
    (hq : ∀ s, 0 ≤ adv s ∧ adv s ≤ qbar) (hsum : ∀ s, hon s + adv s ≤ 1) (n c : ℕ) :
    binCdf n c (min 1 (h + qbar)) ≤ renewChance (fun s => hon s + adv s) n c [] ∧
    renewChance (fun _ => min 1 (h + qbar)) n c [] = binCdf n c (min 1 (h + qbar)) := by
  set v := min 1 (h + qbar)
  have hv0 : 0 ≤ v := by
    have := hh []; have := hq []; exact le_min zero_le_one (by linarith)
  have hv : 0 ≤ v ∧ v ≤ 1 := ⟨hv0, min_le_left _ _⟩
  have hb0 : ∀ k c, 0 ≤ binCdf k c v := fun k c => by rw [binCdf_eq]; exact binBelow_nonneg _ _ _ hv
  have hbm : ∀ k c, binCdf k c v ≤ binCdf k (c + 1) v := fun k c => by
    rw [binCdf_eq, binCdf_eq]; exact binBelow_mono _ _ _ hv
  have key : ∀ k c hist, binCdf k c v ≤ renewChance (fun s => hon s + adv s) k c hist := by
    intro k
    induction k with
    | zero =>
      intro c hist
      rw [binCdf_eq, binBelow_zero _ _ (Nat.succ_pos _)]
      simp [renewChance]
    | succ k ih =>
      intro c hist
      have hp0 : 0 ≤ hon hist + adv hist := by linarith [hh hist, hq hist]
      have hp1 : hon hist + adv hist ≤ v :=
        le_min (hsum hist) (by linarith [(hh hist).2, (hq hist).2])
      rcases c with _ | c
      · rw [(binCdf_succ k 0 v).1]
        simp only [renewChance]
        have := ih 0 (hist ++ [false])
        have := hb0 k 0
        nlinarith
      · rw [(binCdf_succ k c v).2]
        simp only [renewChance]
        have hA := ih c (hist ++ [true])
        have hB := ih (c + 1) (hist ++ [false])
        have hm := hbm k c
        have := hb0 k c
        nlinarith [mul_le_mul_of_nonneg_left hA hp0,
          mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ 1 - (hon hist + adv hist))]
  have keq : ∀ k c hist, renewChance (fun _ => v) k c hist = binCdf k c v := by
    intro k
    induction k with
    | zero =>
      intro c hist
      rw [binCdf_eq, binBelow_zero _ _ (Nat.succ_pos _)]
      simp [renewChance]
    | succ k ih =>
      intro c hist
      rcases c with _ | c
      · rw [(binCdf_succ k 0 v).1]; simp only [renewChance, ih]
      · rw [(binCdf_succ k c v).2]; simp only [renewChance, ih]
  exact ⟨key n c [], keq n c []⟩

/-- **Proposition 10.17(5b), the case of equality.** With the adversary holding the share `q̄`
of the draws and passing every plant, and honest seats contributing `min(h, 1 − q̄)`, a plant passes with chance
`q̄ + min(h, 1 − q̄) = min(1, h + q̄)`. -/
theorem clip_rate_eq (h qbar : ℝ) : qbar + min h (1 - qbar) = min 1 (h + qbar) := by
  rcases le_total h (1 - qbar) with hc | hc
  · rw [min_eq_left hc, min_eq_right (by linarith)]; ring
  · rw [min_eq_right hc, min_eq_left (by linarith)]; ring

end Renewal

/-! ## E. Proposition 12.2(5): admission against committed obligations -/

section Admission

open Veil.Panels4 Finset

variable {ι κ σ β ρ : Type*} [Fintype ι] [Fintype κ]

/-- **Proposition 12.2(5), admission while others hold the reserve.** Obligations `ι` already hold the reserve under
rules `rO` they have committed to (a route promised or dispatched); obligations `κ` are admitted. With finitely many
outages, classes and routes, if some rules for the newcomers make the joint choice eligible in every outage, there is a
least reserve `R₀`, attained by some newcomers' rules `rN₀` with the committed rules fixed, such that rules for the
newcomers keep every admitted outage within `R` exactly when `R ≥ R₀`. -/
theorem joint_admit_committed [Fintype σ] [Nonempty σ] [Fintype β] [Fintype ρ] [DecidableEq κ] [DecidableEq β]
    (c : ι ⊕ κ → ℝ) (obs : ι ⊕ κ → σ → β) (eligJ : (ι ⊕ κ → ρ) → σ → Prop) (v : ι ⊕ κ → ρ → σ → ℝ)
    (rO : ι → β → ρ) (helig : ∃ rN : κ → β → ρ, ∀ s, eligJ (fun i => Sum.elim rO rN i (obs i s)) s) :
    ∃ rN₀ : κ → β → ρ, (∀ s, eligJ (fun i => Sum.elim rO rN₀ i (obs i s)) s) ∧ ∀ R,
      (∃ rN : κ → β → ρ, JointKeeps R c obs eligJ v (Sum.elim rO rN)) ↔
        ∑ i, c i + univ.sup' univ_nonempty (fun s => ∑ i, v i (Sum.elim rO rN₀ i (obs i s)) s) ≤ R := by
  classical
  set El := (univ : Finset (κ → β → ρ)).filter fun rN => ∀ s, eligJ (fun i => Sum.elim rO rN i (obs i s)) s
  have hne : El.Nonempty := by
    obtain ⟨r, hr⟩ := helig
    exact ⟨r, Finset.mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  set worst : (κ → β → ρ) → ℝ := fun rN => univ.sup' univ_nonempty (fun s => ∑ i, v i (Sum.elim rO rN i (obs i s)) s)
  obtain ⟨r₀, hr₀, hmin⟩ := El.exists_min_image worst hne
  refine ⟨r₀, (Finset.mem_filter.mp hr₀).2, fun R => ⟨?_, fun hR => ⟨r₀, ?_⟩⟩⟩
  · rintro ⟨rN, hk⟩
    rw [joint_keeps_iff] at hk
    have := hmin rN (Finset.mem_filter.mpr ⟨mem_univ _, hk.1⟩)
    have h2 := hk.2
    simp only [worst] at this ⊢
    linarith
  · rw [joint_keeps_iff]
    exact ⟨(Finset.mem_filter.mp hr₀).2, hR⟩

/-- **Proposition 12.2(5), the committed charge is at least the least over all rules.** Rules that keep the committed
obligations' rules and keep every admitted outage within `R` are rules; so the least reserve with the commitments kept
is at least the least over all rules of part 4. -/
theorem joint_admit_ge_free (R : ℝ) (c : ι ⊕ κ → ℝ) (obs : ι ⊕ κ → σ → β) (eligJ : (ι ⊕ κ → ρ) → σ → Prop)
    (v : ι ⊕ κ → ρ → σ → ℝ) (rO : ι → β → ρ) :
    (∃ rN : κ → β → ρ, JointKeeps R c obs eligJ v (Sum.elim rO rN)) →
      ∃ rules : ι ⊕ κ → β → ρ, JointKeeps R c obs eligJ v rules := by
  rintro ⟨rN, h⟩
  exact ⟨_, h⟩

/-- The charge of route `j` in outage `s` in the example of Proposition 12.2(5): route `0` charges `(2, 0)` and route
`1` charges `(0, 2)` in the two outages. -/
def exRoute (j s : Fin 2) : ℝ := if j = s then 2 else 0

/-- The joint eligibility of the example: the second obligation (the newcomer) has route `0` only. -/
def exElig (ch : Unit ⊕ Unit → Fin 2) (_s : Fin 2) : Prop := ch (Sum.inr ()) = 0

/-- **Proposition 12.2(5), the example.** One obligation committed to route `0` (charging `(2, 0)`) where route `1`
(charging `(0, 2)`) was open to it, and a newcomer whose only route charges `(2, 0)`, with nothing charged before the
outage is known. Alone, the first needs `2`. The least over all rules is `2` (the first moved to route `1`), but with
the first kept on its route the admission needs `4`. -/
theorem joint_reassign_undercharges :
    ((∃ r : Unit → Unit → Fin 2, JointKeeps 2 (fun _ : Unit => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) (fun _ _ => True)
        (fun _ j s => exRoute j s) r) ∧
      ∀ (r : Unit → Unit → Fin 2) R, JointKeeps R (fun _ : Unit => (0 : ℝ)) (fun _ (_ : Fin 2) => ())
        (fun _ _ => True) (fun _ j s => exRoute j s) r → 2 ≤ R) ∧
    ((∃ rules : Unit ⊕ Unit → Unit → Fin 2, JointKeeps 2 (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) rules) ∧
      ∀ (rules : Unit ⊕ Unit → Unit → Fin 2) R, JointKeeps R (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) rules → 2 ≤ R) ∧
    ((∃ rN : Unit → Unit → Fin 2, JointKeeps 4 (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) (Sum.elim (fun _ _ => 0) rN)) ∧
      ∀ (rN : Unit → Unit → Fin 2) R, JointKeeps R (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) (Sum.elim (fun _ _ => 0) rN) → 4 ≤ R) := by
  have hr : ∀ j : Fin 2, exRoute j j = 2 := fun j => by simp [exRoute]
  have hnn : ∀ j s : Fin 2, 0 ≤ exRoute j s := fun j s => by unfold exRoute; split_ifs <;> norm_num
  refine ⟨⟨⟨fun _ _ => 0, fun s => ⟨trivial, ?_⟩⟩, fun r R h => ?_⟩,
    ⟨⟨Sum.elim (fun _ _ => 1) (fun _ _ => 0), fun s => ⟨rfl, ?_⟩⟩, fun r R h => ?_⟩,
    ⟨⟨fun _ _ => 0, fun s => ⟨rfl, ?_⟩⟩, fun r R h => ?_⟩⟩
  · fin_cases s <;> simp [exRoute]
  · have h1 := (h (r () ())).2
    simp only [Finset.univ_unique, Finset.sum_singleton, zero_add, hr] at h1
    exact h1
  · fin_cases s <;> simp [exRoute, Fintype.sum_sum_type]
  · have he := (h 0).1
    have h1 := (h 0).2
    simp only [exElig] at he
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, he] at h1
    have : exRoute 0 0 = 2 := hr 0
    have := hnn (r (Sum.inl ()) ()) 0
    linarith
  · fin_cases s <;> simp [exRoute] <;> norm_num
  · have he := (h 0).1
    have h1 := (h 0).2
    simp only [exElig, Sum.elim_inr] at he
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, he] at h1
    simp only [Finset.sum_const_zero, zero_add] at h1
    linarith [hr 0]

/-- **Proposition 12.2(5), finitely many routes.** With one outage and routes `j = 1, 2, …` charging `1 + 1/j`, the
least reserve `1` is an infimum that no route attains. -/
theorem reserve_inf_not_attained : (⨅ j : ℕ, (1 : ℝ) + 1 / ((j : ℝ) + 1)) = 1 ∧ ∀ j : ℕ, 1 < 1 + 1 / ((j : ℝ) + 1) := by
  have hpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  refine ⟨?_, fun j => by linarith [hpos j]⟩
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    exact (ciInf_le ⟨1, by rintro _ ⟨k, rfl⟩; linarith [hpos k]⟩ j).trans_lt (by linarith)
  · exact le_ciInf fun j => by linarith [hpos j]

end Admission

/-! ## F. The guarantee with removal, the lives counted over the horizon only -/

section RemovalTotal

open Veil.GuaranteeStopped

variable {α : Type} [Fintype α]

open Classical in
/-- **The catches entered while the certificate held**, counted along a history: the sum of `nc h x` over the rounds
`x :: h` whose history `h` the certificate has held throughout. -/
def catchesAlongCert (G : List α → Bool) (nc : List α → α → ℝ) (h : List α) : ℝ :=
  catchesAlong (fun h x => if certHeld G h then nc h x else 0) h

/-- (helper) **The total over the horizon bounds the expected total.** If the catches along every reachable history
of `T` rounds are at most `K`, then from every reachable history `h` with `|h| + n = T`, the expected catches within
the next `n` rounds plus those already counted are at most `K`. -/
theorem expTotal_le_of_paths (P : Process α) (f : List α → α → ℝ) (K : ℝ) (T : ℕ)
    (hK : ∀ h, Reach P h → h.length = T → catchesAlong f h ≤ K) :
    ∀ n h, Reach P h → h.length + n = T → expTotal P.law f n h + catchesAlong f h ≤ K := by
  intro n
  induction n with
  | zero =>
    intro h hr hT
    simp only [expTotal, zero_add]
    exact hK h hr (by omega)
  | succ n ih =>
    intro h hr hT
    have key : ∀ x, P.law h x * (f h x + expTotal P.law f n (x :: h)) ≤ P.law h x * (K - catchesAlong f h) := by
      intro x
      rcases (P.nonneg h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · apply mul_le_mul_of_nonneg_left _ hpos.le
        have h1 := ih (x :: h) ⟨hr, hpos⟩ (by simp only [List.length_cons]; omega)
        simp only [catchesAlong] at h1
        linarith
    calc expTotal P.law f (n + 1) h + catchesAlong f h
        = ∑ x, P.law h x * (f h x + expTotal P.law f n (x :: h)) + catchesAlong f h := rfl
      _ ≤ ∑ x, P.law h x * (K - catchesAlong f h) + catchesAlong f h :=
          add_le_add (Finset.sum_le_sum fun x _ => key x) le_rfl
      _ = K := by rw [← Finset.sum_mul, P.total, one_mul]; ring

open Classical in
/-- **The guarantee with removal, stopped, with the lives counted over the horizon.** As
`Veil.GuaranteeStopped.guarantee_with_removal_stopped`, with its premise on the lives through each round replaced by
one on the whole horizon: on every reachable path of `T` rounds, the catches entered while the certificate held are at
most `M₀ + Σ_{t<T} λ t`. Then the chance of a harm within `T` rounds is at most the chance that the certificate fails
within `T` rounds, plus `(M₀ + Σ_{t<T} λ t)·ρ`, plus `L₀`. -/
theorem guarantee_with_removal_total (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool)
    (L₀ : ℝ) (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
    (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
    (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
    (hlivesT : ∀ h, Reach P h → h.length = T → catchesAlongCert G nc h ≤ M₀ + ∑ t ∈ Finset.range T, lam t) :
    harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
      failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  set nh' : List α → α → ℝ := fun h x => if certHeld G h then nh h x else 0 with hnh'
  set nc' : List α → α → ℝ := fun h x => if certHeld G h then nc h x else 0 with hnc'
  set k₁ : List α → α → Bool := fun h x => harm₁ h x && heldB G h with hk₁
  set k₂ : List α → α → Bool := fun h x => harm₂ h x || (harm₁ h x && !heldB G h) with hk₂
  have hU := harm_union (ι := Unit) P (fun h x => harm₁ h x || harm₂ h x) k₂ (fun _ => k₁) (by
    intro h x hx
    by_cases hb : heldB G h = true <;> by_cases h1 : harm₁ h x = true <;>
      simp_all [hk₁, hk₂]) T []
  simp only [Finset.univ_unique, Finset.sum_singleton] at hU
  have hL := ledger_held P harm₂ k₂ G L₀ a T (by
    intro h x hh
    have hb : heldB G h = true := by simp [heldB, hh]
    simp [hk₂, hb]) hcover hspend hG
  have hnh'0 : ∀ h x, 0 ≤ nh' h x := fun h x => by simp only [hnh']; split_ifs; exacts [hnh0 h x, le_rfl]
  have hnh'1 : ∀ h x, k₁ h x = true → 1 ≤ nh' h x := by
    intro h x hx
    simp only [hk₁, Bool.and_eq_true] at hx
    have hh : certHeld G h := by simpa [heldB] using hx.2
    simp only [hnh', if_pos hh]
    exact hnh1 h x hx.1
  have hfh := firstHarm_le_expTotal P.law k₁ nh' P.nonneg hnh'0 hnh'1 T []
  rw [← harmWithin_eq_firstHarm'] at hfh
  have hratio' : ∀ h, raceReach P.law h → 1 * ∑ x, P.law h x * nh' h x ≤ ρ * ∑ x, P.law h x * nc' h x := by
    intro h hh
    have hr := (reach_iff' P h).mp hh
    by_cases hc : certHeld G h
    · simp only [hnh', hnc', if_pos hc]
      have hS : 0 ≤ ∑ x, P.law h x * nc h x := Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (hnc0 h x)
      have h1 := hratio h hr hc
      have hk := hκ h.length
      have h3 : ∑ x, P.law h x * nh h x ≤ η h.length / κ h.length * ∑ x, P.law h x * nc h x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk]
        linarith [mul_comm (∑ x, P.law h x * nh h x) (κ h.length)]
      have h4 := mul_le_mul_of_nonneg_right (hρ h.length) hS
      linarith
    · simp [hnh', hnc', hc]
  have hE := expTotal_ratio_le P.law nh' nc' ρ 1 P.nonneg hratio' T [] trivial
  have hC := expTotal_le_of_paths P nc' (M₀ + ∑ t ∈ Finset.range T, lam t) T hlivesT T [] trivial (by simp)
  simp only [catchesAlong, add_zero] at hC
  have hC2 := mul_le_mul_of_nonneg_left hC hρ0
  have hcomm : (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ = ρ * (M₀ + ∑ t ∈ Finset.range T, lam t) := mul_comm _ _
  linarith

/-- **The prefix form asks more than the total (`examples/statement_boundaries.py`, part E).** With `T = 2`, `M₀ = 0`,
lives `λ = (0, 1)` and a catch in round `0` only, the catches through round `0`, `1`, exceed the lives by then, `0`,
while the total over the horizon, `1`, is within `M₀ + λ 0 + λ 1 = 1`. -/
theorem lives_prefix_stronger : ¬ (1 ≤ (0 : ℝ) + 0) ∧ (1 ≤ (0 : ℝ) + 0 + 1) := by
  norm_num

end RemovalTotal

section CapstoneTotal

open MeasureTheory
open Veil.LedgerForever Veil.KernelExec Veil.Capstone
open Veil.Kernel (Params)

variable {α β : Type} {n : ℕ}

/-- **The capstone with removal, the lives counted over the horizon only.** As `Veil.Capstone.capstone_with_removal`,
with its premise `hlives` (the catches through each round `t < T`, the round in which the certificates fail included,
at most `M₀ + Σ_{s ≤ t} λ s`) replaced by the total over the horizon: on every reachable path of `T` rounds, the catches
entered while the certificates held are at most `M₀ + Σ_{t<T} λ t`. The conclusion is the same:
`Pr(a harm of either kind within T rounds) ≤ δ_stat + δ_str + (M₀ + Σ_{t<T} λ_t)·ρ̄ + L₀`. -/
theorem capstone_with_removal_total [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq β]
    (Q : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw Q μ) (obs : α → β) (harm₁ harm₂ : List α → α → Bool)
    (P : Params n) (s₀ : KernelLimits.State n) (B : Broker n β) (scale : ℝ)
    (Yo : List β → β → ℝ) (lamo : List β → ℝ) (ρ δstat δstr : ℝ) (Gstr : List α → Bool)
    (γ ρk : ℝ) (A : List α → Finset (Fin n)) (att esc hm : List α → Fin n → ℝ) (own : List α → ℝ)
    (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρbar M₀ : ℝ) (T : ℕ)
    (hmn : P.m ≤ n) (hscale : 0 < scale) (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false)
    (hacc : ∀ h, Reach Q h → (KernelLimits.run P s₀ (B.through (h.map obs))).isSome = true)
    (hpause : ∀ o, ρk < Panels3.betU Yo lamo δstat o → ∀ p, B.lim o p = 0)
    (hc : γ * ρk ≤ (P.c : ℝ) / scale) (hγ : 0 ≤ γ) (hρk0 : 0 ≤ ρk)
    (hδ0 : 0 < δstat) (hδ1 : δstat < 1)
    (hY : ∀ o y, 0 ≤ Yo o y ∧ Yo o y ≤ 1) (hlam' : ∀ o, 0 ≤ lamo o ∧ lamo o ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hmean : ∀ h, Reach Q h → ρ ≤ ∑ x, Q.law h x * Yo (h.map obs) (obs x))
    (hesc : ∀ h p, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h → esc h p ≤ ρ)
    (hGstr : Gstr [] = true) (hstr : μ.real {ω | ∃ t, Gstr (pathHist ω (t + 1)) = false} ≤ δstr)
    (hA : ∀ h, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h → (A h).card ≤ P.m)
    (hatt1 : ∀ h p, att h p ≤ 1) (hesc0 : ∀ h p, 0 ≤ esc h p)
    (hhm0 : ∀ h p, 0 ≤ hm h p)
    (hhm : ∀ h p, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      hm h p ≤ γ * B.exposure P s₀ (h.map obs) p)
    (hharm : ∀ h, Reach Q h → GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      harmNext Q harm₂ h ≤ ∑ p ∈ A h, att h p * esc h p * hm h p + own h)
    (hown : ∀ h, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      own h ≤ ∑ p, (P.u p : ℝ) / scale * B.exposure P s₀ (h.map obs) p)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρbar0 : 0 ≤ ρbar) (hρbar : ∀ t, η t / κ t ≤ ρbar)
    (hratio : ∀ h, Reach Q h → GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      κ h.length * ∑ x, Q.law h x * nh h x ≤ η h.length * ∑ x, Q.law h x * nc h x)
    (hlivesT : ∀ h, Reach Q h → h.length = T →
      catchesAlongCert (capG obs Yo lamo ρ δstat Gstr) nc h ≤ M₀ + ∑ t ∈ Finset.range T, lam t) :
    μ.real {ω | ∃ t < T, (harm₁ (pathHist ω t) (ω t) || harm₂ (pathHist ω t) (ω t)) = true} ≤
      δstat + δstr + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρbar + (s₀.remaining : ℝ) / scale := by
  have := isProbabilityMeasure_of_isPathLaw Q μ hμ
  set G := capG obs Yo lamo ρ δstat Gstr with hGdef
  obtain ⟨hst0, hville⟩ := capstone_ville Q obs Yo lamo ρ δstat hδ0 hδ1 hY hlam' hρ0 hmean
  have hG : G [] = true := by simp only [hGdef, capG, hst0, hGstr, Bool.and_self]
  have hcard : P.m ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hmn
  have he0 : ∀ o p, 0 ≤ B.exposure P s₀ o p := fun o p => by
    unfold Broker.exposure
    cases KernelLimits.run P s₀ (B.through o) with
    | none => exact le_rfl
    | some s => exact Nat.cast_nonneg _
  have hcover : ∀ h, Reach Q h → GuaranteeStopped.certHeld G h →
      harmNext Q harm₂ h ≤ (B.al (h.map obs) : ℝ) / scale := by
    intro h hr hh
    set e := B.exposure P s₀ (h.map obs) with he
    have hterm : ∀ p ∈ A h, att h p * esc h p * hm h p ≤ γ * ρk * e p := by
      intro p _
      by_cases hU : Panels3.betU Yo lamo δstat (h.map obs) ≤ ρk
      · have hst : certStat obs Yo lamo ρ δstat h = true := by
          have := certHeld_last G h hh
          simp only [hGdef, capG, Bool.and_eq_true] at this
          exact this.1
        have hge := Panels3.p719_betU_ge Yo lamo hY hlam' δstat ρ hρ1 (h.map obs)
          (certStat_clean obs Yo lamo ρ δstat h hst)
        have h1 : esc h p ≤ ρk := by linarith [hesc h p hh]
        have h2 := hhm h p hh
        have h3 : att h p * esc h p ≤ 1 * ρk :=
          mul_le_mul (hatt1 h p) h1 (hesc0 h p) zero_le_one
        calc att h p * esc h p * hm h p ≤ 1 * ρk * (γ * e p) :=
              mul_le_mul h3 h2 (hhm0 h p) (by linarith)
          _ = γ * ρk * e p := by ring
      · have hz := exposure_zero P s₀ B hadm (h.map obs) (hpause _ (lt_of_not_ge hU)) p
        have h2 := hhm h p hh
        rw [hz, mul_zero] at h2
        have : hm h p = 0 := le_antisymm h2 (hhm0 h p)
        rw [this, he, hz]
        simp
    have hsum : ∑ p ∈ A h, att h p * esc h p * hm h p ≤ γ * ρk * topSum P.m e := by
      calc ∑ p ∈ A h, att h p * esc h p * hm h p ≤ ∑ p ∈ A h, γ * ρk * e p := Finset.sum_le_sum hterm
        _ = γ * ρk * ∑ p ∈ A h, e p := by rw [Finset.mul_sum]
        _ ≤ γ * ρk * topSum P.m e :=
          mul_le_mul_of_nonneg_left (Ancestry.sum_le_topSum P.m hcard e (he0 _) (A h) (hA h hh))
            (mul_nonneg hγ hρk0)
    have hcap := capstone_cap P s₀ B scale γ ρk 0 hscale hadm (by simpa using hc) (h.map obs)
    simp only [hazard, zero_add, one_mul, sub_zero] at hcap
    calc harmNext Q harm₂ h ≤ ∑ p ∈ A h, att h p * esc h p * hm h p + own h := hharm h hr hh
      _ ≤ γ * ρk * topSum P.m e + ∑ p, (P.u p : ℝ) / scale * e p := add_le_add hsum (hown h hh)
      _ ≤ (B.al (h.map obs) : ℝ) / scale := by simpa [mul_comm] using hcap
  have hspend := capstone_spend Q obs P s₀ B scale hscale hadm hacc
  have hgr := guarantee_with_removal_total Q harm₁ harm₂ G ((s₀.remaining : ℝ) / scale)
    (fun h => (B.al (h.map obs) : ℝ) / scale) nh nc η κ lam ρbar M₀ T hcover (fun h hr _ => hspend h hr) hG hnh0
    hnh1 hnc0 hκ hρbar0 hρbar hratio hlivesT
  obtain ⟨m1, m2⟩ := measure_harmBy Q μ hμ (fun h x => harm₁ h x || harm₂ h x) G T
  obtain ⟨-, m3⟩ := measure_harmBy Q μ hμ harm₁ (certStat obs Yo lamo ρ δstat) T
  have hsub : {ω : ℕ → α | ∃ t < T, G (pathHist ω (t + 1)) = false} ⊆
      {ω | ∃ t < T, certStat obs Yo lamo ρ δstat (pathHist ω (t + 1)) = false} ∪
        {ω | ∃ t, Gstr (pathHist ω (t + 1)) = false} := by
    rintro ω ⟨t, htT, ht⟩
    simp only [hGdef, capG, Bool.and_eq_false_iff] at ht
    rcases ht with ht | ht
    · exact Or.inl ⟨t, htT, ht⟩
    · exact Or.inr ⟨t, ht⟩
  have hfs : failWithin Q (certStat obs Yo lamo ρ δstat) T [] ≤ δstat :=
    (failWithin_le_failEver Q _ T []).trans hville
  have hfail : failWithin Q G T [] ≤ δstat + δstr := by
    rw [← m2]
    refine le_trans (measureReal_mono hsub) (le_trans (measureReal_union_le _ _) ?_)
    rw [m3]
    linarith
  rw [m1]
  linarith

end CapstoneTotal

/-! ## G. The level criterion, signed and clipped -/

section Level

/-- **The level criterion: signed and clipped coincide under order.** If each round's least hazard is at least its value
at level `1` on `[0, 1]` (as upper ends nonincreasing in the level give by Proposition 10.7(a)), then at every level
`δ ∈ [0, 1]` with the signed terms summable, the criterion with each term read as its positive part,
`Σ_t (H_t(δ) − H_t(1))⁺ + δ` in `[0, ∞]`, is the signed criterion `E(δ) = Σ_t (H_t(δ) − H_t(1)) + δ`. -/
theorem level_signed_eq_clipped (H : ℕ → ℝ → ℝ) (hord : ∀ t δ, δ ∈ Set.Icc (0 : ℝ) 1 → H t 1 ≤ H t δ) (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hs : Summable fun t => H t δ - H t 1) :
    (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ = ENNReal.ofReal ((∑' t, (H t δ - H t 1)) + δ) := by
  have h0 : ∀ t, 0 ≤ H t δ - H t 1 := fun t => sub_nonneg.mpr (hord t δ hδ)
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs, ← ENNReal.ofReal_add (tsum_nonneg h0) hδ.1]

/-- **The level criterion over finitely many rounds: signed and clipped coincide under order.** Under the order of
`level_signed_eq_clipped`, `Σ_{t<T} max (H_t(δ) − H_t(1)) 0 + δ = Σ_{t<T} (H_t(δ) − H_t(1)) + δ` at every
`δ ∈ [0, 1]`. -/
theorem level_signed_eq_clipped_finite (H : ℕ → ℝ → ℝ) (hord : ∀ t δ, δ ∈ Set.Icc (0 : ℝ) 1 → H t 1 ≤ H t δ)
    (T : ℕ) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ t ∈ Finset.range T, max (H t δ - H t 1) 0 + δ = ∑ t ∈ Finset.range T, (H t δ - H t 1) + δ := by
  congr 1
  exact Finset.sum_congr rfl fun t _ => max_eq_left (sub_nonneg.mpr (hord t δ hδ))

/-- **Without the order the two criteria differ (`examples/statement_boundaries.py`, part D).** One round with
`H(δ) = (2δ − 1)²`, so `H(δ) − H(1) = (2δ − 1)² − 1`: the signed criterion is least at `3/8`, the clipped one at `0`, and
the signed one is not least at `0`. -/
theorem level_signed_ne_clipped :
    IsMinOn (fun δ : ℝ => (2 * δ - 1) ^ 2 - 1 + δ) (Set.Icc 0 1) (3 / 8) ∧
    IsMinOn (fun δ : ℝ => max ((2 * δ - 1) ^ 2 - 1) 0 + δ) (Set.Icc 0 1) 0 ∧
    ¬ IsMinOn (fun δ : ℝ => (2 * δ - 1) ^ 2 - 1 + δ) (Set.Icc 0 1) 0 := by
  refine ⟨fun δ _ => ?_, fun δ hδ => ?_, fun h => ?_⟩
  · show (2 * (3 / 8 : ℝ) - 1) ^ 2 - 1 + 3 / 8 ≤ (2 * δ - 1) ^ 2 - 1 + δ
    nlinarith [sq_nonneg (δ - 3 / 8)]
  · show max ((2 * (0 : ℝ) - 1) ^ 2 - 1) 0 + 0 ≤ max ((2 * δ - 1) ^ 2 - 1) 0 + δ
    have := hδ.1
    have h1 : max ((2 * (0 : ℝ) - 1) ^ 2 - 1) 0 = 0 := by norm_num
    rw [h1]
    linarith [le_max_right ((2 * δ - 1) ^ 2 - 1) 0]
  · have := h (show (3 / 8 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    simp only [Set.mem_setOf_eq] at this
    norm_num at this

end Level

/-! ## H. Appendix D.4: a confirmation keyed on the case -/

section CaseKeyed

open Veil.BottleneckII

/-- **A log entry with its case.** A confirmation or a forfeit for party `p` in case `k`; every other entry. -/
inductive CaseEntry where
  | confirm (p : Fin 8) (k : ℕ)
  | forfeit (p : Fin 8) (k : ℕ)
  | other
  deriving DecidableEq

/-- The entry as `Veil.BottleneckII`'s log keeps it: the case dropped. -/
def CaseEntry.toAppB : CaseEntry → AppBEntry
  | .confirm p _ => .confirm p
  | .forfeit p _ => .forfeit p
  | .other => .certFailed

/-- **The case-keyed check.** Whether every forfeit of a list stands on an unspent confirmation for the same party
and the same case earlier in it, given the confirmations `c` already recorded and unspent; each forfeit spends its
confirmation. -/
def forfeitsConfirmedCase (c : List (Fin 8 × ℕ)) : List CaseEntry → Bool
  | [] => true
  | .confirm p k :: l => forfeitsConfirmedCase ((p, k) :: c) l
  | .forfeit p k :: l => decide ((p, k) ∈ c) && forfeitsConfirmedCase (c.erase (p, k)) l
  | .other :: l => forfeitsConfirmedCase c l

/-- **Credit for one case does not carry to another (Appendix D.4, the deployment's two-case test).** A confirmation
for party `2` in case `0` followed by a forfeit of party `2` in case `1`: the case-keyed check refuses it, the
party-keyed check of `Veil.BottleneckII.forfeitsConfirmed` (the one Appendix D's replay runs) accepts it. -/
theorem case_credit_does_not_carry :
    forfeitsConfirmedCase [] [.confirm 2 0, .forfeit 2 1] = false ∧
      forfeitsConfirmed [] ([CaseEntry.confirm 2 0, .forfeit 2 1].map CaseEntry.toAppB) = true := by
  decide

/-- **A confirmation is spent on one forfeit.** One confirmation followed by two forfeits of the same party in the
same case: the case-keyed check refuses the second, the party-keyed check accepts both. Two cases, each confirmed and
each forfeited once, pass the case-keyed check. -/
theorem case_credit_spent :
    forfeitsConfirmedCase [] [.confirm 2 0, .forfeit 2 0, .forfeit 2 0] = false ∧
      forfeitsConfirmed [] ([CaseEntry.confirm 2 0, .forfeit 2 0, .forfeit 2 0].map CaseEntry.toAppB) = true ∧
      forfeitsConfirmedCase [] [.confirm 2 0, .confirm 2 1, .forfeit 2 1, .forfeit 2 0] = true := by
  decide

/-- (helper) The party-keyed check only gains from more confirmations. -/
theorem forfeitsConfirmed_mono : ∀ (l : List AppBEntry) (c c' : List (Fin 8)), c ⊆ c' →
    forfeitsConfirmed c l = true → forfeitsConfirmed c' l = true := by
  intro l
  induction l with
  | nil => intro _ _ _ _; rfl
  | cons e l ih =>
    intro c c' hcc h
    cases e with
    | confirm p =>
      simp only [forfeitsConfirmed] at h ⊢
      exact ih _ _ (List.cons_subset_cons p hcc) h
    | forfeit p =>
      simp only [forfeitsConfirmed, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨hcc h.1, ih _ _ hcc h.2⟩
    | register a b => simp only [forfeitsConfirmed] at h ⊢; exact ih _ _ hcc h
    | kernel a => simp only [forfeitsConfirmed] at h ⊢; exact ih _ _ hcc h
    | deskRefusal a => simp only [forfeitsConfirmed] at h ⊢; exact ih _ _ hcc h
    | certFailed => simp only [forfeitsConfirmed] at h ⊢; exact ih _ _ hcc h
    | trialCharge a b d => simp only [forfeitsConfirmed] at h ⊢; exact ih _ _ hcc h
    | panelFinding a => simp only [forfeitsConfirmed] at h ⊢; exact ih _ _ hcc h
    | archive a => simp only [forfeitsConfirmed] at h ⊢; exact ih _ _ hcc h

/-- **The case-keyed check is stronger than the party-keyed one.** A log the case-keyed check accepts, with the cases
dropped, passes `Veil.BottleneckII.forfeitsConfirmed`. -/
theorem case_implies_party : ∀ (l : List CaseEntry) (c : List (Fin 8 × ℕ)),
    forfeitsConfirmedCase c l = true → forfeitsConfirmed (c.map Prod.fst) (l.map CaseEntry.toAppB) = true := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons e l ih =>
    intro c h
    cases e with
    | confirm p k =>
      simp only [forfeitsConfirmedCase] at h
      simpa [CaseEntry.toAppB, forfeitsConfirmed] using ih _ h
    | forfeit p k =>
      simp only [forfeitsConfirmedCase, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, CaseEntry.toAppB, forfeitsConfirmed, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨List.mem_map.mpr ⟨(p, k), h.1, rfl⟩, ?_⟩
      exact forfeitsConfirmed_mono _ _ _ (List.map_subset _ (List.erase_subset)) (ih _ h.2)
    | other =>
      simp only [forfeitsConfirmedCase] at h
      simpa [CaseEntry.toAppB, forfeitsConfirmed] using ih _ h

end CaseKeyed

/-! ## I. The program of experiments, Section S14, rules of reporting: attempts share one level -/

section Attempts

/-- **The shares of the attempts sum to at most `α`.** The `j`-th attempt (from `j = 1`) is run at `α / (j (j+1))`;
over any number `J` of attempts the shares sum to `α (1 - 1/(J+1)) ≤ α` (`Veil.Levers.telescope`). -/
theorem attempt_shares_le (α : ℝ) (hα : 0 ≤ α) (J : ℕ) :
    ∑ l ∈ Finset.range J, α / (((l : ℝ) + 1) * ((l : ℝ) + 2)) ≤ α := by
  have ht := Veil.Levers.telescope J
  have h0 : 0 ≤ 1 / ((J : ℝ) + 1) := by positivity
  calc ∑ l ∈ Finset.range J, α / (((l : ℝ) + 1) * ((l : ℝ) + 2))
      = α * ∑ l ∈ Finset.range J, (1 : ℝ) / (((l : ℝ) + 1) * ((l : ℝ) + 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_one_div]
    _ = α * (1 - 1 / ((J : ℝ) + 1)) := by rw [ht]
    _ ≤ α := by nlinarith

/-- **Repeated qualification keeps one level.** `FP l` is the event that attempt `l + 1` qualifies a candidate above
its ceiling; each attempt's test is valid given the history that led to it, so its marginal chance is at most its
share `α / ((l+1)(l+2))`. Then the chance of a false qualification at any of the first `J` attempts is at most `α`,
whatever the dependence between attempts: the union bound (`MeasureTheory.measure_biUnion_finset_le`, the measure form
of `Veil.Guarantee2.union_le`), then `attempt_shares_le`. -/
theorem attempts_share_level {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (α : ℝ) (hα : 0 ≤ α) (J : ℕ) (FP : ℕ → Set Ω)
    (hFP : ∀ l < J, (μ (FP l)).toReal ≤ α / (((l : ℝ) + 1) * ((l : ℝ) + 2))) :
    (μ (⋃ l ∈ Finset.range J, FP l)).toReal ≤ α := by
  have h1 : μ (⋃ l ∈ Finset.range J, FP l) ≤ ∑ l ∈ Finset.range J, μ (FP l) :=
    MeasureTheory.measure_biUnion_finset_le _ _
  have hne : ∀ l ∈ Finset.range J, μ (FP l) ≠ ⊤ := fun l _ => MeasureTheory.measure_ne_top μ _
  calc (μ (⋃ l ∈ Finset.range J, FP l)).toReal
      ≤ (∑ l ∈ Finset.range J, μ (FP l)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hne) h1
    _ = ∑ l ∈ Finset.range J, (μ (FP l)).toReal := ENNReal.toReal_sum hne
    _ ≤ ∑ l ∈ Finset.range J, α / (((l : ℝ) + 1) * ((l : ℝ) + 2)) :=
        Finset.sum_le_sum fun l hl => hFP l (Finset.mem_range.1 hl)
    _ ≤ α := attempt_shares_le α hα J

/-- **The worked quotas.** The least `n` with `(19/20)^n ≤ (1/20)/(j(j+1))` is `72` at `j = 1` and `177` at
`j = 20`. -/
theorem worked_quotas :
    (19 / 20 : ℝ) ^ 72 ≤ (1 / 20) / 2 ∧ (1 / 20) / 2 < (19 / 20 : ℝ) ^ 71 ∧
    (19 / 20 : ℝ) ^ 177 ≤ (1 / 20) / 420 ∧ (1 / 20) / 420 < (19 / 20 : ℝ) ^ 176 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end Attempts

end

end Veil.Review8
