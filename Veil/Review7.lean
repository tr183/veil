/-
veil: W22, the propositions of the seventh review (Sections 10, 11 and 13, supplement Section S4). PROOFS,
5 December 2026.
The statements are those of statements/Review7_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Part A: Proposition 10.17(2), recovery spends from the slack, and the converse (`Veil.Guarantee3`'s records and
validity for every `n` at once). Part B: Proposition 11.10(1) and (4): an unbounded slope, doses in quanta, the
unbounded case, and part 4 on the compact domain `[0, m·D_max]` (`Veil.Review5`'s pooled potency). Part C:
Proposition S4.3 on the attainable set and its vertex test. Part D: Proposition 13.15(5b) from a start with marked
standbys holding seats (`Veil.Panels4`'s appointments). Part E: Proposition 11.4(d) and (f), the checks end with zero
thresholds (the support lemma by Cayley-Hamilton, `Veil.Stock3`'s per-admission gate). Part F: Proposition 10.22(b),
the baseline. Part G: the ledger invariant of the race over chains (`Veil.Leftovers.race_chains_guarantee`'s
`hlives`), discharged for the lives that step 3 debits.
-/
import Veil.Review5
import Veil.Guarantee3
import Veil.Panels4
import Veil.Stock3
import Veil.Leftovers

open scoped BigOperators
open Filter Topology

namespace Veil.Review7

open Veil

noncomputable section

/-! ## A. Proposition 10.17(2): recovery spends from the slack, and the converse -/

section Recovery

open Veil.Guarantee3

/-- Part 1's count for a bound below `x`: the least `n` with `(1 − x)^n < δ`. -/
def nBelow (δ x : ℝ) (hδ : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) : ℕ :=
  Nat.find (exists_pow_lt_of_lt_one hδ (by linarith : 1 - x < 1))

/-- **When recovery costs clean draws.** Under the premises of `recovery_price`, the least clean count meeting
`(1 − x)^N ≤ δ − x^k (1 − x)^(m − k)` is `nBelow δ x` exactly when the spend is at most the slack. -/
theorem recovery_slack_iff (δ x : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx0 : 0 < x) (hx1 : x < 1) (k m : ℕ) :
    (1 - x) ^ nBelow δ x hδ0 hx0 hx1 ≤ δ - x ^ k * (1 - x) ^ (m - k) ↔
      x ^ k * (1 - x) ^ (m - k) ≤ δ - (1 - x) ^ nBelow δ x hδ0 hx0 hx1 := by
  constructor <;> intro h <;> linarith

/-- (helper) `nBelow` is part 1's count: `(1 − x)^n < δ` at `n = nBelow δ x` and at no smaller `n`. -/
theorem nBelow_spec (δ x : ℝ) (hδ : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - x) ^ nBelow δ x hδ hx0 hx1 < δ ∧ ∀ n, n < nBelow δ x hδ hx0 hx1 → δ ≤ (1 - x) ^ n := by
  refine ⟨Nat.find_spec (exists_pow_lt_of_lt_one hδ (by linarith : 1 - x < 1)), fun n hn => ?_⟩
  exact not_lt.mp (Nat.find_min (exists_pow_lt_of_lt_one hδ (by linarith : 1 - x < 1)) hn)

/-- **When recovery costs clean draws, the least count.** For `0 < x < 1`, every clean count `N` meeting
`(1 − x)^N ≤ δ − x^k (1 − x)^(m − k)` is at least part 1's count `nBelow δ x` (the spend is positive), and the least
such `N` is `nBelow δ x` exactly when the spend `x^k (1 − x)^(m − k)` is at most the slack `δ − (1 − x)^(nBelow δ x)`. -/
theorem recovery_least_count (δ x : ℝ) (hδ0 : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) (k m : ℕ) :
    (∀ N : ℕ, (1 - x) ^ N ≤ δ - x ^ k * (1 - x) ^ (m - k) → nBelow δ x hδ0 hx0 hx1 ≤ N) ∧
    ((1 - x) ^ nBelow δ x hδ0 hx0 hx1 ≤ δ - x ^ k * (1 - x) ^ (m - k) ↔
      x ^ k * (1 - x) ^ (m - k) ≤ δ - (1 - x) ^ nBelow δ x hδ0 hx0 hx1) := by
  have hs : 0 < x ^ k * (1 - x) ^ (m - k) := mul_pos (pow_pos hx0 k) (pow_pos (by linarith) _)
  refine ⟨fun N hN => ?_, by constructor <;> intro h <;> linarith⟩
  by_contra hlt
  have := (nBelow_spec δ x hδ0 hx0 hx1).2 N (not_le.mp hlt)
  linarith

/-- (helper) `y^k (1 − y)^(m − k)` does not rise on `[k/m, 1]`. -/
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

/-- (helper) **Two cylinders.** A sequence of bounds that is at least `v` everywhere and below `1` only on the clean
cylinder of `N` draws (from draw `N` on) or on the cylinder of a record `g`'s first `m` draws (from draw `m` on) is
valid for every `n` at once at level `δ ≥ 0` when `(1 − y)^N + y^k (1 − y)^(m − k) ≤ δ` for every rate `y ∈ (v, 1)`,
`k` the events among `g`'s first `m` draws. -/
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

/-- **The converse.** Let a record `g` of `m` draws hold `k ≥ 1` events, the first at an index `i < N`. If
`k ≤ m·x` and `(1 − x)^N + x^k (1 − x)^(m − k) < δ`, some adapted sequence valid for every `n` at once lies below `x`
on the clean record at `N` and on every record that begins with `g` at `m`. -/
theorem recovery_converse (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N m : ℕ) (g : ℕ → Bool)
    (hfirst : ∃ i < N, i < m ∧ g i = true) (hk : (evCount g m : ℝ) ≤ m * x)
    (hlt : (1 - x) ^ N + x ^ evCount g m * (1 - x) ^ (m - evCount g m) < δ) :
    ∃ U : ℕ → (ℕ → Bool) → ℝ, Adapted U ∧ AnytimeValid δ U ∧ U N (fun _ => false) < x ∧
      ∀ r : ℕ → Bool, (∀ i < m, r i = g i) → U m r < x := by
  classical
  set k := evCount g m with hkdef
  obtain ⟨i0, -, hi0m, -⟩ := hfirst
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hkm : k ≤ m := by
    simp only [hkdef, evCount]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hkx : (k : ℝ) / m ≤ x := by rw [div_le_iff₀ hm']; linarith
  set f : ℝ → ℝ := fun y => (1 - y) ^ N + y ^ k * (1 - y) ^ (m - k) with hf
  have hfc : Continuous f := by
    simp only [hf]; fun_prop
  have hev : ∀ᶠ y in 𝓝 x, f y < δ := hfc.continuousAt.eventually_lt continuousAt_const hlt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set v := x - ε / 2 with hv
  have hvx : v < x := by linarith
  have hδ : 0 ≤ δ := by
    have : 0 ≤ f x := add_nonneg (pow_nonneg (by linarith) _)
      (mul_nonneg (pow_nonneg hx0.le _) (pow_nonneg (by linarith) _))
    linarith
  have hfle : ∀ y, v < y → y < 1 → f y ≤ δ := by
    intro y hvy hy1
    rcases lt_or_ge y x with hyx | hxy
    · refine (hball ?_).le
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · have h1 : (1 - y) ^ N ≤ (1 - x) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      have h2 := binom_antitoneOn k m hkm ⟨hkx, hx1.le⟩ ⟨hkx.trans hxy, hy1.le⟩ hxy
      have : f y ≤ f x := add_le_add h1 h2
      linarith
  set C : ℕ → (ℕ → Bool) → Prop := fun n r => (N ≤ n ∧ ∀ i < N, r i = false) ∨ (m ≤ n ∧ ∀ i < m, r i = g i)
  refine ⟨fun n r => if C n r then v else 1, ?_, ?_, ?_, ?_⟩
  · intro n r r' hr
    have : C n r ↔ C n r' := by
      simp only [C]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1, fun i hi => (hr i (by omega)) ▸ h2 i hi⟩
        · exact Or.inr ⟨h1, fun i hi => (hr i (by omega)) ▸ h2 i hi⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1, fun i hi => (hr i (by omega)).symm ▸ h2 i hi⟩
        · exact Or.inr ⟨h1, fun i hi => (hr i (by omega)).symm ▸ h2 i hi⟩
    show (if C n r then v else 1) = (if C n r' then v else 1)
    by_cases hc : C n r
    · rw [if_pos hc, if_pos (this.1 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (this.2 h))]
  · refine twoCyl_valid _ v δ N m g hδ (fun n r => ?_) (fun n r h => ?_) hfle
    · show v ≤ (if C n r then v else 1)
      split_ifs <;> linarith
    · change (if C n r then v else 1) < 1 at h
      by_contra hc
      rw [if_neg hc] at h
      exact lt_irrefl _ h
  · show (if C N (fun _ => false) then v else 1) < x
    rw [if_pos (Or.inl ⟨le_rfl, fun _ _ => rfl⟩)]; exact hvx
  · intro r hr
    show (if C m r then v else 1) < x
    rw [if_pos (Or.inr ⟨le_rfl, hr⟩)]; exact hvx

/-- **Recovery's price is strict when `k < m·x`.** Under the premises of `recovery_price`, with the events `k` of
the record fewer than `m·x`, `(1 − x)^N + x^k (1 − x)^(m − k) < δ`: the boundary case `=` is excluded. (The bounds lie
strictly below `x`, so `recovery_price` applies at a rate `y < x`, and the left side falls strictly from `y` to `x`.) -/
theorem recovery_price_strict (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hV : AnytimeValid δ U) (N m : ℕ) (h : ℕ → Bool) (hclean : U N (fun _ => false) < x) (hrec : U m h < x)
    (hfirst : ∃ i < N, i < m ∧ h i = true) (hk : (evCount h m : ℝ) < m * x) :
    (1 - x) ^ N + x ^ evCount h m * (1 - x) ^ (m - evCount h m) < δ := by
  obtain ⟨i0, hi0N, hi0m, hi0⟩ := hfirst
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hkm : evCount h m ≤ m := by
    unfold evCount
    exact (Finset.card_filter_le _ _).trans (Finset.card_range m).le
  set k := evCount h m with hkdef
  have hkx : (k : ℝ) / m < x := by rw [div_lt_iff₀ hm]; linarith
  have hk0 : (0 : ℝ) ≤ k / m := div_nonneg (Nat.cast_nonneg _) hm.le
  set v := max (max (U N (fun _ => false)) (U m h)) ((k : ℝ) / m) with hv
  have hvx : v < x := max_lt (max_lt hclean hrec) hkx
  set y := (v + x) / 2 with hy
  have hvy : v < y := by rw [hy]; linarith
  have hyx : y < x := by rw [hy]; linarith
  have hy0 : 0 < y := lt_of_le_of_lt (hk0.trans (le_max_right _ _)) hvy
  have h1 : U N (fun _ => false) < y := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hvy
  have h2 : U m h < y := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hvy
  have hpr := (recovery_price U hU δ y hy0 (hyx.trans hx1) hV N m h h1 h2 ⟨i0, hi0N, hi0m, hi0⟩).2
  have hkyv : (k : ℝ) / m ≤ y := ((le_max_right _ _).trans hvy.le)
  have hb := binom_antitoneOn k m hkm ⟨hkyv, (hyx.trans hx1).le⟩ ⟨hkyv.trans hyx.le, hx1.le⟩ hyx.le
  have hN : N ≠ 0 := by omega
  have hpow : (1 - x) ^ N < (1 - y) ^ N := pow_lt_pow_left₀ (by linarith) (by linarith) hN
  simp only at hb
  linarith

/-- **When `N_x` clean draws suffice for recovery, boundary included.** For a record `g` of `m` draws whose first
event comes before draw `nBelow δ x` (part 1's count `N_x`) and with `k < m·x` events, some adapted sequence valid for
every `n` at once lies below `x` after `N_x` clean draws and after every record that begins with `g` exactly when the
spend `x^k (1 − x)^(m − k)` is strictly less than the slack `δ − (1 − x)^(N_x)`. At equality, `N_x` draws do not
suffice. -/
theorem recovery_slack_strict_iff (δ x : ℝ) (hδ0 : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) (m : ℕ) (g : ℕ → Bool)
    (hfirst : ∃ i < nBelow δ x hδ0 hx0 hx1, i < m ∧ g i = true) (hk : (evCount g m : ℝ) < m * x) :
    (∃ U : ℕ → (ℕ → Bool) → ℝ, Adapted U ∧ AnytimeValid δ U ∧ U (nBelow δ x hδ0 hx0 hx1) (fun _ => false) < x ∧
      ∀ r : ℕ → Bool, (∀ i < m, r i = g i) → U m r < x) ↔
      x ^ evCount g m * (1 - x) ^ (m - evCount g m) < δ - (1 - x) ^ nBelow δ x hδ0 hx0 hx1 := by
  constructor
  · rintro ⟨U, hU, hV, hc, hr⟩
    have := recovery_price_strict U hU δ x hx0 hx1 hV _ m g hc (hr g fun _ _ => rfl) hfirst hk
    linarith
  · intro hs
    exact recovery_converse δ x hx0 hx1 _ m g hfirst hk.le (by linarith)

/-- **The boundary case** (outside check of 10.17(2)): at `x = 1/2` and `δ = 3/8`, part 1's count is `2`
(`(1/2)^1 ≥ 3/8 > (1/2)^2`), and a record of `3` draws with one event, at the first, spends `(1/2)(1/2)^2 = 1/8`,
exactly the slack `3/8 − (1/2)^2`. No sequence valid for every `n` at once at `3/8` lies below `1/2` both after `2`
clean draws and after that record: at equality, part 1's count does not suffice. -/
theorem recovery_boundary_example :
    (1 - (1 : ℝ) / 2) ^ 1 ≥ 3 / 8 ∧ (1 - (1 : ℝ) / 2) ^ 2 < 3 / 8 ∧
      (1 / 2 : ℝ) ^ 1 * (1 - 1 / 2) ^ (3 - 1) = 3 / 8 - (1 - 1 / 2) ^ 2 ∧
      ∀ U : ℕ → (ℕ → Bool) → ℝ, Adapted U → AnytimeValid (3 / 8) U → U 2 (fun _ => false) < 1 / 2 →
        1 / 2 ≤ U 3 (fun i => decide (i = 0)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun U hU hV hc => ?_⟩
  by_contra hr
  have hev : evCount (fun i => decide (i = 0)) 3 = 1 := by decide
  have := recovery_price_strict U hU (3 / 8) (1 / 2) (by norm_num) (by norm_num) hV 2 3 _ hc (not_le.mp hr)
    ⟨0, by norm_num, by norm_num, rfl⟩ (by rw [hev]; norm_num)
  rw [hev] at this
  norm_num at this

open Classical in
/-- **The two-trigger sequence at `δ = 1/10`, `x = 1/5`** (`examples/recovery_slack.py`, part A): `1` until the
first `11` draws are clean or the first is an event followed by `19` clean draws, `39/200` from then on. -/
def twoTrigger : ℕ → (ℕ → Bool) → ℝ := fun n r =>
  if (11 ≤ n ∧ ∀ i < 11, r i = false) ∨ (20 ≤ n ∧ r 0 = true ∧ ∀ i, 0 < i → i < 20 → r i = false)
  then 39 / 200 else 1

/-- (helper) The record of the second trigger: an event at the first draw, then clean. -/
def firstOnly : ℕ → Bool := fun i => decide (i = 0)

/-- (helper) The second trigger is the cylinder of `firstOnly`'s first `20` draws. -/
theorem firstOnly_iff (r : ℕ → Bool) :
    (r 0 = true ∧ ∀ i, 0 < i → i < 20 → r i = false) ↔ ∀ i < 20, r i = firstOnly i := by
  constructor
  · rintro ⟨h0, h⟩ i hi
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · simp [firstOnly, h0]
    · simp [firstOnly, h i hp hi, hp.ne']
  · intro h
    refine ⟨by simpa [firstOnly] using h 0 (by norm_num), fun i hp hi => ?_⟩
    simpa [firstOnly, hp.ne'] using h i hi

theorem worked_two_trigger :
    Adapted twoTrigger ∧ AnytimeValid (1 / 10) twoTrigger ∧ twoTrigger 11 (fun _ => false) < 1 / 5 ∧
      (4 / 5 : ℝ) ^ 10 ≥ 1 / 10 ∧ (4 / 5 : ℝ) ^ 11 < 1 / 10 ∧
      (1 - 39 / 200 : ℝ) ^ 11 + 39 / 200 * (1 - 39 / 200) ^ 19 < 952 / 10000 := by
  classical
  have hev : evCount firstOnly 20 = 1 := by decide
  have hnum : (1 - 39 / 200 : ℝ) ^ 11 + 39 / 200 * (1 - 39 / 200) ^ 19 < 952 / 10000 := by norm_num
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, hnum⟩
  · intro n r r' hr
    have key : ∀ (a : ℕ) (q : ℕ → Bool), a ≤ n → ((∀ i < a, r i = q i) ↔ (∀ i < a, r' i = q i)) :=
      fun a q ha => ⟨fun h i hi => by rw [← hr i (by omega)]; exact h i hi,
        fun h i hi => by rw [hr i (by omega)]; exact h i hi⟩
    simp only [twoTrigger, firstOnly_iff]
    by_cases h11 : 11 ≤ n
    · have k1 := key 11 (fun _ => false) h11
      by_cases h20 : 20 ≤ n
      · have k2 := key 20 firstOnly h20
        simp only [h11, h20, true_and] at k1 k2 ⊢
        simp only [k1, k2]
      · simp only [h20, false_and, or_false, h11, true_and] at k1 ⊢
        simp only [k1]
    · have h20 : ¬ 20 ≤ n := by omega
      simp only [h11, h20, false_and, or_false]
  · refine twoCyl_valid twoTrigger (39 / 200) (1 / 10) 11 20 firstOnly (by norm_num) (fun n r => ?_)
      (fun n r h => ?_) (fun y hy0 hy1 => ?_)
    · simp only [twoTrigger]; split_ifs <;> norm_num
    · simp only [twoTrigger] at h
      by_cases hc : (11 ≤ n ∧ ∀ i < 11, r i = false) ∨ (20 ≤ n ∧ r 0 = true ∧ ∀ i, 0 < i → i < 20 → r i = false)
      · rcases hc with hc | ⟨h20, hc⟩
        · exact Or.inl hc
        · exact Or.inr ⟨h20, (firstOnly_iff r).1 hc⟩
      · rw [if_neg hc] at h; exact absurd h (lt_irrefl _)
    · rw [hev]
      have h1 : (1 - y) ^ 11 ≤ (1 - 39 / 200 : ℝ) ^ 11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
      have h2 := binom_antitoneOn 1 20 (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num; linarith, hy1.le⟩
        hy0.le
      simp only [Nat.reduceSub, pow_one] at h2
      linarith
  · norm_num [twoTrigger]

set_option maxRecDepth 200000 in
/-- **The slack at the worked values** (`examples/recovery_slack.py`, part B): at `x = δ = 1/1000`, `N₁ = 6,905`,
and recovery after an event at the first draw fits within the slack exactly from `m = 7,263`. -/
theorem worked_recovery_slack :
    (999 / 1000 : ℝ) ^ 6905 + 1 / 1000 * (999 / 1000) ^ 7262 ≤ 1 / 1000 ∧
      1 / 1000 < (999 / 1000 : ℝ) ^ 6905 + 1 / 1000 * (999 / 1000) ^ 7261 := by
  have e : (999 / 1000 : ℝ) = 1 - 1 / 1000 := by norm_num
  have h1 := rec_le_of_nat 6905 7262 (by decide +kernel)
  have h2 := rec_gt_of_nat 6905 7261 (by decide +kernel)
  rw [e]
  generalize (1 - (1 : ℝ) / 1000) = y at h1 h2 ⊢
  constructor <;> linarith

/-- (helper) The worked recovery inequality from integers, strict: with `y = 999/1000`,
`y^N < 1/1000 − (1/1000) y^m'` when `999^N·1000^(m'+1) + 999^m'·1000^N < 1000^(N+m')`. -/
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
/-- **The worked recovery is strictly within the slack** (`examples/recovery_slack.py`, part B): at
`x = δ = 1/1000`, `(999/1000)^6905 + (1/1000)(999/1000)^7262 < 1/1000`, so by `recovery_converse` some sequence valid
for every `n` at once lies below `1/1000` after `6,905` clean draws and after an event at the first draw followed by
`7,262` clean draws: recovery by draw `7,263` costs no clean draw. -/
theorem worked_recovery_within_slack :
    (999 / 1000 : ℝ) ^ 6905 + 1 / 1000 * (999 / 1000) ^ 7262 < 1 / 1000 ∧
    ∃ U : ℕ → (ℕ → Bool) → ℝ, Adapted U ∧ AnytimeValid (1 / 1000) U ∧ U 6905 (fun _ => false) < 1 / 1000 ∧
      ∀ r : ℕ → Bool, (∀ i < 7263, r i = decide (i = 0)) → U 7263 r < 1 / 1000 := by
  have e : (999 / 1000 : ℝ) = 1 - 1 / 1000 := by norm_num
  have h1 := rec_lt_of_nat 6905 7262 (by decide +kernel)
  have hs : (999 / 1000 : ℝ) ^ 6905 + 1 / 1000 * (999 / 1000) ^ 7262 < 1 / 1000 := by
    rw [e]; generalize (1 - (1 : ℝ) / 1000) = y at h1 ⊢; linarith
  have hev : evCount (fun i => decide (i = 0)) 7263 = 1 := by
    unfold evCount
    rw [show (Finset.range 7263).filter (fun i => decide (i = 0) = true) = {0} by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.mem_singleton]; omega]
    rfl
  refine ⟨hs, recovery_converse (1 / 1000) (1 / 1000) (by norm_num) (by norm_num) 6905 7263 _
    ⟨0, by norm_num, by norm_num, rfl⟩ (by rw [hev]; norm_num) ?_⟩
  rw [hev, show 7263 - 1 = 7262 from rfl, show (1 : ℝ) - 1 / 1000 = 999 / 1000 by norm_num]
  simpa using hs

end Recovery

/-! ## B. Proposition 11.10(1) and (4): an unbounded slope, doses in quanta, a compact domain -/

section Pooled

open Veil.Review5

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- **No finite potency for `√z`.** `P(z) = √z` on `[0, 1]` has `P(0) = 0`, and for every `γ ≥ 1` the dose
`z = 1/(4γ²)` has `P(z) = 2γz > γz`; the ratios `P(z)/z` are not bounded above. -/
theorem sqrt_no_potency :
    (∀ γ : ℝ, 1 ≤ γ → Real.sqrt (1 / (4 * γ ^ 2)) = 2 * γ * (1 / (4 * γ ^ 2))) ∧
      ¬ BddAbove ((fun z => Real.sqrt z / z) '' Set.Ioc (0 : ℝ) 1) := by
  have key : ∀ γ : ℝ, 1 ≤ γ → Real.sqrt (1 / (4 * γ ^ 2)) = 2 * γ * (1 / (4 * γ ^ 2)) := by
    intro γ hγ
    have hγ0 : 0 < γ := by linarith
    have e : (1 : ℝ) / (4 * γ ^ 2) = (1 / (2 * γ)) ^ 2 := by field_simp; ring
    rw [e, Real.sqrt_sq (by positivity)]
    field_simp
  refine ⟨key, ?_⟩
  rintro ⟨B, hB⟩
  set γ := max 1 B + 1 with hγ
  have hγ1 : 1 ≤ γ := by have := le_max_left 1 B; linarith
  have hγ0 : 0 < γ := by linarith
  have hz0 : (0 : ℝ) < 1 / (4 * γ ^ 2) := by positivity
  have hz1 : 1 / (4 * γ ^ 2) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]; nlinarith
  have hmem := hB ⟨1 / (4 * γ ^ 2), ⟨hz0, hz1⟩, rfl⟩
  dsimp only at hmem
  rw [key γ hγ1, mul_div_assoc, div_self hz0.ne', mul_one] at hmem
  have := le_max_right 1 B
  linarith

/-- **Part 1 with doses in quanta.** If the escaped part takes values in `𝒵 ⊆ {0} ∪ [z_min, Z̄]`, `z_min > 0`, and
`0 ≤ P ≤ 1`, `P 0 = 0`, then the chance of harm is at most `γ_𝒵·ῑ·Z` with `γ_𝒵 = sSup {P z / z | z ∈ 𝒵, 0 < z}`,
and `γ_𝒵 ≤ 1/z_min`. No bound on `P` between the quanta is assumed. -/
theorem pooled_potency_quantized (P : ℝ → ℝ) (Zset : Set ℝ) (zmin : ℝ) (hzmin : 0 < zmin)
    (hZ : ∀ z ∈ Zset, z = 0 ∨ zmin ≤ z) (hP0 : P 0 = 0) (hP : ∀ z ∈ Zset, 0 ≤ P z ∧ P z ≤ 1)
    (ib Z : ℝ) (μ Z' : Ω → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω) (hin : ∀ ω, Z' ω ∈ Zset)
    (hE : ∑ ω, μ ω * Z' ω ≤ ib * Z) (hib : 0 ≤ ib) :
    sSup ((fun z => P z / z) '' {z ∈ Zset | 0 < z}) ≤ 1 / zmin ∧
      ∑ ω, μ ω * P (Z' ω) ≤ sSup ((fun z => P z / z) '' {z ∈ Zset | 0 < z}) * ib * Z := by
  set S := (fun z => P z / z) '' {z ∈ Zset | 0 < z} with hS
  have hub : ∀ s ∈ S, s ≤ 1 / zmin := by
    rintro _ ⟨z, ⟨hz, hzp⟩, rfl⟩
    have hzm : zmin ≤ z := (hZ z hz).resolve_left hzp.ne'
    calc P z / z ≤ 1 / z := div_le_div_of_nonneg_right (hP z hz).2 hzp.le
      _ ≤ 1 / zmin := one_div_le_one_div_of_le hzmin hzm
  have hbdd : BddAbove S := ⟨1 / zmin, hub⟩
  have hγ0 : 0 ≤ sSup S := by
    by_cases hne : S.Nonempty
    · obtain ⟨s, hs⟩ := hne
      obtain ⟨z, ⟨hz, hzp⟩, rfl⟩ := hs
      exact (div_nonneg (hP z hz).1 hzp.le).trans (le_csSup hbdd ⟨z, ⟨hz, hzp⟩, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  refine ⟨?_, ?_⟩
  · by_cases hne : S.Nonempty
    · exact csSup_le hne hub
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity
  · have hlin : ∀ ω, P (Z' ω) ≤ sSup S * Z' ω := by
      intro ω
      rcases hZ _ (hin ω) with h0 | hpos
      · rw [h0, hP0, mul_zero]
      · have hzp : 0 < Z' ω := lt_of_lt_of_le hzmin hpos
        have := le_csSup hbdd ⟨Z' ω, ⟨hin ω, hzp⟩, rfl⟩
        rwa [div_le_iff₀ hzp] at this
    calc ∑ ω, μ ω * P (Z' ω) ≤ ∑ ω, μ ω * (sSup S * Z' ω) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hlin ω) (hμ0 ω)
      _ = sSup S * ∑ ω, μ ω * Z' ω := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ sSup S * (ib * Z) := mul_le_mul_of_nonneg_left hE hγ0
      _ = sSup S * ib * Z := by ring

/-- **Part 1, the unbounded case.** If the ratios are not bounded above on `(0, Z̄]` and `ῑ > 0`, then for every
finite `γ` some all-or-nothing law of the escaped part breaks the deliberate term (`pooled_potency_sharp`). -/
theorem pooled_potency_unbounded (P : ℝ → ℝ) (Zb ib : ℝ) (hib0 : 0 < ib) (hib1 : ib ≤ 1) (hP0 : P 0 = 0)
    (hunb : ¬ BddAbove ((fun z => P z / z) '' Set.Ioc 0 Zb)) :
    ∀ γ : ℝ, ∃ z₀ ∈ Set.Ioc 0 Zb,
      ∑ b, allOrNothing ib b * P (if b then z₀ else 0) > γ * ∑ b, allOrNothing ib b * (if b then z₀ else 0) := by
  intro γ
  obtain ⟨_, ⟨z₀, hz, rfl⟩, hlt⟩ := not_bddAbove_iff.mp hunb γ
  refine ⟨z₀, hz, ?_⟩
  obtain ⟨-, -, -, h1, h2, h3⟩ := pooled_potency_sharp P γ ib z₀ hP0 hz.1 hlt hib0 hib1
  rw [h1, h2]
  linarith

/-- (helper) A convex `P ≥ 0` on `[0, b]` with `P(0) = 0` is nondecreasing there. -/
theorem convex_mono_Icc (P : ℝ → ℝ) (b : ℝ) (hc : ConvexOn ℝ (Set.Icc 0 b) P) (hP0 : P 0 = 0)
    (hP : ∀ z, 0 ≤ z → z ≤ b → 0 ≤ P z) : MonotoneOn P (Set.Icc 0 b) := by
  intro x hx y hy hxy
  rcases hy.1.lt_or_eq with hy0 | hy0
  · have h := convex_chord P _ hc ⟨le_rfl, hx.1.trans hx.2⟩ x y hy hP0 hx.1 hxy hy0
    nlinarith [hP y hy.1 hy.2, hP x hx.1 hx.2]
  · have : x = 0 := le_antisymm (hy0 ▸ hxy) hx.1
    rw [this, ← hy0]

/-- **Part 4 on a compact domain.** `cap_term_le` with `P` convex on `[0, m·D_max]` only, `θ ≤ D_max`. -/
theorem cap_term_le_Icc (P : ℝ → ℝ) (m : ℕ) (θ Dmax ib : ℝ) (e : ι → ℝ) (A : Finset ι) (μ Z' : Ω → ℝ)
    (hc : ConvexOn ℝ (Set.Icc 0 (m * Dmax)) P) (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ m * Dmax → 0 ≤ P z)
    (hib : 0 ≤ ib) (hθ : 0 ≤ θ) (hθD : θ ≤ Dmax) (hm : m ≤ Fintype.card ι) (he : ∀ p, 0 ≤ e p)
    (hcap : ∀ p, e p ≤ θ) (hA : A.card ≤ m) (hμ0 : ∀ ω, 0 ≤ μ ω) (hZ0 : ∀ ω, 0 ≤ Z' ω)
    (hZ : ∀ ω, Z' ω ≤ ∑ p ∈ A, e p) (hE : ∑ ω, μ ω * Z' ω ≤ ib * ∑ p ∈ A, e p) :
    ∑ ω, μ ω * P (Z' ω) ≤ ib * P (m * θ) := by
  have hZm : ∑ p ∈ A, e p ≤ m * θ :=
    (sum_le_topSum_of_card_le m e A he hA hm).trans (topSum_le_of_cap m e θ hm hcap)
  have hmθ : (m : ℝ) * θ ≤ m * Dmax := mul_le_mul_of_nonneg_left hθD (Nat.cast_nonneg m)
  have hM0 : (0 : ℝ) ≤ m * θ := mul_nonneg (Nat.cast_nonneg m) hθ
  rcases hM0.lt_or_eq with hM | hM
  · have hγ0 : 0 ≤ P (m * θ) / (m * θ) := div_nonneg (hP _ hM.le hmθ) hM.le
    have hlin : ∀ z, 0 ≤ z → z ≤ m * θ → P z ≤ P (m * θ) / (m * θ) * z := by
      intro z hz hzb
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      exact convex_chord P _ hc ⟨le_rfl, hM0.trans hmθ⟩ z _ ⟨hM.le, hmθ⟩ hP0 hz hzb hM
    have h := expect_le_of_linear P _ ib _ (m * θ) μ Z' hγ0 hlin hμ0 hZ0 (fun ω => (hZ ω).trans hZm) hE
    calc ∑ ω, μ ω * P (Z' ω) ≤ P (m * θ) / (m * θ) * ib * ∑ p ∈ A, e p := h
      _ ≤ P (m * θ) / (m * θ) * ib * (m * θ) := mul_le_mul_of_nonneg_left hZm (mul_nonneg hγ0 hib)
      _ = ib * P (m * θ) := by rw [mul_right_comm, div_mul_cancel₀ _ hM.ne']; ring
  · have hz : ∀ ω, Z' ω = 0 := fun ω => le_antisymm ((hZ ω).trans (hZm.trans hM.ge)) (hZ0 ω)
    simp [hz, hP0, ← hM]

/-- **Part 4 on a compact domain, the condition does not fall.** `cap_condition_mono` with `P` convex and `≥ 0` on
`[0, m·D_max]` only: `ῑ·P(mθ) + U·θ` is nondecreasing in `θ ∈ [0, D_max]`. -/
theorem cap_condition_mono_Icc (P : ℝ → ℝ) (m : ℕ) (ib U Dmax : ℝ) (hc : ConvexOn ℝ (Set.Icc 0 (m * Dmax)) P)
    (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ m * Dmax → 0 ≤ P z) (hib : 0 ≤ ib) (hU : 0 ≤ U) :
    MonotoneOn (fun θ => ib * P (m * θ) + U * θ) (Set.Icc 0 Dmax) := by
  intro x hx y hy hxy
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmem : ∀ t ∈ Set.Icc 0 Dmax, (m : ℝ) * t ∈ Set.Icc 0 (m * Dmax) := fun t ht =>
    ⟨mul_nonneg hm0 ht.1, mul_le_mul_of_nonneg_left ht.2 hm0⟩
  have hP' := convex_mono_Icc P _ hc hP0 hP (hmem x hx) (hmem y hy) (mul_le_mul_of_nonneg_left hxy hm0)
  dsimp only
  nlinarith [mul_le_mul_of_nonneg_left hP' hib]

/-- **Part 4 on a compact domain, the largest cap exists.** `cap_largest_exists` with `P` continuous on
`[0, m·D_max]` only. -/
theorem cap_largest_exists_Icc (P : ℝ → ℝ) (m : ℕ) (ib U a Dmax : ℝ) (hcont : ContinuousOn P (Set.Icc 0 (m * Dmax)))
    (hP0 : P 0 = 0) (ha : 0 ≤ a) (hD : 0 ≤ Dmax) :
    ∃ θ, IsGreatest {θ | 0 ≤ θ ∧ θ ≤ Dmax ∧ ib * P (m * θ) + U * θ ≤ a} θ := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hf : ContinuousOn (fun θ : ℝ => ib * P (m * θ) + U * θ) (Set.Icc 0 Dmax) := by
    have h1 : ContinuousOn (fun θ : ℝ => P (m * θ)) (Set.Icc 0 Dmax) :=
      hcont.comp (continuous_const.mul continuous_id).continuousOn
        fun θ hθ => ⟨mul_nonneg hm0 hθ.1, mul_le_mul_of_nonneg_left hθ.2 hm0⟩
    exact (continuousOn_const.mul h1).add (continuousOn_const.mul continuousOn_id)
  have hcl := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := a))
  have heq : {θ | 0 ≤ θ ∧ θ ≤ Dmax ∧ ib * P (m * θ) + U * θ ≤ a} =
      Set.Icc 0 Dmax ∩ (fun θ : ℝ => ib * P (m * θ) + U * θ) ⁻¹' Set.Iic a := by
    ext θ; simp [and_assoc]
  rw [heq]
  apply IsCompact.exists_isGreatest
  · exact isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left
  · exact ⟨0, ⟨le_rfl, hD⟩, by simp [hP0, ha]⟩

/-- **Part 4 on a compact domain, within the allotment.** `cap_within_allotment` with `P` convex and `≥ 0` on
`[0, m·D_max]` only and `θ ≤ D_max`: if `ῑ·P(mθ) + U·θ ≤ a` the common cap `min(D, θ)` is within the allotment, and
when demand does not bind its charge is exactly `ῑ·P(mθ) + U·θ`. -/
theorem cap_within_allotment_Icc (P : ℝ → ℝ) (m : ℕ) (ib θ a Dmax : ℝ) (u D : ι → ℝ)
    (hc : ConvexOn ℝ (Set.Icc 0 (m * Dmax)) P) (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ m * Dmax → 0 ≤ P z)
    (hib : 0 ≤ ib) (hu : ∀ p, 0 ≤ u p) (hD : ∀ p, 0 ≤ D p) (hm : m ≤ Fintype.card ι) (hθ : 0 ≤ θ)
    (hθD : θ ≤ Dmax) :
    (ib * P (m * θ) + (∑ p, u p) * θ ≤ a → convexCharge m ib P u (fun p => min (D p) θ) ≤ a) ∧
    ((∀ p, θ ≤ D p) → convexCharge m ib P u (fun p => min (D p) θ) = ib * P (m * θ) + (∑ p, u p) * θ) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have htop0 : 0 ≤ topSum m (fun p => min (D p) θ) := by
    have := topSum_mono m (fun _ => (0 : ℝ)) (fun p => min (D p) θ) fun p => le_min (hD p) hθ
    rwa [topSum_zero] at this
  refine ⟨fun h => ?_, fun hb => ?_⟩
  · have h1 : topSum m (fun p => min (D p) θ) ≤ m * θ := topSum_le_of_cap m _ θ hm fun p => min_le_right _ _
    have hmθ : (m : ℝ) * θ ≤ m * Dmax := mul_le_mul_of_nonneg_left hθD hm0
    have h2 := convex_mono_Icc P _ hc hP0 hP ⟨htop0, h1.trans hmθ⟩ ⟨mul_nonneg hm0 hθ, hmθ⟩ h1
    have h3 : ∑ p, u p * min (D p) θ ≤ (∑ p, u p) * θ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hu p)
    unfold convexCharge
    nlinarith [mul_le_mul_of_nonneg_left h2 hib]
  · have he : (fun p => min (D p) θ) = fun _ => θ := funext fun p => min_eq_right (hb p)
    unfold convexCharge
    rw [he, topSum_const m θ hm, Finset.sum_mul]

end Pooled

/-! ## C. Proposition S4.3: the attainable set, its vertex test, a zero axis -/

section Resources

open Veil.Review5

variable {ι R Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype Ω]

/-- The doses the adversary's parties can hold: some set `A` of `min(m, n)` parties and `0 ≤ z ≤ Σ_{p∈A} e_p`. -/
def attainable (m : ℕ) (e : ι → R → ℝ) : Set (R → ℝ) :=
  {z | ∃ A : Finset ι, A.card = min m (Fintype.card ι) ∧ ∀ r, 0 ≤ z r ∧ z r ≤ ∑ p ∈ A, e p r}

/-- **The attainable set lies in the box** `B = Π_r [0, Top_m(e_{·,r})]`, for `m ≤ n` and `e ≥ 0`. (For `m > n`,
`Top_m` is `0` by convention and the inclusion fails unless `e = 0`.) -/
theorem attainable_subset_box (m : ℕ) (e : ι → R → ℝ) (he : ∀ p r, 0 ≤ e p r) (hm : m ≤ Fintype.card ι) :
    attainable m e ⊆ {z | ∀ r, 0 ≤ z r ∧ z r ≤ topSum m (fun p => e p r)} := by
  rintro z ⟨A, hA, hz⟩ r
  rw [min_eq_left hm] at hA
  exact ⟨(hz r).1, (hz r).2.trans (sum_le_topSum_of_card_le m _ A (fun p => he p r) hA.le hm)⟩

/-- (helper) A set of at most `min(m, n)` parties lies in one of exactly `min(m, n)`, and its doses are attainable. -/
theorem mem_attainable_of_le (m : ℕ) (e : ι → R → ℝ) (he : ∀ p r, 0 ≤ e p r) (A : Finset ι) (hA : A.card ≤ m)
    (z : R → ℝ) (hz : ∀ r, 0 ≤ z r ∧ z r ≤ ∑ p ∈ A, e p r) : z ∈ attainable m e := by
  have hA' : A.card ≤ min m (Fintype.card ι) := le_min hA (Finset.card_le_univ A)
  obtain ⟨B, hAB, -, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A) hA'
    (by simp)
  exact ⟨B, hB, fun r => ⟨(hz r).1, (hz r).2.trans
    (Finset.sum_le_sum_of_subset_of_nonneg hAB fun p _ _ => he p r)⟩⟩

/-- **S4.3(1) on the attainable set.** `vector_chance_bound` with `hP` asked on `attainable m e` only. -/
theorem vector_chance_bound_attainable (m : ℕ) (ib : ℝ) (γ : R → ℝ) (e : ι → R → ℝ) (A : Finset ι)
    (P : (R → ℝ) → ℝ) (μ : Ω → ℝ) (z' : Ω → R → ℝ) (hib : 0 ≤ ib) (hγ : ∀ r, 0 ≤ γ r) (he : ∀ p r, 0 ≤ e p r)
    (hm : m ≤ Fintype.card ι) (hA : A.card ≤ m) (hμ0 : ∀ ω, 0 ≤ μ ω) (hz0 : ∀ ω r, 0 ≤ z' ω r)
    (hz : ∀ ω r, z' ω r ≤ ∑ p ∈ A, e p r) (hE : ∀ r, ∑ ω, μ ω * z' ω r ≤ ib * ∑ p ∈ A, e p r)
    (hP : ∀ z ∈ attainable m e, P z ≤ ∑ r, γ r * z r) :
    ∑ ω, μ ω * P (z' ω) ≤ ib * topSum m (fun p => ∑ r, γ r * e p r) := by
  have hS : ∀ ω, z' ω ∈ attainable m e := fun ω =>
    mem_attainable_of_le m e he A hA (z' ω) fun r => ⟨hz0 ω r, hz ω r⟩
  have hw : ∀ p, 0 ≤ ∑ r, γ r * e p r := fun p => Finset.sum_nonneg fun r _ => mul_nonneg (hγ r) (he p r)
  calc ∑ ω, μ ω * P (z' ω) ≤ ∑ ω, μ ω * ∑ r, γ r * z' ω r :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hP _ (hS ω)) (hμ0 ω)
    _ = ∑ r, γ r * ∑ ω, μ ω * z' ω r := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ r, γ r * (ib * ∑ p ∈ A, e p r) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hE r) (hγ r)
    _ = ib * ∑ p ∈ A, ∑ r, γ r * e p r := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    _ ≤ ib * topSum m (fun p => ∑ r, γ r * e p r) :=
        mul_le_mul_of_nonneg_left (sum_le_topSum_of_card_le m _ A hw hA hm) hib

/-- **S4.3(2) on the attainable set**: with `P` convex in each resource on each box, the bound holds on the
attainable set exactly when it holds at the vertices of the box of every set of `min(m, n)` parties. -/
theorem vertex_test_attainable [DecidableEq R] (m : ℕ) (e : ι → R → ℝ) (γ : R → ℝ) (P : (R → ℝ) → ℝ)
    (he : ∀ p r, 0 ≤ e p r)
    (hconv : ∀ A : Finset ι, ∀ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ ∑ p ∈ A, e p r) → ∀ a,
      ConvexOn ℝ (Set.Icc 0 (∑ p ∈ A, e p a)) (fun t => P (Function.update z a t))) :
    (∀ z ∈ attainable m e, P z ≤ ∑ r, γ r * z r) ↔
      ∀ A : Finset ι, A.card = min m (Fintype.card ι) →
        ∀ v : R → ℝ, (∀ r, v r = 0 ∨ v r = ∑ p ∈ A, e p r) → P v ≤ ∑ r, γ r * v r := by
  constructor
  · intro h A hA v hv
    refine h v ⟨A, hA, fun r => ?_⟩
    have h0 : 0 ≤ ∑ p ∈ A, e p r := Finset.sum_nonneg fun p _ => he p r
    rcases hv r with h' | h' <;> rw [h'] <;> exact ⟨by linarith, by linarith⟩
  · rintro h z ⟨A, hA, hz⟩
    exact (vertex_test (fun r => ∑ p ∈ A, e p r) γ P (fun r => Finset.sum_nonneg fun p _ => he p r)
      (hconv A)).2 (h A hA) z hz

/-- **The box asks more** (`examples/premise_boundaries.py`, part B): `m = 1`, parties `(1, 0)` and `(0, 1)`,
`P = xy`: `P` vanishes on the attainable set, while on `[0, 1]²` the bound needs `γ_x + γ_y ≥ 1`. -/
theorem attainable_weaker :
    (∀ z ∈ attainable 1 (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ), z 0 * z 1 = 0) ∧
      ∀ gx gy : ℝ, 0 ≤ gx → 0 ≤ gy →
        ((∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ gx * x + gy * y) ↔ 1 ≤ gx + gy) := by
  refine ⟨?_, fun gx gy hgx hgy => ⟨fun h => ?_, fun h x y hx hx1 hy hy1 => ?_⟩⟩
  rotate_left
  · have := h 1 1 zero_le_one le_rfl zero_le_one le_rfl
    linarith
  · nlinarith [mul_nonneg (mul_nonneg hgx hx) (sub_nonneg.2 hy1),
      mul_nonneg (mul_nonneg hgy hy) (sub_nonneg.2 hx1), mul_nonneg (sub_nonneg.2 h) (mul_nonneg hx hy)]
  rintro z ⟨A, hA, hz⟩
  have hA1 : A.card = 1 := by simpa using hA
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
  fin_cases a
  · have h1 := hz 1
    simp at h1
    have : z 1 = 0 := le_antisymm h1.2 h1.1
    rw [this, mul_zero]
  · have h0 := hz 0
    simp at h0
    have : z 0 = 0 := le_antisymm h0.2 h0.1
    rw [this, zero_mul]

end Resources

/-! ## D. Proposition 13.15(5b) from a start with marked seats held -/

section Warm

open Veil.Panels4

variable {α : Type} [Fintype α]

/-- (helper) A chain at level `g`: the appointments `S` were each marked, at each the earlier ones of `S` held seats,
and at each at least `g` marked incumbents still held seats. -/
def chainEventW (mark : α → Bool) (held : List α → Finset ℕ) (inc : List α → ℕ) (g : ℕ) (S : Finset ℕ)
    (h : List α) : Prop :=
  ∀ i ∈ S, (h[i]?).any mark = true ∧ (∀ i' ∈ S, i' < i → i' ∈ held (h.take i)) ∧ g ≤ inc (h.take i)

omit [Fintype α] in
/-- (helper) The incumbents still holding seats do not rise along a history. -/
theorem inc_take_antitone (inc : List α → ℕ) (hinc : ∀ h x, inc (h ++ [x]) ≤ inc h) (H : List α) :
    Antitone fun t => inc (H.take t) := by
  refine antitone_nat_of_succ_le fun t => ?_
  rw [List.take_succ]
  cases hx : H[t]? with
  | none => simp
  | some x => exact hinc _ x

omit [Fintype α] in
/-- (helper) If `j` marked hold seats at once, counting the incumbents, the appointments that brought the others form
a chain at the level of the incumbents still holding then (at most `min(h₀, j)`). -/
theorem ever_chain_warm (mark : α → Bool) (held : List α → Finset ℕ) (inc : List α → ℕ) (h₀ : ℕ)
    (hinc0 : inc [] = h₀) (hinc : ∀ h x, inc (h ++ [x]) ≤ inc h)
    (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k)) (j : ℕ) (H : List α)
    (hE : ∃ t ≤ H.length, j ≤ inc (H.take t) + markedHeld mark held (H.take t)) :
    ∃ g ∈ Finset.range (min h₀ j + 1), ∃ S ∈ (Finset.range H.length).powersetCard (j - g),
      chainEventW mark held inc g S H := by
  obtain ⟨t, ht, hj⟩ := hE
  have hanti := inc_take_antitone inc hinc H
  set c := inc (H.take t) with hc
  have hch : c ≤ h₀ := by
    have := hanti (Nat.zero_le t)
    simpa [hinc0] using this
  set g := min c j with hg
  have hmh : j - g ≤ markedHeld mark held (H.take t) := by omega
  unfold markedHeld at hmh
  obtain ⟨S, hSX, hcard⟩ := Finset.exists_subset_card_eq hmh
  have hlen : (H.take t).length = t := by simp [ht]
  have hmem : ∀ i ∈ S, i ∈ held (H.take t) ∧ i < t ∧ (H[i]?).any mark = true := by
    intro i hi
    have := hSX hi
    rw [Finset.mem_filter] at this
    have hit : i < t := hlen ▸ hheld_lt _ _ this.1
    refine ⟨this.1, hit, ?_⟩
    have h2 := this.2
    rwa [List.getElem?_take, ite_eq_left hit] at h2
  refine ⟨g, Finset.mem_range.mpr (by omega), S, Finset.mem_powersetCard.mpr ⟨fun i hi => ?_, hcard⟩,
    fun i hi => ⟨(hmem i hi).2.2, fun i' hi' hlt => ?_, ?_⟩⟩
  · exact Finset.mem_range.mpr (lt_of_lt_of_le (hmem i hi).2.1 ht)
  · have := hheld_prefix (H.take t) i i' (hmem i' hi').1 hlt (by rw [hlen]; exact (hmem i hi).2.1.le)
    rwa [List.take_take, Nat.min_eq_left (hmem i hi).2.1.le] at this
  · exact (min_le_left c j).trans (hanti (hmem i hi).2.1.le)

/-- (helper) The chain of a set `S` of appointments at level `g`: from a history with `r` of its members already made,
the chance is at most `∏_{r ≤ l < |S|} (A − (g + l))/e_min`. -/
theorem chain_le_warm (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ) (inc : List α → ℕ)
    (e : List α → ℕ) (A emin : ℕ) (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤
      ((A - (inc h + markedHeld mark held h) : ℕ) : ℝ) / e h)
    (g : ℕ) (S : Finset ℕ) :
    ∀ k h, seqChance P (chainEventW mark held inc g S) k h ≤
      ∏ l ∈ Finset.Ico (S.filter (· < h.length)).card S.card, ((A - (g + l) : ℕ) : ℝ) / emin := by
  have hf : ∀ l, (0 : ℝ) ≤ ((A - (g + l) : ℕ) : ℝ) / emin := fun l => by positivity
  intro k
  induction k with
  | zero =>
    intro h
    classical
    simp only [seqChance]
    split_ifs with hE
    · have : S.filter (· < h.length) = S := by
        apply Finset.filter_true_of_mem
        intro i hi
        have := (hE i hi).1
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at this
        simp at this
      rw [this, Finset.Ico_self, Finset.prod_empty]
    · exact Finset.prod_nonneg fun l _ => hf l
  | succ k ih =>
    intro h
    set L := h.length with hL
    set r := (S.filter (· < L)).card with hr
    have hchild : ∀ x, (S.filter (· < (h ++ [x]).length)).card = r + if L ∈ S then 1 else 0 := by
      intro x; simp only [List.length_append, List.length_singleton]; rw [filter_lt_succ_card]
    simp only [seqChance]
    by_cases hLS : L ∈ S
    · by_cases hG : (∀ i' ∈ S, i' < L → i' ∈ held h ∧ (h[i']?).any mark = true) ∧ g ≤ inc h
      · have hrlt : r < S.card := by
          apply Finset.card_lt_card
          exact Finset.filter_ssubset.2 ⟨L, hLS, lt_irrefl L⟩
        have hmr : r ≤ markedHeld mark held h := by
          apply Finset.card_le_card
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact hG.1 i hi.1 hi.2
        have hbound : ∀ x, P.law h.reverse x * seqChance P (chainEventW mark held inc g S) k (h ++ [x]) ≤
            (if mark x then P.law h.reverse x else 0) *
              ∏ l ∈ Finset.Ico (r + 1) S.card, ((A - (g + l) : ℕ) : ℝ) / emin := by
          intro x
          by_cases hx : mark x
          · rw [ite_eq_left hx]
            apply mul_le_mul_of_nonneg_left _ (P.nonneg _ _)
            have := ih (h ++ [x])
            rwa [hchild, ite_eq_left hLS] at this
          · rw [ite_eq_right hx, zero_mul]
            rw [seqChance_dead P _ k (h ++ [x]) (fun g' hc => ?_), mul_zero]
            have := (hc L hLS).1
            rw [List.append_assoc, List.getElem?_append_right (by omega), hL, Nat.sub_self] at this
            simp [hx] at this
        calc ∑ x, P.law h.reverse x * seqChance P (chainEventW mark held inc g S) k (h ++ [x])
            ≤ ∑ x, (if mark x then P.law h.reverse x else 0) *
                ∏ l ∈ Finset.Ico (r + 1) S.card, ((A - (g + l) : ℕ) : ℝ) / emin :=
              Finset.sum_le_sum fun x _ => hbound x
          _ = (∑ x, if mark x then P.law h.reverse x else 0) *
                ∏ l ∈ Finset.Ico (r + 1) S.card, ((A - (g + l) : ℕ) : ℝ) / emin := by rw [Finset.sum_mul]
          _ ≤ ((A - (g + r) : ℕ) : ℝ) / emin * ∏ l ∈ Finset.Ico (r + 1) S.card, ((A - (g + l) : ℕ) : ℝ) / emin := by
              apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun l _ => hf l)
              refine (hp h).trans ?_
              have he0 : (0 : ℝ) < emin := by exact_mod_cast hemin
              have hee : (emin : ℝ) ≤ e h := by exact_mod_cast he h
              have hnum : ((A - (inc h + markedHeld mark held h) : ℕ) : ℝ) ≤ ((A - (g + r) : ℕ) : ℝ) := by
                exact_mod_cast Nat.sub_le_sub_left (by omega) A
              calc ((A - (inc h + markedHeld mark held h) : ℕ) : ℝ) / e h ≤ ((A - (g + r) : ℕ) : ℝ) / e h :=
                    div_le_div_of_nonneg_right hnum (he0.le.trans hee)
                _ ≤ ((A - (g + r) : ℕ) : ℝ) / emin := div_le_div_of_nonneg_left (by positivity) he0 hee
          _ = ∏ l ∈ Finset.Ico r S.card, ((A - (g + l) : ℕ) : ℝ) / emin :=
              (Finset.prod_eq_prod_Ico_succ_bot hrlt _).symm
      · have hdead : ∀ x, seqChance P (chainEventW mark held inc g S) k (h ++ [x]) = 0 := by
          intro x
          apply seqChance_dead
          intro g' hc
          have htk : (h ++ [x] ++ g').take L = h := by rw [List.append_assoc, hL]; exact List.take_left' rfl
          simp only [not_and_or, not_forall] at hG
          rcases hG with hG | hG
          · obtain ⟨i', hi', hlt, hbad⟩ := hG
            have hget : ((h ++ [x] ++ g')[i']?) = h[i']? := by
              rw [List.append_assoc, List.getElem?_append_left (by omega)]
            rcases hbad with hnh | hnm
            · apply hnh
              have := (hc L hLS).2.1 i' hi' hlt
              rwa [htk] at this
            · apply hnm
              have := (hc i' hi').1
              rwa [hget] at this
          · apply hG
            have := (hc L hLS).2.2
            rwa [htk] at this
        simp only [hdead, mul_zero, Finset.sum_const_zero]
        exact Finset.prod_nonneg fun l _ => hf l
    · calc ∑ x, P.law h.reverse x * seqChance P (chainEventW mark held inc g S) k (h ++ [x])
          ≤ ∑ x, P.law h.reverse x * ∏ l ∈ Finset.Ico r S.card, ((A - (g + l) : ℕ) : ℝ) / emin := by
            apply Finset.sum_le_sum
            intro x _
            apply mul_le_mul_of_nonneg_left _ (P.nonneg _ _)
            have := ih (h ++ [x])
            rwa [hchild, ite_eq_right hLS, add_zero] at this
        _ = ∏ l ∈ Finset.Ico r S.card, ((A - (g + l) : ℕ) : ℝ) / emin := by
            rw [← Finset.sum_mul, P.total, one_mul]

/-- **13.15(5b), warm start.** As `sequence_union_bound`, with `h₀` marked standbys holding seats before the first
appointment (counted in `A` and in `markedHeld` until they leave: `heldInit`, a decreasing set of incumbents), the
chance that at some moment `j` or more marked standbys hold seats at once is at most
`Σ_{g ≤ min(h₀, j)} C(n, j − g) ∏_{l=g}^{j−1} (A − l)/e_min`. -/
theorem sequence_union_bound_warm (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ)
    (inc : List α → ℕ) (h₀ : ℕ) (hinc0 : inc [] = h₀) (hinc : ∀ h x, inc (h ++ [x]) ≤ inc h)
    (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k))
    (e : List α → ℕ) (A emin n j : ℕ) (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤
      ((A - (inc h + markedHeld mark held h) : ℕ) : ℝ) / e h) :
    seqChance P (fun g => ∃ t ≤ g.length, j ≤ inc (g.take t) + markedHeld mark held (g.take t)) n [] ≤
      ∑ g ∈ Finset.range (min h₀ j + 1),
        ((n.choose (j - g) : ℝ) * ∏ l ∈ Finset.Ico g j, ((A - l : ℕ) : ℝ) / emin) := by
  set T := (Finset.range (min h₀ j + 1)).sigma fun g => (Finset.range n).powersetCard (j - g) with hT
  refine (seqChance_union P _ T (fun q => chainEventW mark held inc q.1 q.2) n []
    (fun g hg hE => ?_)).trans ?_
  · simp only [List.length_nil, zero_add] at hg
    obtain ⟨g', hg', S, hS, hc⟩ := ever_chain_warm mark held inc h₀ hinc0 hinc hheld_lt hheld_prefix j g hE
    rw [hg] at hS
    exact ⟨⟨g', S⟩, Finset.mem_sigma.mpr ⟨hg', hS⟩, hc⟩
  · rw [hT, Finset.sum_sigma]
    refine Finset.sum_le_sum fun g hg => ?_
    calc ∑ S ∈ (Finset.range n).powersetCard (j - g), seqChance P (chainEventW mark held inc g S) n []
        ≤ ∑ S ∈ (Finset.range n).powersetCard (j - g),
            ∏ l ∈ Finset.range (j - g), ((A - (g + l) : ℕ) : ℝ) / emin := by
          apply Finset.sum_le_sum
          intro S hS
          have := chain_le_warm P mark held inc e A emin hemin he hp g S n []
          rw [(Finset.mem_powersetCard.mp hS).2] at this
          have h0 : (S.filter (· < ([] : List α).length)).card = 0 := by simp
          rwa [h0, ← Finset.range_eq_Ico] at this
      _ = (n.choose (j - g) : ℝ) * ∏ l ∈ Finset.Ico g j, ((A - l : ℕ) : ℝ) / emin := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul,
            Finset.prod_Ico_eq_prod_range]

/-- **13.15(5b), warm start, from an empty start.** With no marked incumbent (`h₀ = 0`) the warm-start bound is the
empty-start bound of `sequence_union_bound`. -/
theorem warm_bound_at_zero (A emin n j : ℕ) :
    ∑ g ∈ Finset.range (min 0 j + 1), ((n.choose (j - g) : ℝ) * ∏ l ∈ Finset.Ico g j, ((A - l : ℕ) : ℝ) / emin) =
      (n.choose j : ℝ) * ∏ l ∈ Finset.range j, ((A - l : ℕ) : ℝ) / emin := by
  rw [Nat.zero_min, zero_add, Finset.sum_range_one, Nat.sub_zero, Finset.range_eq_Ico]

end Warm

/-! ## E. Proposition 11.4(d) and (f): the checks end, zero thresholds included -/

section Checks

open Matrix Veil.Stock2 Veil.Stock3

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (helper) A sequence that obeys a linear recurrence of order `n` and is `0` at `n` consecutive terms from `J` is
`0` from `J` on. -/
theorem rec_zero_run (s : ℕ → ℝ) (n : ℕ) (c : ℕ → ℝ)
    (hrec : ∀ t, s (t + n) = -∑ l ∈ Finset.range n, c l * s (t + l)) (J : ℕ)
    (hz : ∀ l < n, s (J + l) = 0) : ∀ j, J ≤ j → s j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hJ
    by_cases hj : j < J + n
    · have := hz (j - J) (by omega)
      rwa [Nat.add_sub_cancel' hJ] at this
    · have e : j = (j - n) + n := by omega
      rw [e, hrec (j - n), neg_eq_zero]
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      rw [ih (j - n + l) (by omega) (by omega), mul_zero]

omit [DecidableEq ι] in
/-- (helper) **Cayley-Hamilton as a recurrence.** `A^(t+n) = −Σ_{l<n} c_l A^(t+l)`, `c` the coefficients of the
characteristic polynomial of the `n × n` matrix `A`. -/
theorem pow_charpoly_rec [DecidableEq ι] (A : Matrix ι ι ℝ) (t : ℕ) :
    A ^ (t + Fintype.card ι) = -∑ l ∈ Finset.range (Fintype.card ι), A.charpoly.coeff l • A ^ (t + l) := by
  have h0 := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Finset.sum_range_succ] at h0
  have hc : A.charpoly.coeff (Fintype.card ι) = 1 := by
    have := (Matrix.charpoly_monic A).coeff_natDegree
    rwa [Matrix.charpoly_natDegree_eq_dim] at this
  rw [hc, one_smul] at h0
  have h1 : A ^ t * (∑ l ∈ Finset.range (Fintype.card ι), A.charpoly.coeff l • A ^ l + A ^ Fintype.card ι) = 0 := by
    rw [h0, mul_zero]
  rw [mul_add, Finset.mul_sum] at h1
  simp only [Matrix.mul_smul, ← pow_add] at h1
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h1)

/-- **The support lemma.** For an `n × n` matrix `Abar` and a vector `v`, if `(Abar^j v) i = 0` for `n` consecutive
`j` from `J`, then for every `j ≥ J`. (Cayley-Hamilton: `j ↦ (Abar^j v) i` obeys a linear recurrence of order `n`;
nonnegativity is not needed.) -/
theorem zero_run_stays_zero (Abar : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) (J : ℕ)
    (hz : ∀ l < Fintype.card ι, (Abar ^ (J + l) *ᵥ v) i = 0) :
    ∀ j, J ≤ j → (Abar ^ j *ᵥ v) i = 0 := by
  refine rec_zero_run (fun j => (Abar ^ j *ᵥ v) i) (Fintype.card ι) (fun l => Abar.charpoly.coeff l)
    (fun t => ?_) J hz
  show (Abar ^ (t + Fintype.card ι) *ᵥ v) i = _
  rw [pow_charpoly_rec, Matrix.neg_mulVec, Matrix.sum_mulVec, Pi.neg_apply, Finset.sum_apply]
  simp [Matrix.smul_mulVec]

/-- (helper) An entry of a power is a coordinate of the power applied to a unit vector. -/
theorem pow_entry_eq (Abar : Matrix ι ι ℝ) (j : ℕ) (i m : ι) :
    (Abar ^ j) i m = (Abar ^ j *ᵥ Pi.single m 1) i := by
  rw [Matrix.mulVec_single_one]; rfl

omit [DecidableEq ι] in
/-- (helper) An orbit coordinate is nonnegative for `Abar, v ≥ 0`. -/
theorem orbit_nonneg [DecidableEq ι] (Abar : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ Abar i j) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (k : ℕ) (i : ι) : 0 ≤ (Abar ^ k *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg_entry Abar hA k i m) (hv m)

/-- (helper) With `N (1 − Abar) = 1` and `N, Abar, v ≥ 0`, every orbit coordinate tends to `0` (its sum is at most
`(N v) i`). -/
theorem orbit_tendsto_zero (N Abar : Matrix ι ι ℝ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j)
    (hinv : N * (1 - Abar) = 1) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (i : ι) :
    Tendsto (fun k => (Abar ^ k *ᵥ v) i) atTop (𝓝 0) := by
  have hNA : (1 - Abar) * N = 1 := mul_eq_one_comm.mp hinv
  have hpart : ∀ t, ∑ k ∈ Finset.range t, Abar ^ k = N - Abar ^ t * N := by
    intro t
    have h := geom_sum_mul_neg Abar t
    calc ∑ k ∈ Finset.range t, Abar ^ k = (∑ k ∈ Finset.range t, Abar ^ k) * ((1 - Abar) * N) := by
          rw [hNA, Matrix.mul_one]
      _ = (1 - Abar ^ t) * N := by rw [← Matrix.mul_assoc, h]
      _ = N - Abar ^ t * N := by rw [Matrix.sub_mul, Matrix.one_mul]
  have hNv : ∀ m, 0 ≤ (N *ᵥ v) m := fun m => by
    simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_nonneg fun l _ => mul_nonneg (hN m l) (hv l)
  have hle : ∀ t, ∑ k ∈ Finset.range t, (Abar ^ k *ᵥ v) i ≤ (N *ᵥ v) i := by
    intro t
    have e : ∑ k ∈ Finset.range t, (Abar ^ k *ᵥ v) i = (N *ᵥ v) i - (Abar ^ t *ᵥ (N *ᵥ v)) i := by
      rw [← Finset.sum_apply, ← Matrix.sum_mulVec, hpart t, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      rfl
    rw [e]
    linarith [orbit_nonneg Abar hA (N *ᵥ v) hNv t i]
  exact (summable_of_sum_range_le (fun k => orbit_nonneg Abar hA v hv k i) hle).tendsto_atTop_zero

/-- **The check of (d) ends, for a given `K`.** For `Abar, v ≥ 0` and `x* ≥ 0`, if from round `K` on the orbit is
below every positive threshold (as it is from the first `K` at which `w' Abar^K v ≤ w_i x*_i` for every `i` with
`x*_i > 0`, by `Veil.Final.coupled_check_finite`), then the orbit is below `x*` at every `k` exactly when it is at every
`k ≤ max(n − 1, K)`. -/
theorem coupled_check_ends_of (Abar : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ Abar i j) (v xstar : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hx : ∀ i, 0 ≤ xstar i) (K : ℕ)
    (hK : ∀ k, K ≤ k → ∀ i, 0 < xstar i → (Abar ^ k *ᵥ v) i ≤ xstar i) :
    (∀ k i, (Abar ^ k *ᵥ v) i ≤ xstar i) ↔ ∀ k ≤ max (Fintype.card ι - 1) K, ∀ i, (Abar ^ k *ᵥ v) i ≤ xstar i := by
  refine ⟨fun h k _ i => h k i, fun h k i => ?_⟩
  by_cases hkM : k ≤ max (Fintype.card ι - 1) K
  · exact h k hkM i
  · by_cases hxi : 0 < xstar i
    · exact hK k (by omega) i hxi
    · have hx0 : xstar i = 0 := le_antisymm (not_lt.mp hxi) (hx i)
      have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
      have hz : ∀ l < Fintype.card ι, (Abar ^ (0 + l) *ᵥ v) i = 0 := fun l hl => by
        have h1 := h l (by omega) i
        rw [hx0] at h1
        rw [zero_add]
        linarith [orbit_nonneg Abar hA v hv l i]
      rw [hx0, zero_run_stays_zero Abar v i 0 hz k (Nat.zero_le k)]

/-- **The check of (d) ends.** Under the premises of `coupled_check_finite` (`N (1 − Abar) = 1`, `N, Abar ≥ 0`), with
`v ≥ 0` and `x* ≥ 0`, there is `K`, a round from which the orbit is below every positive threshold, such that the
orbit is below `x*` at every `k` exactly when it is at every `k ≤ max(n − 1, K)`: the stocks with a zero threshold need
only the first `n` terms. -/
theorem coupled_check_ends (Abar N : Matrix ι ι ℝ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j)
    (hinv : N * (1 - Abar) = 1) (v xstar : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hx : ∀ i, 0 ≤ xstar i) :
    ∃ K : ℕ, (∀ k, K ≤ k → ∀ i, 0 < xstar i → (Abar ^ k *ᵥ v) i ≤ xstar i) ∧
      ((∀ k i, (Abar ^ k *ᵥ v) i ≤ xstar i) ↔
        ∀ k ≤ max (Fintype.card ι - 1) K, ∀ i, (Abar ^ k *ᵥ v) i ≤ xstar i) := by
  have hev : ∀ᶠ k in atTop, ∀ i, 0 < xstar i → (Abar ^ k *ᵥ v) i ≤ xstar i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hxi : 0 < xstar i
    · exact ((orbit_tendsto_zero N Abar hN hA hinv v hv i).eventually (gt_mem_nhds hxi)).mono
        fun k hk _ => hk.le
    · exact Eventually.of_forall fun k h => absurd h hxi
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  exact ⟨K, fun k hk => hK k hk, coupled_check_ends_of Abar hA v xstar hv hx K fun k hk => hK k hk⟩

/-- (helper) A per-admission charge that is `0` at `n` consecutive ages from `k₀` is `0` at every age from `k₀` on
(`Abar, bbar ≥ 0`). -/
theorem delayCharge_zero_run (Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (hA : ∀ i j, 0 ≤ Abar i j)
    (hb : ∀ i, 0 ≤ bbar i) (Δ : ℕ) (i : ι) (k0 : ℕ)
    (hz : ∀ l < Fintype.card ι, delayCharge Abar bbar Δ (k0 + l) i = 0) :
    ∀ k, k0 ≤ k → delayCharge Abar bbar Δ k i = 0 := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hsup0 : ∀ k m, 0 ≤ (Finset.Icc (k - Δ) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k Δ))
      (fun j => (Abar ^ j) i m) := fun k m =>
    le_trans (pow_nonneg_entry Abar hA k i m)
      (Finset.le_sup' (fun j => (Abar ^ j) i m) (Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩))
  intro k hk
  unfold delayCharge
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hbm : bbar m = 0
  · rw [hbm, zero_mul]
  -- the window's entries vanish along the run
  have hrun : ∀ l < Fintype.card ι, ∀ j ∈ Finset.Icc (k0 + l - Δ) (k0 + l), (Abar ^ j) i m = 0 := by
    intro l hl j hj
    have h1 := hz l hl
    unfold delayCharge at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => mul_nonneg (hb m) (hsup0 (k0 + l) m))).1 h1 m
      (Finset.mem_univ m)
    have h3 := (mul_eq_zero.mp h2).resolve_left hbm
    exact le_antisymm (h3 ▸ Finset.le_sup' (fun j => (Abar ^ j) i m) hj) (pow_nonneg_entry Abar hA j i m)
  have hlate : ∀ j, k0 ≤ j → (Abar ^ j) i m = 0 := by
    intro j hj
    rw [pow_entry_eq]
    refine zero_run_stays_zero Abar (Pi.single m 1) i k0 (fun l hl => ?_) j hj
    rw [← pow_entry_eq]
    exact hrun l hl (k0 + l) (Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩)
  have hwin : ∀ j ∈ Finset.Icc (k - Δ) k, (Abar ^ j) i m = 0 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    by_cases hjk : k0 ≤ j
    · exact hlate j hjk
    · exact hrun 0 hcard j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have : (Finset.Icc (k - Δ) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k Δ)) (fun j => (Abar ^ j) i m) = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun j hj => (hwin j hj).le) (hsup0 k m)
  rw [this, mul_zero]

/-- (helper) **Zero-threshold stocks of (f).** With the record of admissions before step `n₀ ≤ t`, if the gate's
bound on stock `i` is `0` at the `n` rounds `t, …, t + n − 1`, it is `0` at every round from `t` on. -/
theorem delayBound_zero_run (Abar : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (hA : ∀ i j, 0 ≤ Abar i j) (hb : ∀ i, 0 ≤ bbar i) (hX : ∀ i, 0 ≤ X0bar i) (he : ∀ s, 0 ≤ e s)
    (n₀ t : ℕ) (hrec : ∀ s, n₀ ≤ s → e s = 0) (ht : n₀ ≤ t) (i : ι)
    (hz : ∀ l < Fintype.card ι, delayBound Abar bbar X0bar e Δ (t + l) i ≤ 0) :
    ∀ u, t ≤ u → delayBound Abar bbar X0bar e Δ u i = 0 := by
  have hC0 : ∀ s k, 0 ≤ e s * delayCharge Abar bbar (Δ s) k i := fun s k =>
    mul_nonneg (he s) (delayCharge_nonneg Abar bbar hA hb _ _ i)
  -- the two parts vanish along the run
  have hparts : ∀ l < Fintype.card ι, ((Abar ^ (t + l)) *ᵥ X0bar) i = 0 ∧
      ∀ s < t + l, e s * delayCharge Abar bbar (Δ s) (t + l - 1 - s) i = 0 := by
    intro l hl
    have h1 := hz l hl
    have h2 := delayBound_nonneg Abar bbar X0bar e Δ hA hb hX he (t + l) i
    have h3 : delayBound Abar bbar X0bar e Δ (t + l) i = 0 := le_antisymm h1 h2
    unfold delayBound at h3
    have ha := orbit_nonneg Abar hA X0bar hX (t + l) i
    have hs : 0 ≤ ∑ s ∈ Finset.range (t + l), e s * delayCharge Abar bbar (Δ s) (t + l - 1 - s) i :=
      Finset.sum_nonneg fun s _ => hC0 s _
    have hboth := (add_eq_zero_iff_of_nonneg ha hs).1 h3
    refine ⟨hboth.1, fun s hs' => ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hC0 s _).1 hboth.2 s (Finset.mem_range.mpr hs')
  intro u hu
  unfold delayBound
  have ha : ((Abar ^ u) *ᵥ X0bar) i = 0 :=
    zero_run_stays_zero Abar X0bar i t (fun l hl => (hparts l hl).1) u hu
  rw [ha, zero_add]
  refine Finset.sum_eq_zero fun s hs => ?_
  by_cases hsn : n₀ ≤ s
  · rw [hrec s hsn, zero_mul]
  · by_cases hes : e s = 0
    · rw [hes, zero_mul]
    · have hst : s < t := by omega
      have hrun : ∀ l < Fintype.card ι, delayCharge Abar bbar (Δ s) ((t - 1 - s) + l) i = 0 := by
        intro l hl
        have := (hparts l hl).2 s (by omega)
        have e1 : t + l - 1 - s = (t - 1 - s) + l := by omega
        rw [e1] at this
        exact (mul_eq_zero.mp this).resolve_left hes
      rw [delayCharge_zero_run Abar bbar hA hb (Δ s) i (t - 1 - s) hrun (u - 1 - s) (by omega), mul_zero]

/-- **The check of (f) ends, zero thresholds included.** With the record of admissions before step `n₀ ≤ t`, the
gate's condition `P_u ≤ x*` for every `u ≥ t` holds exactly when it holds for `u` from `t` to
`max (t + card ι − 1) u₀`, `u₀ ≥ n₀` a round given by `delay_check_ends` at a level `y* > 0` with `y* ≤ w_i x*_i`
for every positive threshold (as `y* = min {w_i x*_i | x*_i > 0}` is): the zero-threshold stocks need the rounds
`t, …, t + n − 1` only. -/
theorem delay_check_ends_zero (N Abar : Matrix ι ι ℝ) (bbar X0bar xstar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (ρ ystar : ℝ) (n₀ t : ℕ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1)
    (hρ0 : 0 < ρ) (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (hX : ∀ i, 0 ≤ X0bar i)
    (he : ∀ s, 0 ≤ e s) (hrec : ∀ s, n₀ ≤ s → e s = 0) (ht : n₀ ≤ t) (hx : ∀ i, 0 ≤ xstar i)
    (hy : 0 < ystar) (hys : ∀ i, 0 < xstar i → ystar ≤ coupledW N i * xstar i) :
    ∃ u₀, n₀ ≤ u₀ ∧ delayTail N bbar X0bar e Δ ρ u₀ ≤ ystar ∧
      ((∀ u, t ≤ u → ∀ i, delayBound Abar bbar X0bar e Δ u i ≤ xstar i) ↔
        ∀ u, t ≤ u → u ≤ max (t + Fintype.card ι - 1) u₀ → ∀ i, delayBound Abar bbar X0bar e Δ u i ≤ xstar i) := by
  have hw := coupled_weights N Abar hN hA hinv ρ hρw
  have hw0 : ∀ j, 0 < coupledW N j := fun j => lt_of_lt_of_le zero_lt_one (hw.1 j)
  obtain ⟨u₀, hn, htail⟩ : ∃ u₀, n₀ ≤ u₀ ∧ delayTail N bbar X0bar e Δ ρ u₀ ≤ ystar := by
    by_cases hne : Nonempty ι
    · obtain ⟨i0⟩ := hne
      have hρ1 : ρ ≤ 1 := by nlinarith [hw.1 i0, hρw i0]
      exact delay_check_ends N bbar X0bar e Δ ρ ystar n₀ hρ0 hρ1 hrec hy
    · haveI : IsEmpty ι := not_nonempty_iff.mp hne
      refine ⟨n₀, le_rfl, ?_⟩
      simp [delayTail, Finset.univ_eq_empty, hy.le]
  set x' : ι → ℝ := fun j => if 0 < xstar j then xstar j else ystar / coupledW N j with hx'
  have hys' : ∀ j, ystar ≤ coupledW N j * x' j := by
    intro j
    by_cases hj : 0 < xstar j
    · simp only [hx', if_pos hj]; exact hys j hj
    · simp only [hx', if_neg hj]; rw [mul_div_cancel₀ _ (hw0 j).ne']
  have hpos : ∀ u, u₀ ≤ u → ∀ i, 0 < xstar i → delayBound Abar bbar X0bar e Δ u i ≤ xstar i := by
    intro u hu i hi
    have := delay_check_finite N Abar bbar X0bar x' e Δ ρ ystar n₀ u₀ hN hA hinv hρ0.le hρw hb hX he hrec hn
      htail hys' u hu i
    simpa only [hx', if_pos hi] using this
  refine ⟨u₀, hn, htail, fun h u hu _ i => h u hu i, fun h u hu i => ?_⟩
  by_cases huM : u ≤ max (t + Fintype.card ι - 1) u₀
  · exact h u hu huM i
  · by_cases hxi : 0 < xstar i
    · exact hpos u (by omega) i hxi
    · have hx0 : xstar i = 0 := le_antisymm (not_lt.mp hxi) (hx i)
      have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
      have hz : ∀ l < Fintype.card ι, delayBound Abar bbar X0bar e Δ (t + l) i ≤ 0 := fun l hl => by
        have := h (t + l) (by omega) (by omega) i
        rwa [hx0] at this
      rw [hx0, delayBound_zero_run Abar bbar X0bar e Δ hA hb hX he n₀ t hrec ht i hz u hu]

end Checks

/-! ## F. Proposition 10.22(b): the baseline and its boundary -/

section Baseline

open Veil.Review5

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **10.22(b), the baseline.** Under `slack_equal_demand`'s premises (`c' = γ(ῑ − λ) > 0`), `H* = H(0)` with
`H(0) = m γ λ d + λ d Σ_p u°_p`, and `H(e) − H* = c'·Top_m(e) + Σ_p (u_p − λu°_p) e_p`. -/
theorem slack_equal_demand_baseline [Nonempty ι] (m : ℕ) (g ib l d : ℝ) (lam u uo D : ι → ℝ)
    (hc : 0 < g * (ib - l)) (hu : ∀ p, l * uo p ≤ u p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hd : 0 ≤ d)
    (hDd : ∀ p, D p = d) (hlam : ∀ p, lam p = l) :
    Guarantee2.leastHazard m g ib lam u uo D = m * g * l * d + l * d * ∑ p, uo p ∧
      ∀ e, riskHazard m g ib lam u uo D e - Guarantee2.leastHazard m g ib lam u uo D =
        hazard m (g * (ib - l)) (fun p => u p - l * uo p) e := by
  have hu' : ∀ p, 0 ≤ u p - l * uo p := fun p => sub_nonneg.mpr (hu p)
  have hD : ∀ p, 0 ≤ D p := fun p => by rw [hDd p]; exact hd
  have hH : ∀ e : ι → ℝ, riskHazard m g ib lam u uo D e =
      riskHazard m g ib lam u uo D (fun _ => 0) + hazard m (g * (ib - l)) (fun p => u p - l * uo p) e :=
    fun e => hazard_equal_demand m g ib l d lam u uo D e hm hc.le hDd hlam
  have hL := affine_least m g ib _ _ lam u uo D _ hc.le hu' hD (fun e _ => hH e)
  have h0 : riskHazard m g ib lam u uo D (fun _ => 0) = m * g * l * d + l * d * ∑ p, uo p := by
    unfold riskHazard
    simp only [hlam, hDd, mul_zero, zero_add, sub_zero]
    rw [topSum_const m _ hm, Finset.mul_sum]
    have : ∑ p, l * uo p * d = ∑ p, l * d * uo p := Finset.sum_congr rfl fun p _ => by ring
    rw [this]; ring
  refine ⟨hL.trans h0, fun e => ?_⟩
  rw [hL, hH e]; ring

end Baseline

/-! ## G. The race over chains: the lives that step 3 debits meet `hlives` -/

section RaceDebits

open Veil.Leftovers

variable {α : Type} [Fintype α]

omit [Fintype α] in
/-- **The lives step 3 debits for one chain along a path** (Section 10, "The guarantee", last paragraph): reading the
outcomes `xs` (oldest first) after the history `h`, each rise of the ratio, `max 0 (r (x :: h) − r h)`, is debited
while the chain can still harm, that is, until the attempt that ends it in a harm or a catch. With `r` the largest
ratio certified so far, `r` does not fall and `max 0 (r (x :: h) − r h)` is the rise. -/
def lifeDebit (harm caught : List α → α → Bool) (r : List α → ℝ) : List α → List α → ℝ
  | [], _ => 0
  | x :: xs, h => if harm h x || caught h x then 0 else max 0 (r (x :: h) - r h) + lifeDebit harm caught r xs (x :: h)

omit [Fintype α] in
/-- (helper) The debits are nonnegative. -/
theorem lifeDebit_nonneg (harm caught : List α → α → Bool) (r : List α → ℝ) :
    ∀ xs h, 0 ≤ lifeDebit harm caught r xs h := by
  intro xs
  induction xs with
  | nil => intro _; exact le_rfl
  | cons x xs ih =>
    intro h
    simp only [lifeDebit]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (le_max_left _ _) (ih (x :: h))

omit [Fintype α] in
/-- **The step-3 debit invariant.** In the process stopped when the certificates fail, the ratio at which a chain ends
is at most its ratio at the start plus the rises debited while it could still harm: whatever the certificates do,
the stopped chain ends no later than the chain itself. -/
theorem chainEnd_stop_le_debit (G : List α → Bool) (harm caught : List α → α → Bool) (r : List α → ℝ) :
    ∀ xs h, chainEnd (stopHarm G harm) (stopCaught G caught) r xs h ≤ r h + lifeDebit harm caught r xs h := by
  intro xs
  induction xs with
  | nil => intro h; simp [chainEnd, lifeDebit]
  | cons x xs ih =>
    intro h
    have hD := lifeDebit_nonneg harm caught r (x :: xs) h
    by_cases hs : stopHarm G harm h x = true ∨ stopCaught G caught h x = true
    · have hce : chainEnd (stopHarm G harm) (stopCaught G caught) r (x :: xs) h = r h := by
        rcases hs with hs | hs <;> simp [chainEnd, hs]
      rw [hce]; linarith
    · push Not at hs
      have hs1 : stopHarm G harm h x = false := by simpa using hs.1
      have hs2 : stopCaught G caught h x = false := by simpa using hs.2
      have hG : G h = true := by
        simp only [stopCaught, Bool.or_eq_false_iff, Bool.not_eq_false'] at hs2; exact hs2.2
      have hc : caught h x = false := by
        simp only [stopCaught, Bool.or_eq_false_iff] at hs2; exact hs2.1
      have hh : harm h x = false := by
        simp only [stopHarm, hG, Bool.and_true] at hs1; exact hs1
      have hce : chainEnd (stopHarm G harm) (stopCaught G caught) r (x :: xs) h =
          chainEnd (stopHarm G harm) (stopCaught G caught) r xs (x :: h) := by
        simp [chainEnd, hs1, hs2]
      have hld : lifeDebit harm caught r (x :: xs) h = max 0 (r (x :: h) - r h) + lifeDebit harm caught r xs (x :: h) := by
        simp [lifeDebit, hh, hc]
      rw [hce, hld]
      have := ih (x :: h)
      have := le_max_right 0 (r (x :: h) - r h)
      linarith

omit [Fintype α] in
/-- **`hlives` holds for the lives that step 3 debits.** On every path, the sum over the chains of the ratios at which
they end in the process stopped when the certificates fail is at most the lives debited: each chain's ratio at the
start plus every rise while it can still harm. -/
theorem hlives_of_debits {ι : Type} (G : List α → Bool) (C : Finset ι) (harmc caught : ι → List α → α → Bool)
    (r : ι → List α → ℝ) (h : List α) :
    ∑ c ∈ C, chainEnd (stopHarm G (harmc c)) (stopCaught G (caught c)) (r c) h.reverse [] ≤
      ∑ c ∈ C, (r c [] + lifeDebit (harmc c) (caught c) (r c) h.reverse []) := by
  exact Finset.sum_le_sum fun c _ => chainEnd_stop_le_debit G (harmc c) (caught c) (r c) h.reverse []

/-- **The race with a ratio that rises, summed over the chains, with step 3's debits (Section 10, "The guarantee",
the last paragraph): `Pr(severe harm by T) ≤ Pr(G fails) + L₀`.** `race_chains_guarantee` with its premise `hlives`
discharged: the lives debited along a path are each chain's ratio at the start plus each rise while the chain can
still harm (`lifeDebit`), and the ledger's premise is that these debits and the allotments of the rounds before `T`
sum to at most `L₀` on every reachable path. -/
theorem race_chains_debited {β ι : Type} [DecidableEq β] (P : Process α) (obs : α → β) (G : List α → Bool)
    (harm harmO : List α → α → Bool) (C : Finset ι) (harmc caught : ι → List α → α → Bool) (r : ι → List α → ℝ)
    (a : List β → ℝ) (L₀ : ℝ) (T : ℕ)
    (hG : G [] = true) (hGmono : ∀ h x, G (x :: h) = true → G h = true)
    (hsplit : ∀ h x, G h = true → harm h x = true →
      harmO h x = true ∨ ∃ c ∈ C, harmc c h x = true ∧ chainLive (caught c) h = true)
    (hr0 : ∀ c h, 0 ≤ r c h)
    (hratio : ∀ c ∈ C, ∀ h, Reach P h → G h = true →
      raceHarmNext P.law (harmc c) h ≤
        r c h * (raceHarmNext P.law (harmc c) h + raceCatchNext P.law (harmc c) (caught c) h))
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harmO G t o ≤ a o * Measured.obsMass P obs t o)
    (hledger : ∀ h, Reach P h → h.length = T → ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs) +
      ∑ c ∈ C, (r c [] + lifeDebit (harmc c) (caught c) (r c) h.reverse []) ≤ L₀) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  exact race_chains_guarantee P obs G harm harmO C harmc caught r a
    (fun h => ∑ c ∈ C, (r c [] + lifeDebit (harmc c) (caught c) (r c) h.reverse [])) L₀ T hG hGmono hsplit hr0
    hratio hcover (fun h _ _ => hlives_of_debits G C harmc caught r h) hledger

end RaceDebits

end

end Veil.Review7
