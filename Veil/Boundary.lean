/-
veil: boundary cases of Propositions 9.2, 10.1 and 10.10 (b), (c), (d). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Boundary_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
A. Proposition 9.2. "`net` rises and then never rises again, so the best count is the first at which one more front
stops raising it" has no such count when `ν β ≥ A`: every deposit then has negative net service, the net service rises
with the count for ever and its supremum, zero, is not attained. A best count exists when `ν β < A`, and a best deposit
exists when deposits come in units of a least deposit.
B. Proposition 10.1. "The largest `θ` with `C(min(D, θ)) ≤ a`" does not exist when every demand fits: every `θ` at or
above the largest demand gives the same allocation. The largest `θ` in `[0, max_p D_p]` exists and has the properties
`Veil.Program.cap_exists` states.
C. Proposition 10.10. (d) The shares in `[0, 1]` at which coverage beats a rival are none, or all, or those below one
threshold, and above its switch a design's least hazard is flat, so ties are possible. Parts (b) and (c) rest on
`Veil.InstallControls.no_split_attained` and `Veil.InstallControls.veto_beats_all_k_iff`; only the worked boundary of
(c) is stated here.
-/
import Mathlib
import Veil.Round
import Veil.Deposit

open scoped BigOperators

namespace Veil.Boundary

/-! ## A. Proposition 9.2: when a best count exists -/

/-- (helper) For `c > 0`, one more front raises `netFree` exactly when `A (j+1)(j+2) < ν β (j+c)(j+c+1)`. -/
theorem netFree_lt_succ_iff (A c β ν : ℝ) (hc : 0 < c) (j : ℕ) :
    Veil.netFree A c β ν j < Veil.netFree A c β ν (j + 1) ↔
      A * ((j + 1) * (j + 2)) < ν * β * ((j + c) * (j + c + 1)) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hD : (0 : ℝ) < (((j : ℝ) + c) * ((j : ℝ) + c + 1)) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  have key : Veil.netFree A c β ν (j + 1) - Veil.netFree A c β ν j = _ := Veil.netFree_diff_aux A c β ν hc j
  rw [← sub_pos, key, lt_div_iff₀ hD, zero_mul, sub_pos]

/-- (helper) `netFree` below zero, as a comparison of cross products. -/
theorem netFree_neg_iff (A c β ν : ℝ) (hc : 0 < c) (j : ℕ) :
    Veil.netFree A c β ν j < 0 ↔ A * ((j : ℝ) + 1) < ν * β * ((j : ℝ) + c) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold Veil.netFree
  rw [sub_neg, ← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by linarith)]

/-- **Proposition 9.2, no best count when deposits cost too much.** Let `c ≥ 1`, `ν β > 0` and `A ≤ ν β`, with
`c > 1` or `A < ν β`. Without the demand bound, the net service `netFree` at every count is negative, and one more
front always raises it: no count is best, and no count is "the first at which one more front stops raising it". -/
theorem netFree_rises_forever (A c β ν : ℝ) (hc : 1 ≤ c) (hνβ : 0 < ν * β) (hA : A ≤ ν * β)
    (hstrict : 1 < c ∨ A < ν * β) (j : ℕ) :
    Veil.netFree A c β ν j < Veil.netFree A c β ν (j + 1) ∧ Veil.netFree A c β ν j < 0 := by
  have hc0 : 0 < c := by linarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · rw [netFree_lt_succ_iff A c β ν hc0 j]
    have hP : (0 : ℝ) < ((j : ℝ) + 1) * ((j : ℝ) + 2) := by positivity
    have hPQ : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ ((j : ℝ) + c) * ((j : ℝ) + c + 1) := by nlinarith
    rcases hstrict with hc1 | hA1
    · have hPQ' : ((j : ℝ) + 1) * ((j : ℝ) + 2) < ((j : ℝ) + c) * ((j : ℝ) + c + 1) := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right hA hP.le
      have h2 := mul_lt_mul_of_pos_left hPQ' hνβ
      linarith
    · have h1 := mul_lt_mul_of_pos_right hA1 hP
      have h2 := mul_le_mul_of_nonneg_left hPQ hνβ.le
      linarith
  · rw [netFree_neg_iff A c β ν hc0 j]
    rcases hstrict with hc1 | hA1
    · have h1 := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ (j : ℝ) + 1)
      have h2 := mul_lt_mul_of_pos_left (by linarith : (j : ℝ) + 1 < (j : ℝ) + c) hνβ
      linarith
    · have h1 := mul_lt_mul_of_pos_right hA1 (by linarith : (0 : ℝ) < (j : ℝ) + 1)
      have h2 := mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) + 1 ≤ (j : ℝ) + c) hνβ.le
      linarith

/-- (helper) `min d y − min d x ≥ min (y − x) 0`. -/
theorem min_sub_min_ge (d x y : ℝ) : min (y - x) 0 ≤ min d y - min d x := by
  rcases le_total y x with hxy | hxy
  · have : min d x ≤ min d y + (x - y) := by
      rcases le_total d y with h | h
      · rw [min_eq_left h]; linarith [min_le_left d x]
      · rw [min_eq_right h]; linarith [min_le_right d x]
    linarith [min_le_left (y - x) 0]
  · have : min d x ≤ min d y := min_le_min_left d hxy
    linarith [min_le_right (y - x) 0]

/-- (helper) `netAt` tends to `0` when `dem > 0`. -/
theorem netAt_tendsto_zero (A dem c β ν : ℝ) (hdem : 0 < dem) :
    Filter.Tendsto (fun j : ℕ => Veil.netAt A dem c β ν j) Filter.atTop (nhds 0) := by
  have t1 : Filter.Tendsto (fun j : ℕ => A / ((j : ℝ) + c)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)
  have t2 : Filter.Tendsto (fun j : ℕ => β / ((j : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have t3 : Filter.Tendsto (fun j : ℕ => min dem (A / ((j : ℝ) + c)) - ν * (β / ((j : ℝ) + 1))) Filter.atTop
      (nhds (min dem 0 - ν * 0)) := (tendsto_const_nhds.min t1).sub (tendsto_const_nhds.mul t2)
  rw [min_eq_right hdem.le, mul_zero, sub_zero] at t3
  exact t3

/-- **Proposition 9.2, the supremum is not attained.** Under the premises of `netFree_rises_forever` and a demand
`dem > 0`, the net service `netAt` with the demand bound is negative at every count, rises strictly with the count, and
comes within every `η > 0` of zero. So its supremum over counts is zero, the net service of not serving, and no count
attains it. The instance: `A = β = ν = dem = 1`, `c = 2`. -/
theorem netAt_sup_not_attained (A dem c β ν : ℝ) (hc : 1 ≤ c) (hdem : 0 < dem) (hνβ : 0 < ν * β)
    (hA : A ≤ ν * β) (hstrict : 1 < c ∨ A < ν * β) :
    (∀ j : ℕ, Veil.netAt A dem c β ν j < Veil.netAt A dem c β ν (j + 1)) ∧
      (∀ j : ℕ, Veil.netAt A dem c β ν j < 0) ∧
      ∀ η : ℝ, 0 < η → ∃ j : ℕ, -η < Veil.netAt A dem c β ν j := by
  have hc0 : 0 < c := by linarith
  refine ⟨fun j => ?_, fun j => ?_, fun η hη => ?_⟩
  · have hstep := (netFree_rises_forever A c β ν hc hνβ hA hstrict j).1
    have hm := min_sub_min_ge dem (A / ((j : ℝ) + c)) (A / (((j + 1 : ℕ) : ℝ) + c))
    have hpos : 0 < ν * (β / ((j : ℝ) + 1)) - ν * (β / (((j + 1 : ℕ) : ℝ) + 1)) := by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [← mul_div_assoc, ← mul_div_assoc, sub_pos, div_lt_div_iff₀ (by push_cast; linarith) (by linarith)]
      push_cast
      nlinarith
    unfold Veil.netFree at hstep
    unfold Veil.netAt
    rcases le_total (A / (((j + 1 : ℕ) : ℝ) + c) - A / ((j : ℝ) + c)) 0 with h0 | h0
    · rw [min_eq_left h0] at hm
      linarith
    · rw [min_eq_right h0] at hm
      linarith
  · have h := (netFree_rises_forever A c β ν hc hνβ hA hstrict j).2
    unfold Veil.netFree at h
    unfold Veil.netAt
    linarith [min_le_right dem (A / ((j : ℝ) + c))]
  · exact ((netAt_tendsto_zero A dem c β ν hdem).eventually (lt_mem_nhds (by linarith : -η < 0))).exists

/-- **Proposition 9.2, the tie.** With `c = 1` and `A = ν β`, the net service without the demand bound is zero at
every count: every count is best. -/
theorem netFree_tie (A β ν : ℝ) (hA : A = ν * β) (j : ℕ) :
    Veil.netFree A 1 β ν j = 0 := by
  subst hA
  unfold Veil.netFree
  ring

/-- **Proposition 9.2, the best count without the demand bound.** Let `c ≥ 1` and `0 ≤ ν β < A`. There is a count
`jstar` such that one more front raises `netFree` at every count below `jstar` and at no count from `jstar` on; `jstar`
is then a best count. -/
theorem netFree_best_count (A c β ν : ℝ) (hc : 1 ≤ c) (hνβ : 0 ≤ ν * β) (hA : ν * β < A) :
    ∃ jstar : ℕ, (∀ j : ℕ, j < jstar → Veil.netFree A c β ν j < Veil.netFree A c β ν (j + 1)) ∧
      (∀ j : ℕ, jstar ≤ j → Veil.netFree A c β ν (j + 1) ≤ Veil.netFree A c β ν j) ∧
      ∀ j : ℕ, Veil.netFree A c β ν j ≤ Veil.netFree A c β ν jstar := by
  have hc0 : 0 < c := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hδ0 : 0 < A - ν * β := by linarith
  have hex : ∃ j : ℕ, Veil.netFree A c β ν (j + 1) ≤ Veil.netFree A c β ν j := by
    obtain ⟨N, hN⟩ := exists_nat_ge (ν * β * (c - 1) * (c + 2) / (A - ν * β))
    refine ⟨N, ?_⟩
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : ν * β * (c - 1) * (c + 2) ≤ (A - ν * β) * N := by
      rw [div_le_iff₀ hδ0] at hN; linarith
    have h2 : ν * β * (c - 1) ≥ 0 := mul_nonneg hνβ (by linarith)
    have h3 : ν * β * (c - 1) * (c + 2) * ((N : ℝ) + 1) ≤ (A - ν * β) * N * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h4 : ν * β * (c - 1) * (2 * (N : ℝ) + c + 2) ≤ ν * β * (c - 1) * ((c + 2) * ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h2
    have h5 : (A - ν * β) * ((N : ℝ) * ((N : ℝ) + 1)) ≤ (A - ν * β) * (((N : ℝ) + 1) * ((N : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ0.le
    have hnot : ¬ (Veil.netFree A c β ν N < Veil.netFree A c β ν (N + 1)) := by
      rw [netFree_lt_succ_iff A c β ν hc0 N, not_lt]
      nlinarith [h3, h4, h5]
    exact not_lt.mp hnot
  classical
  refine ⟨Nat.find hex, ?_, ?_, ?_⟩
  · intro j hj
    exact not_le.mp (Nat.find_min hex hj)
  · intro j hj
    by_contra hup
    rw [not_le] at hup
    have := Veil.netFree_steps_up_before A c β ν hA0 hc (Nat.find hex) j hj hup
    exact absurd (Nat.find_spec hex) (not_le.mpr this)
  · have hdown : ∀ k, Veil.netFree A c β ν (Nat.find hex + k) ≤ Veil.netFree A c β ν (Nat.find hex) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : Veil.netFree A c β ν (Nat.find hex + k + 1) ≤ Veil.netFree A c β ν (Nat.find hex + k) := by
          by_contra hup
          rw [not_le] at hup
          have := Veil.netFree_steps_up_before A c β ν hA0 hc (Nat.find hex) (Nat.find hex + k) (by omega) hup
          exact absurd (Nat.find_spec hex) (not_le.mpr this)
        rw [← add_assoc]
        linarith
    have hup : ∀ k, k ≤ Nat.find hex →
        Veil.netFree A c β ν (Nat.find hex - k) ≤ Veil.netFree A c β ν (Nat.find hex) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 : Veil.netFree A c β ν (Nat.find hex - (k + 1)) <
            Veil.netFree A c β ν (Nat.find hex - (k + 1) + 1) := not_le.mp (Nat.find_min hex (by omega))
        have e : Nat.find hex - (k + 1) + 1 = Nat.find hex - k := by omega
        rw [e] at h2
        linarith
    intro j
    rcases le_total j (Nat.find hex) with hj | hj
    · have := hup (Nat.find hex - j) (by omega)
      rwa [Nat.sub_sub_self hj] at this
    · have := hdown (j - Nat.find hex)
      rwa [Nat.add_sub_cancel' hj] at this

/-- **Proposition 9.2, a best count with the demand bound.** Let `c ≥ 1`, `dem > 0` and `0 ≤ ν β < A`. Among the
counts from any `j₀` on (the affordable counts, when `j₀` is the least affordable count), some count has the largest
net service `netAt`. -/
theorem netAt_best_count (A dem c β ν : ℝ) (hc : 1 ≤ c) (hdem : 0 < dem) (hνβ : 0 ≤ ν * β) (hA : ν * β < A)
    (j₀ : ℕ) :
    ∃ jstar : ℕ, j₀ ≤ jstar ∧ ∀ j : ℕ, j₀ ≤ j → Veil.netAt A dem c β ν j ≤ Veil.netAt A dem c β ν jstar := by
  have hA0 : 0 < A := by linarith
  have hc0 : 0 < c := by linarith
  set g : ℕ → ℝ := fun j => Veil.netAt A dem c β ν j with hg
  have tA : Filter.Tendsto (fun j : ℕ => A / ((j : ℝ) + c)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (tA.eventually (gt_mem_nhds hdem))
  obtain ⟨N2, hN2⟩ := exists_nat_gt (ν * β * c / (A - ν * β))
  set j1 := max j₀ (max N1 N2) with hj1
  have hj1a : j₀ ≤ j1 := le_max_left _ _
  have hj1b : N1 ≤ j1 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hj1c : N2 ≤ j1 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpos1 : 0 < g j1 := by
    have hj : (0 : ℝ) ≤ j1 := Nat.cast_nonneg j1
    have hmin : min dem (A / ((j1 : ℝ) + c)) = A / ((j1 : ℝ) + c) := min_eq_right (hN1 j1 hj1b).le
    have hN2' : (N2 : ℝ) ≤ j1 := Nat.cast_le.mpr hj1c
    have hδ : 0 < A - ν * β := by linarith
    have h1 : ν * β * c < (A - ν * β) * j1 := by
      rw [div_lt_iff₀ hδ] at hN2; nlinarith
    simp only [hg, Veil.netAt, hmin]
    rw [sub_pos, ← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((netAt_tendsto_zero A dem c β ν hdem).eventually
    (gt_mem_nhds hpos1))
  set s := (Finset.range (max N (j1 + 1))).filter (fun j => j₀ ≤ j) with hs
  have hj1s : j1 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j1) (le_max_right _ _)), hj1a⟩
  have hne : s.Nonempty := ⟨j1, hj1s⟩
  obtain ⟨jstar, hjs, hmax⟩ := Finset.exists_max_image s g hne
  refine ⟨jstar, (Finset.mem_filter.mp hjs).2, fun j hj => ?_⟩
  by_cases hjm : j < max N (j1 + 1)
  · exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj⟩)
  · have h1 : g j < g j1 := hN j (le_trans (le_max_left _ _) (not_lt.mp hjm))
    have h2 : g j1 ≤ g jstar := hmax j1 hj1s
    exact (lt_of_lt_of_le h1 h2).le

/-- **Proposition 9.2, a least deposit gives a best deposit.** If deposits are whole multiples `k d₀` (`k ≥ 1`) of a
least deposit `d₀ > 0`, and `ν ≥ 0`, some deposit has the largest net service, whatever the other values: once the
deposit exceeds `β` it allows no front, and a larger deposit then only costs more. -/
theorem net_grid_best (A dem c β ν d₀ : ℝ) (hν : 0 ≤ ν) (hd : 0 < d₀) :
    ∃ kstar : ℕ, 1 ≤ kstar ∧ ∀ k : ℕ, 1 ≤ k →
      min dem (A / (⌊β / (k * d₀)⌋₊ + c)) - ν * (k * d₀) ≤
        min dem (A / (⌊β / (kstar * d₀)⌋₊ + c)) - ν * (kstar * d₀) := by
  set v : ℕ → ℝ := fun k => min dem (A / (⌊β / (k * d₀)⌋₊ + c)) - ν * (k * d₀) with hv
  set K := ⌊β / d₀⌋₊ + 1 with hK
  have hK1 : 1 ≤ K := by omega
  have hfloor : ∀ k : ℕ, K ≤ k → ⌊β / (k * d₀)⌋₊ = 0 := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast le_trans hK1 hk
      linarith
    have hkd : 0 < (k : ℝ) * d₀ := mul_pos hk0 hd
    apply Nat.floor_eq_zero.mpr
    rw [div_lt_one hkd]
    have h1 : β / d₀ < (K : ℝ) := by
      rw [hK]; push_cast; exact Nat.lt_floor_add_one (β / d₀)
    have h2 : (K : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : β / d₀ < k := lt_of_lt_of_le h1 h2
    rw [div_lt_iff₀ hd] at h3
    linarith
  have htail : ∀ k : ℕ, K ≤ k → v k ≤ v K := by
    intro k hk
    simp only [hv, hfloor k hk, hfloor K le_rfl]
    have : (K : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : ν * ((K : ℝ) * d₀) ≤ ν * ((k : ℝ) * d₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hd.le) hν
    linarith
  obtain ⟨kstar, hks, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 K) v ⟨K, Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩⟩
  refine ⟨kstar, (Finset.mem_Icc.mp hks).1, fun k hk => ?_⟩
  show v k ≤ v kstar
  rcases le_total k K with hkK | hkK
  · exact hmax k (Finset.mem_Icc.mpr ⟨hk, hkK⟩)
  · exact le_trans (htail k hkK) (hmax K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩))

/-! ## B. Proposition 10.1: the cap and the floor, on the range of the demands -/

section Cap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (helper) The certified hazard of the allocation `min(D, θ)` is continuous in `θ`. -/
theorem hazard_min_continuous {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c : ℝ) (u D : ι → ℝ) :
    Continuous (fun θ : ℝ => Veil.hazard m c u (fun p => min (D p) θ)) := by
  show Continuous (fun θ : ℝ => c * Veil.topSum m (fun p => min (D p) θ) + ∑ p, u p * min (D p) θ)
  refine Continuous.add (f := fun θ : ℝ => c * Veil.topSum m (fun p => min (D p) θ))
    (g := fun θ : ℝ => ∑ p, u p * min (D p) θ) ?_ ?_
  · refine Continuous.mul (f := fun _ : ℝ => c) (g := fun θ : ℝ => Veil.topSum m (fun p => min (D p) θ))
      continuous_const ?_
    by_cases hne : ((Finset.univ : Finset ι).powersetCard m).Nonempty
    · have e : (fun θ : ℝ => Veil.topSum m (fun p => min (D p) θ)) =
          fun θ => ((Finset.univ : Finset ι).powersetCard m).sup' hne (fun A => ∑ p ∈ A, min (D p) θ) :=
        funext fun θ => Veil.topSum_eq_sup' _ hne
      rw [e]
      exact Continuous.finset_sup'_apply hne fun A _ =>
        continuous_finsetSum _ fun p _ => continuous_const.min continuous_id
    · have hlt : Fintype.card ι < m := by
        by_contra h
        push_neg at h
        exact hne (Finset.powersetCard_nonempty.mpr (by simpa using h))
      have e : (fun θ : ℝ => Veil.topSum m (fun p => min (D p) θ)) = fun _ => 0 :=
        funext fun θ => Veil.topSum_of_lt _ hlt
      rw [e]
      exact continuous_const
  · exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_const.min continuous_id)

/-- **Proposition 10.1, the cap is the largest in the range of the demands.** Let every demand lie in `[0, M]` (in
use `M = max_p D_p`) and `a ≥ 0`. Among the `θ ∈ [0, M]` whose allocation `min(D_p, θ)` has certified hazard within
the allotment `a` there is a largest; it is `M` or uses the whole allotment; and every `θ'` of any size whose
allocation is within the allotment gives every party at most what this cap gives it. The signs of `c` and `u` are not
needed for this. -/
theorem cap_greatest_in_range (m : ℕ) (c a M : ℝ) (u D : ι → ℝ) (hD : ∀ p, 0 ≤ D p) (hDM : ∀ p, D p ≤ M)
    (hM : 0 ≤ M) (ha : 0 ≤ a) :
    ∃ θ : ℝ, IsGreatest {θ : ℝ | 0 ≤ θ ∧ θ ≤ M ∧ Veil.hazard m c u (fun p => min (D p) θ) ≤ a} θ ∧
      (θ = M ∨ Veil.hazard m c u (fun p => min (D p) θ) = a) ∧
      ∀ θ' : ℝ, Veil.hazard m c u (fun p => min (D p) θ') ≤ a → ∀ p, min (D p) θ' ≤ min (D p) θ := by
  set g : ℝ → ℝ := fun θ => Veil.hazard m c u (fun p => min (D p) θ) with hgdef
  have hg : Continuous g := hazard_min_continuous m c u D
  set S := {θ : ℝ | 0 ≤ θ ∧ θ ≤ M ∧ Veil.hazard m c u (fun p => min (D p) θ) ≤ a} with hS
  have c1 : IsClosed {θ : ℝ | 0 ≤ θ} := isClosed_le continuous_const continuous_id
  have c2 : IsClosed {θ : ℝ | θ ≤ M} := isClosed_le continuous_id continuous_const
  have c3 : IsClosed {θ : ℝ | g θ ≤ a} := isClosed_le hg continuous_const
  have hcl : IsClosed S := c1.inter (c2.inter c3)
  have hcpt : IsCompact S := (isCompact_Icc (a := (0 : ℝ)) (b := M)).of_isClosed_subset hcl
    (fun θ hθ => ⟨hθ.1, hθ.2.1⟩)
  have h0 : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, hM, ?_⟩
    have : (fun p => min (D p) (0 : ℝ)) = fun _ => (0 : ℝ) := funext fun p => min_eq_right (hD p)
    rw [this]
    unfold Veil.hazard
    rw [Veil.topSum_zero]
    simp [ha]
  obtain ⟨θ, hθ⟩ := hcpt.exists_isGreatest ⟨0, h0⟩
  refine ⟨θ, hθ, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hθM, hθa⟩ := hcon
    have hlt : θ < M := lt_of_le_of_ne hθ.1.2.1 hθM
    have hlta : g θ < a := lt_of_le_of_ne hθ.1.2.2 hθa
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ((hg.tendsto θ).eventually (gt_mem_nhds hlta))
    set y := min M (θ + ε / 2) with hy
    have hy1 : θ < y := lt_min hlt (by linarith)
    have hy2 : y ≤ θ + ε / 2 := min_le_right _ _
    have hyS : y ∈ S := by
      refine ⟨by linarith [hθ.1.1], min_le_left _ _, ?_⟩
      have : dist y θ < ε := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
      exact (hball this).le
    exact absurd (hθ.2 hyS) (not_le.mpr hy1)
  · intro θ' hθ' p
    rcases lt_or_ge θ' 0 with h1 | h1
    · exact le_trans (min_le_right _ _) (le_trans h1.le (le_min (hD p) hθ.1.1))
    rcases le_or_gt θ' M with h2 | h2
    · exact min_le_min_left _ (hθ.2 ⟨h1, h2, hθ'⟩)
    · have hMS : M ∈ S := by
        refine ⟨hM, le_rfl, ?_⟩
        have e1 : (fun p => min (D p) M) = fun p => min (D p) θ' :=
          funext fun q => by rw [min_eq_left (hDM q), min_eq_left (le_trans (hDM q) h2.le)]
        rw [e1]
        exact hθ'
      have hθeq : θ = M := le_antisymm hθ.1.2.1 (hθ.2 hMS)
      rw [hθeq, min_eq_left (hDM p)]
      exact min_le_left _ _

/-- **Control for Proposition 10.1: without the range there is no largest cap.** If serving every demand in full is
within the allotment, the set of all `θ` whose allocation is within the allotment has no largest member: every `θ` at or
above every demand gives the same allocation. The instance: `D = (1, 1)`, `m = 1`, `c = 1`, `u = 0`, `a = 5`. -/
theorem cap_unrestricted_no_greatest (m : ℕ) (c a : ℝ) (u D : ι → ℝ) (hfit : Veil.hazard m c u D ≤ a) :
    ¬ ∃ θ : ℝ, IsGreatest {θ : ℝ | Veil.hazard m c u (fun p => min (D p) θ) ≤ a} θ := by
  rintro ⟨θ, _, hmax⟩
  set θ' := |θ| + 1 + ∑ q, |D q| with hθ'
  have hDle : ∀ p, D p ≤ θ' := fun p => by
    have := Finset.single_le_sum (fun q _ => abs_nonneg (D q)) (Finset.mem_univ p)
    linarith [le_abs_self (D p), abs_nonneg θ]
  have e : (fun p => min (D p) θ') = D := funext fun p => min_eq_left (hDle p)
  have hmem : θ' ∈ {θ : ℝ | Veil.hazard m c u (fun p => min (D p) θ) ≤ a} := by
    show Veil.hazard m c u (fun p => min (D p) θ') ≤ a
    rw [e]
    exact hfit
  have h1 := hmax hmem
  have h2 : 0 ≤ ∑ q, |D q| := Finset.sum_nonneg fun q _ => abs_nonneg (D q)
  linarith [le_abs_self θ]

/-- **The floor of an allocation, on the range of the demands (Section 10, the veil objective).** Let every demand lie
in `[0, M]` and let the allocation `e` be nonnegative. Among the `φ ∈ [0, M]` with `e_p ≥ min(D_p, φ)` for every party
there is a largest. -/
theorem floor_greatest_in_range (M : ℝ) (D e : ι → ℝ) (hD : ∀ p, 0 ≤ D p) (hDM : ∀ p, D p ≤ M) (hM : 0 ≤ M)
    (he : ∀ p, 0 ≤ e p) :
    ∃ φ : ℝ, IsGreatest {φ : ℝ | 0 ≤ φ ∧ φ ≤ M ∧ ∀ p, min (D p) φ ≤ e p} φ := by
  set S := {φ : ℝ | 0 ≤ φ ∧ φ ≤ M ∧ ∀ p, min (D p) φ ≤ e p} with hS
  have c1 : IsClosed {φ : ℝ | 0 ≤ φ} := isClosed_le continuous_const continuous_id
  have c2 : IsClosed {φ : ℝ | φ ≤ M} := isClosed_le continuous_id continuous_const
  have c3 : IsClosed {φ : ℝ | ∀ p, min (D p) φ ≤ e p} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_le (continuous_const.min continuous_id) continuous_const
  have hcl : IsClosed S := c1.inter (c2.inter c3)
  have hcpt : IsCompact S := (isCompact_Icc (a := (0 : ℝ)) (b := M)).of_isClosed_subset hcl
    (fun φ hφ => ⟨hφ.1, hφ.2.1⟩)
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, hM, fun p => le_trans (min_le_right _ _) (he p)⟩
  exact hcpt.exists_isGreatest ⟨0, h0⟩

/-- **Control: without the range the floor of a full allocation has no largest value.** If `e` serves every demand in
full, every `φ` satisfies `e_p ≥ min(D_p, φ)`, so the set of such `φ` has no largest member. -/
theorem floor_unrestricted_no_greatest (D e : ι → ℝ) (hfull : ∀ p, D p ≤ e p) :
    ¬ ∃ φ : ℝ, IsGreatest {φ : ℝ | ∀ p, min (D p) φ ≤ e p} φ := by
  rintro ⟨φ, _, hmax⟩
  have hmem : φ + 1 ∈ {φ : ℝ | ∀ p, min (D p) φ ≤ e p} :=
    fun p => le_trans (min_le_left _ _) (hfull p)
  linarith [hmax hmem]

end Cap

/-! ## C. Proposition 10.10: the worked boundary of (c), and the three cases of (d) -/

/-- **Proposition 10.10(c), the two worked boundaries.** In Section 10's round (`m γ = 6/1000`, `U = U° = 109/10⁶`,
`s = 1/100`) the share `169/6109` puts the coverage's refuse hazard exactly at the floor of the serve hazard; and in
the instance (`m γ = 1`, `U = U° = 0`, `s = 1/10`, `ρ = 1/2`, `λ_V = 1/10`) the serve hazard of `k` authorizers exceeds
the coverage's refuse hazard by exactly `(9/10) (1/2)^k`. -/
theorem worked_coverage_boundary :
    (169 / 6109 : ℝ) * (6 / 1000 + 109 / 10 ^ 6) = 6 / 1000 * (1 / 100) + 109 / 10 ^ 6 ∧
      ∀ k : ℕ, (1 : ℝ) * (1 / 10 + (1 - 1 / 10) * (1 / 2) ^ k) + 0 - 1 / 10 * (1 + 0) = 9 / 10 * (1 / 2) ^ k := by
  refine ⟨by norm_num, fun k => by ring⟩

/-- **Proposition 10.10(d), the three cases.** Let a design's least hazard `f` rise with its outside share and be
continuous, and let `c` be the rival's. On the shares in `[0, 1]`, either the design is never below the rival, or it is
below the rival at every share, or there is one threshold `t ∈ (0, 1]` with `f t = c` at which the design ties the
rival, and the design is below the rival exactly at the shares below `t`. `Veil.Install.veto_threshold_exact` states the
third case under premises that exclude the first two (its controls `veto_threshold_exact_needs_h0` and `_needs_h1`),
with shares on `[0, ∞)`, so that a threshold above `1` is the second case here. -/
theorem threshold_trichotomy (f : ℝ → ℝ) (hf : Monotone f) (hcont : Continuous f) (c : ℝ) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → c ≤ f x) ∨ (∀ x : ℝ, 0 ≤ x → x ≤ 1 → f x < c) ∨
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ f t = c ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (f x < c ↔ x < t) := by
  by_cases h1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → c ≤ f x
  · exact Or.inl h1
  right
  by_cases h2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → f x < c
  · exact Or.inl h2
  right
  push_neg at h1 h2
  obtain ⟨x1, hx10, hx11, hx1⟩ := h1
  obtain ⟨x2, hx20, hx21, hx2⟩ := h2
  have hf0 : f 0 < c := lt_of_le_of_lt (hf hx10) hx1
  have hf1 : c ≤ f 1 := le_trans hx2 (hf hx21)
  set T := {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ c ≤ f x} with hT
  have hTne : T.Nonempty := ⟨1, zero_le_one, le_rfl, hf1⟩
  have c1 : IsClosed {x : ℝ | 0 ≤ x} := isClosed_le continuous_const continuous_id
  have c2 : IsClosed {x : ℝ | x ≤ 1} := isClosed_le continuous_id continuous_const
  have c3 : IsClosed {x : ℝ | c ≤ f x} := isClosed_le continuous_const hcont
  have hTcl : IsClosed T := c1.inter (c2.inter c3)
  have hTcpt : IsCompact T := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hTcl
    (fun x hx => ⟨hx.1, hx.2.1⟩)
  obtain ⟨t, htT, htmin⟩ := hTcpt.exists_isLeast hTne
  have ht0 : 0 < t := by
    rcases htT.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at htT; linarith [htT.2.2]
  have hft : f t = c := by
    refine le_antisymm ?_ htT.2.2
    by_contra hgt
    push_neg at hgt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ((hcont.tendsto t).eventually (lt_mem_nhds hgt))
    set y := max 0 (t - ε / 2) with hy
    have hyt : y < t := max_lt ht0 (by linarith)
    have hy0 : 0 ≤ y := le_max_left _ _
    have hyd : dist y t < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : t - ε / 2 ≤ y := le_max_right _ _
      linarith
    have hcy : c < f y := hball hyd
    have hyT : y ∈ T := ⟨hy0, by linarith [htT.2.1], hcy.le⟩
    exact absurd (htmin hyT) (not_le.mpr hyt)
  refine ⟨t, ht0, htT.2.1, hft, fun x hx0 hx1 => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · by_contra hge
    push_neg at hge
    exact absurd (hf hge) (not_le.mpr (by rw [hft]; exact hlt))
  · by_contra hge
    push_neg at hge
    exact absurd (htmin ⟨hx0, hx1, hge⟩) (not_le.mpr hlt)

/-- **Proposition 10.10(d), the plateau above the switch.** With unit demands and equal records a design's least
hazard is `min(A, R λ)` with `R > 0` (Proposition 10.9(c)). It is below the design's own serve hazard `A` exactly at
the shares below the switch `A / R`, and equal to `A` at every share from the switch on: against a rival whose least
hazard is `A`, the design ties at all those shares and is better at none of them. -/
theorem least_sym_plateau (A R lam : ℝ) (hR : 0 < R) :
    (min A (R * lam) < A ↔ lam < A / R) ∧ (A / R ≤ lam → min A (R * lam) = A) := by
  constructor
  · rw [min_lt_iff, lt_div_iff₀ hR]
    constructor
    · rintro (h | h)
      · exact absurd h (lt_irrefl A)
      · linarith
    · intro h; right; linarith
  · intro h
    apply min_eq_left
    rw [div_le_iff₀ hR] at h
    linarith

end Veil.Boundary
