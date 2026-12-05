/-
veil: the round's program and the least-hazard rule, completed (Section 10). PROOFS, 5 December 2026.
The definitions and statements are those of statements/RoundII_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a
replay.
The model is `Veil.Round`'s: parties form a finite type `ι` with `n = Fintype.card ι` members, `e p` is party `p`'s
exposure in one round, and the certified hazard is `Veil.hazard m c u e = c·Top_m(e) + Σ_p u p·e p`. Proposition 10.6's
total hazard is `Veil.totalHazard`, its tiers `Veil.tier` and `Veil.partCost` (`Veil.Values`); Proposition 10.7's worst
case is `Veil.riskHazard` (`Veil.Risk`), Proposition 10.9's with two shares `Veil.Install.riskHazard2`.
What this module adds to `Veil.Round`, `Veil.Program`, `Veil.Values`, `Veil.Risk`, `Veil.Rule`, `Veil.Install` and
`Veil.Regime`:
A. Proposition 10.2 below and at the critical weight: below `ϖ*` every optimum serves some party nothing and does the
   most work the allotment allows (all or nothing); every mix of two optima is an optimum; the worked tie.
B. Proposition 10.4(b) and 10.5 item 1: uniqueness of the common level.
C. Proposition 10.6: the separated objective `Φ` is convex and affine between the breakpoints `0` and the `D p`; its
   right slope is the paper's formula; the least breakpoint with a nonnegative right slope exists and minimizes `Φ`, so
   its tiers minimize the total hazard; the cases `h p = u p` (a tie), `h p = u p + Δ` and `h p = h` with equal
   records; the allotment moves with the stated demands.
D. Proposition 10.9(d)'s second sentence; Proposition 10.10(d) with continuity proved, not assumed; the least hazard is
   continuous in its inputs.
E. The confidence level: `x − 1 − ln x ≥ 0`, so the model bound `d·ln(6/δ) + δ` has its unique least point at `δ = d`;
   the bound with the exact zero-pass bound has a least point, in `(0, G/n]`; the bound over every route has a least
   point on every closed range of levels.
F. Unnumbered statements of Section 10 and its numbers.
G. Where the confidence level's least point lies (in `[6.65, 6.74] × 10⁻⁴` for the worked report of 100 rounds,
   `[6.65, 6.74] × 10⁻³` for 1,000), and the numbers of Section 10's worked round, removal, exit windows, falling floors,
   crossing times, commit costs and record exposures, each against the script that prints it.
-/
import Veil.Rule
import Veil.Values
import Veil.Install
import Veil.Boundary
import Veil.Regime

open scoped BigOperators

namespace Veil.RoundII

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## A. The price of the floor below and at the critical weight (Proposition 10.2) -/

/-- (helper) The certified hazard is convex: a mix of two allocations costs at most the mix of their hazards. -/
theorem hazard_mix_le (m : ℕ) (c t : ℝ) (u e₁ e₂ : ι → ℝ) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hazard m c u (fun p => t * e₁ p + (1 - t) * e₂ p) ≤ t * hazard m c u e₁ + (1 - t) * hazard m c u e₂ := by
  unfold hazard
  have h := mul_le_mul_of_nonneg_left (topSum_convex m e₁ e₂ t ht0 ht1) hc
  have hs : ∑ p, u p * (t * e₁ p + (1 - t) * e₂ p) = t * ∑ p, u p * e₁ p + (1 - t) * ∑ p, u p * e₂ p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hs]
  nlinarith [h]

/-- **Below the critical weight every optimum is all or nothing (Proposition 10.2).** Demand does not bind. Let
`c > 0`, every `u p ≥ 0`, `0 < m ≤ n`, `ϖ ∈ [0, 1]`, let `R` bound work per unit of hazard on sets as in
`Veil.layer_cake`, and let `ϖ` lie strictly below the critical weight: `1/(c·m + U) < ((1 − ϖ)/n)·R`. If an allocation
`e ≥ 0` within the allotment `a`, whose least exposure is `φ`, has role-lottery value `ϖ·φ + ((1 − ϖ)/n)·Σ_p e p` at
least the best set's value `((1 − ϖ)/n)·R·a` (the optimum, by `Veil.role_lottery_bound` and
`Veil.role_lottery_set_attains`), then some party gets nothing (`φ = 0`: there is no floor with extra service on top),
the allocation uses the whole allotment, and its total work is `R·a`. -/
theorem lottery_below_all_or_nothing (m : ℕ) (c a R ϖ φ : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hϖ1 : ϖ ≤ 1)
    (hT : ∀ T : Finset ι, T.Nonempty → (T.card : ℝ) ≤ R * hazard m c u (ind T))
    (hcrit : 1 / (c * m + ∑ p, u p) < (1 - ϖ) / Fintype.card ι * R)
    (he0 : ∀ p, 0 ≤ e p) (he : hazard m c u e ≤ a) (hφ : ∀ p, φ ≤ e p) (hφmin : ∃ p, e p = φ)
    (hval : (1 - ϖ) / Fintype.card ι * R * a ≤ ϖ * φ + (1 - ϖ) / Fintype.card ι * ∑ p, e p) :
    φ = 0 ∧ hazard m c u e = a ∧ ∑ p, e p = R * a := by
  have hK := capDen_pos m c u hc hu hm0
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast lt_of_lt_of_le hm0 hm
  obtain ⟨p₀, hp₀⟩ := hφmin
  have hφ0 : 0 ≤ φ := hp₀ ▸ he0 p₀
  have hK1 : 0 < 1 / (c * m + ∑ p, u p) := by positivity
  have hAR : 0 < (1 - ϖ) / Fintype.card ι * R := lt_trans hK1 hcrit
  have hA : 0 ≤ (1 - ϖ) / Fintype.card ι := div_nonneg (by linarith) hn.le
  have hA' : 0 < (1 - ϖ) / Fintype.card ι := by
    rcases hA.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hAR; exact absurd hAR (lt_irrefl 0)
  have hR : 0 < R := by
    by_contra hR
    push Not at hR
    have := mul_nonpos_of_nonneg_of_nonpos hA hR
    linarith
  have hz : ∀ p, 0 ≤ e p - φ := fun p => sub_nonneg.mpr (hφ p)
  have hsplit : hazard m c u e = hazard m c u (fun p => e p - φ) + hazard m c u (fun _ => φ) :=
    hazard_add_of_mono m c u e (fun p => e p - φ) (fun _ => φ)
      (fun p => by show e p = (e p - φ) + φ; ring)
      (fun p q h => by show e q - φ ≤ e p - φ; linarith) (fun p q _ => le_rfl)
  rw [hazard_const m c φ u hm] at hsplit
  have hsum : ∑ p, e p = ∑ p, (e p - φ) + (Fintype.card ι : ℝ) * φ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hlayer : ∑ p, (e p - φ) ≤ R * hazard m c u (fun p => e p - φ) :=
    layer_cake m c R u (fun p => e p - φ) hT hz
  have hAn : (1 - ϖ) / Fintype.card ι * Fintype.card ι = 1 - ϖ := div_mul_cancel₀ _ hn.ne'
  -- the value is `φ + A·Σ z ≤ φ + A·R·(a − K·φ)`
  set A := (1 - ϖ) / Fintype.card ι with hAdef
  set K := c * m + ∑ p, u p with hKdef
  set Z := hazard m c u (fun p => e p - φ) with hZ
  set S := ∑ p, (e p - φ) with hS
  have hval' : A * R * a ≤ φ + A * S := by
    have : ϖ * φ + A * ∑ p, e p = φ + A * S := by
      rw [hsum, mul_add, ← mul_assoc, hAn]; ring
    linarith
  have hZa : Z ≤ a - K * φ := by linarith
  have hAS : A * S ≤ A * (R * Z) := mul_le_mul_of_nonneg_left hlayer hA
  have hARZ : A * (R * Z) ≤ A * R * (a - K * φ) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hZa hAR.le
  have hcritK : 1 < A * R * K := by
    exact (div_lt_iff₀ hK).mp hcrit
  have hφle : φ * (A * R * K - 1) ≤ 0 := by nlinarith
  have hφz : φ = 0 := by
    by_contra hne
    have hpos : 0 < φ := lt_of_le_of_ne hφ0 (Ne.symm hne)
    have := mul_pos hpos (by linarith : 0 < A * R * K - 1)
    linarith
  subst hφz
  have hZa' : Z = a := by
    have h1 : A * R * a ≤ A * R * Z := by nlinarith
    have h2 := le_of_mul_le_mul_left h1 hAR
    linarith
  have hSa : S = R * a := by
    have h1 : A * (R * a) ≤ A * S := by nlinarith
    have h2 := le_of_mul_le_mul_left h1 hA'
    have h3 : S ≤ R * a := by rw [← hZa']; exact hlayer
    linarith
  refine ⟨rfl, ?_, ?_⟩
  · rw [hsplit, mul_zero, add_zero]; exact hZa'
  · rw [hsum, mul_zero, add_zero]; exact hSa

/-- **Every mix of two allocations attains the mix of their values (Proposition 10.2, at the critical weight).** Let
`c ≥ 0`. If `e₁` and `e₂` are within the allotment `a` with floors `φ₁ ≤ e₁` and `φ₂ ≤ e₂`, then for `t ∈ [0, 1]` the mix
`t·e₁ + (1 − t)·e₂` is within the allotment, has the floor `t·φ₁ + (1 − t)·φ₂`, and its role-lottery value at that
floor is the mix of the two values. So where the role lottery's optimum is attained by two allocations (at `ϖ*`, the
common cap and the best-record allocation, `Veil.Program.price_of_floor`), it is attained by every mix of them. -/
theorem lottery_mix (m : ℕ) (c a ϖ t φ₁ φ₂ : ℝ) (u e₁ e₂ : ι → ℝ) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₁ : hazard m c u e₁ ≤ a) (h₂ : hazard m c u e₂ ≤ a) (hφ₁ : ∀ p, φ₁ ≤ e₁ p) (hφ₂ : ∀ p, φ₂ ≤ e₂ p) :
    hazard m c u (fun p => t * e₁ p + (1 - t) * e₂ p) ≤ a ∧
      (∀ p, t * φ₁ + (1 - t) * φ₂ ≤ t * e₁ p + (1 - t) * e₂ p) ∧
      ϖ * (t * φ₁ + (1 - t) * φ₂) + (1 - ϖ) / Fintype.card ι * ∑ p, (t * e₁ p + (1 - t) * e₂ p) =
        t * (ϖ * φ₁ + (1 - ϖ) / Fintype.card ι * ∑ p, e₁ p) +
          (1 - t) * (ϖ * φ₂ + (1 - ϖ) / Fintype.card ι * ∑ p, e₂ p) := by
  refine ⟨?_, fun p => ?_, ?_⟩
  · have := hazard_mix_le m c t u e₁ e₂ hc ht0 ht1
    nlinarith
  · nlinarith [hφ₁ p, hφ₂ p]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

/-- **The worked tie (Proposition 10.2).** Two parties, `m = 1`, `c = 1/100`, records `(0, 3/100)` and `a = 1/100`.
The best set is the first party alone (`R* = 100`: one unit for hazard `1/100`, against two units for `4/100`), so
`ϖ* = 1 − 2/((1/100 + 3/100)·100) = 1/2`. At `ϖ = 1/2` the allocations `(1/4, 1/4)`, `(1, 0)` and `(5/8, 1/8)` each use
the whole allotment and have value `1/4`, and no allocation within the allotment has more. -/
theorem worked_price_tie :
    (1 : ℝ) - 2 / ((1 / 100 * 1 + (0 + 3 / 100)) * 100) = 1 / 2 ∧
      max (1 / (1 / 100 + 0 : ℝ)) (2 / (1 / 100 + (0 + 3 / 100))) = 100 ∧
      hazard 1 (1 / 100) ![0, 3 / 100] ![1 / 4, 1 / 4] = 1 / 100 ∧
      hazard 1 (1 / 100) ![0, 3 / 100] ![1, 0] = 1 / 100 ∧
      hazard 1 (1 / 100) ![0, 3 / 100] ![5 / 8, 1 / 8] = 1 / 100 ∧
      (1 / 2 : ℝ) * (1 / 4) + (1 - 1 / 2) / 2 * (1 / 4 + 1 / 4) = 1 / 4 ∧
      (1 / 2 : ℝ) * 0 + (1 - 1 / 2) / 2 * (1 + 0) = 1 / 4 ∧
      (1 / 2 : ℝ) * (1 / 8) + (1 - 1 / 2) / 2 * (5 / 8 + 1 / 8) = 1 / 4 ∧
      ∀ (e : Fin 2 → ℝ) (φ : ℝ), (∀ p, φ ≤ e p) → hazard 1 (1 / 100) ![0, 3 / 100] e ≤ 1 / 100 →
        (1 / 2 : ℝ) * φ + (1 - 1 / 2) / 2 * ∑ p, e p ≤ 1 / 4 := by
  have hz : ∀ v : Fin 2 → ℝ, hazard 1 (1 / 100) ![0, 3 / 100] v = 1 / 100 * max (v 0) (v 1) + 3 / 100 * v 1 := by
    intro v
    unfold hazard
    rw [Rule.topSum_one_fin2, Fin.sum_univ_two]
    simp
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [hz]; norm_num
  · rw [hz]; norm_num
  · rw [hz]; norm_num
  · intro e φ hφ he
    rw [hz] at he
    rw [Fin.sum_univ_two]
    have h0 := hφ 1
    have h1 := le_max_left (e 0) (e 1)
    nlinarith

/-! ## B. The common level is the only allocation at its floor (Propositions 10.4(b), 10.5 item 1) -/

/-- **Newcomers: the common level is unique (Proposition 10.4(b)).** Let `c > 0`, every `u p ≥ 0`, `u₀ ≥ 0` and
`0 < m ≤ n`, and let `N` newcomers hold room `x j` each, all of which the adversary may hold at once, so that the round's
hazard is `c·(Top_m(e) + Σ_j x j) + Σ_p u p·e p + u₀·Σ_j x j`. If the round is within the allotment `a` and every
position, established or new, is served at least `ℓ = a/(c·m + U + N·(c + u₀))` (the most every position can share,
`Veil.room_level`), then every position is served exactly `ℓ`. So the leximin allocation over every position present is
the one common level. -/
theorem room_level_unique (m N : ℕ) (c u₀ a : ℝ) (u e : ι → ℝ) (x : Fin N → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hu₀ : 0 ≤ u₀) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hround : c * (topSum m e + ∑ j, x j) + ∑ p, u p * e p + u₀ * ∑ j, x j ≤ a)
    (he : ∀ p, a / (c * m + ∑ p, u p + N * (c + u₀)) ≤ e p)
    (hx : ∀ j, a / (c * m + ∑ p, u p + N * (c + u₀)) ≤ x j) :
    (∀ p, e p = a / (c * m + ∑ p, u p + N * (c + u₀))) ∧ ∀ j, x j = a / (c * m + ∑ p, u p + N * (c + u₀)) := by
  set ℓ := a / (c * m + ∑ p, u p + N * (c + u₀)) with hℓ
  have hK := capDen_pos m c u hc hu hm0
  have hcu : 0 < c + u₀ := by linarith
  have hden : 0 < c * m + ∑ p, u p + N * (c + u₀) := by
    have : (0 : ℝ) ≤ N * (c + u₀) := mul_nonneg (Nat.cast_nonneg N) hcu.le
    linarith
  have hKℓ : (c * m + ∑ p, u p + N * (c + u₀)) * ℓ = a := by rw [hℓ]; exact mul_div_cancel₀ a hden.ne'
  have hU : (∑ p, u p) * ℓ ≤ ∑ p, u p * e p := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (he p) (hu p)
  have hX : ∀ j, (N : ℝ) * ℓ + (x j - ℓ) ≤ ∑ i, x i := by
    intro j
    have h1 : x j - ℓ ≤ ∑ i, (x i - ℓ) :=
      Finset.single_le_sum (f := fun i => x i - ℓ) (fun i _ => sub_nonneg.mpr (hx i)) (Finset.mem_univ j)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have hX0 : (N : ℝ) * ℓ ≤ ∑ i, x i := by
    have : ∑ i : Fin N, (ℓ : ℝ) ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => hx i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hTop : ∀ p, (m : ℝ) * ℓ + (e p - ℓ) ≤ topSum m e := by
    intro p
    have h := topSum_raise_max m (fun _ => ℓ) e p hm0 hm (fun _ => le_rfl) he
    rw [topSum_const m ℓ hm] at h
    exact h
  have hTop0 : (m : ℝ) * ℓ ≤ topSum m e := by
    have h := topSum_mono m (fun _ => ℓ) e he
    rw [topSum_const m ℓ hm] at h
    exact h
  refine ⟨fun p => le_antisymm ?_ (he p), fun j => le_antisymm ?_ (hx j)⟩
  · have h1 := hTop p
    have h2 := mul_le_mul_of_nonneg_left hX0 hcu.le
    by_contra hlt
    push Not at hlt
    have h3 : 0 < c * (e p - ℓ) := mul_pos hc (by linarith)
    nlinarith
  · have h1 := hX j
    have h2 := mul_le_mul_of_nonneg_left h1 hcu.le
    by_contra hlt
    push Not at hlt
    have h3 : 0 < (c + u₀) * (x j - ℓ) := mul_pos hcu (by linarith)
    nlinarith

/-- **The round with removal: the common level is unique (Proposition 10.5, item 1).** In the model of
`Veil.Program.removal_round_level` (parties `Fs` charged every round through `c·Top_{min(m, |Fs|)}`, every party its own
hazard `u p > 0`, `N ≥ 0` newcomers at `x` each, at `c + u₀` per unit), let the parties be nonempty. If the round is within
the allotment `a` and every party and every newcomer is served at least the second term
`ℓ = a/(c·min(m, |Fs|) + U + N·(c + u₀))` (so, when `θR ≥ ℓ`, at least the largest common level of
`Veil.Program.removal_round_level`), then every party is served exactly `ℓ`, and so is every newcomer when `N > 0`.
The parties with a trial left are therefore held at `ℓ`, below their own cap `θR`, and the leximin allocation is the
common level. -/
theorem removal_round_unique [Nonempty ι] (m : ℕ) (N c u₀ a x : ℝ) (u e : ι → ℝ) (Fs : Finset ι) (hc : 0 < c)
    (hu : ∀ p, 0 < u p) (hu₀ : 0 ≤ u₀) (hN : 0 ≤ N)
    (hround : c * topSum (min m Fs.card) (fun p => if p ∈ Fs then e p else 0) + ∑ p, u p * e p +
      N * (c + u₀) * x ≤ a)
    (he : ∀ p, a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀)) ≤ e p)
    (hx : a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀)) ≤ x) :
    (∀ p, e p = a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀))) ∧
      (0 < N → x = a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀))) := by
  set k := min m Fs.card with hk
  set ℓ := a / (c * (k : ℝ) + ∑ p, u p + N * (c + u₀)) with hℓ
  have hU : 0 < ∑ p, u p := Finset.sum_pos (fun p _ => hu p) Finset.univ_nonempty
  have hcu : 0 < c + u₀ := by linarith
  have hden : 0 < c * (k : ℝ) + ∑ p, u p + N * (c + u₀) := by
    have h1 : (0 : ℝ) ≤ c * k := mul_nonneg hc.le (Nat.cast_nonneg k)
    have h2 : 0 ≤ N * (c + u₀) := mul_nonneg hN hcu.le
    linarith
  have hKℓ : (c * (k : ℝ) + ∑ p, u p + N * (c + u₀)) * ℓ = a := by rw [hℓ]; exact mul_div_cancel₀ a hden.ne'
  -- the deliberate term is at least `k·ℓ`
  obtain ⟨A, hAs, hAc⟩ := Finset.exists_subset_card_eq (s := Fs) (n := k) (min_le_right m Fs.card)
  have hTop : (k : ℝ) * ℓ ≤ topSum k (fun p => if p ∈ Fs then e p else 0) := by
    have h1 := le_topSum k (fun p => if p ∈ Fs then e p else 0) A hAc
    have h2 : ∑ p ∈ A, (if p ∈ Fs then e p else 0) = ∑ p ∈ A, e p :=
      Finset.sum_congr rfl fun p hp => by simp [hAs hp]
    have h3 : ∑ p ∈ A, (ℓ : ℝ) ≤ ∑ p ∈ A, e p := Finset.sum_le_sum fun p _ => he p
    rw [Finset.sum_const, hAc, nsmul_eq_mul] at h3
    linarith
  have hown : ∀ p, (∑ q, u q) * ℓ + u p * (e p - ℓ) ≤ ∑ q, u q * e q := by
    intro p
    have h1 : u p * (e p - ℓ) ≤ ∑ q, u q * (e q - ℓ) :=
      Finset.single_le_sum (f := fun q => u q * (e q - ℓ))
        (fun q _ => mul_nonneg (hu q).le (sub_nonneg.mpr (he q))) (Finset.mem_univ p)
    have h2 : ∑ q, u q * (e q - ℓ) = ∑ q, u q * e q - (∑ q, u q) * ℓ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    linarith
  have hcT := mul_le_mul_of_nonneg_left hTop hc.le
  have hNx : N * (c + u₀) * ℓ ≤ N * (c + u₀) * x :=
    mul_le_mul_of_nonneg_left hx (mul_nonneg hN hcu.le)
  refine ⟨fun p => le_antisymm ?_ (he p), fun hNp => le_antisymm ?_ hx⟩
  · by_contra hlt
    push Not at hlt
    have h3 : 0 < u p * (e p - ℓ) := mul_pos (hu p) (by linarith)
    have h4 := hown p
    nlinarith
  · by_contra hlt
    push Not at hlt
    have h3 : 0 < N * (c + u₀) * (x - ℓ) := mul_pos (mul_pos hNp hcu) (by linarith)
    have h4 := hown (Classical.arbitrary ι)
    have h5 : 0 ≤ u (Classical.arbitrary ι) * (e (Classical.arbitrary ι) - ℓ) :=
      mul_nonneg (hu _).le (sub_nonneg.mpr (he _))
    nlinarith

/-! ## C. Least total hazard: the separated objective and its least breakpoint (Proposition 10.6) -/

/-- **Proposition 10.6's separated objective.** `Φ(ν) = c·m·ν + Σ_p [c·(x_p − ν)⁺ + (u_p − h_p)·x_p]`, with `x_p` the
tier of party `p` at the level `ν` (`Veil.tier`, `Veil.partCost`). -/
def sepObj (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (ν : ℝ) : ℝ :=
  c * m * ν + ∑ p, partCost c ν (u p) (h p) (tier c ν (u p) (h p) (D p))

/-- **A party's right slope of `Φ` at `ν`.** `0` for a party not served (`h ≤ u`); `−c` for a party served in full
(`u + c < h`) with `D > ν`; `−(h − u)` for a party of the middle tier with `D > ν`; `0` otherwise. -/
def partSlope (c ν u h D : ℝ) : ℝ :=
  if h ≤ u then 0 else if u + c < h then (if ν < D then -c else 0) else (if ν < D then u - h else 0)

/-- **A party's left slope of `Φ` at `ν`.** As `partSlope`, with `D ≥ ν` in place of `D > ν`. -/
def partSlopeL (c ν u h D : ℝ) : ℝ :=
  if h ≤ u then 0 else if u + c < h then (if ν ≤ D then -c else 0) else (if ν ≤ D then u - h else 0)

/-- **The right slope of `Φ` (Proposition 10.6).** `c·m − c·#{p : u_p + c < h_p, D_p > ν} −
Σ_{p : u_p < h_p ≤ u_p + c, D_p > ν} (h_p − u_p)`, written party by party. -/
def slopeR (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (ν : ℝ) : ℝ :=
  c * m + ∑ p, partSlope c ν (u p) (h p) (D p)

/-- **The left slope of `Φ`.** As `slopeR`, with `D_p ≥ ν` in place of `D_p > ν`. -/
def slopeL (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (ν : ℝ) : ℝ :=
  c * m + ∑ p, partSlopeL c ν (u p) (h p) (D p)

/-- **The right slope is the paper's formula (Proposition 10.6).** -/
theorem slopeR_eq (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (ν : ℝ) (hc : 0 ≤ c) :
    slopeR m c u h D ν = c * m - c * ((Finset.univ.filter (fun p => u p + c < h p ∧ ν < D p)).card : ℝ) -
      ∑ p ∈ Finset.univ.filter (fun p => u p < h p ∧ h p ≤ u p + c ∧ ν < D p), (h p - u p) := by
  unfold slopeR
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
    sub_sub, ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold partSlope
  by_cases h1 : h p ≤ u p
  · have h2 : ¬ (u p + c < h p ∧ ν < D p) := fun hh => by linarith [hh.1]
    have h3 : ¬ (u p < h p ∧ h p ≤ u p + c ∧ ν < D p) := fun h3 => by linarith [h3.1]
    simp [h1, h2, h3]
  · have hlt : u p < h p := lt_of_not_ge h1
    by_cases h2 : u p + c < h p
    · by_cases h3 : ν < D p
      · have h4 : ¬ (u p < h p ∧ h p ≤ u p + c ∧ ν < D p) := fun h4 => by linarith [h4.2.1]
        simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
    · by_cases h3 : ν < D p
      · simp [h1, h2, h3, hlt, le_of_not_gt h2]
      · simp [h1, h2, h3]

/-- (helper) A party's part at the level `ν ≥ 0`. -/
theorem part_eq (c ν u h D : ℝ) (hν : 0 ≤ ν) :
    partCost c ν u h (tier c ν u h D) =
      if h ≤ u then 0 else if u + c < h then c * max (D - ν) 0 + (u - h) * D else (u - h) * min D ν := by
  unfold partCost tier
  split_ifs with h1 h2
  · simp only [zero_sub, mul_zero, add_zero]
    rw [max_eq_right (by linarith)]; ring
  · rfl
  · rw [max_eq_right (by have := min_le_right D ν; linarith)]; ring

/-- (helper) A party's part has its right slope as a subgradient. -/
theorem part_subgrad (c ν θ u h D : ℝ) (hc : 0 ≤ c) (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    partCost c ν u h (tier c ν u h D) + partSlope c ν u h D * (θ - ν) ≤ partCost c θ u h (tier c θ u h D) := by
  rw [part_eq c ν u h D hν, part_eq c θ u h D hθ]
  unfold partSlope
  split_ifs with h1 h2 h3 h3
  · simp
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ D - ν)]
    have := mul_le_mul_of_nonneg_left (le_max_left (D - θ) 0) hc
    nlinarith
  · rw [max_eq_right (by linarith : D - ν ≤ 0)]
    have := mul_nonneg hc (le_max_right (D - θ) 0)
    nlinarith
  · rw [min_eq_right h3.le]
    have hk : 0 < h - u := by linarith
    have := mul_le_mul_of_nonneg_left (min_le_right D θ) hk.le
    nlinarith
  · rw [min_eq_left (le_of_not_gt h3)]
    have hk : 0 < h - u := by linarith
    have := mul_le_mul_of_nonneg_left (min_le_left D θ) hk.le
    nlinarith

/-- (helper) A party's part has its left slope as a subgradient. -/
theorem part_subgradL (c ν θ u h D : ℝ) (hc : 0 ≤ c) (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    partCost c ν u h (tier c ν u h D) + partSlopeL c ν u h D * (θ - ν) ≤ partCost c θ u h (tier c θ u h D) := by
  rw [part_eq c ν u h D hν, part_eq c θ u h D hθ]
  unfold partSlopeL
  split_ifs with h1 h2 h3 h3
  · simp
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ D - ν)]
    have := mul_le_mul_of_nonneg_left (le_max_left (D - θ) 0) hc
    nlinarith
  · rw [max_eq_right (by linarith : D - ν ≤ 0)]
    have := mul_nonneg hc (le_max_right (D - θ) 0)
    nlinarith
  · rw [min_eq_right h3]
    have hk : 0 < h - u := by linarith
    have := mul_le_mul_of_nonneg_left (min_le_right D θ) hk.le
    nlinarith
  · rw [min_eq_left (lt_of_not_ge h3).le]
    have hk : 0 < h - u := by linarith
    have := mul_le_mul_of_nonneg_left (min_le_left D θ) hk.le
    nlinarith

/-- (helper) A party's part is affine between breakpoints. -/
theorem part_affine (c ν θ u h D : ℝ) (hν : 0 ≤ ν) (hνθ : ν ≤ θ) (hD : D ≤ ν ∨ θ ≤ D) :
    partCost c θ u h (tier c θ u h D) = partCost c ν u h (tier c ν u h D) + partSlope c ν u h D * (θ - ν) := by
  rw [part_eq c ν u h D hν, part_eq c θ u h D (le_trans hν hνθ)]
  unfold partSlope
  split_ifs with h1 h2 h3 h3
  · simp
  · rcases hD with hD | hD
    · linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ D - ν), max_eq_left (by linarith : (0 : ℝ) ≤ D - θ)]; ring
  · rcases hD with hD | hD
    · rw [max_eq_right (by linarith : D - ν ≤ 0), max_eq_right (by linarith : D - θ ≤ 0)]; ring
    · have : θ = ν := by linarith [le_of_not_gt h3]
      subst this; ring
  · rcases hD with hD | hD
    · linarith
    · rw [min_eq_right h3.le, min_eq_right hD]; ring
  · rcases hD with hD | hD
    · rw [min_eq_left hD, min_eq_left (le_trans hD hνθ)]; ring
    · have : θ = ν := by linarith [le_of_not_gt h3]
      subst this; ring

/-- **The right slope is a subgradient of `Φ` (Proposition 10.6).** For `c ≥ 0` and levels `ν, θ ≥ 0`,
`Φ(θ) ≥ Φ(ν) + slopeR(ν)·(θ − ν)`. -/
theorem sepObj_subgrad (m : ℕ) (c ν θ : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    sepObj m c u h D ν + slopeR m c u h D ν * (θ - ν) ≤ sepObj m c u h D θ := by
  unfold sepObj slopeR
  have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
    part_subgrad c ν θ (u p) (h p) (D p) hc hν hθ
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  nlinarith

/-- (helper) The left slope is a subgradient of `Φ`. -/
theorem sepObj_subgradL (m : ℕ) (c ν θ : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    sepObj m c u h D ν + slopeL m c u h D ν * (θ - ν) ≤ sepObj m c u h D θ := by
  unfold sepObj slopeL
  have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
    part_subgradL c ν θ (u p) (h p) (D p) hc hν hθ
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  nlinarith

/-- **`Φ` is convex (Proposition 10.6).** For `c ≥ 0`, `Φ` is convex on `[0, ∞)`. -/
theorem sepObj_convex (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ici 0) (sepObj m c u h D) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  have hz : 0 ≤ a * x + b * y := by positivity
  have h1 := sepObj_subgrad m c (a * x + b * y) x u h D hc hz hx
  have h2 := sepObj_subgrad m c (a * x + b * y) y u h D hc hz hy
  obtain rfl : b = 1 - a := by linarith
  set z := a * x + (1 - a) * y
  set s := slopeR m c u h D z
  have e : a * (s * (x - z)) + (1 - a) * (s * (y - z)) = 0 := by simp only [z]; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- **`Φ` is affine between breakpoints (Proposition 10.6).** If no demand lies strictly between `ν ≥ 0` and `θ ≥ ν`,
then `Φ(θ) = Φ(ν) + slopeR(ν)·(θ − ν)`: `Φ` is piecewise linear with breakpoints at `0` and the `D_p`. -/
theorem sepObj_affine (m : ℕ) (c ν θ : ℝ) (u h D : ι → ℝ) (hν : 0 ≤ ν) (hνθ : ν ≤ θ)
    (hD : ∀ p, D p ≤ ν ∨ θ ≤ D p) :
    sepObj m c u h D θ = sepObj m c u h D ν + slopeR m c u h D ν * (θ - ν) := by
  unfold sepObj slopeR
  rw [Finset.sum_congr rfl fun p _ => part_affine c ν θ (u p) (h p) (D p) hν hνθ (hD p),
    Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- (helper) The right slope at `θ` depends only on which demands exceed `θ`. -/
theorem slopeR_congr (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (θ θ' : ℝ) (hθ : ∀ p, θ < D p ↔ θ' < D p) :
    slopeR m c u h D θ = slopeR m c u h D θ' := by
  unfold slopeR partSlope
  congr 1
  exact Finset.sum_congr rfl fun p _ => by simp only [hθ p]

/-- **A level where the left slope is at most `0` and the right slope at least `0` minimizes `Φ`.** -/
theorem sepObj_min_of_slopes (m : ℕ) (c ν : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) (hν : 0 ≤ ν)
    (hR : 0 ≤ slopeR m c u h D ν) (hL : ν = 0 ∨ slopeL m c u h D ν ≤ 0) :
    ∀ θ : ℝ, 0 ≤ θ → sepObj m c u h D ν ≤ sepObj m c u h D θ := by
  intro θ hθ
  rcases le_total ν θ with hνθ | hθν
  · have := sepObj_subgrad m c ν θ u h D hc hν hθ
    nlinarith [mul_nonneg hR (sub_nonneg.mpr hνθ)]
  · rcases hL with h0 | hL
    · have : θ = ν := by linarith
      rw [this]
    · have := sepObj_subgradL m c ν θ u h D hc hν hθ
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hL (by linarith : θ - ν ≤ 0)]

/-- **The least breakpoint exists (Proposition 10.6).** For `c ≥ 0` there is a level `ν* ≥ 0`, equal to `0` or to some
demand `D_p`, at which the right slope of `Φ` is no longer negative, while it is negative at every level in `[0, ν*)`. -/
theorem least_breakpoint_exists (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) :
    ∃ ν : ℝ, 0 ≤ ν ∧ (ν = 0 ∨ ∃ p, D p = ν) ∧ 0 ≤ slopeR m c u h D ν ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < ν → slopeR m c u h D θ < 0 := by
  classical
  set C : Finset ℝ := insert 0 (Finset.univ.image D) with hC
  have hC0 : (0 : ℝ) ∈ C := Finset.mem_insert_self _ _
  set G := C.filter (fun x => 0 ≤ x ∧ 0 ≤ slopeR m c u h D x) with hG
  -- the largest candidate has right slope `c·m ≥ 0`
  have hCne : C.Nonempty := ⟨0, hC0⟩
  set M := C.max' hCne with hM
  have hMD : ∀ p, D p ≤ M := fun p =>
    C.le_max' (D p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D (Finset.mem_univ p)))
  have hM0 : 0 ≤ M := C.le_max' 0 hC0
  have hslopeM : slopeR m c u h D M = c * m := by
    unfold slopeR
    have : ∀ p, partSlope c M (u p) (h p) (D p) = 0 := by
      intro p
      unfold partSlope
      have := hMD p
      split_ifs <;> first | rfl | linarith
    simp [this]
  have hGne : G.Nonempty :=
    ⟨M, Finset.mem_filter.mpr ⟨C.max'_mem hCne, hM0, by rw [hslopeM]; positivity⟩⟩
  refine ⟨G.min' hGne, ?_, ?_, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (G.min'_mem hGne)).2.1
  · have hmem := (Finset.mem_filter.mp (G.min'_mem hGne)).1
    rcases Finset.mem_insert.mp hmem with h0 | h1
    · exact Or.inl h0
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h1
      exact Or.inr ⟨p, hp⟩
  · exact (Finset.mem_filter.mp (G.min'_mem hGne)).2.2
  · intro θ hθ hθν
    by_contra hneg
    push Not at hneg
    -- the largest candidate at or below `θ` has the same right slope
    set Cθ := C.filter (fun x => x ≤ θ) with hCθ
    have hCθne : Cθ.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨hC0, hθ⟩⟩
    set θ' := Cθ.max' hCθne with hθ'
    have hθ'mem := Finset.mem_filter.mp (Cθ.max'_mem hCθne)
    have hθ'0 : 0 ≤ θ' := Cθ.le_max' 0 (Finset.mem_filter.mpr ⟨hC0, hθ⟩)
    have hsame : slopeR m c u h D θ' = slopeR m c u h D θ := by
      apply slopeR_congr
      intro p
      constructor
      · intro hp
        by_contra hq
        push Not at hq
        have : D p ≤ θ' := Cθ.le_max' (D p) (Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem D (Finset.mem_univ p)), hq⟩)
        linarith
      · intro hp; linarith [hθ'mem.2]
    have hθ'G : θ' ∈ G := Finset.mem_filter.mpr ⟨hθ'mem.1, hθ'0, by rw [hsame]; exact hneg⟩
    have := G.min'_le θ' hθ'G
    linarith [hθ'mem.2]

/-- **The least breakpoint minimizes `Φ`, and its tiers minimize the total hazard (Proposition 10.6).** Let `c ≥ 0`,
`m ≤ n` and every `D p ≥ 0`. If `ν ≥ 0` has a nonnegative right slope and every level in `[0, ν)` a negative one (the
least breakpoint at which the right slope is no longer negative, which exists by `least_breakpoint_exists`), then `ν`
minimizes `Φ` over `[0, ∞)`, and serving every party its tier at `ν` minimizes the total hazard `H` over `0 ≤ e ≤ D`. -/
theorem least_breakpoint_least (m : ℕ) (c ν : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hD : ∀ p, 0 ≤ D p) (hν : 0 ≤ ν) (hR : 0 ≤ slopeR m c u h D ν)
    (hless : ∀ θ : ℝ, 0 ≤ θ → θ < ν → slopeR m c u h D θ < 0) :
    (∀ θ : ℝ, 0 ≤ θ → sepObj m c u h D ν ≤ sepObj m c u h D θ) ∧
      ∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
        totalHazard m c u h D (fun p => tier c ν (u p) (h p) (D p)) ≤ totalHazard m c u h D e := by
  classical
  have hmin : ∀ θ : ℝ, 0 ≤ θ → sepObj m c u h D ν ≤ sepObj m c u h D θ := by
    apply sepObj_min_of_slopes m c ν u h D hc hν hR
    rcases hν.lt_or_eq with hpos | h0
    · right
      -- the largest level below `ν` with no demand in between has right slope equal to the left slope at `ν`
      set S : Finset ℝ := insert 0 ((Finset.univ.filter (fun p => D p < ν)).image D) with hS
      have hSne : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
      set θ := S.max' hSne with hθ
      have hθ0 : 0 ≤ θ := S.le_max' 0 (Finset.mem_insert_self _ _)
      have hθν : θ < ν := by
        rcases Finset.mem_insert.mp (S.max'_mem hSne) with h0 | h1
        · rw [hθ, h0]; exact hpos
        · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h1
          rw [hθ, ← hpe]; exact (Finset.mem_filter.mp hp).2
      have hiff : ∀ p, θ < D p ↔ ν ≤ D p := by
        intro p
        constructor
        · intro hp
          by_contra hq
          push Not at hq
          have : D p ≤ θ := S.le_max' (D p) (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem D (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hq⟩)))
          linarith
        · intro hp; linarith
      have hsl : slopeL m c u h D ν = slopeR m c u h D θ := by
        unfold slopeL slopeR partSlopeL partSlope
        congr 1
        exact Finset.sum_congr rfl fun p _ => by simp only [hiff p]
      rw [hsl]
      exact (hless θ hθ0 hθν).le
    · exact Or.inl h0.symm
  refine ⟨hmin, fun e he0 heD => ?_⟩
  exact least_harm_le m c ν u h D e hc hm hD hν (fun θ hθ => by
    have := hmin θ hθ; unfold sepObj at this; exact this) he0 heD

/-- (helper) Every allocation in the box has total hazard at least `Φ(ν) + Σ_p h p·D p` when `ν` minimizes `Φ`. -/
theorem sepObj_le_total (m : ℕ) (c ν : ℝ) (u h D e : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hD : ∀ p, 0 ≤ D p)
    (hmin : ∀ θ : ℝ, 0 ≤ θ → sepObj m c u h D ν ≤ sepObj m c u h D θ)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    sepObj m c u h D ν + ∑ p, h p * D p ≤ totalHazard m c u h D e := by
  simp only [totalHazard, hazard]
  obtain ⟨θ₀, hθ₀⟩ := topSum_eq_lp m e hm
  have hθ₁ : topSum m e = (m : ℝ) * max θ₀ 0 + ∑ p, max (e p - max θ₀ 0) 0 := by
    rcases le_total 0 θ₀ with h0 | h0
    · rw [max_eq_left h0]
      exact hθ₀
    · rw [max_eq_right h0]
      apply le_antisymm (topSum_le_lp m e 0 hm)
      rw [hθ₀]
      have s1 : ∑ p, max (e p - 0) 0 = ∑ p, e p :=
        Finset.sum_congr rfl fun p _ => by rw [sub_zero, max_eq_left (he0 p)]
      have s2 : ∑ p, max (e p - θ₀) 0 = ∑ p, (e p - θ₀) :=
        Finset.sum_congr rfl fun p _ => max_eq_left (by linarith [he0 p])
      have s3 : ∑ p, (e p - θ₀) = ∑ p, e p - (Fintype.card ι : ℝ) * θ₀ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmn : (m : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
      have hprod : 0 ≤ ((Fintype.card ι : ℝ) - m) * (-θ₀) := mul_nonneg (by linarith) (by linarith)
      rw [s1, s2, s3]
      linarith
  have hθ0 : (0 : ℝ) ≤ max θ₀ 0 := le_max_right _ _
  have key := hmin (max θ₀ 0) hθ0
  unfold sepObj at key
  have hT : ∑ p, partCost c (max θ₀ 0) (u p) (h p) (tier c (max θ₀ 0) (u p) (h p) (D p)) ≤
      ∑ p, partCost c (max θ₀ 0) (u p) (h p) (e p) :=
    Finset.sum_le_sum fun p _ =>
      tier_min c (max θ₀ 0) (u p) (h p) (D p) (e p) hc hθ0 (hD p) (he0 p) (heD p)
  have E2 : c * ∑ p, max (e p - max θ₀ 0) 0 + ∑ p, u p * e p + ∑ p, h p * (D p - e p) =
      ∑ p, partCost c (max θ₀ 0) (u p) (h p) (e p) + ∑ p, h p * D p := by
    simp only [partCost, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold sepObj
  rw [hθ₁]
  nlinarith

/-- **At `u_q = h_q` serving up to the common level and not serving tie (Proposition 10.6).** Let `c ≥ 0`, `m ≤ n`,
every `D p ≥ 0`, and let `ν ≥ 0` minimize `Φ`. If party `q`'s own hazard equals the outside's, `u q = h q`, then the
plan that gives every other party its tier at `ν` and `q` any amount `y` between `0` and `min (D q) ν` (not served, or
served up to the common level) is a least plan: its total hazard is at most that of every allocation in the box. -/
theorem tie_at_outside_equal (m : ℕ) (c ν y : ℝ) (u h D : ι → ℝ) (q : ι) (hc : 0 ≤ c)
    (hm : m ≤ Fintype.card ι) (hD : ∀ p, 0 ≤ D p) (hν : 0 ≤ ν)
    (hmin : ∀ θ : ℝ, 0 ≤ θ → sepObj m c u h D ν ≤ sepObj m c u h D θ) (huq : u q = h q)
    (hy0 : 0 ≤ y) (hy : y ≤ min (D q) ν) :
    ∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
      totalHazard m c u h D (Function.update (fun p => tier c ν (u p) (h p) (D p)) q y) ≤
        totalHazard m c u h D e := by
  intro e he0 heD
  set x := Function.update (fun p => tier c ν (u p) (h p) (D p)) q y with hx
  have hpart : ∀ p, partCost c ν (u p) (h p) (x p) = partCost c ν (u p) (h p) (tier c ν (u p) (h p) (D p)) := by
    intro p
    by_cases hpq : p = q
    · subst hpq
      simp only [hx, Function.update_self]
      unfold partCost tier
      rw [if_pos huq.ge, huq, sub_self, zero_mul, add_zero, zero_mul, add_zero,
        max_eq_right (by have := min_le_right (D p) ν; linarith), zero_sub,
        max_eq_right (by linarith)]
    · simp [hx, Function.update_of_ne hpq]
  have hup : totalHazard m c u h D x ≤ sepObj m c u h D ν + ∑ p, h p * D p := by
    simp only [totalHazard, hazard, sepObj]
    have hL := mul_le_mul_of_nonneg_left (topSum_le_lp m x ν hm) hc
    have E1 : c * ∑ p, max (x p - ν) 0 + ∑ p, u p * x p + ∑ p, h p * (D p - x p) =
        ∑ p, partCost c ν (u p) (h p) (x p) + ∑ p, h p * D p := by
      simp only [partCost, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [Finset.sum_congr rfl fun p _ => hpart p] at E1
    nlinarith
  exact hup.trans (sepObj_le_total m c ν u h D e hc hm hD hmin he0 heD)

/-- **When the party itself would do the work outside (Proposition 10.6, `h_p = u_p + Δ`).** For `0 < Δ ≤ c` no
party is excluded and none is served in full beyond the common level: every party's tier at `ν` is `min (D p) ν`; and
the right slope is `c·m − Δ·#{p : D_p > ν}`, so the least-harm level is the least `ν` with `#{p : D_p > ν}·Δ ≤ c·m`
(`least_breakpoint_least`). -/
theorem outside_self (m : ℕ) (c Δ ν : ℝ) (u D : ι → ℝ) (hΔ : 0 < Δ) (hΔc : Δ ≤ c) :
    (∀ p, tier c ν (u p) (u p + Δ) (D p) = min (D p) ν) ∧
      slopeR m c u (fun p => u p + Δ) D ν =
        c * m - Δ * ((Finset.univ.filter (fun p => ν < D p)).card : ℝ) := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold tier
    rw [if_neg (by linarith), if_neg (by linarith)]
  · unfold slopeR
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold partSlope
    rw [if_neg (by linarith), if_neg (by linarith)]
    split_ifs <;> simp

/-- **A common outside route with equal records: all or nothing (Proposition 10.6, `h_p = h`).** Let `c ≥ 0`, `m ≤ n`,
`n > 0`, every party with the same record `u` and the same demand `d ≥ 0`, and refused work carrying `h` outside. If the
inside's certified hazard per unit of work is below the outside's, `(c·m + n·u)/n < h`, serving everyone in full is a
least plan and every least plan serves everyone in full; if it is above, `h < (c·m + n·u)/n`, serving no one is least
and every least plan serves no one. -/
theorem common_outside_all_or_nothing (m : ℕ) (c uu hh d : ℝ) (e : ι → ℝ) (hc : 0 ≤ c)
    (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) (hd : 0 ≤ d) (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ d) :
    ((c * m + Fintype.card ι * uu) / Fintype.card ι < hh →
        totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) (fun _ : ι => d) ≤
          totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) e ∧
        (totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) e ≤
          totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) (fun _ : ι => d) → ∀ p, e p = d)) ∧
      (hh < (c * m + Fintype.card ι * uu) / Fintype.card ι →
        totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) (fun _ : ι => 0) ≤
          totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) e ∧
        (totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) e ≤
          totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) (fun _ : ι => 0) → ∀ p, e p = 0)) := by
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  set E := ∑ p, e p with hE
  -- every plan: `H(e) ≥ (c·m/n + u − h)·E + h·n·d`, with equality at `0` and at `d`
  have havg := topSum_ge_avg m e hm
  have hTe : (m : ℝ) / n * E ≤ topSum m e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hnR]; linarith
  have hHe : totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) e =
      c * topSum m e + uu * E + hh * (n * d) - hh * E := by
    simp only [totalHazard, hazard, hE]
    have h2 : ∑ x : ι, hh * (d - e x) = hh * (n * d) - hh * ∑ p, e p := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [h2, ← Finset.mul_sum]; ring
  have hHd : totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) (fun _ : ι => d) =
      c * (m * d) + uu * (n * d) := by
    simp only [totalHazard, hazard]
    rw [topSum_const m d hm]; simp [Finset.sum_const, ← hndef]; ring
  have hH0 : totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) (fun _ : ι => 0) = hh * (n * d) := by
    simp only [totalHazard, hazard]
    rw [topSum_const m 0 hm]; simp [Finset.sum_const, ← hndef]; ring
  have hEle : E ≤ n * d := by
    have := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => heD p
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this; exact this
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun p _ => he0 p
  have hcT := mul_le_mul_of_nonneg_left hTe hc
  have hkey : (c * m / n + uu - hh) * E + hh * (n * d) ≤
      totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) e := by
    rw [hHe]
    have : c * ((m : ℝ) / n * E) = c * m / n * E := by ring
    nlinarith
  have hcm : (c * m + n * uu) / n = c * m / n + uu := by field_simp
  -- `E = n·d` forces every `e p = d`; `E = 0` forces every `e p = 0`
  have hall : E = n * d → ∀ p, e p = d := by
    intro hEq p
    have hs : ∑ q, (d - e q) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hndef, ← hE, hEq]; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sub_nonneg.mpr (heD q)).mp hs p (Finset.mem_univ p)
    linarith
  have hnone : E = 0 → ∀ p, e p = 0 := by
    intro hEq p
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => he0 q).mp hEq p (Finset.mem_univ p)
  rw [hcm]
  refine ⟨fun hlt => ⟨?_, fun hle => hall ?_⟩, fun hlt => ⟨?_, fun hle => hnone ?_⟩⟩
  · rw [hHd]
    have e1 : c * (m * d) + uu * (n * d) = (c * m / n + uu - hh) * (n * d) + hh * (n * d) := by
      field_simp; ring
    rw [e1]; nlinarith
  · have e1 : c * (m * d) + uu * (n * d) = (c * m / n + uu - hh) * (n * d) + hh * (n * d) := by
      field_simp; ring
    rw [hHd, e1] at hle
    by_contra hne
    have : E < n * d := lt_of_le_of_ne hEle hne
    nlinarith
  · rw [hH0]; nlinarith
  · rw [hH0] at hle
    by_contra hne
    have : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hne)
    nlinarith

/-- **The allotment moves with the stated demands (Proposition 10.6).** Raising any stated demand never raises the
right slope of `Φ` at any level; so if `ν` is the least breakpoint for the demands `D` and `ν'` that for larger demands
`D' ≥ D` (each as in `least_breakpoint_exists`), then `ν ≤ ν'`: a party that overstates its demand raises the common
level for everyone, itself included. -/
theorem breakpoint_mono_demand (m : ℕ) (c ν ν' : ℝ) (u h D D' : ι → ℝ) (hc : 0 ≤ c)
    (hDD : ∀ p, D p ≤ D' p) (hν' : 0 ≤ ν')
    (hless : ∀ θ : ℝ, 0 ≤ θ → θ < ν → slopeR m c u h D θ < 0) (hR' : 0 ≤ slopeR m c u h D' ν') :
    (∀ θ : ℝ, slopeR m c u h D' θ ≤ slopeR m c u h D θ) ∧ ν ≤ ν' := by
  have hmono : ∀ θ : ℝ, slopeR m c u h D' θ ≤ slopeR m c u h D θ := by
    intro θ
    unfold slopeR
    have : ∀ p, partSlope c θ (u p) (h p) (D' p) ≤ partSlope c θ (u p) (h p) (D p) := by
      intro p
      unfold partSlope
      split_ifs <;> first | exact le_rfl | linarith | (exfalso; linarith [hDD p])
    linarith [Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => this p]
  refine ⟨hmono, ?_⟩
  by_contra hlt
  push Not at hlt
  have := hless ν' hν' hlt
  linarith [hmono ν']

/-! ## D. The least hazard in closed form, coverage or checks, and continuity (Propositions 10.9(d), 10.10(d)) -/

/-- **Custody alone never makes refusal least (Proposition 10.9(d), second sentence).** At `f_out = 1`, so that a refused
unit's own hazard outside is `u°_p = u_p + γ·1`, and `λ_H = 1`, the margin condition of 10.9(d),
`γ·(ῑ − λ_A,p)⁺ ≤ λ_H·u°_p − u_p`, holds for every `λ_A ≥ 0` (given `ῑ ≤ 1`, which the paper leaves implicit: `ῑ` is a
chance), so serving all is least whatever the demands, the records and the adversary's share. -/
theorem custody_alone (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib : ℝ) (lamA u D e : ι → ℝ) (hg : 0 ≤ g)
    (hib : ib ≤ 1) (hlamA : ∀ p, 0 ≤ lamA p) (he : ∀ p, e p ≤ D p) :
    (∀ p, g * max (ib - lamA p) 0 ≤ 1 * (u p + g * 1) - u p) ∧
      Install.riskHazard2 m g ib lamA (fun _ => 1) u (fun p => u p + g * 1) D D ≤
        Install.riskHazard2 m g ib lamA (fun _ => 1) u (fun p => u p + g * 1) D e := by
  have hmargin : ∀ p, g * max (ib - lamA p) 0 ≤ 1 * (u p + g * 1) - u p := by
    intro p
    have h1 : max (ib - lamA p) 0 ≤ 1 := max_le (by linarith [hlamA p]) zero_le_one
    have := mul_le_mul_of_nonneg_left h1 hg
    linarith
  exact ⟨hmargin, Install.serve_all_least_of_margin m hm g ib lamA (fun _ => 1) u (fun p => u p + g * 1) D e hg he
    (fun p => by simpa using hmargin p)⟩

/-- **The least worst-case hazard of a round (Proposition 10.7's `H*`).** The least of `Veil.riskHazard` over the plans
`0 ≤ e ≤ D`. -/
def leastHazard (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) : ℝ :=
  sInf ((fun e => riskHazard m g ib lam u uo D e) '' Set.Icc 0 D)

/-- (helper) The least hazard is the hazard of any least plan. -/
theorem leastHazard_eq (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (he : Rule.LeastPlan m g ib lam u uo D e) :
    leastHazard m g ib lam u uo D = riskHazard m g ib lam u uo D e := by
  unfold leastHazard
  apply IsLeast.csInf_eq
  refine ⟨⟨e, ?_, rfl⟩, ?_⟩
  · rw [← Rule.box_eq_Icc]; exact he.1
  · rintro _ ⟨e', he', rfl⟩
    rw [← Rule.box_eq_Icc] at he'
    exact he.2 e' he'

/-- (helper) `Top_m` is continuous. -/
theorem topSum_continuous (m : ℕ) : Continuous fun v : ι → ℝ => topSum m v :=
  Rule.topSum_continuous_plan m (fun v => v) fun p => continuous_apply p

/-- **The least hazard is continuous in its inputs.** If the potency, the escape chance, the outside shares and the
parties' own hazards inside and outside move continuously with a parameter `x`, so does the round's least worst-case
hazard `H*` (the least over the compact box `0 ≤ e ≤ D` of a jointly continuous function). -/
theorem leastHazard_continuous {X : Type} [TopologicalSpace X] (m : ℕ) (g ib : X → ℝ) (lam u uo : X → ι → ℝ)
    (D : ι → ℝ) (hg : Continuous g) (hib : Continuous ib) (hlam : Continuous lam) (hu : Continuous u)
    (huo : Continuous uo) :
    Continuous fun x => leastHazard m (g x) (ib x) (lam x) (u x) (uo x) D := by
  unfold leastHazard
  have hf : Continuous fun q : X × (ι → ℝ) => riskHazard m (g q.1) (ib q.1) (lam q.1) (u q.1) (uo q.1) D q.2 := by
    unfold riskHazard
    have hp : ∀ p, Continuous fun q : X × (ι → ℝ) => lam q.1 p :=
      fun p => (continuous_apply p).comp (hlam.comp continuous_fst)
    have hup : ∀ p, Continuous fun q : X × (ι → ℝ) => u q.1 p :=
      fun p => (continuous_apply p).comp (hu.comp continuous_fst)
    have huop : ∀ p, Continuous fun q : X × (ι → ℝ) => uo q.1 p :=
      fun p => (continuous_apply p).comp (huo.comp continuous_fst)
    have hep : ∀ p, Continuous fun q : X × (ι → ℝ) => q.2 p := fun p => (continuous_apply p).comp continuous_snd
    have hg' : Continuous fun q : X × (ι → ℝ) => g q.1 := hg.comp continuous_fst
    have hib' : Continuous fun q : X × (ι → ℝ) => ib q.1 := hib.comp continuous_fst
    refine Continuous.add ((topSum_continuous m).comp (continuous_pi fun p => ?_)) ?_
    · exact hg'.mul ((hib'.mul (hep p)).add ((hp p).mul (continuous_const.sub (hep p))))
    · exact continuous_finsetSum _ fun p _ =>
        ((hup p).mul (hep p)).add (((hp p).mul (huop p)).mul (continuous_const.sub (hep p)))
  exact isCompact_Icc.continuous_sInf (f := fun x e => riskHazard m (g x) (ib x) (lam x) (u x) (uo x) D e) hf

/-- **Coverage or checks: the three cases, with continuity proved (Proposition 10.10(d)).** Let a design's outside share
move with a parameter `t` (its coverage), continuously and upward in every party (`λ t ≥ 0`, as `t` rises so does every
`λ t p`), with `γ, ῑ ≥ 0`, every `u°_p ≥ 0` and demands `D ≥ 0`. Then the design's least hazard `t ↦ H*(λ t)` is
monotone and continuous (both proved here, not assumed), so against a rival's least hazard `c`, on the shares in
`[0, 1]`: either the design is never below the rival, or always below it, or there is one threshold `t ∈ (0, 1]` at
which it ties the rival and below which, exactly, it is below the rival (`Veil.Boundary.threshold_trichotomy`). -/
theorem coverage_trichotomy (m : ℕ) (g ib : ℝ) (lam : ℝ → ι → ℝ) (u uo D : ι → ℝ) (hD : ∀ p, 0 ≤ D p)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hlam0 : ∀ t p, 0 ≤ lam t p) (hlamc : Continuous lam)
    (hlamm : ∀ t t' : ℝ, t ≤ t' → ∀ p, lam t p ≤ lam t' p) (huo : ∀ p, 0 ≤ uo p) (c : ℝ) :
    Monotone (fun t => leastHazard m g ib (lam t) u uo D) ∧
      Continuous (fun t => leastHazard m g ib (lam t) u uo D) ∧
      ((∀ x : ℝ, 0 ≤ x → x ≤ 1 → c ≤ leastHazard m g ib (lam x) u uo D) ∨
        (∀ x : ℝ, 0 ≤ x → x ≤ 1 → leastHazard m g ib (lam x) u uo D < c) ∨
        ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ leastHazard m g ib (lam t) u uo D = c ∧
          ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (leastHazard m g ib (lam x) u uo D < c ↔ x < t)) := by
  have hmono : Monotone (fun t => leastHazard m g ib (lam t) u uo D) := by
    intro t t' htt
    obtain ⟨e, he⟩ := Rule.least_exists m g ib (lam t) u uo D hD
    obtain ⟨e', he'⟩ := Rule.least_exists m g ib (lam t') u uo D hD
    simp only
    rw [leastHazard_eq m g ib (lam t) u uo D e he, leastHazard_eq m g ib (lam t') u uo D e' he']
    exact Rule.least_hazard_mono m g g ib ib (lam t) (lam t') u u uo uo D e e' hg le_rfl hib le_rfl
      (hlam0 t) (hlamm t t' htt) (fun _ => le_rfl) huo (fun _ => le_rfl) he he'
  have hcont : Continuous (fun t => leastHazard m g ib (lam t) u uo D) :=
    leastHazard_continuous m (fun _ => g) (fun _ => ib) lam (fun _ => u) (fun _ => uo) D continuous_const
      continuous_const hlamc continuous_const continuous_const
  exact ⟨hmono, hcont, Boundary.threshold_trichotomy _ hmono hcont c⟩

/-! ## E. The confidence level and the least point of its bound -/

/-- **The cost of a level not at the least point is never negative (the confidence level).** For `x > 0`,
`x − 1 − ln x ≥ 0`, with equality exactly at `x = 1`. -/
theorem commit_cost_nonneg (x : ℝ) (hx : 0 < x) : 0 ≤ x - 1 - Real.log x ∧ (x - 1 - Real.log x = 0 ↔ x = 1) := by
  refine ⟨by linarith [Real.log_le_sub_one_of_pos hx], fun h => ?_, fun h => by subst h; simp⟩
  by_contra hne
  have := Real.log_lt_sub_one_of_pos hx hne
  linarith

/-- **The model bound has its least point at `δ = G/n` (the confidence level).** With the bound read as
`d·ln(6/δ) + δ`, where `d = G/n > 0` is the potency-weighted adversarial exposure that one plant's worth of evidence
certifies, every level `δ > 0` gives at least the bound at `δ = d`, and only `δ = d` attains it; a level `x` times the
least point costs `d·(x − 1 − ln x)` more (`Veil.Rule.level_commit_cost`). -/
theorem model_least_point (d δ : ℝ) (hd : 0 < d) (hδ : 0 < δ) :
    d * Real.log (6 / d) + d ≤ d * Real.log (6 / δ) + δ ∧
      (d * Real.log (6 / δ) + δ = d * Real.log (6 / d) + d ↔ δ = d) := by
  have hx : 0 < δ / d := div_pos hδ hd
  have hxd : δ / d * d = δ := div_mul_cancel₀ δ hd.ne'
  have hc := Rule.level_commit_cost d (δ / d) hd hx
  rw [hxd] at hc
  obtain ⟨h0, h1⟩ := commit_cost_nonneg (δ / d) hx
  refine ⟨by nlinarith, fun h => ?_, fun h => by rw [h]⟩
  have : d * (δ / d - 1 - Real.log (δ / d)) = 0 := by linarith
  have h2 : δ / d - 1 - Real.log (δ / d) = 0 := by
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hd.ne'
    · exact h3
  have h3 := h1.mp h2
  field_simp at h3
  linarith

/-- **The design's bound with the exact zero-pass bound.** Over a report whose adversarial exposure, weighted by
potency, is `G`, with no pass expected in `n` plants: `K + G·(1 − (δ/6)^{1/n}) + δ`, where `1 − (δ/6)^{1/n}` is the
zero-pass bound on the blind-round chance at the share `δ/6` and `K` collects the terms the level does not move
(`examples/level.py`, part C). -/
def zeroPassBound (K G : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  K + G * (1 - (δ / 6) ^ ((1 : ℝ) / n)) + δ

/-- **The bound has a least point, near `G/n` (the confidence level).** Let `G > 0`, `n > 0` plants and
`d = G/n < 6`. (a) Every level above `d` gives a strictly larger bound than `d`. (b) The bound has a least point over all
levels `δ ≥ 0`, and every least point lies in `[0, d]`. (c) If the bound at `d` is below its value at level `0` (the
trivial bound, which certifies nothing), `d < G·(d/6)^{1/n}`, every least point is positive: the least point lies in
`(0, G/n]`. -/
theorem zeroPass_least_point (K G : ℝ) (n : ℕ) (hG : 0 < G) (hn : 0 < n) (hd6 : G / n < 6) :
    (∀ δ : ℝ, G / n < δ → zeroPassBound K G n (G / n) < zeroPassBound K G n δ) ∧
      (∃ δs : ℝ, 0 ≤ δs ∧ δs ≤ G / n ∧ ∀ δ : ℝ, 0 ≤ δ → zeroPassBound K G n δs ≤ zeroPassBound K G n δ) ∧
      (∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ → zeroPassBound K G n δs ≤ zeroPassBound K G n δ) → δs ≤ G / n) ∧
      (G / n < G * (G / n / 6) ^ ((1 : ℝ) / n) →
        ∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ → zeroPassBound K G n δs ≤ zeroPassBound K G n δ) → 0 < δs) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set d := G / n with hd
  have hd0 : 0 < d := div_pos hG hnR
  set r : ℝ := 1 / n with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hnR]; exact_mod_cast hn
  have hGr : G * r = d := by rw [hr, hd]; ring
  have hq : (d / 6) ^ r < 1 := Real.rpow_lt_one (by positivity) (by linarith) hr0
  have hq0 : 0 ≤ (d / 6) ^ r := Real.rpow_nonneg (by positivity) _
  -- (a): Bernoulli's inequality for the exponent `1/n ≤ 1`
  have ha : ∀ δ : ℝ, d < δ → zeroPassBound K G n d < zeroPassBound K G n δ := by
    intro δ hδ
    have hδ0 : 0 < δ := by linarith
    unfold zeroPassBound
    rw [← hr]
    have hsplit : δ / 6 = d / 6 * (δ / d) := by field_simp
    have hmul : (δ / 6) ^ r = (d / 6) ^ r * (δ / d) ^ r := by
      rw [hsplit, Real.mul_rpow (by positivity) (by positivity)]
    have hbern : (δ / d) ^ r ≤ 1 + r * (δ / d - 1) := by
      have := rpow_one_add_le_one_add_mul_self (s := δ / d - 1) (by
        have : 0 ≤ δ / d := by positivity
        linarith) hr0.le hr1
      simpa using this
    have h1 : G * ((δ / 6) ^ r - (d / 6) ^ r) ≤ (d / 6) ^ r * (δ - d) := by
      rw [hmul]
      have h2 : G * ((d / 6) ^ r * (δ / d) ^ r - (d / 6) ^ r) ≤ G * ((d / 6) ^ r * (r * (δ / d - 1))) := by
        apply mul_le_mul_of_nonneg_left _ hG.le
        nlinarith [mul_le_mul_of_nonneg_left hbern hq0]
      have h3 : G * ((d / 6) ^ r * (r * (δ / d - 1))) = (d / 6) ^ r * (δ - d) := by
        have : G * r * (δ / d - 1) = δ - d := by rw [hGr]; field_simp
        linear_combination (d / 6) ^ r * this
      linarith
    have h4 : 0 < (1 - (d / 6) ^ r) * (δ - d) := mul_pos (by linarith) (by linarith)
    nlinarith
  -- (b): a least point on `[0, d]` by continuity, which is least over `δ ≥ 0` by (a)
  have hcont : Continuous fun δ : ℝ => zeroPassBound K G n δ := by
    unfold zeroPassBound
    exact (continuous_const.add (continuous_const.mul (continuous_const.sub
      ((continuous_id.div_const 6).rpow_const fun _ => Or.inr (by positivity))))).add continuous_id
  obtain ⟨δs, hδs, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hd0.le) hcont.continuousOn
  have hleast : ∀ δ : ℝ, 0 ≤ δ → zeroPassBound K G n δs ≤ zeroPassBound K G n δ := by
    intro δ hδ
    rcases le_or_gt δ d with h | h
    · exact isMinOn_iff.mp hmin δ ⟨hδ, h⟩
    · exact (isMinOn_iff.mp hmin d ⟨hd0.le, le_rfl⟩).trans (ha δ h).le
  refine ⟨ha, ⟨δs, hδs.1, hδs.2, hleast⟩, fun δ' _ hδ' => ?_, fun hlow δ' hδ'0 hδ' => ?_⟩
  · by_contra hgt
    push Not at hgt
    have := hδ' d hd0.le
    linarith [ha δ' hgt]
  · rcases hδ'0.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hδ' d hd0.le
      rw [← h] at this
      unfold zeroPassBound at this
      rw [zero_div, Real.zero_rpow (by positivity)] at this
      rw [← hr] at this
      linarith

/-- **The bound over every route has a least point on every closed range of levels (the confidence level).** Over a
report of `T` rounds, let round `t`'s inputs at the level `δ` (potency, escape chance, outside shares, own hazards,
read at their upper confidence ends) move continuously with `δ`, and its demands `D t` be fixed. Then the design's
certified bound over every route, `Σ_t H*_t(δ) + δ` with `H*_t` the least worst-case hazard of round `t`, attains its
least on every range `[δ₀, δ₁]` of levels (`δ₀ ≤ δ₁`); the regime commits to such a least point. -/
theorem route_bound_least_point (m : ℕ) (T : ℕ) (g ib : Fin T → ℝ → ℝ) (lam u uo : Fin T → ℝ → ι → ℝ)
    (D : Fin T → ι → ℝ) (hg : ∀ t, Continuous (g t)) (hib : ∀ t, Continuous (ib t)) (hlam : ∀ t, Continuous (lam t))
    (hu : ∀ t, Continuous (u t)) (huo : ∀ t, Continuous (uo t)) (δ₀ δ₁ : ℝ) (h01 : δ₀ ≤ δ₁) :
    ∃ δs ∈ Set.Icc δ₀ δ₁, ∀ δ ∈ Set.Icc δ₀ δ₁,
      ∑ t, leastHazard m (g t δs) (ib t δs) (lam t δs) (u t δs) (uo t δs) (D t) + δs ≤
        ∑ t, leastHazard m (g t δ) (ib t δ) (lam t δ) (u t δ) (uo t δ) (D t) + δ := by
  have hcont : Continuous fun δ : ℝ =>
      ∑ t, leastHazard m (g t δ) (ib t δ) (lam t δ) (u t δ) (uo t δ) (D t) + δ :=
    (continuous_finsetSum _ fun t _ => leastHazard_continuous m (g t) (ib t) (lam t) (u t) (uo t) (D t)
      (hg t) (hib t) (hlam t) (hu t) (huo t)).add continuous_id
  obtain ⟨δs, hδs, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr h01) hcont.continuousOn
  exact ⟨δs, hδs, fun δ hδ => isMinOn_iff.mp hmin δ hδ⟩

/-! ## F. Unnumbered statements of Section 10 -/

/-- **Ranks of entry and their levels (step 1 of the round).** With the share `δ_p = δ/(2p(p+1))` of the `p`-th party
to enter, a later rank gets a strictly smaller level, so the record a zero-harm bound needs to reach the same rate `u`,
`ln(1/δ_p)/u`, is strictly longer; and parties that enter together and share their ranks' levels evenly keep the sum. -/
theorem rank_levels (δ u : ℝ) (hδ : 0 < δ) (hu : 0 < u) (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    δ / (2 * q * (q + 1)) < δ / (2 * p * (p + 1)) ∧
      Real.log (1 / (δ / (2 * p * (p + 1)))) / u < Real.log (1 / (δ / (2 * q * (q + 1)))) / u := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpqR : (p : ℝ) < q := by exact_mod_cast hpq
  have hden : (2 : ℝ) * p * (p + 1) < 2 * q * (q + 1) := by nlinarith
  have hp2 : (0 : ℝ) < 2 * p * (p + 1) := by positivity
  have hq2 : (0 : ℝ) < 2 * q * (q + 1) := by linarith
  have hlt : δ / (2 * q * (q + 1)) < δ / (2 * p * (p + 1)) :=
    div_lt_div_of_pos_left hδ hp2 hden
  refine ⟨hlt, div_lt_div_of_pos_right ?_ hu⟩
  apply Real.log_lt_log (by positivity)
  rw [one_div_lt_one_div (div_pos hδ hp2) (div_pos hδ hq2)]
  exact hlt

/-- **Sharing the ranks' levels evenly keeps the sum (step 1 of the round).** If the parties of a nonempty set `S` of
ranks share their levels evenly, each receiving the mean, the total is unchanged. -/
theorem shared_levels_keep_sum (S : Finset ℕ) (hS : S.Nonempty) (lvl : ℕ → ℝ) :
    ∑ _p ∈ S, (∑ q ∈ S, lvl q) / S.card = ∑ q ∈ S, lvl q := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  field_simp

/-- **The common cap moves by formula ("How it moves").** With demand not binding, `θ* = a/(c·m + U)`: it falls as
`c = γ·ῑ` rises (so as `ρ_A` rises, at fixed `k`), as `m` rises, and as `U` rises (a better record anywhere raises every
cap); with `N` newcomers the common level `a/(c·m + U + N·(c + u₀))` falls as `N` rises. -/
theorem cap_moves (a c c' m m' U U' N N' u₀ : ℝ) (ha : 0 ≤ a) (hpos : 0 < c * m + U) (hc : c ≤ c') (hm0 : 0 ≤ m)
    (hm : m ≤ m') (hc0 : 0 ≤ c) (hU : U ≤ U') (hN0 : 0 ≤ N) (hN : N ≤ N') (hcu : 0 ≤ c + u₀) :
    a / (c' * m' + U') ≤ a / (c * m + U) ∧ a / (c * m + U + N' * (c + u₀)) ≤ a / (c * m + U + N * (c + u₀)) := by
  have h1 : c * m ≤ c' * m' := mul_le_mul hc hm hm0 (le_trans hc0 hc)
  refine ⟨div_le_div_of_nonneg_left ha hpos (by linarith), div_le_div_of_nonneg_left ha
    (by nlinarith [mul_nonneg hN0 hcu]) (by nlinarith [mul_le_mul_of_nonneg_right hN hcu])⟩

/-- **The price of the floor is zero exactly when the common cap buys the most work (Proposition 10.2).** With
`c·m + U > 0` and `R > 0`, `ϖ* = 1 − n/((c·m + U)·R) = 0` exactly when `R = n/(c·m + U)`: the common cap's work per unit of
hazard is the most any set buys. -/
theorem price_zero_iff (n cm U R : ℝ) (hK : 0 < cm + U) (hR : 0 < R) :
    1 - n / ((cm + U) * R) = 0 ↔ R = n / (cm + U) := by
  constructor
  · intro h
    have : n / ((cm + U) * R) = 1 := by linarith
    field_simp at this ⊢
    linarith
  · intro h
    have hn : n ≠ 0 := by
      intro h0
      rw [h0, zero_div] at h
      linarith
    rw [h]
    field_simp
    ring

/-- **Identities are per identity (the exit rule).** A person who uses `j` identities in turn, each with a chance of a
wrongful finding of at most `ε_W`, has a chance of a wrongful finding over them of at most `j·ε_W` (the union bound). -/
theorem identities_union {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (j : ℕ) (A : ℕ → Set Ω)
    (ε : ENNReal) (hA : ∀ i < j, μ (A i) ≤ ε) :
    μ (⋃ i ∈ Finset.range j, A i) ≤ j * ε := by
  calc μ (⋃ i ∈ Finset.range j, A i) ≤ ∑ i ∈ Finset.range j, μ (A i) := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range j, ε := Finset.sum_le_sum fun i hi => hA i (Finset.mem_range.mp hi)
    _ = j * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The stakes margin (Risk aversion).** Value a plan at `(1 − P)·(V + B)`, with `V > 0` and work worth between `0` and
`B_max`. A plan whose chance exceeds another's by more than `B_max/V` is worth strictly less, whatever the two plans'
work: no plan whose chance exceeds the least by more than `B_max/V` is chosen. -/
theorem stakes_margin (V Bmax B B' P P' : ℝ) (hV : 0 < V) (hB : 0 ≤ B) (hBm : B ≤ Bmax) (hB'0 : 0 ≤ B')
    (hB' : B' ≤ Bmax) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hgap : P + Bmax / V < P') :
    (1 - P') * (V + B') < (1 - P) * (V + B) := by
  have hBV : Bmax / V * V = Bmax := div_mul_cancel₀ Bmax hV.ne'
  have hΔ : Bmax < (P' - P) * V := by nlinarith
  have hm : 0 ≤ Bmax / V := div_nonneg (le_trans hB hBm) hV.le
  rcases le_total B B' with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hP0 (sub_nonneg.mpr h), mul_nonneg (by linarith : 0 ≤ P' - P) hB'0]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - P) (sub_nonneg.mpr h),
      mul_nonneg (by linarith : 0 ≤ P' - P) hB'0]

/-- **Who runs refused work: the outside's potency (Proposition 10.7).** With an outside potency `γ_out > 0`, the first
comparison `γ_out·λ ≥ γ·ῑ` holds exactly when `λ ≥ (γ/γ_out)·ῑ`: the switch for `λ_A` scales by `γ/γ_out`. -/
theorem switch_scales (γ γo ib lam : ℝ) (hγo : 0 < γo) : γ * ib ≤ γo * lam ↔ γ / γo * ib ≤ lam := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hγo, mul_comm lam]

/-- **Removal is a refusal that lasts.** A party's adversarial term `γ·(ῑ·e + λ̄·(D − e))` falls as its service rises
when `λ̄ > ῑ` (and `γ ≥ 0`): more service never raises it, so removal, which sets the service to zero, never lowers it. -/
theorem adversarial_term_falls (γ ib lam D e e' : ℝ) (hγ : 0 ≤ γ) (hlam : ib < lam) (hee : e ≤ e') :
    γ * (ib * e' + lam * (D - e')) ≤ γ * (ib * e + lam * (D - e)) := by
  have : (ib * e' + lam * (D - e')) ≤ (ib * e + lam * (D - e)) := by nlinarith
  exact mul_le_mul_of_nonneg_left this hγ

/-- **A composite's chance: the ratio of steps and the last authorizer (Prices that follow).** With
`P(k) = C(S, k)/C(N, k)`, `k ≤ S < N`: `P(k + 1) = P(k)·(S − k)/(N − k)`, and `P(S + 1) = 0`, so authorizers are added
until `P(k) = 0` at `k = S + 1`. -/
theorem composite_ratio (S N k : ℕ) (hk : k ≤ S) (hSN : S < N) :
    (S.choose (k + 1) : ℝ) / N.choose (k + 1) =
        (S.choose k : ℝ) / N.choose k * (((S : ℝ) - k) / ((N : ℝ) - k)) ∧
      (S.choose (S + 1) : ℝ) / N.choose (S + 1) = 0 := by
  refine ⟨?_, by rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self S)]; simp⟩
  have hS := Nat.choose_succ_right_eq S k
  have hN := Nat.choose_succ_right_eq N k
  have hkN : k < N := lt_of_le_of_lt hk hSN
  have hS' : (S.choose (k + 1) : ℝ) * (k + 1) = S.choose k * ((S : ℝ) - k) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hS
    push_cast [Nat.cast_sub hk] at this
    exact this
  have hN' : (N.choose (k + 1) : ℝ) * (k + 1) = N.choose k * ((N : ℝ) - k) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hN
    push_cast [Nat.cast_sub hkN.le] at this
    exact this
  have hNk : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkN.le
  have hNk1 : (0 : ℝ) < N.choose (k + 1) := by exact_mod_cast Nat.choose_pos hkN
  have hNkR : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) < N := by exact_mod_cast hkN
    linarith
  rw [div_mul_div_comm, div_eq_div_iff hNk1.ne' (mul_pos hNk hNkR).ne']
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  apply mul_right_cancel₀ hk1.ne'
  calc (S.choose (k + 1) : ℝ) * (N.choose k * ((N : ℝ) - k)) * (k + 1)
      = (S.choose (k + 1) * (k + 1)) * (N.choose k * ((N : ℝ) - k)) := by ring
    _ = (S.choose k * ((S : ℝ) - k)) * (N.choose (k + 1) * (k + 1)) := by rw [hS', ← hN']
    _ = (S.choose k : ℝ) * ((S : ℝ) - k) * N.choose (k + 1) * (k + 1) := by ring

/-- **The marginal values of the two channels (after Proposition 10.9).** In the mixed case of 10.9(b) with a common
share `λ` (`λ_A = λ_H = λ`) and the partition fixed (parties `Z` with `a_p ≤ 0` served, `Mid` with `0 < a_p < Δ_λ`
served, the `b` parties of `Ref` refused, `U° = Σ_Z u° + Σ_Mid u° + Σ_Ref u°`), and `S > 0`, the closed form
`H* = m·γ·λ + λ·U° + Σ_Z a_p − (γ·(λ − ῑ)·(m − b) − Σ_Mid a_p)` with `a_p = u_p − λ·u°_p` is affine in `(ῑ, λ)` with
`∂H*/∂ῑ = γ·(m − b)` and `∂H*/∂λ = γ·b + Σ_Ref u°_p`. -/
theorem channel_margins (Z Mid Ref : Finset ι) (m b g ib ib' lam lam' Uo : ℝ) (u uo : ι → ℝ)
    (hUo : Uo = ∑ p ∈ Z, uo p + ∑ p ∈ Mid, uo p + ∑ p ∈ Ref, uo p) :
    (m * g * lam' + lam' * Uo + ∑ p ∈ Z, (u p - lam' * uo p) -
        (g * (lam' - ib') * (m - b) - ∑ p ∈ Mid, (u p - lam' * uo p))) -
      (m * g * lam + lam * Uo + ∑ p ∈ Z, (u p - lam * uo p) -
        (g * (lam - ib) * (m - b) - ∑ p ∈ Mid, (u p - lam * uo p))) =
      g * (m - b) * (ib' - ib) + (g * b + ∑ p ∈ Ref, uo p) * (lam' - lam) := by
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hUo]
  ring

/-! ## G. The least point located, and the numbers of Section 10 -/

/-- (helper) Below a level `δ'` with `δ' < (G/n)·(δ'/6)^{1/n}`, every level gives a strictly larger bound. -/
theorem zeroPass_below (K G : ℝ) (n : ℕ) (hG : 0 < G) (hn : 0 < n) (δ' : ℝ) (hδ' : 0 < δ')
    (hlo : δ' < G / n * (δ' / 6) ^ ((1 : ℝ) / n)) :
    ∀ δ : ℝ, 0 ≤ δ → δ < δ' → zeroPassBound K G n δ' < zeroPassBound K G n δ := by
  intro δ hδ hδδ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set r : ℝ := 1 / n with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hnR]; exact_mod_cast hn
  have hq0 : 0 ≤ (δ' / 6) ^ r := Real.rpow_nonneg (by positivity) _
  unfold zeroPassBound
  rw [← hr]
  have hmul : (δ / 6) ^ r = (δ' / 6) ^ r * (δ / δ') ^ r := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have hbern : (δ / δ') ^ r ≤ 1 + r * (δ / δ' - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := δ / δ' - 1) (by
      have : 0 ≤ δ / δ' := by positivity
      linarith) hr0.le hr1
    simpa using this
  have hGr : G * r = G / n := by rw [hr]; ring
  have key : G * ((δ' / 6) ^ r - (δ / 6) ^ r) ≥ G / n * (δ' / 6) ^ r * (δ' - δ) / δ' := by
    rw [hmul]
    have h1 : (δ' / 6) ^ r * (δ / δ') ^ r ≤ (δ' / 6) ^ r * (1 + r * (δ / δ' - 1)) :=
      mul_le_mul_of_nonneg_left hbern hq0
    have h2 : G * ((δ' / 6) ^ r - (δ' / 6) ^ r * (1 + r * (δ / δ' - 1))) =
        G / n * (δ' / 6) ^ r * (δ' - δ) / δ' := by
      rw [← hGr]; field_simp; ring
    nlinarith
  have h3 : G / n * (δ' / 6) ^ r * (δ' - δ) / δ' > δ' - δ := by
    rw [gt_iff_lt, lt_div_iff₀ hδ']
    nlinarith
  linarith

/-- (helper) Above a level `δ''` with `(G/n)·(δ''/6)^{1/n} < δ''`, every level gives a strictly larger bound. -/
theorem zeroPass_above (K G : ℝ) (n : ℕ) (hG : 0 < G) (hn : 0 < n) (δ'' : ℝ) (hδ'' : 0 < δ'')
    (hhi : G / n * (δ'' / 6) ^ ((1 : ℝ) / n) < δ'') :
    ∀ δ : ℝ, δ'' < δ → zeroPassBound K G n δ'' < zeroPassBound K G n δ := by
  intro δ hδδ
  have hδ : 0 < δ := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set r : ℝ := 1 / n with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hnR]; exact_mod_cast hn
  have hq0 : 0 ≤ (δ'' / 6) ^ r := Real.rpow_nonneg (by positivity) _
  unfold zeroPassBound
  rw [← hr]
  have hmul : (δ / 6) ^ r = (δ'' / 6) ^ r * (δ / δ'') ^ r := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have hbern : (δ / δ'') ^ r ≤ 1 + r * (δ / δ'' - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := δ / δ'' - 1) (by
      have : 0 ≤ δ / δ'' := by positivity
      linarith) hr0.le hr1
    simpa using this
  have hGr : G * r = G / n := by rw [hr]; ring
  have key : G * ((δ / 6) ^ r - (δ'' / 6) ^ r) ≤ G / n * (δ'' / 6) ^ r * (δ - δ'') / δ'' := by
    rw [hmul]
    have h1 : (δ'' / 6) ^ r * (δ / δ'') ^ r ≤ (δ'' / 6) ^ r * (1 + r * (δ / δ'' - 1)) :=
      mul_le_mul_of_nonneg_left hbern hq0
    have h2 : G * ((δ'' / 6) ^ r * (1 + r * (δ / δ'' - 1)) - (δ'' / 6) ^ r) =
        G / n * (δ'' / 6) ^ r * (δ - δ'') / δ'' := by
      rw [← hGr]; field_simp; ring
    nlinarith
  have h3 : G / n * (δ'' / 6) ^ r * (δ - δ'') / δ'' < δ - δ'' := by
    rw [div_lt_iff₀ hδ'']
    nlinarith
  linarith

/-- **Where the least point lies (the confidence level).** With `G > 0` and `n > 0`: if `lo > 0` has
`lo < (G/n)·(lo/6)^{1/n}` and `hi > 0` has `(G/n)·(hi/6)^{1/n} < hi`, every least point of the bound over `δ ≥ 0` lies in
`[lo, hi]`. -/
theorem zeroPass_brackets (K G : ℝ) (n : ℕ) (hG : 0 < G) (hn : 0 < n) (lo hi : ℝ) (hlo0 : 0 < lo) (hhi0 : 0 < hi)
    (hlo : lo < G / n * (lo / 6) ^ ((1 : ℝ) / n)) (hhi : G / n * (hi / 6) ^ ((1 : ℝ) / n) < hi) :
    ∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ → zeroPassBound K G n δs ≤ zeroPassBound K G n δ) → lo ≤ δs ∧ δs ≤ hi := by
  intro δs hδs hmin
  constructor
  · by_contra h
    push Not at h
    have := zeroPass_below K G n hG hn lo hlo0 hlo δs hδs h
    linarith [hmin lo hlo0.le]
  · by_contra h
    push Not at h
    have := zeroPass_above K G n hG hn hi hhi0 hhi δs h
    linarith [hmin hi hhi0.le]

/-- (helper) `c < y^{1/n}` from `c^n < y`. -/
theorem lt_rpow_of_pow_lt (c y : ℝ) (n : ℕ) (hn : 0 < n) (hc : 0 ≤ c) (h : c ^ n < y) :
    c < y ^ ((1 : ℝ) / n) := by
  have e := Real.pow_rpow_inv_natCast hc hn.ne'
  rw [one_div]
  calc c = (c ^ n) ^ ((n : ℝ)⁻¹) := e.symm
    _ < y ^ ((n : ℝ)⁻¹) := Real.rpow_lt_rpow (pow_nonneg hc n) h (by positivity)

/-- (helper) `y^{1/n} < c` from `y < c^n`. -/
theorem rpow_lt_of_lt_pow (c y : ℝ) (n : ℕ) (hn : 0 < n) (hc : 0 ≤ c) (hy : 0 ≤ y) (h : y < c ^ n) :
    y ^ ((1 : ℝ) / n) < c := by
  have e := Real.pow_rpow_inv_natCast hc hn.ne'
  rw [one_div]
  calc y ^ ((n : ℝ)⁻¹) < (c ^ n) ^ ((n : ℝ)⁻¹) := Real.rpow_lt_rpow hy h (by positivity)
    _ = c := e

/-- **The worked least points (the confidence level, `examples/level.py`).** Section 10's inputs (`γ = 1/1000`, `m = 6`,
unit demand, `ρ_A = 77/500`, `k = 2`, `866` plants planned, no pass): the potency-weighted adversarial exposure the
bound covers is `G = T·γ·m·(1 − ρ_A²)`. The design's bound `K + G·(1 − (δ/6)^{1/866}) + δ` has a least point, and every
least point lies in `[6.65 × 10⁻⁴, 6.74 × 10⁻⁴]` for a report of `100` rounds and in `[6.65 × 10⁻³, 6.74 × 10⁻³]` for
`1,000`: the paper's `6.7 × 10⁻⁴` and `6.7 × 10⁻³` (the script's `6.693 × 10⁻⁴` and `6.711 × 10⁻³`; `G/n` itself is
`6.764 × 10⁻⁴`, which would print as `6.8 × 10⁻⁴`). -/
theorem worked_least_points (K : ℝ) :
    (∃ δs : ℝ, 0 ≤ δs ∧ ∀ δ : ℝ, 0 ≤ δ →
      zeroPassBound K (100 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δs ≤
        zeroPassBound K (100 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δ) ∧
    (∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ →
      zeroPassBound K (100 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δs ≤
        zeroPassBound K (100 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δ) →
      665 / 10 ^ 6 ≤ δs ∧ δs ≤ 674 / 10 ^ 6) ∧
    (∃ δs : ℝ, 0 ≤ δs ∧ ∀ δ : ℝ, 0 ≤ δ →
      zeroPassBound K (1000 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δs ≤
        zeroPassBound K (1000 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δ) ∧
    (∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ →
      zeroPassBound K (1000 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δs ≤
        zeroPassBound K (1000 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δ) →
      665 / 10 ^ 5 ≤ δs ∧ δs ≤ 674 / 10 ^ 5) := by
  have hn : (0 : ℕ) < 866 := by norm_num
  have e1 : ((866 : ℕ) : ℝ) = 866 := by norm_num
  -- the brackets, from `c^866` against `δ/6`
  have l1 := lt_rpow_of_pow_lt (4947 / 5000) (665 / 10 ^ 6 / 6) 866 hn (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have u1 := rpow_lt_of_lt_pow (9897 / 10000) (674 / 10 ^ 6 / 6) 866 hn (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have l2 := lt_rpow_of_pow_lt (984 / 1000) (665 / 10 ^ 5 / 6) 866 hn (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have u2 := rpow_lt_of_lt_pow (9935 / 10000) (674 / 10 ^ 5 / 6) 866 hn (by norm_num) (by norm_num)
    (by set_option exponentiation.threshold 2000 in norm_num)
  have hG1 : (0 : ℝ) < 100 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2) := by norm_num
  have hG2 : (0 : ℝ) < 1000 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2) := by norm_num
  have ex1 := (zeroPass_least_point K _ 866 hG1 hn (by rw [e1]; norm_num)).2.1
  have ex2 := (zeroPass_least_point K _ 866 hG2 hn (by rw [e1]; norm_num)).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨δs, h0, _, h⟩ := ex1; exact ⟨δs, h0, h⟩
  · apply zeroPass_brackets K _ 866 hG1 hn _ _ (by norm_num) (by norm_num)
    · rw [e1]; nlinarith [l1]
    · rw [e1]; nlinarith [u1, Real.rpow_nonneg (show (0 : ℝ) ≤ 674 / 10 ^ 6 / 6 by norm_num) ((1 : ℝ) / (866 : ℕ))]
  · obtain ⟨δs, h0, _, h⟩ := ex2; exact ⟨δs, h0, h⟩
  · apply zeroPass_brackets K _ 866 hG2 hn _ _ (by norm_num) (by norm_num)
    · rw [e1]; nlinarith [l2]
    · rw [e1]; nlinarith [u2, Real.rpow_nonneg (show (0 : ℝ) ≤ 674 / 10 ^ 5 / 6 by norm_num) ((1 : ℝ) / (866 : ℕ))]

/-- (helper) `ln 2` within `5 × 10⁻¹⁰`. -/
theorem log_two_bounds : 0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

/-- (helper) `ln(1 − x)` from the series, for `|x| < 1`. -/
theorem log_one_sub_bounds (x : ℝ) (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|) ≤ Real.log (1 - x) ∧
      Real.log (1 - x) ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- **Records from the absence of severe harm (step 1 of the round, `examples/record_exposure.py`).** At
`δ_p = δ/(2p(p+1))` with `δ = 1/1000` and `u = 10⁻⁷`, the exposure `ln(1/δ_p)/u` is `ln 4000·10⁷ ∈
[8.29395 × 10⁷, 8.29405 × 10⁷)` for the first party (`8.2940 × 10⁷`, about `8.3 × 10⁷`) and `ln 20,200,000·10⁷ ∈
[1.68205 × 10⁸, 1.68215 × 10⁸)` for the hundredth (`1.6821 × 10⁸`, about `1.7 × 10⁸`). -/
theorem worked_record_exposure :
    (1 / 1000 : ℝ) / (2 * 1 * (1 + 1)) = 1 / 4000 ∧ (1 / 1000 : ℝ) / (2 * 100 * (100 + 1)) = 1 / 20200000 ∧
      (82939500 : ℝ) ≤ Real.log 4000 / (1 / 10 ^ 7) ∧ Real.log 4000 / (1 / 10 ^ 7) < 82940500 ∧
      (168205000 : ℝ) ≤ Real.log 20200000 / (1 / 10 ^ 7) ∧ Real.log 20200000 / (1 / 10 ^ 7) < 168215000 := by
  obtain ⟨l2, u2⟩ := log_two_bounds
  have e4000 : Real.log 4000 = 12 * Real.log 2 + Real.log (1 - 3 / 128) := by
    rw [← Real.log_rpow two_pos, ← Real.log_mul (by positivity) (by norm_num)]
    norm_num
  have e202 : Real.log 20200000 = 24 * Real.log 2 + Real.log (1 - (-(3422784 / 16777216))) := by
    rw [← Real.log_rpow two_pos, ← Real.log_mul (by positivity) (by norm_num)]
    norm_num
  obtain ⟨a1, a2⟩ := log_one_sub_bounds (3 / 128) (by norm_num [abs_of_pos]) 5
  obtain ⟨b1, b2⟩ := log_one_sub_bounds (-(3422784 / 16777216)) (by norm_num [abs_of_pos]) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a1 a2 b1 b2
  norm_num [abs_of_pos] at a1 a2 b1 b2
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    · rw [div_eq_mul_inv]; norm_num; first | rw [e4000] | rw [e202]
      linarith

/-- **The proportional rule's figure (Proposition 10.3(c), the caption).** In the worked round, a party demanding `1`
with a record of `10⁻⁷`, when the others state `1000`, is served within `5 × 10⁻⁶` of `0.00029` (`0.000290535`). -/
theorem worked_caption_proportional (c a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (ha : a = 9 / 100000) :
    |a / (c * 6 * 1000 + (89 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * 1000 + 1 / 10 ^ 7) - 29 / 100000| ≤
      1 / 200000 := by
  subst hc ha
  rw [abs_le]; constructor <;> norm_num

/-- **The worked tie and the box, the one-party examples (Proposition 10.7).** One party, unit demand, `m = 1`,
`γ = 1/10`, `ῑ = 1/2`, `λ = 1`, `u = 1/5`, `u° = 0`: serving all has `H_λ = 1/4`, refusing all `1/10`
(`examples/refused_own_hazard.py`): a party whose work is more hazardous inside is not covered by 10.7(b). -/
theorem worked_refused_own_hazard :
    riskHazard 1 (1 / 10) (1 / 2) (fun _ : Fin 1 => 1) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 1) (fun _ => 1) =
        1 / 4 ∧
      riskHazard 1 (1 / 10) (1 / 2) (fun _ : Fin 1 => 1) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 1) (fun _ => 0) =
        1 / 10 := by
  constructor <;> rw [Rule.riskHazard_fin1] <;> norm_num

/-- **The switch of Proposition 10.7(d) in the worked round.** With `u° = u`, `U = 1.09 × 10⁻⁴`, `m·γ = 6/1000`, the switch
`λ* = (m·γ·ῑ + U)/(m·γ + U°)` is `0.0507` at two authorizers (`ῑ = 0.0335`; about `1.5·ῑ`) and `0.0312` at three
(`ῑ = 0.0136`); `m·γ·ῑ = 2.0 × 10⁻⁴`; at a common `λ = 0.04` refusing all has `2.44 × 10⁻⁴` and serving all
`3.10 × 10⁻⁴`. -/
theorem worked_switch (i2 i3 U : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hi3 : i3 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3) (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) :
    U = 109 / 10 ^ 6 ∧
      |(6 / 1000 * i2 + U) / (6 / 1000 + U) - 507 / 10000| ≤ 1 / 20000 ∧
      |(6 / 1000 * i3 + U) / (6 / 1000 + U) - 312 / 10000| ≤ 1 / 20000 ∧
      |(6 / 1000 * i2 + U) / (6 / 1000 + U) / i2 - 3 / 2| ≤ 1 / 20 ∧
      |6 / 1000 * i2 - 2 / 10 ^ 4| ≤ 1 / 10 ^ 5 ∧
      |4 / 100 * (6 / 1000 + U) - 244 / 10 ^ 6| ≤ 1 / 200000 ∧
      |6 / 1000 * i2 + U - 310 / 10 ^ 6| ≤ 1 / 200000 ∧
      4 / 100 * (6 / 1000 + U) < 6 / 1000 * i2 + U := by
  subst hi2 hi3 hU
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **The worked removal (Proposition 10.5, `examples/removal.py`, `k = 2`, `T = 100`, `M = m_P = 5`).** The panel of
`12` judges finding against at `10` or more has power `g = (1 − 10⁻⁴)·P[Bin(12, 423/500) ≥ 10]`, and with every refusal
referred `κ = (1 − ῑ)·g`. Then: the break-even horizon `M/(m_P·κ)` is `1.43` rounds; removal's level
`L/(T·D_R + M·c/κ)` is `0.621` with the unlinked unit open, `0.808` with it closed, and `0.155` with the room of ten
newcomers; with `U = 0`, no room and the unlinked unit closed, the whole allowance buys `θ_R = L·κ/(c·(M − L)) = 37.6`,
full service costs the one-time charge `M·c/(c + κ) = 2.4 × 10⁻⁴`, and the ledger alone gives `L/(c·m) = 44.8` rounds
(`44` whole rounds); laundering returns the common level to `(1 − once/L)·L/(T·(c·m + U)) = 0.283`; holding the
per-round class below the common level costs `(c·6 + 6·10⁻⁷)/((U − 10⁻⁷)/99) = 183` units of removal-backed work per
unit of its level. -/
theorem worked_removal_levels (i2 c U g κ : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hc : c = 1 / 1000 * i2) (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))
    (hg : g = (1 - 1 / 10 ^ 4) * ((Nat.choose 12 10 : ℝ) * (423 / 500) ^ 10 * (77 / 500) ^ 2 +
      (Nat.choose 12 11 : ℝ) * (423 / 500) ^ 11 * (77 / 500) + (423 / 500) ^ 12))
    (hκ : κ = (1 - i2) * g) :
    |5 / (5 * κ) - 143 / 100| ≤ 1 / 200 ∧
      |9 / 1000 / (100 * (c * 1 + U) + 5 * c / κ) - 621 / 1000| ≤ 1 / 2000 ∧
      |9 / 1000 / (100 * U + 5 * c / κ) - 808 / 1000| ≤ 1 / 2000 ∧
      |9 / 1000 / (100 * (c * 1 + U + 10 * (c + 1 / 10 ^ 5)) + 5 * c / κ) - 155 / 1000| ≤ 1 / 2000 ∧
      |9 / 1000 * κ / (c * (5 - 9 / 1000)) - 376 / 10| ≤ 1 / 20 ∧
      |5 * c / (c + κ) - 24 / 10 ^ 5| ≤ 1 / 200000 ∧
      |9 / 1000 / (c * 6) - 448 / 10| ≤ 1 / 20 ∧
      (44 : ℝ) ≤ 9 / 1000 / (c * 6) ∧ 9 / 1000 / (c * 6) < 45 ∧
      |(1 - 5 * c / (c + κ) / (9 / 1000)) * (9 / 1000) / (100 * (c * 6 + U)) - 283 / 1000| ≤ 1 / 2000 ∧
      |(c * 6 + 6 / 10 ^ 7) / ((U - 1 / 10 ^ 7) / 99) - 183| ≤ 1 / 2 := by
  have h1210 : (Nat.choose 12 10 : ℝ) = 66 := by norm_num [Nat.choose]
  have h1211 : (Nat.choose 12 11 : ℝ) = 12 := by norm_num [Nat.choose]
  rw [h1210, h1211] at hg
  subst hi2 hc hU hg hκ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **The exit rule's windows (`examples/removal.py`, `k = 2`, `J̄ = 50`).** An honest request is refused with chance
`ψ = 1 − (99/100)²` with honest authorizers and `1 − ((94/100)·(99/100))²` with adversarial authorizers refusing at will;
the expected removal-backed window `J̄/(ψ·π_H)` is `2,513` and `373` rounds when every refusal is referred (`π_H = 1`),
and `251,256` and `37,318` rounds when referral reads evidence (`π_H = 1/100`), each within one half. With `n = 100`
parties exits run at `n/W`: `0.04` with the shorter window and `4 × 10⁻⁴` with the longer. A person framed for `10,000`
rounds at a window of `373` rounds passes through `27` identities (`26 < 10,000/W ≤ 27`). -/
theorem worked_windows :
    |50 / (1 - (99 / 100 : ℝ) ^ 2) - 2513| ≤ 1 / 2 ∧
      |50 / (1 - (94 / 100 * (99 / 100) : ℝ) ^ 2) - 373| ≤ 1 / 2 ∧
      |50 / ((1 - (99 / 100 : ℝ) ^ 2) * (1 / 100)) - 251256| ≤ 1 / 2 ∧
      |50 / ((1 - (94 / 100 * (99 / 100) : ℝ) ^ 2) * (1 / 100)) - 37318| ≤ 1 / 2 ∧
      |100 / (50 / (1 - (99 / 100 : ℝ) ^ 2)) - 4 / 100| ≤ 1 / 200 ∧
      |100 / (50 / ((1 - (99 / 100 : ℝ) ^ 2) * (1 / 100))) - 4 / 10 ^ 4| ≤ 1 / 20000 ∧
      (26 : ℝ) < 10000 / (50 / (1 - (94 / 100 * (99 / 100) : ℝ) ^ 2)) ∧
      10000 / (50 / (1 - (94 / 100 * (99 / 100) : ℝ) ^ 2)) ≤ 27 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **A floor that falls (the bottleneck alone buys time).** For a floor `q > 0` falling by a constant factor `ρ ∈ [0, 1)`,
the total `Σ_t q·ρ^t` is within `L > 0` exactly when the fall `1 − ρ` is at least `q/L`. In the example (`q = 6 × 10⁻⁵`,
`L = 9/1000`) that is a fall of at least `1/150 ≈ 0.67%` a round, which halves the floor every `104` rounds
(`(149/150)^104 ≤ 1/2 < (149/150)^103`); within `1/10` (`L = 1/10 − 1/1000`) a fall of `0.061%`; a floor held at `q` for
`100` rounds and then removed spends `0.006` of the `0.009`. -/
theorem worked_floor_falls (q L ρ : ℝ) (hq : 0 < q) (hL : 0 < L) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' t : ℕ, q * ρ ^ t ≤ L ↔ q / L ≤ 1 - ρ) ∧
      (6 / 10 ^ 5 : ℝ) / (9 / 1000) = 1 / 150 ∧ |(1 / 150 : ℝ) - 67 / 10000| ≤ 1 / 20000 ∧
      (149 / 150 : ℝ) ^ 104 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (149 / 150) ^ 103 ∧
      |(6 / 10 ^ 5 : ℝ) / (1 / 10 - 1 / 1000) - 61 / 10 ^ 5| ≤ 1 / 200000 ∧
      100 * (6 / 10 ^ 5 : ℝ) = 6 / 1000 := by
  have hs : ∑' t : ℕ, q * ρ ^ t = q / (1 - ρ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  refine ⟨?_, by norm_num, by rw [abs_le]; constructor <;> norm_num, by norm_num, by norm_num,
    by rw [abs_le]; constructor <;> norm_num, by norm_num⟩
  rw [hs, div_le_iff₀ (by linarith), div_le_iff₀ hL]
  constructor <;> intro h <;> nlinarith

/-- **More crossing times and the certificate's time (Proposition 10.8, `examples/horizon_labels.py`).** If the six
parties' harms coincide (`q = 10⁻⁵`) the chance of a harm first reaches `1/10` at `10,536` rounds; if the units harm
independently in a blind round (`q = (1/100)·(1 − (999/1000)^6)`) it first reaches `1/2` at `11,582`. At the charge of
two authorizers, `m·γ·ῑ + U`, the certified total `L = 9/1000` is spent in `29` whole rounds (`29.04`). -/
theorem worked_crossings_more (i2 U : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) :
    ((1 - 1 / 100000 : ℝ) ^ 10536 ≤ 9 / 10 ∧ (9 / 10 : ℝ) < (1 - 1 / 100000) ^ 10535) ∧
      ((1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6) : ℝ) ^ 11582 ≤ 1 / 2 ∧
        (1 / 2 : ℝ) < (1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6)) ^ 11581) ∧
      (29 : ℝ) ≤ 9 / 1000 / (6 / 1000 * i2 + U) ∧ 9 / 1000 / (6 / 1000 * i2 + U) < 30 := by
  subst hi2 hU
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by norm_num, by norm_num⟩ <;>
    (set_option exponentiation.threshold 20000 in norm_num)

/-- **What a level fixed away from the least point costs, in the worked report (the confidence level).** With the
script's least point `δ* = 6.693 × 10⁻⁴` and 100-round bound `2.1023 × 10⁻²` (`examples/level.py`), the cost
`δ*·(x − 1 − ln x)` of a level fixed at `x` times the least point is under `1%` of the bound at `x = 1/2` and `x = 2`,
`4.5%` at `x = 1/10` and `21%` at `x = 10`. -/
theorem worked_commit_costs :
    6693 / 10 ^ 7 * (1 / 2 - 1 - Real.log (1 / 2)) / (21023 / 10 ^ 6) < 1 / 100 ∧
      6693 / 10 ^ 7 * (2 - 1 - Real.log 2) / (21023 / 10 ^ 6) < 1 / 100 ∧
      |6693 / 10 ^ 7 * (1 / 10 - 1 - Real.log (1 / 10)) / (21023 / 10 ^ 6) - 45 / 1000| ≤ 1 / 2000 ∧
      |6693 / 10 ^ 7 * (10 - 1 - Real.log 10) / (21023 / 10 ^ 6) - 21 / 100| ≤ 1 / 200 := by
  obtain ⟨l2, u2⟩ := log_two_bounds
  have e10 : Real.log 10 = 3 * Real.log 2 + Real.log (1 - (-(1 / 4))) := by
    rw [← Real.log_rpow two_pos, ← Real.log_mul (by positivity) (by norm_num)]
    norm_num
  obtain ⟨a1, a2⟩ := log_one_sub_bounds (-(1 / 4)) (by norm_num [abs_of_pos]) 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a1 a2
  norm_num [abs_of_pos] at a1 a2
  have hh : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have ht : Real.log (1 / 10) = -Real.log 10 := by rw [one_div, Real.log_inv]
  rw [hh, ht, e10]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith
  · rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; nlinarith
  · rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; nlinarith

/-- **A composite's steps (Prices that follow, `examples/spillover.py`, part I).** With `6` of `20` roles held,
`P(k) = C(6, k)/C(20, k)` falls from `k = 1` in steps `0.221`, `0.061`, `0.0144` and `0.0027` (the third is
`0.014448`, which the script prints as `0.01445`; it rounds to `0.0144`, not `0.0145`). -/
theorem worked_composite_steps :
    |((Nat.choose 6 1 : ℝ) / Nat.choose 20 1 - Nat.choose 6 2 / Nat.choose 20 2) - 221 / 1000| ≤ 1 / 2000 ∧
      |((Nat.choose 6 2 : ℝ) / Nat.choose 20 2 - Nat.choose 6 3 / Nat.choose 20 3) - 61 / 1000| ≤ 1 / 2000 ∧
      |((Nat.choose 6 3 : ℝ) / Nat.choose 20 3 - Nat.choose 6 4 / Nat.choose 20 4) - 144 / 10000| ≤ 1 / 20000 ∧
      |((Nat.choose 6 3 : ℝ) / Nat.choose 20 3 - Nat.choose 6 4 / Nat.choose 20 4) - 1445 / 100000| ≤ 1 / 200000 ∧
      |((Nat.choose 6 4 : ℝ) / Nat.choose 20 4 - Nat.choose 6 5 / Nat.choose 20 5) - 27 / 10000| ≤ 1 / 20000 := by
  have c1 : (Nat.choose 6 1 : ℝ) = 6 := by norm_num [Nat.choose]
  have c2 : (Nat.choose 6 2 : ℝ) = 15 := by norm_num [Nat.choose]
  have c3 : (Nat.choose 6 3 : ℝ) = 20 := by norm_num [Nat.choose]
  have c4 : (Nat.choose 6 4 : ℝ) = 15 := by norm_num [Nat.choose]
  have c5 : (Nat.choose 6 5 : ℝ) = 6 := by norm_num [Nat.choose]
  have d1 : (Nat.choose 20 1 : ℝ) = 20 := by norm_num [Nat.choose]
  have d2 : (Nat.choose 20 2 : ℝ) = 190 := by norm_num [Nat.choose]
  have d3 : (Nat.choose 20 3 : ℝ) = 1140 := by norm_num [Nat.choose]
  have d4 : (Nat.choose 20 4 : ℝ) = 4845 := by norm_num [Nat.choose]
  have d5 : (Nat.choose 20 5 : ℝ) = 15504 := by norm_num [Nat.choose]
  rw [c1, c2, c3, c4, c5, d1, d2, d3, d4, d5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **Measuring who runs refused work: the widths (Who runs refused work).** With a fifth of refusals unresolved, tracing
that leaves `1/100` of the traced unresolved leaves a width `v·v₂ = 0.002`, below the target `0.0031`, and tracing that
leaves `1/20` leaves `0.01`, above it. -/
theorem worked_trace_widths :
    (1 / 5 : ℝ) * (1 / 100) = 2 / 1000 ∧ (2 / 1000 : ℝ) < 31 / 10000 ∧ (1 / 5 : ℝ) * (1 / 20) = 1 / 100 ∧
      (31 / 10000 : ℝ) < 1 / 100 := by
  norm_num

end

end Veil.RoundII
