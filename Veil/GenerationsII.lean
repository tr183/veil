import Veil.LevelsII
import Veil.Gate

/-!
veil: release 47, Sections 8 ("Generations"), 4 ("What a gate can enforce") and 9 ("Entry, restriction, and
incentives") in Lean. PROOFS, 9 December 2026.
Helper lemmas carry docstrings beginning `(helper)`. Claims of these sections that are mathematics and that no earlier
release states. Section 8, which factor to buy (after Proposition 8.4): the least cost with stocks held at their
starting levels (`held_margin_least`) and its linear form, the rule `v_i·y_i = max(v_i·y_{i,0}, μ)`
(`linear_held_least`); the level `μ` that meets a target exists (`rule_level_exists`); the bound of Proposition 8.4 is
reached exactly when no starting spending is above `μ` (`rule_bound_iff`); with continuous increasing costs a least-cost
choice exists (`least_cost_exists`), meets the target exactly when costs rise strictly (`least_cost_meets`), and
satisfies the conditions of the rule (`least_cost_conditions`); the worked stocks (`worked_spread_rule`). Section 8,
what evidence allows: Section 10's work lasts fewer than `32,680` rounds (`worked_evidence_fewer`,
`evidence_rounds_fewer`); a bound with a chance device of its own lies outside Proposition 8.3(a) (`coin_bound_valid`);
`8,000` clean attempts certify at best `1.09·10⁻³` (`worked_attempts_bound`). Section 8, other claims: a level at its
limit at both ends of a round can peak above it, and a bound on its rate of rise holds it (`peak_within_round`); potency
capped at `1` (`capped_potency_sum`); four small worked examples (`worked_small_examples`). Section 4: a class whose
harmful and useful requests share their observed law passes the same share of each (`shared_law_same_share`). Section
9: the one-time cap of lifetime funds grows with the deposit (`one_time_cap_grows`); parties who leave raise the cap of
those who stay (`leavers_raise_cap`). `Veil.GenerationsIIB` holds the worked numbers of efficiency, the trend at
constant use and Table 8.1.
-/

open scoped BigOperators
open Filter Topology

namespace Veil.GenerationsII

open Veil

/-! ## Which factor to buy (Section 8, after Proposition 8.4) -/

/-- (helper) A cost linear in the stock, `x ↦ v·x`, is convex on `(0, ∞)`. -/
theorem linear_convexOn (v : ℝ) : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => v * x) := by
  refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ => ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq (by ring_nf)

/-- (helper) The tangent step in proportional form: `d·(y − x) = (x·d)·(y/x − 1)` for `x ≠ 0`. -/
theorem tangent_form (d x y : ℝ) (hx : x ≠ 0) : d * (y - x) = (x * d) * (y / x - 1) := by
  have h : y / x * x = y := by field_simp
  linear_combination (-d) * h

/-- **The least cost with stocks held at their starting levels (Section 8, after Proposition 8.4, "Which factor to
buy").** Let factor `i`'s stock `y i ≥ y0 i > 0` cost `C i (y i)`, with `C i` convex on `(0, ∞)` and differentiable at
`y* i ≥ y0 i`. If every factor raised above its starting stock has the same `y* i·C i'(y* i) = μ ≥ 0`, and every factor
held at its starting stock has `y* i·C i'(y* i) ≥ μ`, then `y*` costs no more than any stocks `y ≥ y0` whose product is
at least that of `y*`. -/
theorem held_margin_least {F : ℕ} (C : Fin F → ℝ → ℝ) (hC : ∀ i, ConvexOn ℝ (Set.Ioi 0) (C i))
    (y0 ystar y : Fin F → ℝ) (hy0 : ∀ i, 0 < y0 i) (hys : ∀ i, y0 i ≤ ystar i) (hy : ∀ i, y0 i ≤ y i)
    (μ : ℝ) (hμ : 0 ≤ μ) (hdiff : ∀ i, DifferentiableAt ℝ (C i) (ystar i))
    (hup : ∀ i, y0 i < ystar i → ystar i * deriv (C i) (ystar i) = μ)
    (hheld : ∀ i, ystar i = y0 i → μ ≤ ystar i * deriv (C i) (ystar i))
    (hprod : ∏ i, ystar i ≤ ∏ i, y i) :
    ∑ i, C i (ystar i) ≤ ∑ i, C i (y i) := by
  have hsp : ∀ i, 0 < ystar i := fun i => lt_of_lt_of_le (hy0 i) (hys i)
  have hyp : ∀ i, 0 < y i := fun i => lt_of_lt_of_le (hy0 i) (hy i)
  have htan : ∀ i, C i (ystar i) + μ * (y i / ystar i - 1) ≤ C i (y i) := by
    intro i
    have h := Levels.tangent_le (C i) (hC i) (ystar i) (y i) (hsp i) (hyp i) (hdiff i)
    rw [tangent_form _ _ _ (hsp i).ne'] at h
    have hcmp : μ * (y i / ystar i - 1) ≤ (ystar i * deriv (C i) (ystar i)) * (y i / ystar i - 1) := by
      rcases lt_or_eq_of_le (hys i) with hlt | heq
      · rw [hup i hlt]
      · have hge : 0 ≤ y i / ystar i - 1 := by
          rw [sub_nonneg, le_div_iff₀ (hsp i), one_mul, ← heq]
          exact hy i
        exact mul_le_mul_of_nonneg_right (hheld i heq.symm) hge
    linarith
  have hlog : ∀ i, Real.log (y i / ystar i) ≤ y i / ystar i - 1 := fun i =>
    Real.log_le_sub_one_of_pos (div_pos (hyp i) (hsp i))
  have hsumlog : 0 ≤ ∑ i, Real.log (y i / ystar i) := by
    rw [← Real.log_prod (fun i _ => (div_pos (hyp i) (hsp i)).ne')]
    apply Real.log_nonneg
    rw [Finset.prod_div_distrib, le_div_iff₀ (Finset.prod_pos fun i _ => hsp i), one_mul]
    exact hprod
  have h1 : μ * ∑ i, Real.log (y i / ystar i) ≤ ∑ i, μ * (y i / ystar i - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlog i) hμ
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htan i
  rw [Finset.sum_add_distrib] at h2
  nlinarith [mul_nonneg hμ hsumlog]

/-- (helper) The derivative of a linear cost `x ↦ v·x` is `v`. -/
theorem linear_hasDerivAt (v x : ℝ) : HasDerivAt (fun y : ℝ => v * y) v x := by
  simpa using (hasDerivAt_id' x).const_mul v

/-- **The rule for choosing what to fund, at linear prices (Section 8, after Proposition 8.4, "Which factor to
buy").** Let stock `i` cost `v i > 0` a unit and start at `y0 i > 0`, and let `μ ≥ 0`. The stocks `y*` with
`v i·y* i = max(v i·y0 i, μ)` (equal spending `μ` on every stock raised above its start, and a stock whose starting
spending is above `μ` left where it is) cost no more than any stocks `y ≥ y0` whose product is at least that of `y*`. -/
theorem linear_held_least {F : ℕ} (v y0 ystar y : Fin F → ℝ) (hv : ∀ i, 0 < v i) (hy0 : ∀ i, 0 < y0 i)
    (μ : ℝ) (hμ : 0 ≤ μ) (hrule : ∀ i, v i * ystar i = max (v i * y0 i) μ) (hy : ∀ i, y0 i ≤ y i)
    (hprod : ∏ i, ystar i ≤ ∏ i, y i) :
    ∑ i, v i * ystar i ≤ ∑ i, v i * y i := by
  have hys : ∀ i, y0 i ≤ ystar i := fun i => by
    have h : v i * y0 i ≤ v i * ystar i := by rw [hrule i]; exact le_max_left _ _
    exact le_of_mul_le_mul_left h (hv i)
  have hder : ∀ i, deriv (fun x : ℝ => v i * x) (ystar i) = v i := fun i =>
    (linear_hasDerivAt (v i) (ystar i)).deriv
  refine held_margin_least (fun i x => v i * x) (fun i => linear_convexOn (v i)) y0 ystar y hy0 hys hy μ hμ
    (fun i => (linear_hasDerivAt (v i) (ystar i)).differentiableAt) ?_ ?_ hprod
  · intro i hlt
    show ystar i * deriv (fun x : ℝ => v i * x) (ystar i) = μ
    rw [hder i, mul_comm, hrule i]
    have h : v i * y0 i < v i * ystar i := mul_lt_mul_of_pos_left hlt (hv i)
    rw [hrule i] at h
    exact max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le
  · intro i _
    show μ ≤ ystar i * deriv (fun x : ℝ => v i * x) (ystar i)
    rw [hder i, mul_comm, hrule i]
    exact le_max_right _ _

/-- **The bound of Proposition 8.4 is reached only when no starting spending is above `μ` (Section 8, after
Proposition 8.4, "Which factor to buy").** Let a floor `φ₀·Π_i y_{i,0}/y_i` with `φ₀ > 0` and `F ≥ 1` factors miss a
target `0 < φ* < φ₀` at the starting stocks, and let stocks `y*` follow the rule `v i·y* i = max(v i·y0 i, μ)` and meet
the target exactly. Their cost equals the bound `F·((φ₀/φ*)·Π_i v_i·y_{i,0})^(1/F)` of Proposition 8.4 exactly when
every starting spending `v i·y0 i` is at most `μ`. -/
theorem rule_bound_iff {F : ℕ} (hF : 0 < F) (φ₀ φs : ℝ) (hφ₀ : 0 < φ₀) (hφs : 0 < φs) (hshort : φs < φ₀)
    (v y0 ystar : Fin F → ℝ) (hv : ∀ i, 0 < v i) (hy0 : ∀ i, 0 < y0 i) (μ : ℝ)
    (hrule : ∀ i, v i * ystar i = max (v i * y0 i) μ) (hmeet : φ₀ * ∏ i, (y0 i / ystar i) = φs) :
    ((F : ℝ) * (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / F) = ∑ i, v i * ystar i ↔ ∀ i, v i * y0 i ≤ μ) := by
  have hys : ∀ i, y0 i ≤ ystar i := fun i => by
    have h : v i * y0 i ≤ v i * ystar i := by rw [hrule i]; exact le_max_left _ _
    exact le_of_mul_le_mul_left h (hv i)
  obtain ⟨-, hiff⟩ := LevelsII.spread_cost_paper hF φ₀ φs hφ₀ hφs v ystar y0 hv hy0 hys hmeet.le
  rw [hiff]
  constructor
  · rintro ⟨heq, -⟩ i
    by_contra hnot
    have hlt : μ < v i * y0 i := not_le.mp hnot
    have hall : ∀ k, ystar k = y0 k := by
      intro k
      have h2 : v i * ystar i = v i * y0 i := by rw [hrule i]; exact max_eq_left hlt.le
      have h3 : μ < v k * ystar k := by rw [heq k i, h2]; exact hlt
      have h4 : v k * ystar k = v k * y0 k := by
        rw [hrule k] at h3 ⊢
        rcases le_total (v k * y0 k) μ with h | h
        · rw [max_eq_right h] at h3
          exact absurd h3 (lt_irrefl _)
        · exact max_eq_left h
      exact mul_left_cancel₀ (hv k).ne' h4
    have hone : ∏ k, (y0 k / ystar k) = 1 :=
      Finset.prod_eq_one fun k _ => by rw [hall k, div_self (hy0 k).ne']
    rw [hone, mul_one] at hmeet
    linarith
  · intro hle
    exact ⟨fun i j => by rw [hrule i, hrule j, max_eq_right (hle i), max_eq_right (hle j)], hmeet⟩

/-- **The level `μ` of the rule exists (Section 8, after Proposition 8.4, "Which factor to buy").** With `F ≥ 1`
stocks at prices `v > 0` starting at `y0 > 0` whose product falls short of a target `K`, there is a level `μ ≥ 0` at
which the stocks of the rule, `max(v i·y0 i, μ)/v i`, have product exactly `K`. -/
theorem rule_level_exists {F : ℕ} (hF : 0 < F) (v y0 : Fin F → ℝ) (hv : ∀ i, 0 < v i) (hy0 : ∀ i, 0 < y0 i)
    (K : ℝ) (hK : ∏ i, y0 i < K) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∏ i, max (v i * y0 i) μ / v i = K := by
  have hcont : Continuous (fun μ : ℝ => ∏ i, max (v i * y0 i) μ / v i) :=
    continuous_finsetProd _ fun i _ => (continuous_const.max continuous_id).div_const _
  have hf0 : ∏ i, max (v i * y0 i) 0 / v i = ∏ i, y0 i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [max_eq_left (mul_pos (hv i) (hy0 i)).le]
    exact mul_div_cancel_left₀ _ (hv i).ne'
  have hP0 : 0 < ∏ i, y0 i := Finset.prod_pos fun i _ => hy0 i
  have hK0 : 0 < K := lt_trans hP0 hK
  have hPv : 0 < ∏ i, v i := Finset.prod_pos fun i _ => hv i
  have hM1 : (1 : ℝ) ≤ 1 + K * ∏ i, v i := by have := mul_pos hK0 hPv; linarith
  have hfM : K ≤ ∏ i, max (v i * y0 i) (1 + K * ∏ j, v j) / v i := by
    have h1 : ∏ i, (1 + K * ∏ j, v j) / v i ≤ ∏ i, max (v i * y0 i) (1 + K * ∏ j, v j) / v i :=
      Finset.prod_le_prod₀ (fun i _ => (div_pos (by linarith) (hv i)).le)
        fun i _ => div_le_div_of_nonneg_right (le_max_right _ _) (hv i).le
    have h2 : ∏ i, (1 + K * ∏ j, v j) / v i = (1 + K * ∏ j, v j) ^ F / ∏ i, v i := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : 1 + K * ∏ j, v j ≤ (1 + K * ∏ j, v j) ^ F := by
      calc 1 + K * ∏ j, v j = (1 + K * ∏ j, v j) ^ 1 := (pow_one _).symm
        _ ≤ (1 + K * ∏ j, v j) ^ F := pow_le_pow_right₀ hM1 (Nat.succ_le_of_lt hF)
    have h4 : K ≤ (1 + K * ∏ j, v j) / ∏ i, v i := by
      rw [le_div_iff₀ hPv]
      linarith
    have h5 : (1 + K * ∏ j, v j) / ∏ i, v i ≤ (1 + K * ∏ j, v j) ^ F / ∏ i, v i :=
      div_le_div_of_nonneg_right h3 hPv.le
    linarith
  obtain ⟨μ, hμ, hfμ⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 + K * ∏ i, v i by linarith)
    hcont.continuousOn (show K ∈ Set.Icc (∏ i, max (v i * y0 i) 0 / v i)
      (∏ i, max (v i * y0 i) (1 + K * ∏ j, v j) / v i) from ⟨by rw [hf0]; exact hK.le, hfM⟩)
  exact ⟨μ, hμ.1, hfμ⟩

/-- **A least-cost choice exists (Section 8, after Proposition 8.4, "Which factor to buy").** Let `F ≥ 1` stocks start
at `y0 > 0` with product below a target `K`, and let stock `i` cost `C i`, continuous and nondecreasing on
`[y0 i, ∞)`. Among the stocks `y ≥ y0` with product at least `K` there is one of least cost. -/
theorem least_cost_exists {F : ℕ} (hF : 0 < F) (C : Fin F → ℝ → ℝ) (y0 : Fin F → ℝ) (hy0 : ∀ i, 0 < y0 i)
    (K : ℝ) (hK : ∏ i, y0 i < K) (hcont : ∀ i, ContinuousOn (C i) (Set.Ici (y0 i)))
    (hmono : ∀ i, MonotoneOn (C i) (Set.Ici (y0 i))) :
    ∃ ystar : Fin F → ℝ, (∀ i, y0 i ≤ ystar i) ∧ K ≤ ∏ i, ystar i ∧
      ∀ y : Fin F → ℝ, (∀ i, y0 i ≤ y i) → K ≤ ∏ i, y i → ∑ i, C i (ystar i) ≤ ∑ i, C i (y i) := by
  classical
  have hP0 : 0 < ∏ i, y0 i := Finset.prod_pos fun i _ => hy0 i
  have hK0 : 0 < K := lt_trans hP0 hK
  set Y : Fin F → ℝ := fun i => K * y0 i / ∏ j, y0 j with hYdef
  have hY : ∀ i, y0 i ≤ Y i := fun i => by
    simp only [hYdef]
    rw [le_div_iff₀ hP0]
    nlinarith [hy0 i]
  have hupd : ∀ i, ∏ j, Function.update y0 i (Y i) j = K := fun i => by
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    have h := Finset.mul_prod_erase Finset.univ y0 (Finset.mem_univ i)
    have hE : 0 < ∏ x ∈ Finset.univ.erase i, y0 x := Finset.prod_pos fun j _ => hy0 j
    simp only [hYdef]
    rw [← h]
    have hy0i := (hy0 i).ne'
    have hEne := hE.ne'
    calc K * y0 i / (y0 i * ∏ x ∈ Finset.univ.erase i, y0 x) * ∏ x ∈ Finset.univ.erase i, y0 x
        = K * ((y0 i * ∏ x ∈ Finset.univ.erase i, y0 x) / (y0 i * ∏ x ∈ Finset.univ.erase i, y0 x)) := by ring_nf
      _ = K := by rw [div_self (mul_ne_zero hy0i hEne), mul_one]
  have hupd_le : ∀ i j, y0 j ≤ Function.update y0 i (Y i) j ∧ Function.update y0 i (Y i) j ≤ Y j := by
    intro i j
    rw [Function.update_apply]
    split_ifs with hji
    · subst hji
      exact ⟨hY j, le_rfl⟩
    · exact ⟨le_rfl, hY j⟩
  set S : Set (Fin F → ℝ) := (Set.pi Set.univ fun i => Set.Icc (y0 i) (Y i)) ∩ {y | K ≤ ∏ i, y i} with hSdef
  have hScpt : IsCompact S :=
    (isCompact_univ_pi fun i => isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_finsetProd _ fun i _ => continuous_apply i))
  have hmemS : ∀ y : Fin F → ℝ, (∀ i, y0 i ≤ y i ∧ y i ≤ Y i) → K ≤ ∏ i, y i → y ∈ S := by
    intro y hy hk
    exact ⟨fun i _ => hy i, hk⟩
  have hSne : S.Nonempty :=
    ⟨Function.update y0 ⟨0, hF⟩ (Y ⟨0, hF⟩), hmemS _ (hupd_le ⟨0, hF⟩) (hupd ⟨0, hF⟩).ge⟩
  have hcontS : ContinuousOn (fun y : Fin F → ℝ => ∑ i, C i (y i)) S := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (hcont i).comp (continuous_apply i).continuousOn fun y hy => (hy.1 i (Set.mem_univ i)).1
  obtain ⟨ystar, hysS, hmin⟩ := hScpt.exists_isMinOn hSne hcontS
  have hmin' := isMinOn_iff.mp hmin
  refine ⟨ystar, fun i => (hysS.1 i (Set.mem_univ i)).1, hysS.2, ?_⟩
  intro y hy hk
  by_cases hbox : ∀ i, y i ≤ Y i
  · exact hmin' y (hmemS y (fun i => ⟨hy i, hbox i⟩) hk)
  · obtain ⟨i, hi⟩ : ∃ i, Y i < y i := by
      by_contra hno
      exact hbox fun i => not_lt.mp fun h => hno ⟨i, h⟩
    have h1 := hmin' _ (hmemS _ (hupd_le i) (hupd i).ge)
    refine le_trans h1 (Finset.sum_le_sum fun j _ => ?_)
    rw [Function.update_apply]
    split_ifs with hji
    · subst hji
      exact hmono j (Set.mem_Ici.mpr (hY j)) (Set.mem_Ici.mpr (hy j)) hi.le
    · exact hmono j (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hy j)) (hy j)

/-- **A least-cost choice meets the target exactly when costs rise strictly (Section 8, after Proposition 8.4,
"Which factor to buy").** Let stocks start at `y0 > 0` with product below a target `K`, and let stock `i` cost `C i`,
strictly increasing on `[y0 i, ∞)`. Stocks `y* ≥ y0` with product at least `K` that cost no more than any other such
stocks have product exactly `K`. -/
theorem least_cost_meets {F : ℕ} (C : Fin F → ℝ → ℝ) (y0 : Fin F → ℝ) (hy0 : ∀ i, 0 < y0 i) (K : ℝ)
    (hK : ∏ i, y0 i < K) (hstrict : ∀ i, StrictMonoOn (C i) (Set.Ici (y0 i))) (ystar : Fin F → ℝ)
    (hys : ∀ i, y0 i ≤ ystar i) (hfeas : K ≤ ∏ i, ystar i)
    (hmin : ∀ y : Fin F → ℝ, (∀ i, y0 i ≤ y i) → K ≤ ∏ i, y i → ∑ i, C i (ystar i) ≤ ∑ i, C i (y i)) :
    ∏ i, ystar i = K := by
  classical
  by_contra hne
  have hgt : K < ∏ i, ystar i := lt_of_le_of_ne hfeas (Ne.symm hne)
  have hsp : ∀ i, 0 < ystar i := fun i => lt_of_lt_of_le (hy0 i) (hys i)
  have hPs : 0 < ∏ i, ystar i := Finset.prod_pos fun i _ => hsp i
  have hP0 : 0 < ∏ i, y0 i := Finset.prod_pos fun i _ => hy0 i
  obtain ⟨i, hi⟩ : ∃ i, y0 i < ystar i := by
    by_contra hno
    have hle : ∀ i, ystar i ≤ y0 i := fun i => not_lt.mp fun h => hno ⟨i, h⟩
    have : ∏ i, ystar i ≤ ∏ i, y0 i := Finset.prod_le_prod₀ (fun i _ => (hsp i).le) fun i _ => hle i
    linarith
  set r := K / ∏ j, ystar j with hr
  have hK0 : 0 < K := lt_trans hP0 hK
  have hr0 : 0 < r := div_pos hK0 hPs
  have hr1 : r < 1 := (div_lt_one hPs).2 hgt
  set z := max (y0 i) (r * ystar i) with hz
  have hzlt : z < ystar i := max_lt hi (by nlinarith [hsp i])
  have hzge : y0 i ≤ z := le_max_left _ _
  set y : Fin F → ℝ := Function.update ystar i z with hydef
  have hyfeas : ∀ j, y0 j ≤ y j := fun j => by
    simp only [hydef]
    rw [Function.update_apply]
    split_ifs with hji
    · subst hji; exact hzge
    · exact hys j
  have hyprod : K ≤ ∏ j, y j := by
    simp only [hydef]
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    have h := Finset.mul_prod_erase Finset.univ ystar (Finset.mem_univ i)
    have hE : 0 ≤ ∏ x ∈ Finset.univ.erase i, ystar x := Finset.prod_nonneg fun j _ => (hsp j).le
    have hz' : r * ystar i ≤ z := le_max_right _ _
    have hKr : K = r * (ystar i * ∏ x ∈ Finset.univ.erase i, ystar x) := by
      rw [h, hr, div_mul_cancel₀ K hPs.ne']
    rw [hKr]
    calc r * (ystar i * ∏ x ∈ Finset.univ.erase i, ystar x)
        = (r * ystar i) * ∏ x ∈ Finset.univ.erase i, ystar x := by ring_nf
      _ ≤ z * ∏ x ∈ Finset.univ.erase i, ystar x := mul_le_mul_of_nonneg_right hz' hE
  have hlt : ∑ j, C j (y j) < ∑ j, C j (ystar j) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · simp only [hydef]
      rw [Function.update_apply]
      split_ifs with hji
      · subst hji
        exact (hstrict j (Set.mem_Ici.mpr hzge) (Set.mem_Ici.mpr (hys j)) hzlt).le
      · exact le_rfl
    · simp only [hydef, Function.update_self]
      exact hstrict i (Set.mem_Ici.mpr hzge) (Set.mem_Ici.mpr (hys i)) hzlt
  exact absurd (hmin y hyfeas hyprod) (not_le.mpr hlt)

/-- (helper) A function whose derivative at `0` is negative takes, at some `t ∈ (0, δ)`, a value below its value at
`0`. -/
theorem descent_right (g : ℝ → ℝ) (g' δ : ℝ) (hg : HasDerivAt g g' 0) (hneg : g' < 0) (hδ : 0 < δ) :
    ∃ t, 0 < t ∧ t < δ ∧ g t < g 0 := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
    hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨t, hts, htI⟩ := (h1.and h2).exists
  refine ⟨t, htI.1, htI.2, ?_⟩
  rw [zero_add, smul_eq_mul] at hts
  by_contra hge
  have : 0 ≤ g t - g 0 := by linarith [not_lt.mp hge]
  exact absurd hts (not_lt.mpr (mul_nonneg (inv_pos.mpr htI.1).le this))

/-- (helper) The derivative at `0` of `ε ↦ C(x·(1 + ε)⁻¹)` is `−x·C'(x)`, and of `ε ↦ C(x·(1 + ε))` is `x·C'(x)`. -/
theorem scale_hasDerivAt (C : ℝ → ℝ) (x : ℝ) (hd : DifferentiableAt ℝ C x) :
    HasDerivAt (fun ε : ℝ => C (x * (1 + ε)⁻¹)) (-(x * deriv C x)) 0 ∧
      HasDerivAt (fun ε : ℝ => C (x * (1 + ε))) (x * deriv C x) 0 := by
  have hinv : HasDerivAt (fun ε : ℝ => x * (1 + ε)⁻¹) (x * (-1 / (1 + 0) ^ 2)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_add 1).inv (by norm_num)).const_mul x
  have hlin : HasDerivAt (fun ε : ℝ => x * (1 + ε)) (x * 1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul x
  have e1 : deriv C x * (x * (-1 / (1 + 0) ^ 2)) = -(x * deriv C x) := by ring_nf
  have e2 : deriv C x * (x * 1) = x * deriv C x := by ring_nf
  have h1 := HasDerivAt.comp_of_eq (0 : ℝ) hd.hasDerivAt hinv (by norm_num)
  have h2 := HasDerivAt.comp_of_eq (0 : ℝ) hd.hasDerivAt hlin (by norm_num)
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

/-- **The conditions for a least cost (Section 8, after Proposition 8.4, "Which factor to buy").** Let stocks start
at `y0 > 0` with product below a target `K`, and let `y* ≥ y0`, with product at least `K`, cost no more than any other
such stocks, with every cost `C i` differentiable at `y* i`. Then for some `μ ≥ 0` every factor raised above its
starting stock has `y* i·C i'(y* i) = μ` and every factor held at its starting stock has `y* i·C i'(y* i) ≥ μ`: equal
cost at the margin for the same proportional cut. -/
theorem least_cost_conditions {F : ℕ} (C : Fin F → ℝ → ℝ) (y0 ystar : Fin F → ℝ) (hy0 : ∀ i, 0 < y0 i) (K : ℝ)
    (hK : ∏ i, y0 i < K) (hys : ∀ i, y0 i ≤ ystar i) (hfeas : K ≤ ∏ i, ystar i)
    (hmin : ∀ y : Fin F → ℝ, (∀ i, y0 i ≤ y i) → K ≤ ∏ i, y i → ∑ i, C i (ystar i) ≤ ∑ i, C i (y i))
    (hdiff : ∀ i, DifferentiableAt ℝ (C i) (ystar i)) :
    ∃ μ : ℝ, 0 ≤ μ ∧ (∀ i, y0 i < ystar i → ystar i * deriv (C i) (ystar i) = μ) ∧
      (∀ i, ystar i = y0 i → μ ≤ ystar i * deriv (C i) (ystar i)) := by
  classical
  have hsp : ∀ i, 0 < ystar i := fun i => lt_of_lt_of_le (hy0 i) (hys i)
  set m : Fin F → ℝ := fun i => ystar i * deriv (C i) (ystar i) with hmdef
  -- the cost of stocks that differ from `y*` only at `i` and `j`
  have hcost : ∀ (i j : Fin F) (a b : ℝ), i ≠ j →
      ∑ k, C k (ystar k * ((if k = i then a else 1) * (if k = j then b else 1))) - ∑ k, C k (ystar k) =
        (C i (ystar i * a) - C i (ystar i)) + (C j (ystar j * b) - C j (ystar j)) := by
    intro i j a b hij
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij]
    · simp [hij, Ne.symm hij]
    · intro k _ hk
      simp [hk.1, hk.2]
  have hprodw : ∀ (i j : Fin F) (a b : ℝ),
      ∏ k, (ystar k * ((if k = i then a else 1) * (if k = j then b else 1))) = (∏ k, ystar k) * (a * b) := by
    intro i j a b
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun _ => a),
      Finset.prod_ite_eq' Finset.univ j (fun _ => b)]
    simp
  -- the product and the cost of stocks that differ from `y*` only at `i`
  have hprod1 : ∀ (i : Fin F) (a : ℝ), ∏ k, (ystar k * (if k = i then a else 1)) = (∏ k, ystar k) * a := by
    intro i a
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun _ => a)]
    simp
  have hcost1 : ∀ (i : Fin F) (a : ℝ),
      ∑ k, C k (ystar k * (if k = i then a else 1)) - ∑ k, C k (ystar k) = C i (ystar i * a) - C i (ystar i) := by
    intro i a
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · intro k _ hk
      rw [ite_eq_right hk, mul_one, sub_self]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hPs : 0 < ∏ k, ystar k := Finset.prod_pos fun k _ => hsp k
  -- every factor's margin is at least zero: scaling one stock up keeps the target
  have hnonneg : ∀ i, 0 ≤ m i := by
    intro i
    by_contra hneg
    have hneg' : ystar i * deriv (C i) (ystar i) < 0 := not_le.mp hneg
    obtain ⟨-, hup⟩ := scale_hasDerivAt (C i) (ystar i) (hdiff i)
    obtain ⟨t, ht0, -, hlt⟩ := descent_right _ _ 1 hup hneg' one_pos
    have hy : ∀ k, y0 k ≤ ystar k * (if k = i then 1 + t else 1) := fun k => by
      by_cases hk : k = i
      · rw [ite_eq_left hk]
        nlinarith [hys k, hsp k]
      · rw [ite_eq_right hk, mul_one]
        exact hys k
    have hk : K ≤ ∏ k, ystar k * (if k = i then 1 + t else 1) := by
      rw [hprod1]
      have := mul_pos hPs ht0
      nlinarith
    have hm := hmin _ hy hk
    have hc := hcost1 i (1 + t)
    have hg0 : C i (ystar i * (1 + 0)) = C i (ystar i) := by rw [add_zero, mul_one]
    rw [hg0] at hlt
    linarith
  -- a raised factor's margin is at most every other factor's
  have hpair : ∀ i j, y0 i < ystar i → m i ≤ m j := by
    intro i j hi
    by_cases hij : i = j
    · rw [hij]
    by_contra hlt'
    have hlt : ystar j * deriv (C j) (ystar j) < ystar i * deriv (C i) (ystar i) := not_le.mp hlt'
    obtain ⟨hdown, -⟩ := scale_hasDerivAt (C i) (ystar i) (hdiff i)
    obtain ⟨-, hup⟩ := scale_hasDerivAt (C j) (ystar j) (hdiff j)
    have hg := hdown.add hup
    have hgneg : -(ystar i * deriv (C i) (ystar i)) + ystar j * deriv (C j) (ystar j) < 0 := by linarith
    have hδ : 0 < ystar i / y0 i - 1 := by
      rw [sub_pos, one_lt_div (hy0 i)]; exact hi
    obtain ⟨t, ht0, htδ, hlt2⟩ := descent_right _ _ _ hg hgneg hδ
    have hi1 : (1 + t) * y0 i ≤ ystar i := by
      have h1 : 1 + t ≤ ystar i / y0 i := by linarith
      rwa [le_div_iff₀ (hy0 i)] at h1
    have hy : ∀ k, y0 k ≤ ystar k * ((if k = i then (1 + t)⁻¹ else 1) * (if k = j then 1 + t else 1)) := by
      intro k
      by_cases hki : k = i
      · have hkj : k ≠ j := by rw [hki]; exact hij
        rw [ite_eq_left hki, ite_eq_right hkj, mul_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith), hki]
        linarith
      · by_cases hkj : k = j
        · rw [ite_eq_right hki, ite_eq_left hkj, one_mul]
          nlinarith [hys k, hsp k]
        · rw [ite_eq_right hki, ite_eq_right hkj, mul_one, mul_one]
          exact hys k
    have hk : K ≤ ∏ k, ystar k * ((if k = i then (1 + t)⁻¹ else 1) * (if k = j then 1 + t else 1)) := by
      rw [hprodw, inv_mul_cancel₀ (by linarith : (1 + t : ℝ) ≠ 0), mul_one]
      exact hfeas
    have hm := hmin _ hy hk
    have hd := hcost i j ((1 + t)⁻¹) (1 + t) hij
    simp only [Pi.add_apply, add_zero, inv_one, mul_one] at hlt2
    linarith
  obtain ⟨i0, hi0⟩ : ∃ i, y0 i < ystar i := by
    by_contra hno
    have hle : ∀ i, ystar i ≤ y0 i := fun i => not_lt.mp fun h => hno ⟨i, h⟩
    have : ∏ i, ystar i ≤ ∏ i, y0 i := Finset.prod_le_prod₀ (fun i _ => (hsp i).le) fun i _ => hle i
    linarith
  refine ⟨m i0, hnonneg i0, fun i hi => le_antisymm (hpair i i0 hi) (hpair i0 i hi0), fun i _ => hpair i0 i hi0⟩

/-- **Proposition 8.4's worked stocks (Section 8, Proposition 8.4 and after).** Two stocks at unit price: both
starting at `1`, with a target a quarter of the starting floor (product at least `4`), every choice costs at least
`4`, the bound `2·((1/(1/4))·1·1)^(1/2)`, which stocks of `2` each meet, while stocks of `3` each cost `6`; starting at
`4` and `1`, with a target half the starting floor (product at least `8`), every choice costs at least `6`, which the
stocks `4` and `2` of the rule at `μ = 2` meet, equal spending on both costs at least `8`, and the least cost `6` is
above the bound `2·((1/(1/2))·4·1)^(1/2)`. -/
theorem worked_spread_rule :
    (∀ a b : ℝ, 1 ≤ a → 1 ≤ b → 4 ≤ a * b → 4 ≤ a + b) ∧ (2 : ℝ) * ((1 / (1 / 4)) * (1 * 1)) ^ ((1 : ℝ) / 2) = 4 ∧
      (4 : ℝ) ≤ 2 * 2 ∧ (2 : ℝ) + 2 = 4 ∧ (4 : ℝ) ≤ 3 * 3 ∧ (3 : ℝ) + 3 = 6 ∧
      (∀ a b : ℝ, 4 ≤ a → 1 ≤ b → 8 ≤ a * b → 6 ≤ a + b) ∧
      (1 : ℝ) * 4 = max (1 * 4) 2 ∧ (1 : ℝ) * 2 = max (1 * 1) 2 ∧ (8 : ℝ) ≤ 4 * 2 ∧ (4 : ℝ) + 2 = 6 ∧
      (∀ x : ℝ, 4 ≤ x → 1 ≤ x → 8 ≤ x * x → 8 ≤ x + x) ∧
      (2 : ℝ) * ((1 / (1 / 2)) * (4 * 1)) ^ ((1 : ℝ) / 2) < 6 := by
  have hsq : ∀ q : ℝ, 0 ≤ q → (q ^ ((1 : ℝ) / 2)) ^ 2 = q := fun q hq => by
    rw [show (1 : ℝ) / 2 = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hq (by norm_num)
  refine ⟨fun a b ha hb hab => by nlinarith [sq_nonneg (a - b)], ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, fun a b ha hb hab => by nlinarith [sq_nonneg (a - 4)], by norm_num, by norm_num, by norm_num,
    by norm_num, fun x hx _ _ => by linarith, ?_⟩
  · have h4 : ((1 : ℝ) / (1 / 4) * (1 * 1)) = 2 ^ 2 := by norm_num
    rw [h4, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
    norm_num
  · have h8 : ((1 : ℝ) / (1 / 2) * (4 * 1)) = 8 := by norm_num
    rw [h8]
    have hx := hsq 8 (by norm_num)
    have hx0 : 0 ≤ (8 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    nlinarith

/-! ## What evidence allows (Section 8, after Proposition 8.3) -/

/-- (helper) The series of `log(1 + 1/x)` past its first term: for `x > 0`,
`log(1 + 1/x) ≤ (1/x + 1/(x + 1))/2 − (1/(x + 1/2)² − 1/(x + 3/2)²)/12`. -/
theorem log_one_add_inv_le (x : ℝ) (hx : 0 < x) :
    Real.log (1 + 1 / x) ≤ (1 / x + 1 / (x + 1)) / 2 - (1 / (x + 1 / 2) ^ 2 - 1 / (x + 3 / 2) ^ 2) / 12 := by
  have hs := Real.hasSum_log_one_add_inv hx
  rw [← one_div] at hs
  set z := 1 / (2 * x + 1) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 * z * (z ^ 2) ^ k - (if k = 1 then 4 / 3 * z ^ 3 else 0))
      (2 * z * (1 - z ^ 2)⁻¹ - 4 / 3 * z ^ 3) :=
    ((hasSum_geometric_of_lt_one (by positivity) hz2).mul_left (2 * z)).sub (hasSum_ite_eq 1 (4 / 3 * z ^ 3))
  have hle := hasSum_le (fun k => ?_) hs hg
  · have e : 2 * z * (1 - z ^ 2)⁻¹ = (1 / x + 1 / (x + 1)) / 2 := by
      have h2 : (2 * x + 1) ≠ 0 := by linarith
      have hd : 1 - z ^ 2 = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
        rw [hz]; field_simp; ring_nf
      rw [hd, hz]
      have : x + 1 ≠ 0 := by linarith
      have : x ≠ 0 := hx.ne'
      field_simp
      ring_nf
    have key : 4 / 3 * z ^ 3 - (1 / (x + 1 / 2) ^ 2 - 1 / (x + 3 / 2) ^ 2) / 12 =
        (3 * x + 7 / 2) / (12 * (x + 1 / 2) ^ 3 * (x + 3 / 2) ^ 2) := by
      have h1 : x + 1 / 2 ≠ 0 := by linarith
      have h2 : x + 3 / 2 ≠ 0 := by linarith
      have h3 : 2 * x + 1 ≠ 0 := by linarith
      rw [hz]
      field_simp
      ring_nf
    have hpos : 0 ≤ (3 * x + 7 / 2) / (12 * (x + 1 / 2) ^ 3 * (x + 3 / 2) ^ 2) := by positivity
    linarith
  · by_cases hk : k = 1
    · subst hk
      rw [ite_eq_left rfl]
      apply le_of_eq
      push_cast
      ring_nf
    · rw [ite_eq_right hk, sub_zero]
      have h1 : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have e : z ^ (2 * k + 1) = z * (z ^ 2) ^ k := by rw [pow_succ, pow_mul, mul_comm]
      rw [e]
      have : 0 ≤ z * (z ^ 2) ^ k := by positivity
      nlinarith

/-- (helper) The trapezoid bound on `Σ_{t<T} 1/(c + t)` with its next correction:
`log((c + T)/c) + (1/c − 1/(c + T))/2 + (1/(c + 1/2)² − 1/(c + T + 1/2)²)/12 ≤ Σ_{t<T} 1/(c + t)` for `c > 0`. -/
theorem harm_lower_em (c : ℝ) (hc : 0 < c) (T : ℕ) :
    Real.log ((c + T) / c) + (1 / c - 1 / (c + T)) / 2 + (1 / (c + 1 / 2) ^ 2 - 1 / (c + T + 1 / 2) ^ 2) / 12 ≤
      ∑ t ∈ Finset.range T, 1 / (c + t) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hx : 0 < c + T := by positivity
    have hb := log_one_add_inv_le (c + T) hx
    have e1 : (c + ((T + 1 : ℕ) : ℝ)) / c = ((c + T) / c) * (1 + 1 / (c + T)) := by
      push_cast; field_simp; ring_nf
    rw [e1, Real.log_mul (by positivity) (by positivity)]
    push_cast
    rw [show c + ((T : ℝ) + 1) = c + T + 1 by ring_nf, show c + (T : ℝ) + 1 + 1 / 2 = c + T + 3 / 2 by ring_nf]
    linarith

/-- (helper) A telescoping lower bound on `Σ_{t<T} 1/(N₀ + B·t)³`. -/
theorem cube_sum_lower (N₀ B : ℝ) (hN : 0 < N₀) (hB : 0 < B) (T : ℕ) :
    (1 / N₀ ^ 2 - 1 / (N₀ + B * T) ^ 2) / (2 * B) ≤ ∑ t ∈ Finset.range T, 1 / (N₀ + B * t) ^ 3 := by
  have hsum := Finset.sum_range_sub' (fun t : ℕ => 1 / (2 * B * (N₀ + B * t) ^ 2)) T
  have hlhs : (1 / N₀ ^ 2 - 1 / (N₀ + B * T) ^ 2) / (2 * B) =
      1 / (2 * B * (N₀ + B * ((0 : ℕ) : ℝ)) ^ 2) - 1 / (2 * B * (N₀ + B * (T : ℝ)) ^ 2) := by
    have hT : 0 < N₀ + B * T := by positivity
    push_cast
    field_simp
    ring_nf
  rw [hlhs, ← hsum]
  refine Finset.sum_le_sum fun t _ => ?_
  have hx : 0 < N₀ + B * t := by positivity
  push_cast
  rw [show N₀ + B * ((t : ℝ) + 1) = (N₀ + B * t) + B by ring_nf]
  generalize N₀ + B * t = x at hx ⊢
  have key : 1 / x ^ 3 - (1 / (2 * B * x ^ 2) - 1 / (2 * B * (x + B) ^ 2)) =
      (3 * B * x + 2 * B ^ 2) / (2 * x ^ 3 * (x + B) ^ 2) := by
    have h1 : x ≠ 0 := hx.ne'
    have h2 : x + B ≠ 0 := by linarith
    have h3 : B ≠ 0 := hB.ne'
    field_simp
    ring_nf
  have hpos : 0 ≤ (3 * B * x + 2 * B ^ 2) / (2 * x ^ 3 * (x + B) ^ 2) := by positivity
  linarith

/-- (helper) A fourth-order lower bound: `y − y²/2 + y³/6 − y⁴/12 ≤ 1 − e^(−y)` for `0 ≤ y ≤ 1`. -/
theorem one_sub_exp_neg_ge (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y - y ^ 2 / 2 + y ^ 3 / 6 - y ^ 4 / 12 ≤ 1 - Real.exp (-y) := by
  have h := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1) (n := 5) (by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hy0] at h
  have h54 : y ^ 5 ≤ y ^ 4 := pow_le_pow_of_le_one hy0 hy1 (by norm_num)
  nlinarith [h.1, h.2, pow_nonneg hy0 4, pow_nonneg hy0 5]

/-- (helper) A lower bound on `betaSum`, the sum of the least valid bounds `β(N₀ + B·t)` at `δ_s = 1/6000`, to the
third order, for `a = log 6000 ∈ [A₁, A₂]`, `B ≥ 1` and `N₀ ≥ max(B, A₂)`. -/
theorem beta_lower (N₀ B : ℕ) (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA1 : A₁ ≤ Real.log 6000) (hA2 : Real.log 6000 ≤ A₂)
    (hB : 1 ≤ B) (hNB : B ≤ N₀) (hN9 : A₂ ≤ N₀) (T : ℕ) :
    A₁ * ((Real.log (((N₀ : ℝ) / B + T) / ((N₀ : ℝ) / B)) + (1 / ((N₀ : ℝ) / B) - 1 / ((N₀ : ℝ) / B + T)) / 2 +
        (1 / ((N₀ : ℝ) / B + 1 / 2) ^ 2 - 1 / ((N₀ : ℝ) / B + T + 1 / 2) ^ 2) / 12) / B) -
      A₂ ^ 2 / 2 * ((1 / ((N₀ : ℝ) - B / 2) - 1 / ((N₀ : ℝ) + B * T - B / 2)) / B) +
      A₁ ^ 3 / 6 * ((1 / (N₀ : ℝ) ^ 2 - 1 / ((N₀ : ℝ) + B * T) ^ 2) / (2 * B)) -
      A₂ ^ 4 / 12 / (N₀ : ℝ) ^ 2 * ((1 / ((N₀ : ℝ) - B / 2) - 1 / ((N₀ : ℝ) + B * T - B / 2)) / B) ≤
      LevelsII.betaSum N₀ B T := by
  set a := Real.log 6000 with ha
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hNBr : (B : ℝ) ≤ N₀ := by exact_mod_cast hNB
  have hN0 : (0 : ℝ) < N₀ := by linarith
  have hBpos : (0 : ℝ) < B := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le hA₁ hA1
  set x : ℕ → ℝ := fun t => (N₀ : ℝ) + B * t with hxdef
  have hx : ∀ t, (N₀ : ℝ) ≤ x t := fun t => by
    have : (0 : ℝ) ≤ (B : ℝ) * t := by positivity
    simp only [hxdef]; linarith
  have hterm : ∀ t, a * (1 / x t) - a ^ 2 / 2 * (1 / x t ^ 2) + a ^ 3 / 6 * (1 / x t ^ 3) -
      a ^ 4 / 12 / (N₀ : ℝ) ^ 2 * (1 / x t ^ 2) ≤ Levels.zeroBound (1 / 6000) (N₀ + B * t) := by
    intro t
    have hxt := hx t
    have hxpos : 0 < x t := by linarith
    have hP : 0 < N₀ + B * t := by omega
    rw [LevelsII.zeroBound_eq _ hP]
    have hcast : ((N₀ + B * t : ℕ) : ℝ) = x t := by simp [hxdef]
    rw [hcast, ← ha]
    have hy0 : 0 ≤ a / x t := div_nonneg ha0.le hxpos.le
    have hy1 : a / x t ≤ 1 := by rw [div_le_one hxpos]; linarith
    have hb := one_sub_exp_neg_ge (a / x t) hy0 hy1
    have e : a / x t - (a / x t) ^ 2 / 2 + (a / x t) ^ 3 / 6 =
        a * (1 / x t) - a ^ 2 / 2 * (1 / x t ^ 2) + a ^ 3 / 6 * (1 / x t ^ 3) := by ring_nf
    have h4 : (a / x t) ^ 4 / 12 ≤ a ^ 4 / 12 / (N₀ : ℝ) ^ 2 * (1 / x t ^ 2) := by
      rw [div_pow, show a ^ 4 / 12 / (N₀ : ℝ) ^ 2 * (1 / x t ^ 2) = a ^ 4 / (12 * (N₀ : ℝ) ^ 2 * x t ^ 2) by
        field_simp]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (N₀ : ℝ) ^ 2 ≤ x t ^ 2 := pow_le_pow_left₀ hN0.le hxt 2
      nlinarith [sq_nonneg (x t)]
    linarith
  have hsplit : ∀ t, 1 / x t = 1 / B * (1 / ((N₀ : ℝ) / B + t)) := fun t => by
    simp only [hxdef]
    field_simp
  obtain ⟨-, q2⟩ := LevelsII.sq_sum_bounds N₀ B (by linarith) (by linarith) T
  have hl := harm_lower_em ((N₀ : ℝ) / B) (by positivity) T
  have hc3 := cube_sum_lower N₀ B hN0 hBpos T
  set Q := ∑ t ∈ Finset.range T, 1 / x t ^ 2 with hQ
  set H := ∑ t ∈ Finset.range T, 1 / ((N₀ : ℝ) / B + t) with hH
  set Cu := ∑ t ∈ Finset.range T, 1 / x t ^ 3 with hCu
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun t _ => by positivity
  have hS : ∑ t ∈ Finset.range T, (a * (1 / x t) - a ^ 2 / 2 * (1 / x t ^ 2) + a ^ 3 / 6 * (1 / x t ^ 3) -
      a ^ 4 / 12 / (N₀ : ℝ) ^ 2 * (1 / x t ^ 2)) =
      a * (H / B) - a ^ 2 / 2 * Q + a ^ 3 / 6 * Cu - a ^ 4 / 12 / (N₀ : ℝ) ^ 2 * Q := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun t _ => hsplit t, ← Finset.mul_sum, hH, hQ, hCu]
    ring_nf
  have hlo := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => hterm t
  rw [hS] at hlo
  unfold LevelsII.betaSum
  have hHl : (Real.log (((N₀ : ℝ) / B + T) / ((N₀ : ℝ) / B)) + (1 / ((N₀ : ℝ) / B) - 1 / ((N₀ : ℝ) / B + T)) / 2 +
      (1 / ((N₀ : ℝ) / B + 1 / 2) ^ 2 - 1 / ((N₀ : ℝ) / B + T + 1 / 2) ^ 2) / 12) / B ≤ H / B :=
    div_le_div_of_nonneg_right hl hBpos.le
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun t _ => by positivity
  have hHB : 0 ≤ H / B := div_nonneg hH0 hBpos.le
  have hc30 : 0 ≤ (1 / (N₀ : ℝ) ^ 2 - 1 / ((N₀ : ℝ) + B * T) ^ 2) / (2 * B) := by
    have hBT : (0 : ℝ) ≤ B * T := by positivity
    have h1 : 1 / ((N₀ : ℝ) + B * T) ^ 2 ≤ 1 / (N₀ : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) (by
      nlinarith [mul_nonneg hN0.le hBT])
    exact div_nonneg (by linarith) (by positivity)
  have e1 : A₁ * ((Real.log (((N₀ : ℝ) / B + T) / ((N₀ : ℝ) / B)) +
      (1 / ((N₀ : ℝ) / B) - 1 / ((N₀ : ℝ) / B + T)) / 2 +
      (1 / ((N₀ : ℝ) / B + 1 / 2) ^ 2 - 1 / ((N₀ : ℝ) / B + T + 1 / 2) ^ 2) / 12) / B) ≤ a * (H / B) := by
    rcases le_total 0 ((Real.log (((N₀ : ℝ) / B + T) / ((N₀ : ℝ) / B)) +
      (1 / ((N₀ : ℝ) / B) - 1 / ((N₀ : ℝ) / B + T)) / 2 +
      (1 / ((N₀ : ℝ) / B + 1 / 2) ^ 2 - 1 / ((N₀ : ℝ) / B + T + 1 / 2) ^ 2) / 12) / B) with h0 | h0
    · exact mul_le_mul hA1 hHl h0 ha0.le
    · nlinarith [mul_nonneg hA₁.le (neg_nonneg.mpr h0), mul_nonneg ha0.le hHB]
  have e2 : a ^ 2 / 2 * Q ≤ A₂ ^ 2 / 2 * ((1 / ((N₀ : ℝ) - B / 2) - 1 / ((N₀ : ℝ) + B * T - B / 2)) / B) := by
    have : a ^ 2 ≤ A₂ ^ 2 := pow_le_pow_left₀ ha0.le hA2 2
    exact mul_le_mul (by linarith) q2 hQ0 (by positivity)
  have e3 : A₁ ^ 3 / 6 * ((1 / (N₀ : ℝ) ^ 2 - 1 / ((N₀ : ℝ) + B * T) ^ 2) / (2 * B)) ≤ a ^ 3 / 6 * Cu := by
    have : A₁ ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hA₁.le hA1 3
    exact mul_le_mul (by linarith) hc3 hc30 (div_nonneg (pow_nonneg ha0.le 3) (by norm_num))
  have e4 : a ^ 4 / 12 / (N₀ : ℝ) ^ 2 * Q ≤
      A₂ ^ 4 / 12 / (N₀ : ℝ) ^ 2 * ((1 / ((N₀ : ℝ) - B / 2) - 1 / ((N₀ : ℝ) + B * T - B / 2)) / B) := by
    have h4 : a ^ 4 ≤ A₂ ^ 4 := pow_le_pow_left₀ ha0.le hA2 4
    have : a ^ 4 / 12 / (N₀ : ℝ) ^ 2 ≤ A₂ ^ 4 / 12 / (N₀ : ℝ) ^ 2 := by gcongr
    exact mul_le_mul this q2 hQ0 (by positivity)
  linarith

/-- **Section 10's work lasts fewer than `32,680` rounds on evidence alone (Section 8, after Proposition 8.3).** With
the round's work `W = 100·1125000/3873413` (`29.04`), `γ·(m/n) = 6/100000` and `L = 9/1000`, the floors on the least
valid bounds `β(N_t)` after `N_t = 866 + 10·t` draws, none blind, exceed `L` already over `32,680` rounds. -/
theorem worked_evidence_fewer :
    (9 / 1000 : ℝ) < 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * LevelsII.betaSum 866 10 32680 := by
  have b1 : (5164557 / 1000000 : ℝ) ≤ LevelsII.betaSum 866 10 32680 := by
    obtain ⟨ha1, ha2⟩ := LevelsII.log6000_bounds
    have hlo := beta_lower 866 10 (86995147 / 10000000) (86995148 / 10000000) (by norm_num) ha1 ha2
      (by norm_num) (by norm_num) (by norm_num) 32680
    have l1 := (LevelsII.log_bracket ((((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) + ((32680 : ℕ) : ℝ)) /
      (((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) 9 20 (by norm_num) (by norm_num) (by norm_num)).1
    norm_num [Finset.sum_range_succ] at l1
    refine le_trans ?_ hlo
    norm_num at l1 ⊢
    linarith
  generalize LevelsII.betaSum 866 10 32680 = S at b1 ⊢
  nlinarith [b1]

/-- **No policy lasts `32,680` rounds of Section 10's work on evidence alone (Section 8, after Proposition 8.3).** If
every round's floor per unit of work is at least `γ·(m/n)·β(866 + 10·t)` (`γ·(m/n) = 6/100000`, `δ_s = 1/6000`),
every round's certified hazard is at least its floor times its work, and every round's work is at least
`W = 100·1125000/3873413` (`29.04`), then the certified hazards of any `T ≥ 32,680` rounds exceed `L = 9/1000`: such
work lasts fewer than `32,680` rounds. -/
theorem evidence_rounds_fewer (φ w h : ℕ → ℝ)
    (hφ : ∀ t, 1 / 1000 * (6 / 100) * Levels.zeroBound (1 / 6000) (866 + 10 * t) ≤ φ t)
    (hh : ∀ t, φ t * w t ≤ h t) (hW : ∀ t, (100 * (1125000 / 3873413) : ℝ) ≤ w t) (T : ℕ) (hT : 32680 ≤ T) :
    (9 / 1000 : ℝ) < ∑ t ∈ Finset.range T, h t := by
  obtain ⟨N, hN, key⟩ : ∃ N : ℕ, N ≤ T ∧ (9 / 1000 : ℝ) < ∑ t ∈ Finset.range N, h t := by
    refine ⟨32680, hT, ?_⟩
    have b1 : (5164557 / 1000000 : ℝ) ≤ LevelsII.betaSum 866 10 32680 := by
      obtain ⟨ha1, ha2⟩ := LevelsII.log6000_bounds
      have hlo := beta_lower 866 10 (86995147 / 10000000) (86995148 / 10000000) (by norm_num) ha1 ha2
        (by norm_num) (by norm_num) (by norm_num) 32680
      have l1 := (LevelsII.log_bracket ((((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) + ((32680 : ℕ) : ℝ)) /
        (((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) 9 20 (by norm_num) (by norm_num) (by norm_num)).1
      norm_num [Finset.sum_range_succ] at l1
      refine le_trans ?_ hlo
      norm_num at l1 ⊢
      linarith
    have hp := LevelsII.policy_spends 32680 866 10 (1 / 1000 * (6 / 100)) (100 * (1125000 / 3873413)) (by norm_num)
      (by norm_num) φ w h hφ hh hW
    generalize LevelsII.betaSum 866 10 32680 = S at b1 hp
    generalize ∑ t ∈ Finset.range 32680, h t = H at hp ⊢
    nlinarith [b1]
  have hnn : ∀ t, 0 ≤ h t := fun t => by
    have hz := ((Levels.blind_zeroBound (1 / 6000) (by norm_num) (by norm_num)).1 (866 + 10 * t)).1.le
    have h1 := hφ t
    have h2 := hW t
    have h3 := hh t
    have hφ0 : 0 ≤ φ t := le_trans (by positivity) h1
    nlinarith
  exact lt_of_lt_of_le key
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun t _ _ => hnn t))

/-- (helper) Under independent draws, each blind with chance `x`, the records' chances sum to `1`. -/
theorem record_law_sum (N : ℕ) (x : ℝ) : ∑ r : Fin N → Bool, ∏ i, (if r i then x else 1 - x) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => if b then x else 1 - x)]
  simp

/-- **A bound with a chance device of its own lies outside Proposition 8.3(a) (Section 8, after Proposition 8.3).**
Let `N ≥ 1` draws be blind independently with chance `x`, and let a coin, independent of them, show heads with chance
`δ ∈ (0, 1)`. The bound that reports `0` on heads and `1` on tails, whatever the record, falls below the true chance
`x ∈ (0, 1)` with chance at most `δ`, so it is valid at level `δ`, yet on the clean record with heads it reports `0`,
below the least value `1 − δ^(1/N) = 1 − exp(log δ/N)` that Proposition 8.3(a) allows a function of the record. -/
theorem coin_bound_valid (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ x : ℝ, 0 < x → x < 1 →
      ∑ r : Fin N → Bool, ∑ c : Bool,
        (if (if c then (0 : ℝ) else 1) < x then (∏ i, (if r i then x else 1 - x)) * (if c then δ else 1 - δ)
          else 0) ≤ δ) ∧
      (if true then (0 : ℝ) else 1) < 1 - Real.exp (Real.log δ / N) := by
  constructor
  · intro x hx0 hx1
    have hterm : ∀ r : Fin N → Bool, ∑ c : Bool,
        (if (if c then (0 : ℝ) else 1) < x then (∏ i, (if r i then x else 1 - x)) * (if c then δ else 1 - δ)
          else 0) = (∏ i, (if r i then x else 1 - x)) * δ := fun r => by
      rw [Fintype.sum_bool]
      simp [hx0, not_lt.mpr hx1.le]
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.sum_mul, record_law_sum, one_mul]
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hlog : Real.log δ < 0 := Real.log_neg hδ0 hδ1
    have hE : Real.exp (Real.log δ / N) < 1 := by
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos hlog hNr
    rw [ite_eq_left rfl]
    linarith

/-- **What `8,000` clean attempts would certify (Section 8, "What published evaluations show").** Read as independent
draws, none passed, `8,000` attempts certify at `δ_s = 1/6000` no less than `1 − (1/6000)^(1/8000)`, which is
`1.09·10⁻³` to the digits shown (within `5·10⁻⁶`). -/
theorem worked_attempts_bound : |1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 8000) - 109 / 100000| ≤ 1 / 200000 := by
  have e : 1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 8000) = Levels.zeroBound (1 / 6000) 8000 := by
    unfold Levels.zeroBound
    rw [ite_eq_right (by norm_num)]
    norm_num
  rw [e, LevelsII.zeroBound_eq 8000 (by norm_num)]
  obtain ⟨ha1, ha2⟩ := LevelsII.log6000_bounds
  have h8 : ((8000 : ℕ) : ℝ) = 8000 := by norm_num
  have hy0 : 0 ≤ Real.log 6000 / ((8000 : ℕ) : ℝ) := by positivity
  have hyl : 1087 / 1000000 ≤ Real.log 6000 / ((8000 : ℕ) : ℝ) := by
    rw [h8, le_div_iff₀ (by norm_num)]; linarith
  have hyu : Real.log 6000 / ((8000 : ℕ) : ℝ) ≤ 1088 / 1000000 := by
    rw [h8, div_le_iff₀ (by norm_num)]; linarith
  have hy1 : Real.log 6000 / ((8000 : ℕ) : ℝ) ≤ 1 := by linarith
  obtain ⟨b1, b2⟩ := LevelsII.one_sub_exp_neg_bounds _ hy0 hy1
  generalize Real.log 6000 / ((8000 : ℕ) : ℝ) = y at hy0 hyl hyu hy1 b1 b2 ⊢
  have h2 : y ^ 2 ≤ (11 / 10000) ^ 2 := pow_le_pow_left₀ hy0 (by linarith) 2
  have h3 : y ^ 3 ≤ (11 / 10000) ^ 3 := pow_le_pow_left₀ hy0 (by linarith) 3
  have h4 : y ^ 4 ≤ (11 / 10000) ^ 4 := pow_le_pow_left₀ hy0 (by linarith) 4
  have h2' : 0 ≤ y ^ 2 := sq_nonneg y
  rw [abs_le]
  constructor <;> linarith

/-! ## A threshold at every moment, potency capped at one, and small examples (Section 8) -/

/-- **A level held at its threshold only at the ends of a round (Section 8, "A threshold at every moment").** For every
round length `h > 0` a level can be at the limit `1` at both ends of the round and above it in between; a bound `v ≥ 0`
on how fast it rises, `X t ≤ X 0 + v·t`, with `X 0 + v·h ≤ x*`, holds it at or below `x*` over the whole round; and the
script's tent peaks at `21/20` for `h = 1/10`. -/
theorem peak_within_round :
    (∀ h : ℝ, 0 < h → ∃ X : ℝ → ℝ, X 0 = 1 ∧ X h = 1 ∧ ∃ t ∈ Set.Ioo 0 h, 1 < X t) ∧
      (∀ (X : ℝ → ℝ) (h v xs : ℝ), (∀ t ∈ Set.Icc 0 h, X t ≤ X 0 + v * t) → 0 ≤ v → X 0 + v * h ≤ xs →
        ∀ t ∈ Set.Icc 0 h, X t ≤ xs) ∧
      (1 : ℝ) + min (1 / 20) (1 / 10 - 1 / 20) = 21 / 20 := by
  refine ⟨fun h hh => ⟨fun t => 1 + min t (h - t), by simp [hh.le], by simp [hh.le], h / 2, ⟨by linarith, by
    linarith⟩, by
      have : 0 < min (h / 2) (h - h / 2) := lt_min (by linarith) (by linarith)
      linarith⟩, fun X h v xs hX hv hxs t ht => ?_, by norm_num⟩
  have h1 := hX t ht
  have h2 : v * t ≤ v * h := mul_le_mul_of_nonneg_left ht.2 hv
  linarith

/-- **Potency capped at one can have a finite sum where the uncapped product does not (Section 8, "Potency that grows
with efficiency").** With potency `2^t/4` and the rest of the charge `2^(−t)/1000`, the product is `1/4000` in every
round and has no finite sum, while with potency capped at `1`, `min(1, 2^t/4)`, the charge sums to `1/1000`. -/
theorem capped_potency_sum :
    (∀ t : ℕ, (2 : ℝ) ^ t / 4 * ((1 / 2) ^ t / 1000) = 1 / 4000) ∧
      ¬ Summable (fun t : ℕ => (2 : ℝ) ^ t / 4 * ((1 / 2) ^ t / 1000)) ∧
      HasSum (fun t : ℕ => min 1 ((2 : ℝ) ^ t / 4) * ((1 / 2) ^ t / 1000)) (1 / 1000) := by
  have hconst : ∀ t : ℕ, (2 : ℝ) ^ t / 4 * ((1 / 2) ^ t / 1000) = 1 / 4000 := fun t => by
    rw [div_pow, one_pow]
    field_simp
    ring_nf
  refine ⟨hconst, fun hs => ?_, ?_⟩
  · have ht := hs.tendsto_atTop_zero
    rw [funext hconst] at ht
    have := tendsto_nhds_unique ht tendsto_const_nhds
    norm_num at this
  · rw [← hasSum_nat_add_iff' 2]
    have htail : ∀ n : ℕ, min 1 ((2 : ℝ) ^ (n + 2) / 4) * ((1 / 2) ^ (n + 2) / 1000) = 1 / 4000 * (1 / 2) ^ n :=
      fun n => by
        have h1 : (1 : ℝ) ≤ 2 ^ (n + 2) / 4 := by
          rw [le_div_iff₀ (by norm_num), pow_add]
          have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          nlinarith
        rw [min_eq_left h1, pow_add]
        ring_nf
    simp only [htail]
    have hg := (hasSum_geometric_two).mul_left (1 / 4000 : ℝ)
    norm_num [Finset.sum_range_succ] at hg ⊢
    convert hg using 1

/-- **Four small worked examples of Section 8.** Two independent risks of `5%` give `9.75%`, not `10%` ("Behind the
veil"); two independent rounds at `0.6` have the sum `1.2` and pass without a harm with chance `0.16` ("The rule under
the regime's reading"); potency `1/100`, a common miss bound of `1/10` and one adversarial party among `2^t` of equal
exposure give the floor `10⁻³·2⁻ᵗ` ("A threshold at every moment"); and a raise of `1/1000` buys `11.1` rounds at
Appendix D's allotment `9/100000` ("When the allowance runs out"). -/
theorem worked_small_examples :
    (1 - (1 - 1 / 20 : ℝ) ^ 2 = 39 / 400 ∧ (39 / 400 : ℝ) < 1 / 10) ∧
      ((3 / 5 : ℝ) + 3 / 5 = 6 / 5 ∧ (1 - 3 / 5 : ℝ) ^ 2 = 4 / 25) ∧
      (∀ t : ℕ, (1 / 100 : ℝ) * (1 / 10) * (1 / 2 ^ t) = 1 / 1000 * (1 / 2) ^ t) ∧
      |(1 / 1000 : ℝ) / (9 / 100000) - 111 / 10| ≤ 1 / 20 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun t => ?_, ?_⟩
  · rw [div_pow, one_pow]; ring_nf
  · rw [abs_le]; constructor <;> norm_num

/-! ## What a gate can enforce (Section 4, after Proposition 4.2) -/

/-- **A class whose harmful and useful requests share their observed law (Section 4, after Proposition 4.2).** If
every route of the class carries harmful mass `c` times its useful mass, every randomized public gate lets through
harmful mass exactly `c` times the useful mass it serves; when both totals are positive, it passes the same share of
the class's harmful mass as of its useful mass. -/
theorem shared_law_same_share {O ι : Type} [Fintype ι] (routes : Finset (List (Visit O)))
    (wU wH : List (Visit O) → ℝ) (c : ℝ) (μ : ι → ℝ) (gs : ι → O → Bool)
    (hratio : ∀ r ∈ routes, wH r = c * wU r) :
    massPassed routes wH μ gs = c * massPassed routes wU μ gs ∧
      (0 < ∑ r ∈ routes, wU r → 0 < ∑ r ∈ routes, wH r →
        massPassed routes wH μ gs / ∑ r ∈ routes, wH r = massPassed routes wU μ gs / ∑ r ∈ routes, wU r) := by
  have hmass : massPassed routes wH μ gs = c * massPassed routes wU μ gs := by
    unfold massPassed
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr => by rw [hratio r hr]; ring_nf
  have htot : ∑ r ∈ routes, wH r = c * ∑ r ∈ routes, wU r := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr => hratio r hr
  refine ⟨hmass, fun hU hH => ?_⟩
  have hc : c ≠ 0 := by
    intro h0
    rw [htot, h0, zero_mul] at hH
    exact lt_irrefl _ hH
  rw [hmass, htot, mul_div_mul_left _ _ hc]

/-! ## Entry, restriction, and incentives (Section 9) -/

/-- **The one-time cap of lifetime funds grows with the deposit (Section 9.1, the deposit with removal).** With
lifetime funds `B`, a deposit `b > 0` allows at most `M = ⌊B/b⌋` removals, and a one-time debit `L_R` buys the cap
`θ_R = L_R·κ/(c·M)` (Proposition 10.5, part 2). For `b ≤ b'`, `c > 0`, `κ ≥ 0`, `L_R ≥ 0` and `⌊B/b'⌋ ≥ 1`, the cap at
`b'` is at least the cap at `b`. -/
theorem one_time_cap_grows (B b b' L κ c : ℝ) (hb : 0 < b) (hbb : b ≤ b') (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hM : 0 < ⌊B / b'⌋₊) :
    L * κ / (c * ((⌊B / b⌋₊ : ℕ) : ℝ)) ≤ L * κ / (c * ((⌊B / b'⌋₊ : ℕ) : ℝ)) := by
  have hB : 0 ≤ B := by
    by_contra hB
    have h0 : ⌊B / b'⌋₊ = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_le.mp hB).le (by linarith))
    omega
  have hfl : ⌊B / b'⌋₊ ≤ ⌊B / b⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_left hB hb hbb)
  have hfl' : (((⌊B / b'⌋₊ : ℕ) : ℝ)) ≤ ((⌊B / b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfl
  have hM' : (0 : ℝ) < ((⌊B / b'⌋₊ : ℕ) : ℝ) := by exact_mod_cast hM
  apply div_le_div_of_nonneg_left (mul_nonneg hL hκ)
  · exact mul_pos hc hM'
  · exact mul_le_mul_of_nonneg_left hfl' hc.le

/-- **Parties who leave raise the cap of those who stay (Section 9.2, after Proposition 9.3).** The common cap of an
allotment `a ≥ 0` is `a/(G + U)`, with `G = c·m > 0` the deliberate term and `U` the sum of the parties' own hazards
`u_p ≥ 0`. When the parties outside `S ⊆ P` leave, taking their own hazard with them, the cap of those who stay is at
least the cap before; it is strictly larger when `a > 0` and some party that leaves has `u_p > 0`. -/
theorem leavers_raise_cap {ι : Type} [DecidableEq ι] (P S : Finset ι) (hSP : S ⊆ P) (u : ι → ℝ) (hu : ∀ p ∈ P, 0 ≤ u p)
    (a G : ℝ) (ha : 0 ≤ a) (hG : 0 < G) :
    a / (G + ∑ p ∈ P, u p) ≤ a / (G + ∑ p ∈ S, u p) ∧
      (0 < a → (∃ p ∈ P \ S, 0 < u p) → a / (G + ∑ p ∈ P, u p) < a / (G + ∑ p ∈ S, u p)) := by
  have hS0 : 0 ≤ ∑ p ∈ S, u p := Finset.sum_nonneg fun p hp => hu p (hSP hp)
  have hsplit : ∑ p ∈ P \ S, u p + ∑ p ∈ S, u p = ∑ p ∈ P, u p := Finset.sum_sdiff hSP
  have hD0 : 0 ≤ ∑ p ∈ P \ S, u p := Finset.sum_nonneg fun p hp => hu p (Finset.mem_sdiff.mp hp).1
  refine ⟨div_le_div_of_nonneg_left ha (by linarith) (by linarith), fun ha' ⟨p, hp, hup⟩ => ?_⟩
  have hD : 0 < ∑ p ∈ P \ S, u p :=
    lt_of_lt_of_le hup (Finset.single_le_sum (fun q hq => hu q (Finset.mem_sdiff.mp hq).1) hp)
  exact div_lt_div_of_pos_left ha' (by linarith) (by linarith)

end Veil.GenerationsII
