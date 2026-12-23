/-
veil: release 56, judgments set wrong, outside terms raised on purpose, reviews against an adversary that chooses its
class, and the cap with injected input (Section 13). PROOFS, 23 December 2026.
The statements are those of statements/Judgment_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.TopSum
import Veil.Risk
import Veil.Round
import Veil.Rule
import Veil.WeighedAccount

/-!
# Veil.Judgment: attacks on what the regime takes as stated

1. Proposition 13.18, a judgment set wrong. The charge of a round is `Veil.hazard m c u e = c · Top_m(e) + Σ u_p e_p`,
   with `c = γ ῑ`. `top_scale`: the `m'` largest exposures are at most `m' / m` times the `m` largest. (a) `too_low`:
   the chance of a harm in the rounds considered is at most `κ (m' / m) L₀ + δ'`, on any probability space with a
   filtration, for plans, escape chances, and charges that adapt to the past, and for any set of rounds;
   `true_charge_le` a round, `true_charge_attained` its equality. (b) `too_high_bound`: the bound stands;
   `too_high_cap`: the common cap is at least `m / (κ m')` of the one at the true values, `too_high_cap_attained`: with
   no own hazard it is that.
2. Proposition 13.19, outside terms raised on purpose, for the adversary whose work runs where the plan puts it
   (`Veil.riskHazard`) and for the one that Section 10 assumes (`assumedHazard`), with the honest work that the checks
   refuse (`withRefusals`). (a) `route_is_served_planned`, `route_is_served_either`: every least plan serves the party
   in full; `served_for_the_route`: a party refused before, served after. (b) `keep_terms_planned`,
   `keep_terms_assumed`: what a plan kept at the earlier terms costs; `keep_terms_attained`: the bound is attained.
3. Proposition 13.6(3), the rule for an adversary that chooses its class: `worst_class_least`, `rule_stops`.
4. Proposition 13.15, the common cap at every escape chance of injected input: `injected_cap_iff`,
   `injected_cap_safe`, `injected_cap_second`, `worked_injected_cap`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

namespace Veil.Judgment

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### 1. A judgment set wrong (Proposition 13.18) -/

/-- **The `m'` largest exposures average no more than the `m` largest:** `m · Top_{m'}(e) ≤ m' · Top_m(e)` for
`m ≤ m' ≤ n`, whatever the signs of the exposures. -/
theorem top_scale (m m' : ℕ) (e : ι → ℝ) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι) :
    (m : ℝ) * Veil.topSum m' e ≤ m' * Veil.topSum m e := by
  obtain ⟨A, hA, hAe⟩ := Veil.exists_topSum_eq m' e hm'
  obtain ⟨B, _, hB, hBe⟩ := Veil.exists_subset_avg' e m m' A hA hm
  rw [← hAe]
  rw [hA] at hBe
  exact hBe.trans (mul_le_mul_of_nonneg_left (Veil.le_topSum m e B hB) (Nat.cast_nonneg _))

/-- (helper) The sum of the largest exposures is not negative. -/
theorem top_nonneg (m : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) : 0 ≤ Veil.topSum m e := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, _, hAe⟩ := Veil.exists_topSum_eq m e hm
    rw [← hAe]; exact sum_nonneg fun p _ => he p
  · rw [Veil.topSum_of_lt e hm]

/-- (helper) Counting more parties never lowers the sum, for exposures that are not negative. -/
theorem top_count_mono (k m : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (hk : k ≤ m) (hm : m ≤ Fintype.card ι) :
    Veil.topSum k e ≤ Veil.topSum m e := by
  obtain ⟨A, hA, hAe⟩ := Veil.exists_topSum_eq k e (hk.trans hm)
  obtain ⟨B, hAB, hB⟩ := exists_superset_card_eq (s := A) (by rw [hA]; exact hk) hm
  rw [← hAe]
  exact (sum_le_sum_of_subset_of_nonneg hAB fun p _ _ => he p).trans (Veil.le_topSum m e B hB)

/-- **(a), one round.** Let `m` parties be counted, `1 ≤ m`, and let the stated factor `c = γ ῑ` and the stated own
hazards `u` be too low by at most `κ`. If in truth at most `m'` parties are the adversary's, `m ≤ m' ≤ n`, the true
charge is at most `κ (m' / m)` times the stated one. -/
theorem true_charge_le (k m m' : ℕ) (κ c c' : ℝ) (u u' e : ι → ℝ) (hm0 : 1 ≤ m) (hm : m ≤ m')
    (hm' : m' ≤ Fintype.card ι) (hk : k ≤ m') (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hc' : c' ≤ κ * c) (hu : ∀ p, 0 ≤ u p)
    (hu' : ∀ p, u' p ≤ κ * u p) (he : ∀ p, 0 ≤ e p) :
    Veil.hazard k c' u' e ≤ κ * (m' / m) * Veil.hazard m c u e := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have h1 : (1 : ℝ) ≤ m' / m := by rw [le_div_iff₀ hmr, one_mul]; exact_mod_cast hm
  have h2 : Veil.topSum k e ≤ m' / m * Veil.topSum m e := by
    refine (top_count_mono k m' e he hk hm').trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hmr, mul_comm]
    exact top_scale m m' e hm hm'
  have h3 : c' * Veil.topSum k e ≤ κ * c * (m' / m * Veil.topSum m e) :=
    (mul_le_mul_of_nonneg_right hc' (top_nonneg k e he)).trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hκ hc))
  have h4 : ∑ p, u' p * e p ≤ κ * (m' / m) * ∑ p, u p * e p := by
    have h5 : ∑ p, u' p * e p ≤ κ * ∑ p, u p * e p := by
      rw [mul_sum]
      exact sum_le_sum fun p _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hu' p) (he p)
    have h6 : 0 ≤ ∑ p, u p * e p := sum_nonneg fun p _ => mul_nonneg (hu p) (he p)
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ h6)
    exact le_mul_of_one_le_right hκ h1
  unfold Veil.hazard
  calc c' * Veil.topSum k e + ∑ p, u' p * e p
      ≤ κ * c * (m' / m * Veil.topSum m e) + κ * (m' / m) * ∑ p, u p * e p := add_le_add h3 h4
    _ = κ * (m' / m) * (c * Veil.topSum m e + ∑ p, u p * e p) := by ring

/-- **(a), one round, is attained.** Where all exposures are equal and no party has a hazard of its own, a potency `κ`
times the stated one with `m'` parties for `m` makes the true charge the stated one times `κ m' / m`. -/
theorem true_charge_attained (m m' : ℕ) (κ c x : ℝ) (hm0 : 1 ≤ m) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι) :
    Veil.hazard m' (κ * c) (fun _ : ι => 0) (fun _ => x) =
      κ * (m' / m) * Veil.hazard m c (fun _ : ι => 0) fun _ => x := by
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Veil.hazard_const m' (κ * c) x _ hm', Veil.hazard_const m c x _ (hm.trans hm')]
  simp only [sum_const_zero, add_zero]
  field_simp

/-- **Proposition 13.18(a): a judgment set too low.** A probability space, what the bottleneck has observed by each
round, and any set `J` of rounds. In round `t` the plan is `e t`, the escape chance `ib t`, and the stated charge `γ
(ib t) Top_m(e t) + Σ u_p (e t)_p`; the stated charges of the rounds of `J` sum to at most `L₀` on every path. In truth
the potency `γ'` and the own hazards `u'` are at most `κ` times the stated ones, `k ≤ m'` parties are the adversary's,
and the certificates `G t` hold in all rounds of `J` but with chance at most `δ'`. Then the chance of a severe harm in
the rounds of `J` is at most `κ (m' / m) L₀ + δ'`. -/
theorem too_low {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (J : Set ℕ) [DecidablePred (· ∈ J)] (H G : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t))
    (hGm : ∀ t, MeasurableSet (G t)) (k m m' : ℕ) (hm0 : 1 ≤ m) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι) (hk : k ≤ m')
    (κ γ γ' L₀ δ' : ℝ) (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hγ' : γ' ≤ κ * γ) (u u' : ι → ℝ) (hu : ∀ p, 0 ≤ u p)
    (hu' : ∀ p, u' p ≤ κ * u p) (ib : ℕ → Ω → ℝ) (hib : ∀ t ω, 0 ≤ ib t ω) (e : ℕ → Ω → ι → ℝ)
    (he : ∀ t ω p, 0 ≤ e t ω p)
    (hcover : ∀ t ∈ J, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ Veil.hazard k (γ' * ib t ω) u' (e t ω))
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T with t ∈ J, Veil.hazard m (γ * ib t ω) u (e t ω) ≤ L₀)
    (hδ : μ (⋂ t ∈ J, G t)ᶜ ≤ ENNReal.ofReal δ') :
    μ (⋃ t ∈ J, H t) ≤ ENNReal.ofReal (κ * (m' / m) * L₀) + ENNReal.ofReal δ' := by
  have h0 : 0 ≤ κ * ((m' : ℝ) / m) := mul_nonneg hκ (by positivity)
  have h1 := Veil.WeighedAccount.ledger_rounds (μ := μ) F J H G hH hGm
    (fun t ω => κ * (m' / m) * Veil.hazard m (γ * ib t ω) u (e t ω)) (κ * (m' / m) * L₀)
    (fun t ht => by
      filter_upwards [hcover t ht] with ω h2
      refine h2.trans (true_charge_le k m m' κ (γ * ib t ω) (γ' * ib t ω) u u' (e t ω) hm0 hm hm' hk hκ
        (mul_nonneg hγ (hib t ω)) ?_ hu hu' (he t ω))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hγ' (hib t ω))
    fun T => by
      filter_upwards [hL T] with ω h2
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h2 h0
  rw [add_comm]
  exact h1.trans (add_le_add hδ le_rfl)

/-- **(b), one round.** Stated values that are at least the true ones, with `m' ≥ m` parties counted where `m` are the
adversary's, charge at least the true hazard. -/
theorem stated_charge_ge (m m' : ℕ) (c c' : ℝ) (u u' e : ι → ℝ) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι)
    (hc : 0 ≤ c) (hc' : c ≤ c') (hu' : ∀ p, u p ≤ u' p) (he : ∀ p, 0 ≤ e p) :
    Veil.hazard m c u e ≤ Veil.hazard m' c' u' e := by
  unfold Veil.hazard
  refine add_le_add ?_ (sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hu' p) (he p))
  exact (mul_le_mul_of_nonneg_left (top_count_mono m m' e he hm hm') hc).trans
    (mul_le_mul_of_nonneg_right hc' (top_nonneg m' e he))

/-- **Proposition 13.18(b): a judgment set too high, and the bound stands.** With the true charge below the stated one
in every round, the chance of a severe harm in the rounds of `J` is at most `L₀ + δ'`, as stated. -/
theorem too_high_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (J : Set ℕ) [DecidablePred (· ∈ J)] (H G : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t))
    (hGm : ∀ t, MeasurableSet (G t)) (m m' : ℕ) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι)
    (γ γ' L₀ δ' : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ γ') (u u' : ι → ℝ) (hu' : ∀ p, u p ≤ u' p) (ib : ℕ → Ω → ℝ)
    (hib : ∀ t ω, 0 ≤ ib t ω) (e : ℕ → Ω → ι → ℝ) (he : ∀ t ω p, 0 ≤ e t ω p)
    (hcover : ∀ t ∈ J, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ Veil.hazard m (γ * ib t ω) u (e t ω))
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T with t ∈ J, Veil.hazard m' (γ' * ib t ω) u' (e t ω) ≤ L₀)
    (hδ : μ (⋂ t ∈ J, G t)ᶜ ≤ ENNReal.ofReal δ') :
    μ (⋃ t ∈ J, H t) ≤ ENNReal.ofReal L₀ + ENNReal.ofReal δ' := by
  have h1 := Veil.WeighedAccount.ledger_rounds (μ := μ) F J H G hH hGm
    (fun t ω => Veil.hazard m' (γ' * ib t ω) u' (e t ω)) L₀
    (fun t ht => by
      filter_upwards [hcover t ht] with ω h2
      exact h2.trans (stated_charge_ge m m' (γ * ib t ω) (γ' * ib t ω) u u' (e t ω) hm hm'
        (mul_nonneg hγ (hib t ω)) (mul_le_mul_of_nonneg_right hγ' (hib t ω)) hu' (he t ω))) hL
  rw [add_comm]
  exact h1.trans (add_le_add hδ le_rfl)

omit [DecidableEq ι] in
/-- **Proposition 13.18(b), the price.** Let the stated factor `c'` and own hazards `u'` be at most `κ` times the true
`c` and `u`, and let `m' ≥ m ≥ 1` parties be counted. The common cap `a / (c' m' + Σ u'_p)` is at least `m / (κ m')` of
the cap `a / (c m + Σ u_p)` that the true values would give. -/
theorem too_high_cap (m m' : ℕ) (κ a c c' : ℝ) (u u' : ι → ℝ) (hm0 : 1 ≤ m) (hm : m ≤ m') (hκ : 0 < κ) (ha : 0 ≤ a)
    (hc' : c' ≤ κ * c) (hu : ∀ p, 0 ≤ u p) (hu' : ∀ p, u' p ≤ κ * u p) (hden : 0 < c' * m' + ∑ p, u' p) :
    m / (κ * m') * (a / (c * m + ∑ p, u p)) ≤ a / (c' * m' + ∑ p, u' p) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have hmr' : (0 : ℝ) < m' := hmr.trans_le hmm
  have hU : 0 ≤ ∑ p, u p := sum_nonneg fun p _ => hu p
  have hU' : ∑ p, u' p ≤ κ * ∑ p, u p := by rw [mul_sum]; exact sum_le_sum fun p _ => hu' p
  have h1 : c' * m' + ∑ p, u' p ≤ κ * (m' / m) * (c * m + ∑ p, u p) := by
    have h2 : c' * m' ≤ κ * c * m' := mul_le_mul_of_nonneg_right hc' hmr'.le
    have h3 : κ * ∑ p, u p ≤ κ * (m' / m) * ∑ p, u p := by
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hκ.le ?_) hU
      rw [le_div_iff₀ hmr, one_mul]; exact hmm
    have h4 : κ * (m' / m) * (c * m + ∑ p, u p) = κ * c * m' + κ * (m' / m) * ∑ p, u p := by
      field_simp
    linarith
  have hden' : 0 < c * m + ∑ p, u p := by
    have h5 : 0 < κ * ((m' : ℝ) / m) := by positivity
    by_contra h6
    exact absurd (hden.trans_le h1) (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h5.le (not_lt.1 h6)))
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hden]
  have h7 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hmr.le)
  have h8 : a * m * (κ * (m' / m) * (c * m + ∑ p, u p)) = a * (κ * m' * (c * m + ∑ p, u p)) := by field_simp
  linarith

/-- **(b), the price, is attained** where no party has a hazard of its own and every value is stated at `κ` times the
truth. -/
theorem too_high_cap_attained (m m' : ℕ) (κ a c : ℝ) (hm0 : 1 ≤ m) (hm : m ≤ m') (hκ : 0 < κ) (hc : 0 < c) :
    a / (κ * c * m') = m / (κ * m') * (a / (c * m)) := by
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hmr' : (m' : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' ≠ 0)
  field_simp

/-- **The worked figures.** A potency stated ten times too low, with twelve adversarial parties where six are counted,
turns the allowance `0.009` into `0.18`. Stated ten times too high, with the own hazards, it takes the common cap from
`0.290` to `0.029`. -/
theorem worked_judgment :
    (10 : ℝ) * ((12 : ℕ) / (6 : ℕ)) * (9 / 1000) = 18 / 100 ∧
    |(9 / 100000 : ℝ) / (6 * (1 / 1000) * (335 / 10000) + 109 / 1000000) - 290 / 1000| < 5 / 10000 ∧
    |(9 / 100000 : ℝ) / (10 * (6 * (1 / 1000) * (335 / 10000) + 109 / 1000000)) - 29 / 1000| < 5 / 100000 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-! ### 2. Outside terms raised on purpose (Proposition 13.19) -/

/-- (definition) `ũ_p = u_p + f̄_v (λ_p u°_p − u_p)⁺`: a party's own hazard for each unit served, with the share `fv`
of its honest work that the checks refuse and that then runs outside with chance `λ_p`. -/
noncomputable def withRefusals (fv : ℝ) (lam u uo : ι → ℝ) (p : ι) : ℝ :=
  u p + fv * max (lam p * uo p - u p) 0

/-- (definition) The total for the adversary that Section 10 assumes, which chooses its route and tries again: a unit
served goes unchecked with chance `ῑ ⊕ λ_p`, so its entry is `γ (λ_p D_p + ῑ (1 − λ_p) e_p)`. -/
noncomputable def assumedHazard (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : ℝ :=
  Veil.topSum m (fun p => g * (lam p * D p + ib * (1 - lam p) * e p)) +
    ∑ p, (u p * e p + lam p * uo p * (D p - e p))

/-- (definition) A plan within the demands `D` that no other such plan betters, for a total `T`. -/
def Least (T : (ι → ℝ) → ℝ) (D e : ι → ℝ) : Prop :=
  (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧ ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p ∧ e' p ≤ D p) → T e ≤ T e'

omit [DecidableEq ι] in
/-- **For the adversary whose work runs where the plan puts it,** the least plans are those of release 10. -/
theorem least_iff (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) :
    Least (Veil.riskHazard m g ib lam u uo D) D e ↔ Veil.Rule.LeastPlan m g ib lam u uo D e := by
  exact Iff.rfl

/-- **The two adversaries.** The entry of the one assumed is at least that of the other, by `γ λ_p (1 − ῑ)` a unit
served, which is what the checks stop and is tried again outside. At share `1` a unit served has the entry `γ` whatever
`ῑ` is. -/
theorem two_entries (g ib l D e : ℝ) :
    g * (l * D + ib * (1 - l) * e) = g * (ib * e + l * (D - e)) + g * (l * (1 - ib) * e) ∧
    g * (1 * D + ib * (1 - 1) * e) = g * D := by
  constructor <;> ring

/-- (helper) If one entry rises by at most `r`, so does the sum of the `m` largest. -/
theorem top_one_entry (m : ℕ) (x x' : ι → ℝ) (q : ι) (r : ℝ) (hr : 0 ≤ r) (hq : x' q ≤ x q + r)
    (h : ∀ p, p ≠ q → x' p = x p) : Veil.topSum m x' ≤ Veil.topSum m x + r := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, hA, hAe⟩ := Veil.exists_topSum_eq m x' hm
    rw [← hAe]
    have h1 : ∑ p ∈ A, x' p ≤ ∑ p ∈ A, (x p + if p = q then r else 0) := sum_le_sum fun p _ => by
      by_cases hp : p = q
      · rw [hp, ite_eq_left rfl]; exact hq
      · rw [ite_eq_right hp, h p hp, add_zero]
    refine h1.trans ?_
    rw [sum_add_distrib]
    refine add_le_add (Veil.le_topSum m x A hA) ?_
    rw [sum_ite_eq']
    split_ifs
    exacts [le_rfl, hr]
  · rw [Veil.topSum_of_lt x' hm, Veil.topSum_of_lt x hm, zero_add]; exact hr

/-- (helper) A plan that serves `q` less than its demand is not least, if a unit more raises its entry by at most `r ≥
0` and lowers the own term by more. -/
theorem serve_full (m : ℕ) (D e own : ι → ℝ) (entry : ι → ℝ → ℝ) (T : (ι → ℝ) → ℝ) (C : ι → ℝ)
    (hT : ∀ e, T e = Veil.topSum m (fun p => entry p (e p)) + ∑ p, (C p + own p * e p)) (q : ι) (r : ℝ) (hr : 0 ≤ r)
    (hentry : ∀ x y, x ≤ y → entry q y ≤ entry q x + r * (y - x)) (hown : own q + r < 0) (h : Least T D e) :
    e q = D q := by
  by_contra h0
  have hlt : e q < D q := lt_of_le_of_ne (h.1 q).2 h0
  set e' := Function.update e q (D q) with he'
  have hq : e' q = D q := Function.update_self _ _ _
  have hne : ∀ p, p ≠ q → e' p = e p := fun p hp => Function.update_of_ne hp _ _
  have h1 := h.2 e' fun p => by
    by_cases hp : p = q
    · rw [hp, hq]; exact ⟨(h.1 q).1.trans (h.1 q).2, le_rfl⟩
    · rw [hne p hp]; exact h.1 p
  rw [hT, hT] at h1
  have h2 := top_one_entry m (fun p => entry p (e p)) (fun p => entry p (e' p)) q (r * (D q - e q))
    (mul_nonneg hr (by linarith)) (by simp only [hq]; exact hentry _ _ hlt.le)
    fun p hp => by simp only [hne p hp]
  have h3 : ∑ p, (C p + own p * e' p) = ∑ p, (C p + own p * e p) + own q * (D q - e q) := by
    have h4 : ∀ p, C p + own p * e' p = C p + own p * e p + if p = q then own q * (D q - e q) else 0 := fun p => by
      by_cases hp : p = q
      · rw [hp, hq, ite_eq_left rfl]; ring
      · rw [ite_eq_right hp, hne p hp, add_zero]
    rw [sum_congr rfl fun p _ => h4 p, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ q)]
  have h5 : (own q + r) * (D q - e q) < 0 := mul_neg_of_neg_of_pos hown (by linarith)
  rw [h3] at h1
  linarith

/-- **Proposition 13.19(a), the first condition.** Against the adversary whose work runs where the plan puts it, and
where the checks do not refuse all honest work (`f̄_v < 1`): once `λ_q ≥ ῑ` and `λ_q u°_q > u_q`, every least plan
serves `q` in full. -/
theorem route_is_served_planned (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g) (hfv : fv < 1)
    (hlam : ib ≤ lam q) (hown : u q < lam q * uo q)
    (h : Least (Veil.riskHazard m g ib lam (withRefusals fv lam u uo) uo D) D e) : e q = D q := by
  refine Veil.Rule.least_serves_full m g ib lam (withRefusals fv lam u uo) uo D e q hg hlam ?_ h
  rw [withRefusals, max_eq_left (by linarith)]
  nlinarith

/-- **Proposition 13.19(a), the second condition, against either adversary.** Once `λ_q u°_q − ũ_q > γ ῑ (1 − λ_q)`,
every least plan serves `q` in full, whichever of the two adversaries it is least against, and whatever share of honest
work the checks refuse. -/
theorem route_is_served_either (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g) (hib0 : 0 ≤ ib)
    (hib1 : ib ≤ 1) (hl0 : 0 ≤ lam q) (hl1 : lam q ≤ 1)
    (hown : g * ib * (1 - lam q) < lam q * uo q - withRefusals fv lam u uo q)
    (h : Least (Veil.riskHazard m g ib lam (withRefusals fv lam u uo) uo D) D e ∨
      Least (assumedHazard m g ib lam (withRefusals fv lam u uo) uo D) D e) : e q = D q := by
  have hr : 0 ≤ g * ib * (1 - lam q) := mul_nonneg (mul_nonneg hg hib0) (by linarith)
  rcases h with h | h
  · refine serve_full m D e (fun p => withRefusals fv lam u uo p - lam p * uo p)
      (fun p x => g * (ib * x + lam p * (D p - x))) _ (fun p => lam p * uo p * D p) (fun e => ?_) q
      (g * ib * (1 - lam q)) hr (fun x y hxy => ?_) (by linarith) h
    · rw [Veil.riskHazard]
      congr 1
      exact sum_congr rfl fun p _ => by ring
    · have h1 : g * (ib - lam q) ≤ g * ib * (1 - lam q) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hg
      have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hxy)
      linarith
  · refine serve_full m D e (fun p => withRefusals fv lam u uo p - lam p * uo p)
      (fun p x => g * (lam p * D p + ib * (1 - lam p) * x)) _ (fun p => lam p * uo p * D p) (fun e => ?_) q
      (g * ib * (1 - lam q)) hr (fun x y _ => le_of_eq (by ring)) (by linarith) h
    rw [assumedHazard]
    congr 1
    exact sum_congr rfl fun p _ => by ring

/-- (helper) One party: the sum of the largest entry is the entry. -/
theorem one_party_totals (g ib l u uo D x : ℝ) :
    Veil.riskHazard 1 g ib (fun _ : Fin 1 => l) (fun _ => u) (fun _ => uo) (fun _ => D) (fun _ => x) =
      g * (ib * x + l * (D - x)) + (u * x + l * uo * (D - x)) ∧
    assumedHazard 1 g ib (fun _ : Fin 1 => l) (fun _ => u) (fun _ => uo) (fun _ => D) (fun _ => x) =
      g * (l * D + ib * (1 - l) * x) + (u * x + l * uo * (D - x)) := by
  constructor
  · rw [Veil.riskHazard, Veil.Rule.topSum_one_fin1, Fin.sum_univ_one]
  · rw [assumedHazard, Veil.Rule.topSum_one_fin1, Fin.sum_univ_one]

/-- (helper) A plan for one party is one number. -/
theorem one_party_plan (e : Fin 1 → ℝ) : e = fun _ => e 0 := by
  ext p; fin_cases p; rfl

/-- (helper) The least plans of one party whose total is a line. -/
theorem least_line (T : (Fin 1 → ℝ) → ℝ) (D A B : ℝ) (hD : 0 ≤ D) (hT : ∀ x : ℝ, T (fun _ => x) = A + B * x)
    (e : Fin 1 → ℝ) : (0 < B → (Least T (fun _ => D) e ↔ e 0 = 0)) ∧ (B < 0 → (Least T (fun _ => D) e ↔ e 0 = D)) ∧
      (B = 0 → (Least T (fun _ => D) e ↔ 0 ≤ e 0 ∧ e 0 ≤ D)) := by
  have hTe : ∀ e : Fin 1 → ℝ, T e = A + B * e 0 := fun e => by
    conv_lhs => rw [one_party_plan e]
    exact hT _
  have key : Least T (fun _ => D) e ↔ (0 ≤ e 0 ∧ e 0 ≤ D) ∧ ∀ x : ℝ, 0 ≤ x → x ≤ D → B * e 0 ≤ B * x := by
    constructor
    · intro h
      refine ⟨h.1 0, fun x hx0 hxD => ?_⟩
      have h1 := h.2 (fun _ => x) fun _ => ⟨hx0, hxD⟩
      rw [hTe, hT] at h1
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨fun p => by fin_cases p; exact h1, fun e' he' => ?_⟩
      rw [hTe, hTe]
      linarith [h2 (e' 0) (he' 0).1 (he' 0).2]
  refine ⟨fun hB => ?_, fun hB => ?_, fun hB => ?_⟩ <;> rw [key]
  · constructor
    · rintro ⟨h1, h2⟩
      nlinarith [h2 0 le_rfl hD]
    · intro h
      rw [h]
      exact ⟨⟨le_rfl, hD⟩, fun x hx _ => by nlinarith⟩
  · constructor
    · rintro ⟨h1, h2⟩
      nlinarith [h2 D hD le_rfl]
    · intro h
      rw [h]
      exact ⟨⟨hD, le_rfl⟩, fun x _ hx => by nlinarith⟩
  · rw [hB]
    simp

/-- **A route built to be served.** One party, `γ = 1`, `ῑ = 1/10`, no hazard inside, and a hazard of `1/2` a unit
outside. While its refused work cannot run outside (`λ = 0`), every least plan refuses it, against either adversary.
Once it has made its share `1`, every least plan serves it in full, against either adversary. -/
theorem served_for_the_route (l : ℝ) (e : Fin 1 → ℝ) :
    let T₁ := Veil.riskHazard 1 1 (1 / 10) (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 1 / 2) fun _ => 1
    let T₂ := assumedHazard 1 1 (1 / 10) (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 1 / 2) fun _ => 1
    (l = 0 → (Least T₁ (fun _ => 1) e ↔ e 0 = 0) ∧ (Least T₂ (fun _ => 1) e ↔ e 0 = 0)) ∧
      (l = 1 → (Least T₁ (fun _ => 1) e ↔ e 0 = 1) ∧ (Least T₂ (fun _ => 1) e ↔ e 0 = 1)) := by
  intro T₁ T₂
  refine ⟨fun hl => ⟨?_, ?_⟩, fun hl => ⟨?_, ?_⟩⟩
  · exact (least_line T₁ 1 0 (1 / 10) zero_le_one (fun x =>
      (one_party_totals 1 (1 / 10) l 0 (1 / 2) 1 x).1.trans (by rw [hl]; ring)) e).1 (by norm_num)
  · exact (least_line T₂ 1 0 (1 / 10) zero_le_one (fun x =>
      (one_party_totals 1 (1 / 10) l 0 (1 / 2) 1 x).2.trans (by rw [hl]; ring)) e).1 (by norm_num)
  · exact (least_line T₁ 1 (3 / 2) (-(7 / 5)) zero_le_one (fun x =>
      (one_party_totals 1 (1 / 10) l 0 (1 / 2) 1 x).1.trans (by rw [hl]; ring)) e).2.1 (by norm_num)
  · exact (least_line T₂ 1 (3 / 2) (-(1 / 2)) zero_le_one (fun x =>
      (one_party_totals 1 (1 / 10) l 0 (1 / 2) 1 x).2.trans (by rw [hl]; ring)) e).2.1 (by norm_num)

/-- (helper) The own term rises, for each party, by at least nothing and at most the rise of `λ u°` times
`D_p − (1 − f̄_v) e_p`. -/
theorem own_rise (fv u w w' D x : ℝ) (hfv : 0 ≤ fv) (hw : w ≤ w') (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    0 ≤ (u + fv * max (w' - u) 0) * x + w' * (D - x) - ((u + fv * max (w - u) 0) * x + w * (D - x)) ∧
    (u + fv * max (w' - u) 0) * x + w' * (D - x) - ((u + fv * max (w - u) 0) * x + w * (D - x)) ≤
      (w' - w) * (D - (1 - fv) * x) := by
  have h1 : max (w - u) 0 ≤ max (w' - u) 0 := max_le_max (by linarith) le_rfl
  have h2 : max (w' - u) 0 ≤ max (w - u) 0 + (w' - w) :=
    max_le (by linarith [le_max_left (w - u) 0]) (by linarith [le_max_right (w - u) 0])
  have h3 : 0 ≤ fv * x := mul_nonneg hfv hx0
  constructor
  · nlinarith [mul_nonneg h3 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 hxD)]
  · nlinarith [mul_nonneg h3 (sub_nonneg.2 h2)]

omit [DecidableEq ι] in
/-- (helper) The own terms of all parties, where only those of `S` rise. -/
theorem own_sum (fv : ℝ) (lam lam' u uo uo' D e : ι → ℝ) (S : Finset ι) (hfv : 0 ≤ fv)
    (hw : ∀ p, lam p * uo p ≤ lam' p * uo' p) (hS : ∀ p, p ∉ S → lam' p = lam p ∧ uo' p = uo p)
    (he : ∀ p, 0 ≤ e p ∧ e p ≤ D p) :
    ∑ p, (withRefusals fv lam' u uo' p * e p + lam' p * uo' p * (D p - e p)) ≤
      ∑ p, (withRefusals fv lam u uo p * e p + lam p * uo p * (D p - e p)) +
        ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p) := by
  have h1 : ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p) =
      ∑ p, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p) :=
    sum_subset (subset_univ S) fun p _ hp => by rw [(hS p hp).1, (hS p hp).2, sub_self, zero_mul]
  rw [h1, ← sum_add_distrib]
  exact sum_le_sum fun p _ => by
    have h3 := (own_rise fv (u p) _ _ (D p) (e p) hfv (hw p) (he p).1 (he p).2).2
    simp only [withRefusals]; linarith

/-- (helper) The sum of the largest entries is subadditive, with a common factor. -/
theorem top_rise (m : ℕ) (g : ℝ) (hg : 0 ≤ g) (x x' d : ι → ℝ) (h : ∀ p, x' p ≤ x p + g * d p) :
    Veil.topSum m x' ≤ Veil.topSum m x + g * Veil.topSum m d := by
  refine (Veil.topSum_mono m x' (fun p => x p + g * d p) h).trans ((Veil.topSum_add_le m x fun p => g * d p).trans ?_)
  rw [Veil.topSum_smul m d g hg]

/-- **Proposition 13.19(b): the price of keeping the earlier terms, against the adversary whose work runs where the
plan puts it.** The parties of `S` raise their outside terms from `(λ⁰, u⁰)` to `(λ', u')`, each at least as large, and
the other parties' stay. A plan `e` that is least at the earlier terms has, at the new ones, a total above that of
every plan, so above the least, by at most `γ Top_m((λ' − λ⁰) ∘ (D − e)) + Σ_{p ∈ S} (λ'_p u'_p − λ⁰_p u⁰_p) (D_p − (1
− f̄_v) e_p)`. -/
theorem keep_terms_planned (m : ℕ) (g ib fv : ℝ) (lam lam' u uo uo' D e : ι → ℝ) (S : Finset ι) (hg : 0 ≤ g)
    (hfv : 0 ≤ fv) (hl0 : ∀ p, 0 ≤ lam p) (hl : ∀ p, lam p ≤ lam' p) (ho0 : ∀ p, 0 ≤ uo p) (ho : ∀ p, uo p ≤ uo' p)
    (hS : ∀ p, p ∉ S → lam' p = lam p ∧ uo' p = uo p)
    (h : Least (Veil.riskHazard m g ib lam (withRefusals fv lam u uo) uo D) D e) (e' : ι → ℝ)
    (he' : ∀ p, 0 ≤ e' p ∧ e' p ≤ D p) :
    Veil.riskHazard m g ib lam' (withRefusals fv lam' u uo') uo' D e ≤
      Veil.riskHazard m g ib lam' (withRefusals fv lam' u uo') uo' D e' +
        (g * Veil.topSum m (fun p => (lam' p - lam p) * (D p - e p)) +
          ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p)) := by
  have hw : ∀ p, lam p * uo p ≤ lam' p * uo' p := fun p =>
    mul_le_mul (hl p) (ho p) (ho0 p) ((hl0 p).trans (hl p))
  have h1 : Veil.topSum m (fun p => g * (ib * e p + lam' p * (D p - e p))) ≤
      Veil.topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) +
        g * Veil.topSum m (fun p => (lam' p - lam p) * (D p - e p)) :=
    top_rise m g hg _ _ _ fun p => le_of_eq (by ring)
  have h2 : ∑ p, (withRefusals fv lam' u uo' p * e p + lam' p * uo' p * (D p - e p)) ≤
      ∑ p, (withRefusals fv lam u uo p * e p + lam p * uo p * (D p - e p)) +
        ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p) :=
    own_sum fv lam lam' u uo uo' D e S hfv hw hS h.1
  have h4 : Veil.riskHazard m g ib lam (withRefusals fv lam u uo) uo D e' ≤
      Veil.riskHazard m g ib lam' (withRefusals fv lam' u uo') uo' D e' := by
    refine add_le_add (Veil.topSum_mono m _ _ fun p => mul_le_mul_of_nonneg_left ?_ hg) (sum_le_sum fun p _ => ?_)
    · have := mul_le_mul_of_nonneg_right (hl p) (sub_nonneg.2 (he' p).2)
      linarith
    · have h3 := (own_rise fv (u p) _ _ (D p) (e' p) hfv (hw p) (he' p).1 (he' p).2).1
      simp only [withRefusals]; linarith
  have h5 := h.2 e' he'
  unfold Veil.riskHazard at *
  linarith

/-- **Proposition 13.19(b), against the adversary that Section 10 assumes.** The same, with `D` in place of `D − e` in
the first term; the proof gives it with the smaller `D − ῑ e`. -/
theorem keep_terms_assumed (m : ℕ) (g ib fv : ℝ) (lam lam' u uo uo' D e : ι → ℝ) (S : Finset ι) (hg : 0 ≤ g)
    (hib0 : 0 ≤ ib) (hib1 : ib ≤ 1) (hfv : 0 ≤ fv) (hl0 : ∀ p, 0 ≤ lam p) (hl : ∀ p, lam p ≤ lam' p)
    (ho0 : ∀ p, 0 ≤ uo p) (ho : ∀ p, uo p ≤ uo' p) (hS : ∀ p, p ∉ S → lam' p = lam p ∧ uo' p = uo p)
    (h : Least (assumedHazard m g ib lam (withRefusals fv lam u uo) uo D) D e) (e' : ι → ℝ)
    (he' : ∀ p, 0 ≤ e' p ∧ e' p ≤ D p) :
    assumedHazard m g ib lam' (withRefusals fv lam' u uo') uo' D e ≤
      assumedHazard m g ib lam' (withRefusals fv lam' u uo') uo' D e' +
        (g * Veil.topSum m (fun p => (lam' p - lam p) * (D p - ib * e p)) +
          ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p)) ∧
    Veil.topSum m (fun p => (lam' p - lam p) * (D p - ib * e p)) ≤ Veil.topSum m fun p => (lam' p - lam p) * D p := by
  have hw : ∀ p, lam p * uo p ≤ lam' p * uo' p := fun p =>
    mul_le_mul (hl p) (ho p) (ho0 p) ((hl0 p).trans (hl p))
  have h1 : Veil.topSum m (fun p => g * (lam' p * D p + ib * (1 - lam' p) * e p)) ≤
      Veil.topSum m (fun p => g * (lam p * D p + ib * (1 - lam p) * e p)) +
        g * Veil.topSum m (fun p => (lam' p - lam p) * (D p - ib * e p)) :=
    top_rise m g hg _ _ _ fun p => le_of_eq (by ring)
  have h2 : ∑ p, (withRefusals fv lam' u uo' p * e p + lam' p * uo' p * (D p - e p)) ≤
      ∑ p, (withRefusals fv lam u uo p * e p + lam p * uo p * (D p - e p)) +
        ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p) :=
    own_sum fv lam lam' u uo uo' D e S hfv hw hS h.1
  have h4 : assumedHazard m g ib lam (withRefusals fv lam u uo) uo D e' ≤
      assumedHazard m g ib lam' (withRefusals fv lam' u uo') uo' D e' := by
    refine add_le_add (Veil.topSum_mono m _ _ fun p => mul_le_mul_of_nonneg_left ?_ hg) (sum_le_sum fun p _ => ?_)
    · have h5 : ib * e' p ≤ D p := (mul_le_of_le_one_left (he' p).1 hib1).trans (he' p).2
      nlinarith [mul_le_mul_of_nonneg_right (hl p) (sub_nonneg.2 h5)]
    · have h3 := (own_rise fv (u p) _ _ (D p) (e' p) hfv (hw p) (he' p).1 (he' p).2).1
      simp only [withRefusals]; linarith
  have h5 := h.2 e' he'
  refine ⟨?_, Veil.topSum_mono m _ _ fun p => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hl p))⟩
  · unfold assumedHazard at *
    linarith
  · linarith [mul_nonneg hib0 (h.1 p).1]

/-- **The price is attained, against either adversary.** One party with unit demand, refused at the earlier terms, where
every plan is least. Where it raises its share from `ῑ` to `1` with no own hazard, the plan kept costs `γ (1 − ῑ)` more
than the least against the adversary whose work runs where the plan puts it. Where it raises its hazard outside from
`0` to `w` at a fixed share `l`, at `γ = 0`, the plan kept costs `l w` more, against the adversary assumed. Each is the
bound of (b). -/
theorem keep_terms_attained (g ib l w : ℝ) :
    (Least (Veil.riskHazard 1 g ib (fun _ : Fin 1 => ib) (fun _ => 0) (fun _ => 0) fun _ => 1) (fun _ => 1)
        (fun _ => 0) ∧
      Veil.riskHazard 1 g ib (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) =
        Veil.riskHazard 1 g ib (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) +
          g * Veil.topSum 1 (fun _ : Fin 1 => (1 - ib) * (1 - 0))) ∧
    (Least (assumedHazard 1 0 ib (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) fun _ => 1) (fun _ => 1) (fun _ => 0) ∧
      assumedHazard 1 0 ib (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => w) (fun _ => 1) (fun _ => 0) =
        assumedHazard 1 0 ib (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => w) (fun _ => 1) (fun _ => 1) +
          ∑ _p ∈ ({0} : Finset (Fin 1)), (l * w - l * 0) * (1 - (1 - 0) * 0)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine ((least_line _ 1 (g * ib) 0 zero_le_one (fun x => ?_) _).2.2 rfl).2 ⟨le_rfl, zero_le_one⟩
    rw [(one_party_totals g ib ib 0 0 1 x).1]; ring
  · rw [(one_party_totals g ib 1 0 0 1 0).1, (one_party_totals g ib 1 0 0 1 1).1, Veil.Rule.topSum_one_fin1]; ring
  · refine ((least_line _ 1 0 0 zero_le_one (fun x => ?_) _).2.2 rfl).2 ⟨le_rfl, zero_le_one⟩
    rw [(one_party_totals 0 ib l 0 0 1 x).2]; ring
  · rw [(one_party_totals 0 ib l 0 w 1 0).2, (one_party_totals 0 ib l 0 w 1 1).2, sum_singleton]; ring

/-! ### 3. Reviews against an adversary that chooses its class (Proposition 13.6, part 3) -/

section Reviews

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- (definition) The seat-time that an allocation of reviews takes: `Σ_j ω_j k_j`. -/
def cost (ω : J → ℝ) (k : J → ℕ) : ℝ := ∑ j, ω j * k j

/-- (definition) Class `j` is a worst class under `k`: no `X_i ῑ_i(k_i)` is larger than its own. -/
def Worst (X : J → ℝ) (ib : J → ℕ → ℝ) (k : J → ℕ) (j : J) : Prop :=
  ∀ i, X i * ib i (k i) ≤ X j * ib j (k j)

/-- (definition) The rule: start with no review, and give each next review to a worst class, as long as it fits in `K`.
Ties are broken in any way. `Given X ib ω K k` says that the rule can reach the allocation `k`. -/
inductive Given (X : J → ℝ) (ib : J → ℕ → ℝ) (ω : J → ℝ) (K : ℝ) : (J → ℕ) → Prop
  | start : Given X ib ω K fun _ => 0
  | next (k : J → ℕ) (j : J) (hk : Given X ib ω K k) (hj : Worst X ib k j) (hfit : cost ω k + ω j ≤ K) :
      Given X ib ω K (Function.update k j (k j + 1))

/-- (definition) The rule stops at `k`: the next review of the worst class that it picks does not fit. -/
def Stops (X : J → ℝ) (ib : J → ℕ → ℝ) (ω : J → ℝ) (K : ℝ) (k : J → ℕ) : Prop :=
  ∃ j, Worst X ib k j ∧ K < cost ω k + ω j

/-- (helper) One more review of class `j` costs `ω_j`. -/
theorem cost_next (ω : J → ℝ) (k : J → ℕ) (j : J) : cost ω (Function.update k j (k j + 1)) = cost ω k + ω j := by
  have h1 : ∀ i, ω i * ((Function.update k j (k j + 1) i : ℕ) : ℝ) = ω i * k i + if i = j then ω j else 0 := fun i => by
    by_cases hi : i = j
    · rw [hi, Function.update_self, ite_eq_left rfl]; push_cast; ring
    · rw [Function.update_of_ne hi, ite_eq_right hi, add_zero]
  rw [cost, sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ j)]
  rfl

/-- (helper) Every review went to a class that was then at least as bad as any class is now. -/
theorem given_reviews (X : J → ℝ) (hX : ∀ j, 0 ≤ X j) (ib : J → ℕ → ℝ) (hib : ∀ j, Antitone (ib j)) (ω : J → ℝ) (K : ℝ)
    (k : J → ℕ) (h : Given X ib ω K k) : ∀ i, ∀ n < k i, ∀ l, X l * ib l (k l) ≤ X i * ib i n := by
  induction h with
  | start => exact fun i n hn => absurd hn (Nat.not_lt_zero n)
  | next k j hk hj hfit ih =>
    intro i n hn l
    have h1 : X l * ib l (Function.update k j (k j + 1) l) ≤ X l * ib l (k l) := by
      refine mul_le_mul_of_nonneg_left (hib l ?_) (hX l)
      by_cases hl : l = j
      · rw [hl, Function.update_self]; exact Nat.le_succ _
      · rw [Function.update_of_ne hl]
    refine h1.trans ?_
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self] at hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h2 | h2
      · exact ih i n h2 l
      · rw [h2]; exact hj l
    · rw [Function.update_of_ne hi] at hn
      exact ih i n hn l

/-- **Proposition 13.6(3): the rule finds the least worst class.** Let no `ῑ_j` rise with the number of reviews, and
let the exposures `X_j` and the times `ω_j` be nonnegative, equal or not. Where the rule stops, no allocation within
`K` has a smaller worst class: for every `k'` with `Σ ω_j k'_j ≤ K`, some class is at least as bad under `k'` as every
class is under `k`. -/
theorem worst_class_least (X : J → ℝ) (hX : ∀ j, 0 ≤ X j) (ib : J → ℕ → ℝ) (hib : ∀ j, Antitone (ib j)) (ω : J → ℝ)
    (hω : ∀ j, 0 ≤ ω j) (K : ℝ) (k : J → ℕ) (h : Given X ib ω K k) (hs : Stops X ib ω K k) (k' : J → ℕ)
    (hk' : cost ω k' ≤ K) : ∃ i, ∀ l, X l * ib l (k l) ≤ X i * ib i (k' i) := by
  obtain ⟨j, hj, hK⟩ := hs
  by_contra h0
  push Not at h0
  have h1 : ∀ i, X i * ib i (k' i) < X j * ib j (k j) := fun i => by
    obtain ⟨l, hl⟩ := h0 i
    exact hl.trans_le (hj l)
  have h2 : ∀ i, k i ≤ k' i := fun i => by
    by_contra h3
    exact absurd (given_reviews X hX ib hib ω K k h i (k' i) (not_le.1 h3) j) (not_le.2 (h1 i))
  have h4 : k j + 1 ≤ k' j := by
    by_contra h3
    exact absurd (mul_le_mul_of_nonneg_left (hib j (Nat.lt_succ_iff.1 (not_le.1 h3))) (hX j)) (not_le.2 (h1 j))
  have h5 : cost ω (Function.update k j (k j + 1)) ≤ cost ω k' := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hω i)
    by_cases hi : i = j
    · rw [hi, Function.update_self]; exact_mod_cast h4
    · rw [Function.update_of_ne hi]; exact_mod_cast h2 i
  rw [cost_next] at h5
  linarith

/-- (helper) What the rule gives fits in `K`. -/
theorem given_fits (X : J → ℝ) (ib : J → ℕ → ℝ) (ω : J → ℝ) (K : ℝ) (hK : 0 ≤ K) (k : J → ℕ) (h : Given X ib ω K k) :
    cost ω k ≤ K := by
  cases h with
  | start => simpa [cost] using hK
  | next k j _ _ hfit => rw [cost_next]; exact hfit

/-- **The rule stops,** within `K`, if every review takes some time and there is a class. -/
theorem rule_stops [Nonempty J] (X : J → ℝ) (ib : J → ℕ → ℝ) (ω : J → ℝ) (hω : ∀ j, 0 < ω j) (K : ℝ) (hK : 0 ≤ K) :
    ∃ k, Given X ib ω K k ∧ Stops X ib ω K k ∧ cost ω k ≤ K := by
  by_contra h0
  push Not at h0
  have h1 : ∀ n : ℕ, ∃ k, Given X ib ω K k ∧ ∑ j, k j = n := fun n => by
    induction n with
    | zero => exact ⟨fun _ => 0, Given.start, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk, hn⟩ := ih
      obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => X i * ib i (k i)) univ_nonempty
      have hj' : Worst X ib k j := fun i => hj i (mem_univ i)
      have hfit : cost ω k + ω j ≤ K := by
        by_contra h2
        exact absurd (given_fits X ib ω K hK k hk) (not_le.2 (h0 k hk ⟨j, hj', not_le.1 h2⟩))
      refine ⟨_, Given.next k j hk hj' hfit, ?_⟩
      rw [sum_update_of_mem (mem_univ j), ← hn, ← add_sum_erase univ k (mem_univ j), sdiff_singleton_eq_erase]
      omega
  obtain ⟨j₀, -, hj₀⟩ := exists_min_image univ ω univ_nonempty
  obtain ⟨n, hn⟩ := exists_nat_gt (K / ω j₀)
  obtain ⟨k, hk, hkn⟩ := h1 n
  have h2 : ω j₀ * n ≤ cost ω k := by
    rw [← hkn]; push_cast; rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hj₀ i (mem_univ i)) (Nat.cast_nonneg _)
  rw [div_lt_iff₀ (hω j₀)] at hn
  linarith [given_fits X ib ω K hK k hk]

end Reviews

/-! ### 4. The common cap with injected input (Proposition 13.15) -/

/-- **Proposition 13.15, at every escape chance of injected input.** A share `φ` of each party's exposure reads input
the adversary can reach and carries the charge `c_I`, besides the charges of the round. At a common level `θ` the
certified hazard is `θ (c m + c_I φ n + U)`, which is within the allotment `a` exactly when `θ ≤ a / (c m + c_I φ n +
U)`. No premise relates `c_I` to `c`. -/
theorem injected_cap_iff (m : ℕ) (c cI φ a θ : ℝ) (u : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hden : 0 < c * m + cI * φ * Fintype.card ι + ∑ p, u p) :
    Veil.hazard m c u (fun _ => θ) + cI * ∑ _p : ι, φ * θ = θ * (c * m + cI * φ * Fintype.card ι + ∑ p, u p) ∧
    (Veil.hazard m c u (fun _ => θ) + cI * ∑ _p : ι, φ * θ ≤ a ↔
      θ ≤ a / (c * m + cI * φ * Fintype.card ι + ∑ p, u p)) := by
  have h1 : Veil.hazard m c u (fun _ => θ) + cI * ∑ _p : ι, φ * θ =
      θ * (c * m + cI * φ * Fintype.card ι + ∑ p, u p) := by
    rw [Veil.hazard_const m c θ u hm, sum_const, card_univ, nsmul_eq_mul]; ring
  exact ⟨h1, by rw [h1, le_div_iff₀ hden]⟩

/-- **Every plan under the cap is safe:** if no party is served more than `a / (c m + c_I φ n + U)`, whatever the
demands, the certified hazard of the round, injected input included, is within `a`. -/
theorem injected_cap_safe (m : ℕ) (c cI φ a : ℝ) (u e : ι → ℝ) (hm : m ≤ Fintype.card ι) (hc : 0 ≤ c) (hcI : 0 ≤ cI)
    (hφ : 0 ≤ φ) (hu : ∀ p, 0 ≤ u p) (hden : 0 < c * m + cI * φ * Fintype.card ι + ∑ p, u p)
    (he : ∀ p, e p ≤ a / (c * m + cI * φ * Fintype.card ι + ∑ p, u p)) :
    Veil.hazard m c u e + cI * ∑ p, φ * e p ≤ a := by
  refine le_trans ?_ ((injected_cap_iff m c cI φ a _ u hm hden).2.2 le_rfl)
  unfold Veil.hazard
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Veil.topSum_mono m _ _ he) hc)
    (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (he p) (hu p)))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (he p) hφ) hcI)

omit [DecidableEq ι] in
/-- **The second cap,** `a / (c (m + φ n) + U)`, which needs no value of `c_I`, is no larger if `c_I ≤ c`. -/
theorem injected_cap_second (m : ℕ) (c cI φ a : ℝ) (u : ι → ℝ) (ha : 0 ≤ a) (hφ : 0 ≤ φ) (hcI : cI ≤ c)
    (hden : 0 < c * m + cI * φ * Fintype.card ι + ∑ p, u p) :
    a / (c * (m + φ * Fintype.card ι) + ∑ p, u p) ≤ a / (c * m + cI * φ * Fintype.card ι + ∑ p, u p) := by
  refine div_le_div_of_nonneg_left ha hden ?_
  have h1 := mul_le_mul_of_nonneg_right hcI (mul_nonneg hφ (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)))
  linarith

/-- **Nothing certified about injected input.** In the round of Section 10, with an escape chance of `1` for injected
input, `c_I = γ = 1/1000`, and a tenth of all exposure that reads it, the common cap falls from `0.290` to `0.0087`. -/
theorem worked_injected_cap :
    |(9 / 100000 : ℝ) / (1 / 1000 * (335 / 10000) * 6 + 1 / 1000 * (1 / 10) * 100 + 109 / 1000000) - 87 / 10000| <
      5 / 100000 := by
  rw [abs_lt]; constructor <;> norm_num

end Veil.Judgment
