/-
veil: release 57, short bounds of Section S9.13 and notes beside them, third part. PROOFS, 23 December 2026.
The statements are those of statements/ShortBoundsIII_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.TopSum
import Veil.Round
import Veil.Risk
import Veil.Judgment
import Veil.Install
import Veil.Streamline

/-!
# Veil.ShortBoundsIII: Section S9.13, items (4), (8), and (11), and notes beside them

1. *Outside terms and judgments.* `overstated_outside`: S9.13(4). `terms_too_high_planned`, `terms_too_high_assumed`:
   what a plan costs that is least at outside terms stated too high, for the two adversaries of Section 10.
   `three_numbers`: `max(a, O) ≤ H ≤ a + O` for a round's plan, with refusals and shares apart (Section S9.10).
   `too_low_product`: Proposition 13.18(a), read on the product `γ ῑ`. `capital_count`: the count of parties when the
   capital is stated too low. `lineage_share_cap`, `worked_lineage_caps`: the common cap by the share of the lineages
   that may be adversarial.
2. *S9.13(8), judges under a flood.* `judges_under_flood`, `largest_docket_enough`.
3. *S9.13(11), one line each.* `units_to_finding`, `split_secret`, `captured_reader`, `out_of_pool`, `carriers_reach`,
   `review_makes_work`, `fund_pays_in_time`, `induced_finding`, `between_honest`.
4. *A clean record and use without end (Section S9.8).* `clean_record_adds_nothing` for any prior,
   `ever_after_one_rate`, `ever_after_near`.
5. *A quiet record (Section 5).* `quiet_record_not_summable`, `faster_watch_summable`.

Chances given the past are conditional expectations with respect to a filtration, or to the past of one step. The
controls are in `Veil.ShortBoundsIIIControls`.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Veil.ShortBoundsIII

/-! ### 1. Section S9.13(4): overstated danger outside -/

section Outside

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Overstated danger outside (Section S9.13(4)).** In the setting of Proposition 10.7, let the adversary's work run
only where the plan puts it, and let no honest work be refused wrongly. Let a plan `e` be least at the stated outside
terms `λ', u°'`, which are at least the true ones `λ, u°`. Its true total is at most `C(D)`, the charge inside of
serving every demand. -/
theorem overstated_outside (m : ℕ) (g ib : ℝ) (lam lam' u uo uo' D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hD : 0 ≤ D)
    (hl0 : 0 ≤ lam) (hl : lam ≤ lam') (ho0 : 0 ≤ uo) (ho : uo ≤ uo')
    (h : Judgment.Least (Veil.riskHazard m g ib lam' u uo' D) D e) :
    Veil.riskHazard m g ib lam u uo D e ≤ Veil.hazard m (g * ib) u D := by
  have h1 : Veil.riskHazard m g ib lam u uo D e ≤ Veil.riskHazard m g ib lam' u uo' D e := by
    refine add_le_add (Veil.topSum_mono m _ _ fun p => mul_le_mul_of_nonneg_left ?_ hg) (sum_le_sum fun p _ => ?_)
    · have := mul_le_mul_of_nonneg_right (hl p) (sub_nonneg.2 (h.1 p).2)
      linarith
    · have h2 := mul_le_mul (hl p) (ho p) (ho0 p) ((hl0 p).trans (hl p))
      have := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 (h.1 p).2)
      linarith
  refine h1.trans ((h.2 D fun p => ⟨hD p, le_rfl⟩).trans (le_of_eq ?_))
  unfold Veil.riskHazard Veil.hazard
  simp only [sub_self, mul_zero, add_zero]
  rw [← Veil.topSum_smul m D (g * ib) (mul_nonneg hg hib)]
  congr 2
  funext p; ring

/-- **Outside terms stated too high, against the adversary whose work runs where the plan puts it (Section S9.13, "What
each judgment is worth").** Let the stated terms of the parties of `S` be `λ', u°'`, at least the true `λ, u°`, and the
others' be true. A plan `e'` that is least at the stated terms has a true total above that of any plan `e`, the truly
least one included, by at most the expression of Proposition 13.19(b) read at `e`. -/
theorem terms_too_high_planned (m : ℕ) (g ib fv : ℝ) (lam lam' u uo uo' D e e' : ι → ℝ) (S : Finset ι) (hg : 0 ≤ g)
    (hfv : 0 ≤ fv) (hl0 : ∀ p, 0 ≤ lam p) (hl : ∀ p, lam p ≤ lam' p) (ho0 : ∀ p, 0 ≤ uo p) (ho : ∀ p, uo p ≤ uo' p)
    (hS : ∀ p, p ∉ S → lam' p = lam p ∧ uo' p = uo p)
    (h : Judgment.Least (Veil.riskHazard m g ib lam' (Judgment.withRefusals fv lam' u uo') uo' D) D e')
    (he : ∀ p, 0 ≤ e p ∧ e p ≤ D p) :
    Veil.riskHazard m g ib lam (Judgment.withRefusals fv lam u uo) uo D e' ≤
      Veil.riskHazard m g ib lam (Judgment.withRefusals fv lam u uo) uo D e +
        (g * Veil.topSum m (fun p => (lam' p - lam p) * (D p - e p)) +
          ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p)) := by
  have hw : ∀ p, lam p * uo p ≤ lam' p * uo' p := fun p =>
    mul_le_mul (hl p) (ho p) (ho0 p) ((hl0 p).trans (hl p))
  have h1 : Veil.topSum m (fun p => g * (ib * e p + lam' p * (D p - e p))) ≤
      Veil.topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) +
        g * Veil.topSum m (fun p => (lam' p - lam p) * (D p - e p)) :=
    Judgment.top_rise m g hg _ _ _ fun p => le_of_eq (by ring)
  have h2 := Judgment.own_sum fv lam lam' u uo uo' D e S hfv hw hS he
  have h4 : Veil.riskHazard m g ib lam (Judgment.withRefusals fv lam u uo) uo D e' ≤
      Veil.riskHazard m g ib lam' (Judgment.withRefusals fv lam' u uo') uo' D e' := by
    refine add_le_add (Veil.topSum_mono m _ _ fun p => mul_le_mul_of_nonneg_left ?_ hg) (sum_le_sum fun p _ => ?_)
    · have := mul_le_mul_of_nonneg_right (hl p) (sub_nonneg.2 (h.1 p).2)
      linarith
    · have h3 := (Judgment.own_rise fv (u p) _ _ (D p) (e' p) hfv (hw p) (h.1 p).1 (h.1 p).2).1
      simp only [Judgment.withRefusals]; linarith
  have h5 := h.2 e he
  unfold Veil.riskHazard at *
  linarith

/-- **Outside terms stated too high, against the adversary that Section 10 assumes (Section S9.13, "What each judgment
is worth").** The same, with `D − ῑ e`, and so with `D`, in place of `D − e` in the first term. -/
theorem terms_too_high_assumed (m : ℕ) (g ib fv : ℝ) (lam lam' u uo uo' D e e' : ι → ℝ) (S : Finset ι) (hg : 0 ≤ g)
    (hib0 : 0 ≤ ib) (hib1 : ib ≤ 1) (hfv : 0 ≤ fv) (hl0 : ∀ p, 0 ≤ lam p) (hl : ∀ p, lam p ≤ lam' p)
    (ho0 : ∀ p, 0 ≤ uo p) (ho : ∀ p, uo p ≤ uo' p) (hS : ∀ p, p ∉ S → lam' p = lam p ∧ uo' p = uo p)
    (h : Judgment.Least (Judgment.assumedHazard m g ib lam' (Judgment.withRefusals fv lam' u uo') uo' D) D e')
    (he : ∀ p, 0 ≤ e p ∧ e p ≤ D p) :
    Judgment.assumedHazard m g ib lam (Judgment.withRefusals fv lam u uo) uo D e' ≤
        Judgment.assumedHazard m g ib lam (Judgment.withRefusals fv lam u uo) uo D e +
          (g * Veil.topSum m (fun p => (lam' p - lam p) * (D p - ib * e p)) +
            ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p)) ∧
      Veil.topSum m (fun p => (lam' p - lam p) * (D p - ib * e p)) ≤
        Veil.topSum m fun p => (lam' p - lam p) * D p := by
  have hw : ∀ p, lam p * uo p ≤ lam' p * uo' p := fun p =>
    mul_le_mul (hl p) (ho p) (ho0 p) ((hl0 p).trans (hl p))
  have h1 : Veil.topSum m (fun p => g * (lam' p * D p + ib * (1 - lam' p) * e p)) ≤
      Veil.topSum m (fun p => g * (lam p * D p + ib * (1 - lam p) * e p)) +
        g * Veil.topSum m (fun p => (lam' p - lam p) * (D p - ib * e p)) :=
    Judgment.top_rise m g hg _ _ _ fun p => le_of_eq (by ring)
  have h2 := Judgment.own_sum fv lam lam' u uo uo' D e S hfv hw hS he
  have h4 : Judgment.assumedHazard m g ib lam (Judgment.withRefusals fv lam u uo) uo D e' ≤
      Judgment.assumedHazard m g ib lam' (Judgment.withRefusals fv lam' u uo') uo' D e' := by
    refine add_le_add (Veil.topSum_mono m _ _ fun p => mul_le_mul_of_nonneg_left ?_ hg) (sum_le_sum fun p _ => ?_)
    · have h5 : ib * e' p ≤ D p := (mul_le_of_le_one_left (h.1 p).1 hib1).trans (h.1 p).2
      have := mul_le_mul_of_nonneg_right (hl p) (sub_nonneg.2 h5)
      linarith
    · have h3 := (Judgment.own_rise fv (u p) _ _ (D p) (e' p) hfv (hw p) (h.1 p).1 (h.1 p).2).1
      simp only [Judgment.withRefusals]; linarith
  have h5 := h.2 e he
  refine ⟨?_, Veil.topSum_mono m _ _ fun p => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hl p))⟩
  · unfold Judgment.assumedHazard at *
    linarith
  · have := mul_nonneg hib0 (he p).1
    linarith

/-- **The three numbers of a round, with refusals and shares apart (Section S9.10, on the inequality between them).**
For a plan `0 ≤ e ≤ D`, let `a = C(e) = γ ῑ Top_m(e) + ∑ u_p e_p` be the ledger's charge, and let the shares `λ_p` be
any numbers at least `0`, one for each party, and `0 ≤ f̄_v ≤ 1`. Against the adversary that the rule assumes, with
`O = Top_m(γ λ ∘ (D − ῑ e)) + ∑ λ_p u°_p (D_p − (1 − f̄_v) e_p)` for the exposure outside, `max(a, O) ≤ H ≤ a + O`.
Against the one whose work runs where the plan puts it, the same holds with `D − e` in the first term of `O`. -/
theorem three_numbers (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib0 : 0 ≤ ib) (hib1 : ib ≤ 1)
    (hfv0 : 0 ≤ fv) (hfv1 : fv ≤ 1) (hl0 : 0 ≤ lam) (hu : 0 ≤ u) (huo : 0 ≤ uo) (he0 : 0 ≤ e) (heD : e ≤ D) :
    let a := Veil.hazard m (g * ib) u e
    let own := ∑ p, lam p * uo p * (D p - (1 - fv) * e p)
    let O₁ := Veil.topSum m (fun p => g * (lam p * (D p - ib * e p))) + own
    let O₂ := Veil.topSum m (fun p => g * (lam p * (D p - e p))) + own
    let H₁ := Judgment.assumedHazard m g ib lam (Judgment.withRefusals fv lam u uo) uo D e
    let H₂ := Veil.riskHazard m g ib lam (Judgment.withRefusals fv lam u uo) uo D e
    (max a O₁ ≤ H₁ ∧ H₁ ≤ a + O₁) ∧ (max a O₂ ≤ H₂ ∧ H₂ ≤ a + O₂) := by
  intro a own O₁ O₂ H₁ H₂
  have ha : a = Veil.topSum m (fun p => g * ib * e p) + ∑ p, u p * e p := by
    simp only [a, Veil.hazard]
    rw [Veil.topSum_smul m e (g * ib) (mul_nonneg hg hib0)]
  have hw : ∀ p, 0 ≤ lam p * uo p := fun p => mul_nonneg (hl0 p) (huo p)
  have hown : ∀ p, u p ≤ Judgment.withRefusals fv lam u uo p ∧
      fv * (lam p * uo p) ≤ Judgment.withRefusals fv lam u uo p ∧
      Judgment.withRefusals fv lam u uo p ≤ u p + fv * (lam p * uo p) := by
    intro p
    have hup : 0 ≤ u p := hu p
    unfold Judgment.withRefusals
    have h1 := mul_nonneg hfv0 (le_max_right (lam p * uo p - u p) 0)
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (lam p * uo p - u p) 0) hfv0
    have h3 := mul_le_mul_of_nonneg_right hfv1 hup
    have h4 : max (lam p * uo p - u p) 0 ≤ lam p * uo p := max_le (by linarith) (hw p)
    have h5 := mul_le_mul_of_nonneg_left h4 hfv0
    refine ⟨by linarith, by linarith, by linarith⟩
  have s1 : ∑ p, u p * e p ≤
      ∑ p, (Judgment.withRefusals fv lam u uo p * e p + lam p * uo p * (D p - e p)) := sum_le_sum fun p _ => by
    have := mul_le_mul_of_nonneg_right (hown p).1 (he0 p)
    have := mul_nonneg (hw p) (sub_nonneg.2 (heD p))
    linarith
  have s2 : own ≤ ∑ p, (Judgment.withRefusals fv lam u uo p * e p + lam p * uo p * (D p - e p)) :=
    sum_le_sum fun p _ => by
      have := mul_le_mul_of_nonneg_right (hown p).2.1 (he0 p)
      linarith
  have s3 : ∑ p, (Judgment.withRefusals fv lam u uo p * e p + lam p * uo p * (D p - e p)) ≤
      ∑ p, u p * e p + own := by
    simp only [own]
    rw [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have := mul_le_mul_of_nonneg_right (hown p).2.2 (he0 p)
    linarith
  have hie : ∀ p, ib * e p ≤ D p := fun p => (mul_le_of_le_one_left (he0 p) hib1).trans (heD p)
  have hge : ∀ p, 0 ≤ g * ib * e p := fun p => mul_nonneg (mul_nonneg hg hib0) (he0 p)
  have t1 : ∀ p, 0 ≤ g * (lam p * (D p - ib * e p)) := fun p =>
    mul_nonneg hg (mul_nonneg (hl0 p) (sub_nonneg.2 (hie p)))
  have t2 : ∀ p, 0 ≤ g * (lam p * (D p - e p)) := fun p =>
    mul_nonneg hg (mul_nonneg (hl0 p) (sub_nonneg.2 (heD p)))
  have e1 : (fun p => g * (lam p * D p + ib * (1 - lam p) * e p)) =
      fun p => g * ib * e p + g * (lam p * (D p - ib * e p)) := by funext p; ring
  have e2 : (fun p => g * (ib * e p + lam p * (D p - e p))) =
      fun p => g * ib * e p + g * (lam p * (D p - e p)) := by funext p; ring
  have key : ∀ x y : ι → ℝ, (∀ p, 0 ≤ x p) → (∀ p, 0 ≤ y p) →
      Veil.topSum m x ≤ Veil.topSum m (fun p => x p + y p) ∧ Veil.topSum m y ≤ Veil.topSum m (fun p => x p + y p) ∧
        Veil.topSum m (fun p => x p + y p) ≤ Veil.topSum m x + Veil.topSum m y := fun x y hx hy =>
    ⟨Veil.topSum_mono m _ _ fun p => by linarith [hy p], Veil.topSum_mono m _ _ fun p => by linarith [hx p],
      Veil.topSum_add_le m x y⟩
  obtain ⟨k1, k2, k3⟩ := key _ _ hge t1
  obtain ⟨l1, l2, l3⟩ := key _ _ hge t2
  simp only [H₁, H₂, O₁, O₂, Judgment.assumedHazard, Veil.riskHazard]
  rw [ha, e1, e2]
  exact ⟨⟨max_le (add_le_add k1 s1) (add_le_add k2 s2), by linarith⟩,
    ⟨max_le (add_le_add l1 s1) (add_le_add l2 s2), by linarith⟩⟩

/-- **A judgment set too low, read on the product `γ ῑ` (Proposition 13.18(a)).** `Veil.Judgment.too_low` has the true
potency at most `κ` times the stated one, at one escape chance. Here, as the text has it, the product is stated as `c t`
and is in truth `c' t ≤ κ c t`, round by round and past by past, whichever of the two factors is wrong. In truth
`k ≤ m'` parties are the adversary's where `m` are counted, the own hazards are at most `κ` times the stated ones, and
the premises fail with chance at most `δ'`. The chance of a severe harm in the rounds of `J` is at most
`κ (m'/m) L₀ + δ'`. -/
theorem too_low_product {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (J : Set ℕ) [DecidablePred (· ∈ J)] (H G : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t))
    (hGm : ∀ t, MeasurableSet (G t)) (k m m' : ℕ) (hm0 : 1 ≤ m) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι) (hk : k ≤ m')
    (κ L₀ δ' : ℝ) (hκ : 0 ≤ κ) (u u' : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (hu' : ∀ p, u' p ≤ κ * u p) (c c' : ℕ → Ω → ℝ)
    (hc : ∀ t ω, 0 ≤ c t ω) (hc' : ∀ t ω, c' t ω ≤ κ * c t ω) (e : ℕ → Ω → ι → ℝ) (he : ∀ t ω p, 0 ≤ e t ω p)
    (hcover : ∀ t ∈ J, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ Veil.hazard k (c' t ω) u' (e t ω))
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T with t ∈ J, Veil.hazard m (c t ω) u (e t ω) ≤ L₀)
    (hδ : μ (⋂ t ∈ J, G t)ᶜ ≤ ENNReal.ofReal δ') :
    μ (⋃ t ∈ J, H t) ≤ ENNReal.ofReal (κ * (m' / m) * L₀) + ENNReal.ofReal δ' := by
  refine Judgment.too_low μ F J H G hH hGm k m m' hm0 hm hm' hk κ 1 κ L₀ δ' hκ zero_le_one (by rw [mul_one]) u u' hu
    hu' c hc e he (fun t ht => ?_) (by simpa only [one_mul] using hL) hδ
  filter_upwards [hcover t ht] with ω h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (hc' t ω) ?_) le_rfl)
  exact Judgment.top_nonneg k (e t ω) (he t ω)

/-- **Capital stated too low (Section S9.13, "What each judgment is worth").** `m = ⌊β/d⌋` parties are counted from a
stated capital `β` and a deposit `d > 0`, at least one. If the capital is in truth `r > 0` times the stated one, the
count `m' = ⌊r β/d⌋` has `m'/m < r (1 + 1/m)`, the factor by which the bound of Proposition 13.18(a) can rise. -/
theorem capital_count (β d r : ℝ) (_hd : 0 < d) (hr : 0 < r) (hm : 1 ≤ ⌊β / d⌋₊) :
    (⌊r * β / d⌋₊ : ℝ) / ⌊β / d⌋₊ < r * (1 + 1 / (⌊β / d⌋₊ : ℝ)) := by
  have h1 : (0 : ℝ) < ⌊β / d⌋₊ := by exact_mod_cast hm
  have hβ : 0 ≤ β / d := by
    by_contra h
    rw [Nat.floor_of_nonpos (not_le.1 h).le] at hm
    omega
  have h2 := Nat.lt_floor_add_one (β / d)
  have h3 : (⌊r * β / d⌋₊ : ℝ) ≤ r * (β / d) := by
    rw [← mul_div_assoc]
    exact Nat.floor_le (by rw [mul_div_assoc]; exact mul_nonneg hr.le hβ)
  have h4 : r * (1 + 1 / (⌊β / d⌋₊ : ℝ)) = r * (⌊β / d⌋₊ + 1) / ⌊β / d⌋₊ := by field_simp
  rw [h4]
  exact div_lt_div_of_pos_right (h3.trans_lt (mul_lt_mul_of_pos_left h2 hr)) h1

/-- (definition) The common cap of a round where work moves freely among lineages and the share `x = m_L/n_L` of them
may be adversarial: `a / (c (1 − x) m + c x n + U)`. -/
noncomputable def lineageCap (a c U : ℝ) (m n : ℕ) (x : ℝ) : ℝ := a / (c * (1 - x) * m + c * x * n + U)

/-- **The cap depends on the lineages only through the share that may be adversarial (after Proposition 6.3).** With
`c ≥ 0`, own hazards of a sum above `0`, and `m ≤ n` parties, of `m_L ≤ n_L` lineages, let the round's charge be
`c (1 − m_L/n_L) Top_m(e) + c (m_L/n_L) ∑ e_p + ∑ u_p e_p`. A common level `θ` is within the allotment `a` exactly when
`θ ≤ lineageCap a c U m n (m_L/n_L)`. So `k` times as many lineages, `k` times as many of them adversarial, change
nothing; and a larger share never raises the cap. -/
theorem lineage_share_cap (m : ℕ) (hm : m ≤ Fintype.card ι) (c a θ : ℝ) (u : ι → ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (mL nL : ℕ) (hL : mL ≤ nL) (hU : 0 < ∑ p, u p) :
    (c * (1 - (mL : ℝ) / nL) * Veil.topSum m (fun _ : ι => θ) + c * ((mL : ℝ) / nL) * ∑ _p : ι, θ + ∑ p, u p * θ ≤ a ↔
        θ ≤ lineageCap a c (∑ p, u p) m (Fintype.card ι) ((mL : ℝ) / nL)) ∧
      (∀ k : ℕ, 0 < k → ((k * mL : ℕ) : ℝ) / ((k * nL : ℕ) : ℝ) = (mL : ℝ) / nL) ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
        lineageCap a c (∑ p, u p) m (Fintype.card ι) y ≤ lineageCap a c (∑ p, u p) m (Fintype.card ι) x := by
  have hn : (m : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  have hden : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < c * (1 - x) * m + c * x * Fintype.card ι + ∑ p, u p := by
    intro x h0 h1
    have h2 := mul_nonneg (mul_nonneg hc (sub_nonneg.2 h1)) (Nat.cast_nonneg (α := ℝ) m)
    have h3 := mul_nonneg (mul_nonneg hc h0) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith
  refine ⟨?_, fun k hk => ?_, fun x y h0 hxy h1 => ?_⟩
  · have h0 : (0 : ℝ) ≤ (mL : ℝ) / nL := by positivity
    have h1 : (mL : ℝ) / nL ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hL) (Nat.cast_nonneg _)
    unfold lineageCap
    rw [le_div_iff₀ (hden _ h0 h1), Veil.topSum_const m θ hm, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    constructor <;> intro h <;> linarith
  · push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast hk.ne')
  · unfold lineageCap
    refine div_le_div_of_nonneg_left ha (hden x h0 (hxy.trans h1)) ?_
    have := mul_nonneg (mul_nonneg hc (sub_nonneg.2 hxy)) (sub_nonneg.2 hn)
    linarith

/-- **The caps of the worked round (Section 6, after Proposition 6.3).** With `γ = 1/1000`, `ῑ = s̄ + (1 − s̄) ρ²`
at `s̄ = 1/100` and `ρ = 0.154`, `100` parties of whom `6` may be adversarial, own hazards of `109/10⁶` in all, and the
allotment `9/10⁵`: the cap is `0.290` with no lineage term, `0.082` where one lineage in four may be adversarial, and
`0.157` where one in twelve may be, each to three places. -/
theorem worked_lineage_caps :
    let c : ℝ := 1 / 1000 * (1 / 100 + (1 - 1 / 100) * 0.154 ^ 2)
    let cap := lineageCap (9 / 10 ^ 5) c (109 / 10 ^ 6) 6 100
    |cap 0 - 0.290| ≤ 0.0005 ∧ |cap (1 / 4) - 0.082| ≤ 0.0005 ∧ |cap (1 / 12) - 0.157| ≤ 0.0005 := by
  intro c cap
  simp only [cap, c, lineageCap]
  norm_num [abs_le]

end Outside

/-! ### 2. Section S9.13(8): judges under a flood -/

section Chances

variable {Ω : Type*} {m𝓕 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) An event whose chance given the past is at most a bound that holds almost surely has at most that chance.
-/
theorem chance_le_of_past [IsProbabilityMeasure μ] (hm : m𝓕 ≤ mΩ) (W : Set Ω) (hW : MeasurableSet W) (V : ℝ)
    (h : ∀ᵐ ω ∂μ, (μ⟦W|m𝓕⟧) ω ≤ V) : μ.real W ≤ V := by
  have h1 := integral_condExp (μ := μ) (f := W.indicator fun _ => (1 : ℝ)) hm
  have h2 := integral_mono_ae integrable_condExp (integrable_const V) h
  rw [h1, integral_const, probReal_univ, one_smul, integral_indicator_const _ hW, smul_eq_mul, mul_one] at h2
  exact h2

/-- **Judges under a flood (Section S9.13(8)).** Trial `j < J` comes after the past `𝓕 j`, with a docket `Y j` that
stays in `[0, M]`; by Proposition 13.1 (`Veil.Streamline.review_under_flood`) that is so with `M = Y₀ + Y₁ T`. The
chance of a wrongful finding, given the past, is at most `err y` at a docket of `y`. Let it be certified at each of
finitely many bands of dockets that cover `[0, M]`: `err y ≤ v b` for `y` in band `b`. If `V` is the largest certified
value, the chance of a wrongful finding over the `J` trials is at most `J V`. -/
theorem judges_under_flood [IsProbabilityMeasure μ] {B : Type*} (bands : Finset B) (band : B → Set ℝ) (err : ℝ → ℝ)
    (v : B → ℝ) (M V : ℝ) (hcov : ∀ y ∈ Set.Icc 0 M, ∃ b ∈ bands, y ∈ band b)
    (hcert : ∀ b ∈ bands, ∀ y ∈ band b, err y ≤ v b) (hV : ∀ b ∈ bands, v b ≤ V) (J : ℕ) (𝓕 : ℕ → MeasurableSpace Ω)
    (h𝓕 : ∀ j, 𝓕 j ≤ mΩ) (Y : ℕ → Ω → ℝ) (W : ℕ → Set Ω) (hW : ∀ j, MeasurableSet (W j))
    (hY : ∀ j < J, ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc 0 M) (herr : ∀ j < J, ∀ᵐ ω ∂μ, (μ⟦W j|𝓕 j⟧) ω ≤ err (Y j ω)) :
    μ.real (⋃ j ∈ range J, W j) ≤ J * V := by
  calc _ ≤ ∑ j ∈ range J, μ.real (W j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ range J, V := by
        refine sum_le_sum fun j hj => chance_le_of_past (h𝓕 j) _ (hW j) V ?_
        have hj := mem_range.1 hj
        filter_upwards [hY j hj, herr j hj] with ω h1 h2
        obtain ⟨b, hb, h3⟩ := hcov _ h1
        exact h2.trans ((hcert b hb _ h3).trans (hV b hb))
    _ = J * V := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **One certificate at the largest docket does it where the error does not fall as the docket grows (Section
S9.13(8)).** Then `err M` bounds the error of every trial, and the chance over `J` trials is at most `J err M`. That it
fails where the error falls is `largest_docket_misleads` in the controls. -/
theorem largest_docket_enough [IsProbabilityMeasure μ] (err : ℝ → ℝ) (M : ℝ) (hmono : MonotoneOn err (Set.Icc 0 M))
    (J : ℕ) (𝓕 : ℕ → MeasurableSpace Ω) (h𝓕 : ∀ j, 𝓕 j ≤ mΩ) (Y : ℕ → Ω → ℝ) (W : ℕ → Set Ω)
    (hW : ∀ j, MeasurableSet (W j)) (hY : ∀ j < J, ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc 0 M)
    (herr : ∀ j < J, ∀ᵐ ω ∂μ, (μ⟦W j|𝓕 j⟧) ω ≤ err (Y j ω)) :
    μ.real (⋃ j ∈ range J, W j) ≤ J * err M := by
  refine judges_under_flood {()} (fun _ : Unit => Set.Icc 0 M) err (fun _ => err M) M (err M)
    (fun y hy => ⟨(), mem_singleton_self _, hy⟩) (fun _ _ y hy => ?_) (fun _ _ => le_rfl) J 𝓕 h𝓕 Y W hW hY herr
  exact hmono hy ⟨hy.1.trans hy.2, le_rfl⟩ hy.2

/-! ### 3. Section S9.13(11): one line each -/

/-- (helper) An event of the past and a next event of chance at least `r` given the past. -/
theorem past_then_ge [IsProbabilityMeasure μ] (hm : m𝓕 ≤ mΩ) {A S : Set Ω} (hA : MeasurableSet[m𝓕] A)
    (hS : MeasurableSet S) (r : ℝ) (hr : ∀ᵐ ω ∂μ, r ≤ (μ⟦S|m𝓕⟧) ω) : r * μ.real A ≤ μ.real (A ∩ S) := by
  have h1 := setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hS) hA (μ := μ)
  have h2 := setIntegral_mono_ae (μ := μ) (s := A) (integrable_const r).integrableOn integrable_condExp.integrableOn hr
  rw [h1, setIntegral_const, setIntegral_indicator hS, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm] at h2
  exact h2

/-- (helper) The same for a chance of at most `q`. -/
theorem past_then_le [IsProbabilityMeasure μ] (hm : m𝓕 ≤ mΩ) {A S : Set Ω} (hA : MeasurableSet[m𝓕] A)
    (hS : MeasurableSet S) (q : ℝ) (hq : ∀ᵐ ω ∂μ, (μ⟦S|m𝓕⟧) ω ≤ q) : μ.real (A ∩ S) ≤ q * μ.real A := by
  have h1 := setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hS) hA (μ := μ)
  have h2 := setIntegral_mono_ae (μ := μ) (s := A) integrable_condExp.integrableOn (integrable_const q).integrableOn hq
  rw [h1, setIntegral_const, setIntegral_indicator hS, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm (μ.real A)] at h2
  exact h2

/-- (definition) None of the first `n` events occurs. -/
def noneOf (S : ℕ → Set Ω) (n : ℕ) : Set Ω := ⋂ i ∈ range n, (S i)ᶜ

omit mΩ in
/-- (helper) One event more. -/
theorem noneOf_succ (S : ℕ → Set Ω) (n : ℕ) : noneOf S (n + 1) = noneOf S n \ (noneOf S n ∩ S n) := by
  ext ω
  simp only [noneOf, Set.mem_iInter, mem_range, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_inter_iff, not_and]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun _ => h n (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact h1 i h
    · exact h2 h1

/-- (helper) What happened in the first `n` steps is known then. -/
theorem noneOf_past (F : Filtration ℕ mΩ) (S : ℕ → Set Ω) (hS : ∀ n, MeasurableSet[F (n + 1)] (S n)) (n : ℕ) :
    MeasurableSet[F n] (noneOf S n) := by
  refine Finset.measurableSet_biInter _ fun i hi => ?_
  have h1 : i + 1 ≤ n := by have := mem_range.1 hi; omega
  exact (F.mono h1 _ (hS i)).compl

/-- (helper) If each event has chance at least `r` given the past, none of the first `n` occurs with chance at most
`(1 − r)^n`; and at least `(1 − q)^n` where each has chance at most `q`. -/
theorem noneOf_chance [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S : ℕ → Set Ω)
    (hS : ∀ n, MeasurableSet[F (n + 1)] (S n)) (r q : ℝ) (hr1 : r ≤ 1) (hq1 : q ≤ 1) (n : ℕ) :
    ((∀ i < n, ∀ᵐ ω ∂μ, r ≤ (μ⟦S i|F i⟧) ω) → μ.real (noneOf S n) ≤ (1 - r) ^ n) ∧
      ((∀ i < n, ∀ᵐ ω ∂μ, (μ⟦S i|F i⟧) ω ≤ q) → (1 - q) ^ n ≤ μ.real (noneOf S n)) := by
  induction n with
  | zero => simp [noneOf]
  | succ n ih =>
    have hA := noneOf_past F S hS n
    have hSn := F.le _ _ (hS n)
    have h1 : μ.real (noneOf S (n + 1)) = μ.real (noneOf S n) - μ.real (noneOf S n ∩ S n) := by
      rw [noneOf_succ, measureReal_sdiff Set.inter_subset_left ((F.le _ _ hA).inter hSn)]
    rw [h1]
    constructor
    · intro h
      have h2 := past_then_ge (F.le n) hA hSn r (h n (by omega))
      have h3 := mul_le_mul_of_nonneg_right (ih.1 fun i hi => h i (by omega)) (sub_nonneg.2 hr1)
      rw [pow_succ]; linarith
    · intro h
      have h2 := past_then_le (F.le n) hA hSn q (h n (by omega))
      have h3 := mul_le_mul_of_nonneg_right (ih.2 fun i hi => h i (by omega)) (sub_nonneg.2 hq1)
      rw [pow_succ]; linarith

/-- (definition) The units that a seat runs up to the first finding, the found one included: unit `n` is among them when
none of the units before it was found. -/
noncomputable def unitsRun (S : ℕ → Set Ω) (ω : Ω) : ENNReal := ∑' n, (noneOf S n).indicator (fun _ => 1) ω

omit mΩ in
/-- (helper) If the first finding is at unit `n`, counted from `0`, the seat ran `n + 1` units. -/
theorem unitsRun_eq (S : ℕ → Set Ω) (ω : Ω) (n : ℕ) (hn : ω ∈ S n) (hb : ∀ i < n, ω ∉ S i) :
    unitsRun S ω = n + 1 := by
  have h1 : ∀ k, ω ∈ noneOf S k ↔ k ∈ range (n + 1) := by
    intro k
    simp only [noneOf, Set.mem_iInter, mem_range, Set.mem_compl_iff]
    constructor
    · intro h; by_contra h2; exact h n (by omega) hn
    · intro h i hi; exact hb i (by omega)
  unfold unitsRun
  rw [tsum_eq_sum (s := range (n + 1)) fun k hk => Set.indicator_of_notMem (fun h => hk ((h1 k).1 h)) _,
    sum_congr rfl fun k hk => Set.indicator_of_mem ((h1 k).2 hk) _]
  simp

/-- **Units run up to the first finding (Section S9.13(11)).** If each unit of a seat's work is sampled, and so found,
with chance at least `r > 0` given every past, the units that it runs up to the first finding, the found one included,
number at most `1/r` in mean; and exactly `1/r` where the chance is `r`. -/
theorem units_to_finding [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S : ℕ → Set Ω)
    (hS : ∀ n, MeasurableSet[F (n + 1)] (S n)) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hr : ∀ n, ∀ᵐ ω ∂μ, r ≤ (μ⟦S n|F n⟧) ω) :
    ∫⁻ ω, unitsRun S ω ∂μ ≤ ENNReal.ofReal (1 / r) ∧
      ((∀ n, ∀ᵐ ω ∂μ, (μ⟦S n|F n⟧) ω ≤ r) → ∫⁻ ω, unitsRun S ω ∂μ = ENNReal.ofReal (1 / r)) := by
  have hA : ∀ n, MeasurableSet (noneOf S n) := fun n => F.le _ _ (noneOf_past F S hS n)
  have h1 : ∫⁻ ω, unitsRun S ω ∂μ = ∑' n, μ (noneOf S n) := by
    unfold unitsRun
    rw [lintegral_tsum fun n => (measurable_const.indicator (hA n)).aemeasurable]
    exact tsum_congr fun n => by rw [lintegral_indicator_const (hA n), one_mul]
  have hq0 : 0 ≤ 1 - r := by linarith
  have h2 : ENNReal.ofReal (1 / r) = ∑' n : ℕ, ENNReal.ofReal ((1 - r) ^ n) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hq0 n)
      (summable_geometric_of_lt_one hq0 (by linarith)), tsum_geometric_of_lt_one hq0 (by linarith), sub_sub_cancel,
      one_div]
  have h3 : ∀ n, μ (noneOf S n) = ENNReal.ofReal (μ.real (noneOf S n)) := fun n => (ofReal_measureReal).symm
  rw [h1, h2]
  refine ⟨tsum_le_tsum fun n => ?_, fun hq => tsum_congr fun n => ?_⟩
  · rw [h3]
    exact ENNReal.ofReal_le_ofReal ((noneOf_chance F S hS r r hr1 hr1 n).1 fun i _ => hr i)
  · rw [h3]
    congr 1
    exact le_antisymm ((noneOf_chance F S hS r r hr1 hr1 n).1 fun i _ => hr i)
      ((noneOf_chance F S hS r r hr1 hr1 n).2 fun i _ => hq i)

/-- (definition) A set `C` of seats can open a secret split so that any `t` seats open it. -/
def Opens {N : ℕ} (t : ℕ) (C : Finset (Fin N)) : Prop := ∃ T ⊆ C, T.card = t

/-- **A split secret (Section S9.13(11)).** Of `N` seats, any `t` open the secret. A coalition of `f` seats can neither
read it nor, by staying away, keep the others from opening it, exactly when `f < t ≤ N − f`. -/
theorem split_secret {N : ℕ} (t f : ℕ) (C : Finset (Fin N)) (hC : C.card = f) :
    (¬Opens t C ∧ Opens t Cᶜ) ↔ f < t ∧ t ≤ N - f := by
  have h1 : ∀ D : Finset (Fin N), Opens t D ↔ t ≤ D.card := fun D =>
    ⟨fun ⟨T, h2, h3⟩ => h3 ▸ card_le_card h2, fun h => exists_subset_card_eq h⟩
  rw [h1, h1, card_compl, Fintype.card_fin, hC, not_le]

/-- **A request drawn to `k` seats (Section S9.13(11)).** If each draw lands on a captured seat with chance at most
`q ≤ 1` given the draws before it, a captured seat reads the request with chance at most `1 − (1 − q)^k ≤ k q`. -/
theorem captured_reader [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ n, MeasurableSet[F (n + 1)] (C n)) (q : ℝ) (hq1 : q ≤ 1) (k : ℕ)
    (hq : ∀ i < k, ∀ᵐ ω ∂μ, (μ⟦C i|F i⟧) ω ≤ q) :
    μ.real (⋃ i ∈ range k, C i) ≤ 1 - (1 - q) ^ k ∧ 1 - (1 - q) ^ k ≤ k * q := by
  have h1 : ⋃ i ∈ range k, C i = (noneOf C k)ᶜ := by
    ext ω; simp [noneOf]
  refine ⟨?_, ?_⟩
  · rw [h1, probReal_compl_eq_one_sub (F.le _ _ (noneOf_past F C hC k))]
    linarith [(noneOf_chance F C hC q q hq1 hq1 k).2 hq]
  · have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith) k
    rw [← sub_eq_add_neg] at this
    linarith

/-- (helper) Where each of the `k` seats is captured with chance at most `q`, in whatever way the draws depend on each
other, a captured seat reads the request with chance at most `k q`. The sharper `1 − (1 − q)^k` needs the chance given
the draws before, by `one_seat_of_two` in the controls. -/
theorem captured_reader_any [IsProbabilityMeasure μ] (C : ℕ → Set Ω) (q : ℝ) (k : ℕ) (hq : ∀ i < k, μ.real (C i) ≤ q) :
    μ.real (⋃ i ∈ range k, C i) ≤ k * q := by
  calc _ ≤ ∑ i ∈ range k, μ.real (C i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ range k, q := sum_le_sum fun i hi => hq i (mem_range.1 hi)
    _ = k * q := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **Seats that leave a pool and return (Section S9.13(11)).** If at most `a` seats leave in a round and at least the
share `ϱ` of those out return, so that `x (t + 1) ≤ x t − ϱ x t + a`, at most `max(x₀, a/ϱ)` are ever out. -/
theorem out_of_pool (x : ℕ → ℝ) (a ϱ : ℝ) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hx : ∀ t, x (t + 1) ≤ x t - ϱ * x t + a)
    (t : ℕ) : x t ≤ max (x 0) (a / ϱ) := by
  induction t with
  | zero => exact le_max_left _ _
  | succ t ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hϱ1)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (x 0) (a / ϱ)) hϱ0.le
    rw [mul_div_cancel₀ _ hϱ0.ne'] at h2
    linarith [hx t]

/-- **A count that derivations raise (Section S9.13(11)).** `X 0 ≥ 0` carriers at the start, with a mean; derivation `n`
raises the count by one on the event `R n`, of chance at most `p` given every past. The count reaches `x > 0` within `N`
derivations with chance at most `(E[X 0] + p N)/x`. -/
theorem carriers_reach [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X₀ : Ω → ℝ) (h0 : ∀ ω, 0 ≤ X₀ ω)
    (hint : Integrable X₀ μ) (R : ℕ → Set Ω) (hR : ∀ n, MeasurableSet (R n)) (p : ℝ)
    (hp : ∀ n, ∀ᵐ ω ∂μ, (μ⟦R n|F n⟧) ω ≤ p) (x : ℝ) (hx : 0 < x) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, x ≤ X₀ ω + ∑ i ∈ range n, (R i).indicator (fun _ => (1 : ℝ)) ω} ≤
      (∫ ω, X₀ ω ∂μ + p * N) / x := by
  have hi : ∀ i, Integrable ((R i).indicator fun _ => (1 : ℝ)) μ := fun i => (integrable_const 1).indicator (hR i)
  have hs : Integrable (fun ω => ∑ i ∈ range N, (R i).indicator (fun _ => (1 : ℝ)) ω) μ :=
    integrable_finsetSum _ fun i _ => hi i
  have h1 : {ω | ∃ n ≤ N, x ≤ X₀ ω + ∑ i ∈ range n, (R i).indicator (fun _ => (1 : ℝ)) ω} ⊆
      {ω | x ≤ X₀ ω + ∑ i ∈ range N, (R i).indicator (fun _ => (1 : ℝ)) ω} := by
    rintro ω ⟨n, hn, h2⟩
    refine h2.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (range_mono hn) fun i _ _ => ?_))
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω => X₀ ω + ∑ i ∈ range N, (R i).indicator (fun _ => (1 : ℝ)) ω)
    (ae_of_all _ fun ω => add_nonneg (h0 ω) (sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω))
    (hint.add hs) x
  have h3 : ∫ ω, X₀ ω + ∑ i ∈ range N, (R i).indicator (fun _ => (1 : ℝ)) ω ∂μ ≤ ∫ ω, X₀ ω ∂μ + p * N := by
    rw [integral_add hint hs, integral_finsetSum _ fun i _ => hi i]
    refine add_le_add le_rfl ?_
    calc _ ≤ ∑ _i ∈ range N, p := sum_le_sum fun i _ => by
          rw [integral_indicator_const _ (hR i), smul_eq_mul, mul_one]
          exact chance_le_of_past (F.le i) _ (hR i) p (hp i)
      _ = p * N := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  rw [le_div_iff₀ hx, mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono h1) hx.le).trans (h2.trans h3)

omit mΩ in
/-- **Review that makes work for itself (Section S9.13(11)).** In the setting of Proposition 13.1, let review add
`w j ≥ 0` of new work in round `j`, at most `y` a round over every stretch, besides the work `a j` that comes from
outside. While `Y₁ + y ≤ Ω`, the backlog never exceeds `Y₀ + (Y₁ + y) T`, and all work of the rounds up to `u` is done
by every round `t ≥ u + 1 + T + Y₀/Ω`. -/
theorem review_makes_work (a w c Q : ℕ → ℝ) (Y0 Y1 y Ωr T : ℝ) (hQ0 : Q 0 = 0)
    (hQ : ∀ j, Q (j + 1) = Q j + (a j + w j) - c j) (hQnn : ∀ j, 0 ≤ Q j) (ha : ∀ j, 0 ≤ a j) (hw0 : ∀ j, 0 ≤ w j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) (hw : ∀ j, w j ≤ y)
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ωr * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Ico s t, c j)
    (hΩ0 : 0 < Ωr) (hY1 : 0 ≤ Y1) (hΩ : Y1 + y ≤ Ωr) :
    (∀ t, Q t ≤ Y0 + (Y1 + y) * T) ∧
      ∀ u t : ℕ, (u : ℝ) + 1 + T + Y0 / Ωr ≤ t → ∑ j ∈ range (u + 1), (a j + w j) ≤ ∑ j ∈ range t, c j := by
  have hy : 0 ≤ y := (hw0 0).trans (hw 0)
  refine Streamline.review_under_flood (fun j => a j + w j) c Q Y0 (Y1 + y) Ωr T hQ0 hQ hQnn
    (fun j => add_nonneg (ha j) (hw0 j)) (fun s t hst => ?_) hserv hΩ0 (add_nonneg hY1 hy) hΩ
  have h1 : ∑ j ∈ Ico s t, w j ≤ y * ((t : ℝ) - s) := by
    calc _ ≤ ∑ _j ∈ Ico s t, y := sum_le_sum fun j _ => hw j
      _ = y * ((t : ℝ) - s) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hst, mul_comm]
  rw [sum_add_distrib]
  linarith [harr s t hst]

omit mΩ in
/-- **A fund that pays each remedy at its deadline (Section S9.13(11)).** Remedy `i` is of `a i ≥ 0` and due at `d i`;
by time `t` the fund can have collected `K t ≥ 0`, which never falls. Some way to pay every remedy by its deadline,
never having paid more than was collected, exists exactly when at every deadline the fund could have collected what fell
due by then. And then paying each remedy at its deadline is such a way. -/
theorem fund_pays_in_time {n : ℕ} {T : Type*} [LinearOrder T] (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (d : Fin n → T)
    (K : T → ℝ) (hK0 : ∀ t, 0 ≤ K t) (hK : Monotone K) :
    ((∃ s : Fin n → T, (∀ i, s i ≤ d i) ∧ ∀ t, ∑ i with s i ≤ t, a i ≤ K t) ↔
        ∀ j, ∑ i with d i ≤ d j, a i ≤ K (d j)) ∧
      ((∀ j, ∑ i with d i ≤ d j, a i ≤ K (d j)) → ∀ t, ∑ i with d i ≤ t, a i ≤ K t) := by
  have h1 : (∀ j, ∑ i with d i ≤ d j, a i ≤ K (d j)) → ∀ t, ∑ i with d i ≤ t, a i ≤ K t := by
    intro h t
    rcases (univ.filter fun i => d i ≤ t).eq_empty_or_nonempty with h2 | h2
    · rw [h2, sum_empty]; exact hK0 t
    · obtain ⟨j, hj, h3⟩ := exists_max_image _ d h2
      have h4 : (univ.filter fun i => d i ≤ t) = univ.filter fun i => d i ≤ d j := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h5 => h3 i (mem_filter.2 ⟨mem_univ i, h5⟩), fun h5 => h5.trans (mem_filter.1 hj).2⟩
      rw [h4]
      exact (h j).trans (hK (mem_filter.1 hj).2)
  refine ⟨⟨?_, fun h => ⟨d, fun i => le_rfl, h1 h⟩⟩, h1⟩
  rintro ⟨s, h2, h3⟩ j
  refine (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => ha i).trans (h3 (d j))
  exact mem_filter.2 ⟨mem_univ i, (h2 i).trans (mem_filter.1 hi).2⟩

/-- **An act induced in a party's model (Section S9.13(11)).** In a round an act is induced on the event `I`, with
chance at most `x`; given that, the marks still lay it on the party, the event `L`, with chance at most `r`; and a
finding is wrongful otherwise, that is, other than by an induced act that is laid on the party, with chance at most `w`.
A wrongful finding, the event `W`, has chance at most `w + x r`. -/
theorem induced_finding [IsProbabilityMeasure μ] (I L W : Set Ω) (w x r : ℝ) (hr : 0 ≤ r) (hI : μ.real I ≤ x)
    (hL : μ.real (I ∩ L) ≤ r * μ.real I) (hW : μ.real (W \ (I ∩ L)) ≤ w) : μ.real W ≤ w + x * r := by
  have h1 := mul_le_mul_of_nonneg_left hI hr
  have h2 : μ.real W ≤ μ.real (W \ (I ∩ L) ∪ I ∩ L) :=
    measureReal_mono (by rw [Set.sdiff_union_self]; exact Set.subset_union_left)
  linarith [measureReal_union_le (μ := μ) (W \ (I ∩ L)) (I ∩ L)]

omit mΩ in
/-- **A value between two honest ones (Section S9.13(11)).** Of `n ≥ 2 f + 1` answers at most `f` are faulty. Let `z` be
the `(f + 1)`-th largest answer: at most `f` answers are above it, and at least `f + 1` are at least it. Then some
honest answer is at most `z` and some honest answer is at least `z`. -/
theorem between_honest {n : ℕ} (v : Fin n → ℝ) (faulty : Finset (Fin n)) (f : ℕ) (hn : 2 * f + 1 ≤ n)
    (hf : faulty.card ≤ f) (z : ℝ) (habove : (univ.filter fun i => z < v i).card ≤ f)
    (hatleast : f + 1 ≤ (univ.filter fun i => z ≤ v i).card) :
    ∃ i j, i ∉ faulty ∧ j ∉ faulty ∧ v i ≤ z ∧ z ≤ v j := by
  have h1 : f < (univ.filter fun i => v i ≤ z).card := by
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => z < v i
    simp only [not_lt, card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨i, hi, h3⟩ := exists_mem_notMem_of_card_lt_card (hf.trans_lt h1)
  obtain ⟨j, hj, h4⟩ := exists_mem_notMem_of_card_lt_card (hf.trans_lt (Nat.lt_of_succ_le hatleast))
  exact ⟨i, j, h3, h4, (mem_filter.1 hi).2, (mem_filter.1 hj).2⟩

end Chances

/-! ### 4. What a clean record says of use without end (Section S9.8, after "What a prior belief changes") -/

section Prior

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **For all time a clean record adds nothing (Section S9.8, after "What a prior belief changes").** A system fails
each use with a chance `X` drawn from any prior on `[0, 1]`, and given `X` the first `n` uses are all clean with chance
`(1 − X)^n`, for every `n`, as when the uses fail independently given `X`. Let `P = Pr(X = 0)` be the chance that it
cannot fail. After `n` clean uses, the chance of a failure ever is `1 − P/Pr(n clean uses)`, which is the chance that
the system can fail, and it is at most `1 − P`, the chance of that before any use. -/
theorem clean_record_adds_nothing [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (hX01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc 0 1) (F : ℕ → Set Ω) (hF : ∀ n, MeasurableSet (F n))
    (hclean : ∀ n, μ⟦noneOf F n|MeasurableSpace.comap X inferInstance⟧ =ᵐ[μ] fun ω => (1 - X ω) ^ n) (n : ℕ)
    (hn : 0 < μ.real (noneOf F n)) :
    μ.real (noneOf F n ∩ ⋃ i, F i) / μ.real (noneOf F n) = 1 - μ.real {ω | X ω = 0} / μ.real (noneOf F n) ∧
      μ.real (noneOf F n ∩ {ω | X ω ≠ 0}) / μ.real (noneOf F n) =
        1 - μ.real {ω | X ω = 0} / μ.real (noneOf F n) ∧
      1 - μ.real {ω | X ω = 0} / μ.real (noneOf F n) ≤ 1 - μ.real {ω | X ω = 0} := by
  have hm : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hC : ∀ n, MeasurableSet (noneOf F n) := fun n => Finset.measurableSet_biInter _ fun i _ => (hF i).compl
  have h0 : MeasurableSet[MeasurableSpace.comap X inferInstance] {ω | X ω = 0} :=
    ⟨{0}, measurableSet_singleton 0, rfl⟩
  have h0' : MeasurableSet {ω | X ω = 0} := hm _ h0
  -- the system that cannot fail stays clean
  have h1 : ∀ n, μ.real (noneOf F n ∩ {ω | X ω = 0}) = μ.real {ω | X ω = 0} := by
    intro n
    have h2 := setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator (hC n)) h0 (μ := μ)
    rw [setIntegral_indicator (hC n), setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm] at h2
    rw [← h2, setIntegral_congr_ae (g := fun _ => (1 : ℝ)) h0', setIntegral_const, smul_eq_mul, mul_one]
    filter_upwards [hclean n] with ω h3 h4
    have h5 : X ω = 0 := h4
    rw [h3, h5, sub_zero, one_pow]
  -- the chance of `n` clean uses, and its limit
  have h2 : ∀ n, μ.real (noneOf F n) = ∫ ω, (1 - X ω) ^ n ∂μ := by
    intro n
    have h3 := integral_condExp (μ := μ) (f := (noneOf F n).indicator fun _ => (1 : ℝ)) hm
    rw [integral_indicator_const _ (hC n), smul_eq_mul, mul_one] at h3
    rw [← h3]
    exact integral_congr_ae (hclean n)
  have hanti : Antitone (noneOf F) := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [noneOf_succ]; exact Set.sdiff_subset
  have h3 : Filter.Tendsto (fun n => μ.real (noneOf F n)) Filter.atTop (nhds (μ.real (⋂ n, noneOf F n))) := by
    have h4 := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hC n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ _⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h4
  have h4 : Filter.Tendsto (fun n => μ.real (noneOf F n)) Filter.atTop (nhds (μ.real {ω | X ω = 0})) := by
    simp only [h2]
    have h5 : μ.real {ω | X ω = 0} = ∫ ω, {ω | X ω = 0}.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      rw [integral_indicator_const _ h0', smul_eq_mul, mul_one]
    rw [h5]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((measurable_const.sub hX).pow_const n).aestronglyMeasurable) (integrable_const 1) (fun n => ?_) ?_
    · filter_upwards [hX01] with ω h6
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith [h6.2]) n)]
      exact pow_le_one₀ (by linarith [h6.2]) (by linarith [h6.1])
    · filter_upwards [hX01] with ω h6
      by_cases h7 : X ω = 0
      · simp [h7]
      · rw [Set.indicator_of_notMem (by simpa using h7)]
        have h8 : 0 < X ω := lt_of_le_of_ne h6.1 (Ne.symm h7)
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [h6.2]) (by linarith)
  have h5 : μ.real (⋂ n, noneOf F n) = μ.real {ω | X ω = 0} := tendsto_nhds_unique h3 h4
  have h6 : noneOf F n ∩ ⋃ i, F i = noneOf F n \ ⋂ n, noneOf F n := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_iInter, not_forall]
    refine and_congr_right fun _ => ⟨fun ⟨i, hi⟩ => ⟨i + 1, fun h => ?_⟩, fun ⟨k, hk⟩ => ?_⟩
    · simp only [noneOf, Set.mem_iInter, mem_range] at h
      exact h i (by omega) hi
    · simp only [noneOf, Set.mem_iInter, mem_range, Set.mem_compl_iff, not_forall, not_not] at hk
      obtain ⟨i, -, hi⟩ := hk
      exact ⟨i, hi⟩
  have h7 : noneOf F n ∩ {ω | X ω ≠ 0} = noneOf F n \ (noneOf F n ∩ {ω | X ω = 0}) := by
    ext ω; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h6, measureReal_sdiff (Set.iInter_subset _ n) (MeasurableSet.iInter hC), h5, sub_div, div_self hn.ne']
  · rw [h7, measureReal_sdiff Set.inter_subset_left ((hC n).inter h0'), h1, sub_div, div_self hn.ne']
  · have h8 : μ.real {ω | X ω = 0} ≤ μ.real {ω | X ω = 0} / μ.real (noneOf F n) := by
      rw [le_div_iff₀ hn]
      exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
    linarith

/-- (definition) The chance of a failure ever after `n` clean uses, where with chance `1 − P` each use fails with one
chance `x`, independently given `x`, and with chance `P` the system cannot fail. -/
noncomputable def everAfter (P x : ℝ) (n : ℕ) : ℝ := (1 - P) * (1 - x) ^ n / (P + (1 - P) * (1 - x) ^ n)

/-- **The formula for one rate (Section S9.8).** In the setting of `clean_record_adds_nothing`, let `X` be `0` or
`x ∈ (0, 1]`. After `n` clean uses the chance of a failure ever is
`(1 − P)(1 − x)^n / (P + (1 − P)(1 − x)^n)`. -/
theorem ever_after_one_rate [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hXx : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = x) (F : ℕ → Set Ω) (hF : ∀ n, MeasurableSet (F n))
    (hclean : ∀ n, μ⟦noneOf F n|MeasurableSpace.comap X inferInstance⟧ =ᵐ[μ] fun ω => (1 - X ω) ^ n) (n : ℕ)
    (hn : 0 < μ.real (noneOf F n)) :
    μ.real (noneOf F n ∩ ⋃ i, F i) / μ.real (noneOf F n) = everAfter (μ.real {ω | X ω = 0}) x n := by
  have hX01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc 0 1 := by
    filter_upwards [hXx] with ω h
    rcases h with h | h <;> rw [h]
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hx0.le, hx1⟩
  have hm : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hC : MeasurableSet (noneOf F n) := Finset.measurableSet_biInter _ fun i _ => (hF i).compl
  have h0 : MeasurableSet {ω | X ω = 0} := hX (measurableSet_singleton 0)
  have h1 : μ.real (noneOf F n) = μ.real {ω | X ω = 0} + (1 - μ.real {ω | X ω = 0}) * (1 - x) ^ n := by
    have h3 := integral_condExp (μ := μ) (f := (noneOf F n).indicator fun _ => (1 : ℝ)) hm
    rw [integral_indicator_const _ hC, smul_eq_mul, mul_one, integral_congr_ae (hclean n)] at h3
    have h4 : (fun ω => (1 - X ω) ^ n) =ᵐ[μ]
        fun ω => {ω | X ω = 0}.indicator (fun _ => (1 : ℝ)) ω + {ω | X ω = 0}ᶜ.indicator (fun _ => (1 - x) ^ n) ω := by
      filter_upwards [hXx] with ω h
      by_cases h5 : X ω = 0
      · rw [Set.indicator_of_mem (by exact h5), Set.indicator_of_notMem (by simpa using h5), h5]; simp
      · rw [Set.indicator_of_notMem (by exact h5), Set.indicator_of_mem (by simpa using h5), h.resolve_left h5,
        zero_add]
    rw [← h3, integral_congr_ae h4, integral_add ((integrable_const _).indicator h0)
      ((integrable_const _).indicator h0.compl), integral_indicator_const _ h0, integral_indicator_const _ h0.compl,
      probReal_compl_eq_one_sub h0, smul_eq_mul, smul_eq_mul, mul_one]
  rw [(clean_record_adds_nothing X hX hX01 F hF hclean n hn).1, everAfter]
  rw [← h1, eq_div_iff hn.ne', sub_mul, div_mul_cancel₀ _ hn.ne', one_mul]
  linarith

/-- **It comes as close to `1 − P` as one likes, whatever the record (Section S9.8).** For every number `n` of clean
uses, the chance of a failure ever tends to `1 − P` as the rate `x > 0` falls to zero. So for each `n` and each `ε > 0`
some rate `x ∈ (0, 1)` leaves it above `1 − P − ε`. -/
theorem ever_after_near (P : ℝ) (n : ℕ) :
    Filter.Tendsto (fun x => everAfter P x n) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - P)) ∧
      ∀ ε > 0, ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 1 - P - ε < everAfter P x n := by
  have h1 : Filter.Tendsto (fun x => everAfter P x n) (nhds 0) (nhds (1 - P)) := by
    have c1 : Continuous fun x : ℝ => (1 - P) * (1 - x) ^ n := by fun_prop
    have c2 : Continuous fun x : ℝ => P + (1 - P) * (1 - x) ^ n := by fun_prop
    have h2 : ContinuousAt (fun x => everAfter P x n) 0 :=
      c1.continuousAt.div c2.continuousAt (by norm_num)
    have h3 : everAfter P 0 n = 1 - P := by simp [everAfter]
    rw [← h3]; exact h2
  have h2 := h1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ⟨h2, fun ε hε => ?_⟩
  have h3 := h2.eventually (lt_mem_nhds (show 1 - P - ε < 1 - P by linarith))
  have h4 : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨x, h5, h6⟩ := (h3.and h4).exists
  exact ⟨x, h6.1, h6.2, h5⟩

end Prior

/-! ### 5. A quiet record (Section 5; Proposition 10.16(a) with one unit a round) -/

/-- (helper) What a record of `N ≥ 1` clean draws certifies at level `δ`, `1 − δ^{1/N}`, is between `a/(N + a)` and
`a/N`, with `a = ln(1/δ)`. -/
theorem record_order (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℝ) (hN : 0 < N) :
    Real.log (1 / δ) / (N + Real.log (1 / δ)) ≤ 1 - δ ^ (1 / N) ∧ 1 - δ ^ (1 / N) ≤ Real.log (1 / δ) / N := by
  set a := Real.log (1 / δ) with ha
  have ha0 : 0 < a := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have h1 : δ ^ (1 / N) = Real.exp (-(a / N)) := by
    rw [Real.rpow_def_of_pos hδ0, ha, one_div δ, Real.log_inv]
    congr 1; ring
  rw [h1]
  constructor
  · have h2 := Real.add_one_le_exp (a / N)
    have h3 : 0 < a / N + 1 := by positivity
    have h4 : Real.exp (-(a / N)) ≤ (a / N + 1)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ h3 h2
    have h5 : (a / N + 1)⁻¹ = N / (N + a) := by field_simp; ring
    have h6 : a / (N + a) = 1 - N / (N + a) := by field_simp; ring
    rw [h6, ← h5]; linarith
  · linarith [Real.add_one_le_exp (-(a / N))]

/-- **A quiet record gives no finite sum (Section 5; Proposition 10.16(a) with one unit a round).** Let the certificate
of round `t` be at least the smaller of a no-record value `u₀ > 0` and what a clean record of `N t ≥ 1` draws allows at
a level `δ < 1`, `1 − δ^{1/N t}`. While the watch grows no faster than time, `N t ≤ E₀ + K (t + 1)`, the certificates
have no finite sum. That what `t` clean rounds certify is of order `1/t` is `record_order`. -/
theorem quiet_record_not_summable (δ u₀ E₀ K : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu0 : 0 < u₀) (hE0 : 0 ≤ E₀) (hK : 0 < K)
    (N u : ℕ → ℝ) (hN1 : ∀ t, 1 ≤ N t) (hN : ∀ t : ℕ, N t ≤ E₀ + K * (t + 1))
    (hu : ∀ t, min u₀ (1 - δ ^ (1 / N t)) ≤ u t) : ¬Summable u := by
  have ha0 : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have h1 := Install.evidence_must_outgrow_use (fun _ => 1) u u₀ (Real.log (1 / δ)) E₀ K hu0 ha0 hE0 hK
    (fun _ => zero_le_one) (fun t => ?_) fun M => ?_
  · simpa only [one_mul] using h1
  · refine le_trans (min_le_min le_rfl ?_) (hu t)
    have hNt : 0 < N t := lt_of_lt_of_le one_pos (hN1 t)
    refine le_trans ?_ (record_order δ hδ0 hδ1 (N t) hNt).1
    refine div_le_div_of_nonneg_left ha0.le (by linarith) ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    linarith [hN t]
  · obtain ⟨t, ht⟩ := exists_nat_gt M
    refine ⟨t, ht.trans ?_⟩
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast; linarith

/-- **Unless the watch grows faster than time (Section 5).** With `N t = (t + 1)²` clean draws behind round `t`, what
the record certifies, `1 − δ^{1/N t}`, has a finite sum. -/
theorem faster_watch_summable (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Summable fun t : ℕ => 1 - δ ^ (1 / ((t : ℝ) + 1) ^ 2) := by
  have h1 : Summable fun t : ℕ => Real.log (1 / δ) * (1 / ((t : ℝ) + 1) ^ 2) := by
    have h2 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
    refine Summable.mul_left _ (h2.congr fun t => ?_)
    push_cast; rfl
  refine h1.of_nonneg_of_le (fun t => ?_) fun t => ?_
  · exact sub_nonneg.2 (Real.rpow_le_one hδ0.le hδ1.le (by positivity))
  · have h2 := (record_order δ hδ0 hδ1 (((t : ℝ) + 1) ^ 2) (by positivity)).2
    rwa [mul_one_div]

end Veil.ShortBoundsIII
