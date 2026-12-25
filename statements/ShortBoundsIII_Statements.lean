/-
veil: release 57, short bounds of Section S5.13 and notes beside them, third part. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ShortBoundsIII.lean` repeats every statement word for word. Helper lemmas carry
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
# Veil.ShortBoundsIII: Section S5.13, items (4), (8), and (11), and notes beside them

1. *Outside terms and judgments.* `overstated_outside`: S5.13(4). `terms_too_high_planned`, `terms_too_high_assumed`:
   what a plan costs that is least at outside terms stated too high, for the two adversaries of Section 10.
   `three_numbers`: `max(a, O) ≤ H ≤ a + O` for a round's plan, with refusals and shares apart (Section S5.10).
   `too_low_product`: Proposition 13.18(a), read on the product `γ ῑ`. `capital_count`: the count of parties when the
   capital is stated too low. `lineage_share_cap`, `worked_lineage_caps`: the common cap by the share of the lineages
   that may be adversarial.
2. *S5.13(8), judges under a flood.* `judges_under_flood`, `largest_docket_enough`.
3. *S5.13(11), one line each.* `units_to_finding`, `split_secret`, `captured_reader`, `out_of_pool`, `carriers_reach`,
   `review_makes_work`, `fund_pays_in_time`, `induced_finding`, `between_honest`.
4. *A clean record and use without end (Section S5.8).* `clean_record_adds_nothing` for any prior,
   `ever_after_one_rate`, `ever_after_near`.
5. *A quiet record (Section 5).* `quiet_record_not_summable`, `faster_watch_summable`.

Chances given the past are conditional expectations with respect to a filtration, or to the past of one step. The
controls are in `Veil.ShortBoundsIIIControls`.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Veil.ShortBoundsIII

/-! ### 1. Section S5.13(4): overstated danger outside -/

section Outside

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Overstated danger outside (Section S5.13(4)).** In the setting of Proposition 10.7, let the adversary's work run
only where the plan puts it, and let no honest work be refused wrongly. Let a plan `e` be least at the stated outside
terms `λ', u°'`, which are at least the true ones `λ, u°`. Its true total is at most `C(D)`, the charge inside of
serving every demand. -/
theorem overstated_outside (m : ℕ) (g ib : ℝ) (lam lam' u uo uo' D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hD : 0 ≤ D)
    (hl0 : 0 ≤ lam) (hl : lam ≤ lam') (ho0 : 0 ≤ uo) (ho : uo ≤ uo')
    (h : Judgment.Least (Veil.riskHazard m g ib lam' u uo' D) D e) :
    Veil.riskHazard m g ib lam u uo D e ≤ Veil.hazard m (g * ib) u D := by
  sorry

/-- **Outside terms stated too high, against the adversary whose work runs where the plan puts it (Section S5.13, "What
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
  sorry

/-- **Outside terms stated too high, against the adversary that Section 10 assumes (Section S5.13, "What each judgment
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
  sorry

/-- **The three numbers of a round, with refusals and shares apart (Section S5.10, on the inequality between them).**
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
  sorry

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
  sorry

/-- **Capital stated too low (Section S5.13, "What each judgment is worth").** `m = ⌊β/d⌋` parties are counted from a
stated capital `β` and a deposit `d > 0`, at least one. If the capital is in truth `r > 0` times the stated one, the
count `m' = ⌊r β/d⌋` has `m'/m < r (1 + 1/m)`, the factor by which the bound of Proposition 13.18(a) can rise. -/
theorem capital_count (β d r : ℝ) (_hd : 0 < d) (hr : 0 < r) (hm : 1 ≤ ⌊β / d⌋₊) :
    (⌊r * β / d⌋₊ : ℝ) / ⌊β / d⌋₊ < r * (1 + 1 / (⌊β / d⌋₊ : ℝ)) := by
  sorry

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
  sorry

/-- **The caps of the worked round (Section 6, after Proposition 6.3).** With `γ = 1/1000`, `ῑ = s̄ + (1 − s̄) ρ²`
at `s̄ = 1/100` and `ρ = 0.154`, `100` parties of whom `6` may be adversarial, own hazards of `109/10⁶` in all, and the
allotment `9/10⁵`: the cap is `0.290` with no lineage term, `0.082` where one lineage in four may be adversarial, and
`0.157` where one in twelve may be, each to three places. -/
theorem worked_lineage_caps :
    let c : ℝ := 1 / 1000 * (1 / 100 + (1 - 1 / 100) * 0.154 ^ 2)
    let cap := lineageCap (9 / 10 ^ 5) c (109 / 10 ^ 6) 6 100
    |cap 0 - 0.290| ≤ 0.0005 ∧ |cap (1 / 4) - 0.082| ≤ 0.0005 ∧ |cap (1 / 12) - 0.157| ≤ 0.0005 := by
  sorry

end Outside

/-! ### 2. Section S5.13(8): judges under a flood -/

section Chances

variable {Ω : Type*} {m𝓕 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) An event whose chance given the past is at most a bound that holds almost surely has at most that chance.
-/
theorem chance_le_of_past [IsProbabilityMeasure μ] (hm : m𝓕 ≤ mΩ) (W : Set Ω) (hW : MeasurableSet W) (V : ℝ)
    (h : ∀ᵐ ω ∂μ, (μ⟦W|m𝓕⟧) ω ≤ V) : μ.real W ≤ V := by
  sorry

/-- **Judges under a flood (Section S5.13(8)).** Trial `j < J` comes after the past `𝓕 j`, with a docket `Y j` that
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
  sorry

/-- **One certificate at the largest docket does it where the error does not fall as the docket grows (Section
S5.13(8)).** Then `err M` bounds the error of every trial, and the chance over `J` trials is at most `J err M`. That it
fails where the error falls is `largest_docket_misleads` in the controls. -/
theorem largest_docket_enough [IsProbabilityMeasure μ] (err : ℝ → ℝ) (M : ℝ) (hmono : MonotoneOn err (Set.Icc 0 M))
    (J : ℕ) (𝓕 : ℕ → MeasurableSpace Ω) (h𝓕 : ∀ j, 𝓕 j ≤ mΩ) (Y : ℕ → Ω → ℝ) (W : ℕ → Set Ω)
    (hW : ∀ j, MeasurableSet (W j)) (hY : ∀ j < J, ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc 0 M)
    (herr : ∀ j < J, ∀ᵐ ω ∂μ, (μ⟦W j|𝓕 j⟧) ω ≤ err (Y j ω)) :
    μ.real (⋃ j ∈ range J, W j) ≤ J * err M := by
  sorry

/-! ### 3. Section S5.13(11): one line each -/

/-- (helper) An event of the past and a next event of chance at least `r` given the past. -/
theorem past_then_ge [IsProbabilityMeasure μ] (hm : m𝓕 ≤ mΩ) {A S : Set Ω} (hA : MeasurableSet[m𝓕] A)
    (hS : MeasurableSet S) (r : ℝ) (hr : ∀ᵐ ω ∂μ, r ≤ (μ⟦S|m𝓕⟧) ω) : r * μ.real A ≤ μ.real (A ∩ S) := by
  sorry

/-- (helper) The same for a chance of at most `q`. -/
theorem past_then_le [IsProbabilityMeasure μ] (hm : m𝓕 ≤ mΩ) {A S : Set Ω} (hA : MeasurableSet[m𝓕] A)
    (hS : MeasurableSet S) (q : ℝ) (hq : ∀ᵐ ω ∂μ, (μ⟦S|m𝓕⟧) ω ≤ q) : μ.real (A ∩ S) ≤ q * μ.real A := by
  sorry

/-- (definition) None of the first `n` events occurs. -/
def noneOf (S : ℕ → Set Ω) (n : ℕ) : Set Ω := ⋂ i ∈ range n, (S i)ᶜ

omit mΩ in
/-- (helper) One event more. -/
theorem noneOf_succ (S : ℕ → Set Ω) (n : ℕ) : noneOf S (n + 1) = noneOf S n \ (noneOf S n ∩ S n) := by
  sorry

/-- (helper) What happened in the first `n` steps is known then. -/
theorem noneOf_past (F : Filtration ℕ mΩ) (S : ℕ → Set Ω) (hS : ∀ n, MeasurableSet[F (n + 1)] (S n)) (n : ℕ) :
    MeasurableSet[F n] (noneOf S n) := by
  sorry

/-- (helper) If each event has chance at least `r` given the past, none of the first `n` occurs with chance at most
`(1 − r)^n`; and at least `(1 − q)^n` where each has chance at most `q`. -/
theorem noneOf_chance [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S : ℕ → Set Ω)
    (hS : ∀ n, MeasurableSet[F (n + 1)] (S n)) (r q : ℝ) (hr1 : r ≤ 1) (hq1 : q ≤ 1) (n : ℕ) :
    ((∀ i < n, ∀ᵐ ω ∂μ, r ≤ (μ⟦S i|F i⟧) ω) → μ.real (noneOf S n) ≤ (1 - r) ^ n) ∧
      ((∀ i < n, ∀ᵐ ω ∂μ, (μ⟦S i|F i⟧) ω ≤ q) → (1 - q) ^ n ≤ μ.real (noneOf S n)) := by
  sorry

/-- (definition) The units that a seat runs up to the first finding, the found one included: unit `n` is among them when
none of the units before it was found. -/
noncomputable def unitsRun (S : ℕ → Set Ω) (ω : Ω) : ENNReal := ∑' n, (noneOf S n).indicator (fun _ => 1) ω

omit mΩ in
/-- (helper) If the first finding is at unit `n`, counted from `0`, the seat ran `n + 1` units. -/
theorem unitsRun_eq (S : ℕ → Set Ω) (ω : Ω) (n : ℕ) (hn : ω ∈ S n) (hb : ∀ i < n, ω ∉ S i) :
    unitsRun S ω = n + 1 := by
  sorry

/-- **Units run up to the first finding (Section S5.13(11)).** If each unit of a seat's work is sampled, and so found,
with chance at least `r > 0` given every past, the units that it runs up to the first finding, the found one included,
number at most `1/r` in mean; and exactly `1/r` where the chance is `r`. -/
theorem units_to_finding [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S : ℕ → Set Ω)
    (hS : ∀ n, MeasurableSet[F (n + 1)] (S n)) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hr : ∀ n, ∀ᵐ ω ∂μ, r ≤ (μ⟦S n|F n⟧) ω) :
    ∫⁻ ω, unitsRun S ω ∂μ ≤ ENNReal.ofReal (1 / r) ∧
      ((∀ n, ∀ᵐ ω ∂μ, (μ⟦S n|F n⟧) ω ≤ r) → ∫⁻ ω, unitsRun S ω ∂μ = ENNReal.ofReal (1 / r)) := by
  sorry

/-- (definition) A set `C` of seats can open a secret split so that any `t` seats open it. -/
def Opens {N : ℕ} (t : ℕ) (C : Finset (Fin N)) : Prop := ∃ T ⊆ C, T.card = t

/-- **A split secret (Section S5.13(11)).** Of `N` seats, any `t` open the secret. A coalition of `f` seats can neither
read it nor, by staying away, keep the others from opening it, exactly when `f < t ≤ N − f`. -/
theorem split_secret {N : ℕ} (t f : ℕ) (C : Finset (Fin N)) (hC : C.card = f) :
    (¬Opens t C ∧ Opens t Cᶜ) ↔ f < t ∧ t ≤ N - f := by
  sorry

/-- **A request drawn to `k` seats (Section S5.13(11)).** If each draw lands on a captured seat with chance at most
`q ≤ 1` given the draws before it, a captured seat reads the request with chance at most `1 − (1 − q)^k ≤ k q`. -/
theorem captured_reader [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ n, MeasurableSet[F (n + 1)] (C n)) (q : ℝ) (hq1 : q ≤ 1) (k : ℕ)
    (hq : ∀ i < k, ∀ᵐ ω ∂μ, (μ⟦C i|F i⟧) ω ≤ q) :
    μ.real (⋃ i ∈ range k, C i) ≤ 1 - (1 - q) ^ k ∧ 1 - (1 - q) ^ k ≤ k * q := by
  sorry

/-- (helper) Where each of the `k` seats is captured with chance at most `q`, in whatever way the draws depend on each
other, a captured seat reads the request with chance at most `k q`. The sharper `1 − (1 − q)^k` needs the chance given
the draws before, by `one_seat_of_two` in the controls. -/
theorem captured_reader_any [IsProbabilityMeasure μ] (C : ℕ → Set Ω) (q : ℝ) (k : ℕ) (hq : ∀ i < k, μ.real (C i) ≤ q) :
    μ.real (⋃ i ∈ range k, C i) ≤ k * q := by
  sorry

/-- **Seats that leave a pool and return (Section S5.13(11)).** If at most `a` seats leave in a round and at least the
share `ϱ` of those out return, so that `x (t + 1) ≤ x t − ϱ x t + a`, at most `max(x₀, a/ϱ)` are ever out. -/
theorem out_of_pool (x : ℕ → ℝ) (a ϱ : ℝ) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hx : ∀ t, x (t + 1) ≤ x t - ϱ * x t + a)
    (t : ℕ) : x t ≤ max (x 0) (a / ϱ) := by
  sorry

/-- **A count that derivations raise (Section S5.13(11)).** `X 0 ≥ 0` carriers at the start, with a mean; derivation `n`
raises the count by one on the event `R n`, of chance at most `p` given every past. The count reaches `x > 0` within `N`
derivations with chance at most `(E[X 0] + p N)/x`. -/
theorem carriers_reach [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X₀ : Ω → ℝ) (h0 : ∀ ω, 0 ≤ X₀ ω)
    (hint : Integrable X₀ μ) (R : ℕ → Set Ω) (hR : ∀ n, MeasurableSet (R n)) (p : ℝ)
    (hp : ∀ n, ∀ᵐ ω ∂μ, (μ⟦R n|F n⟧) ω ≤ p) (x : ℝ) (hx : 0 < x) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, x ≤ X₀ ω + ∑ i ∈ range n, (R i).indicator (fun _ => (1 : ℝ)) ω} ≤
      (∫ ω, X₀ ω ∂μ + p * N) / x := by
  sorry

omit mΩ in
/-- **Review that makes work for itself (Section S5.13(11)).** In the setting of Proposition 13.1, let review add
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
  sorry

omit mΩ in
/-- **A fund that pays each remedy at its deadline (Section S5.13(11)).** Remedy `i` is of `a i ≥ 0` and due at `d i`;
by time `t` the fund can have collected `K t ≥ 0`, which never falls. Some way to pay every remedy by its deadline,
never having paid more than was collected, exists exactly when at every deadline the fund could have collected what fell
due by then. And then paying each remedy at its deadline is such a way. -/
theorem fund_pays_in_time {n : ℕ} {T : Type*} [LinearOrder T] (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (d : Fin n → T)
    (K : T → ℝ) (hK0 : ∀ t, 0 ≤ K t) (hK : Monotone K) :
    ((∃ s : Fin n → T, (∀ i, s i ≤ d i) ∧ ∀ t, ∑ i with s i ≤ t, a i ≤ K t) ↔
        ∀ j, ∑ i with d i ≤ d j, a i ≤ K (d j)) ∧
      ((∀ j, ∑ i with d i ≤ d j, a i ≤ K (d j)) → ∀ t, ∑ i with d i ≤ t, a i ≤ K t) := by
  sorry

/-- **An act induced in a party's model (Section S5.13(11)).** In a round an act is induced on the event `I`, with
chance at most `x`; given that, the marks still lay it on the party, the event `L`, with chance at most `r`; and a
finding is wrongful otherwise, that is, other than by an induced act that is laid on the party, with chance at most `w`.
A wrongful finding, the event `W`, has chance at most `w + x r`. -/
theorem induced_finding [IsProbabilityMeasure μ] (I L W : Set Ω) (w x r : ℝ) (hr : 0 ≤ r) (hI : μ.real I ≤ x)
    (hL : μ.real (I ∩ L) ≤ r * μ.real I) (hW : μ.real (W \ (I ∩ L)) ≤ w) : μ.real W ≤ w + x * r := by
  sorry

omit mΩ in
/-- **A value between two honest ones (Section S5.13(11)).** Of `n ≥ 2 f + 1` answers at most `f` are faulty. Let `z` be
the `(f + 1)`-th largest answer: at most `f` answers are above it, and at least `f + 1` are at least it. Then some
honest answer is at most `z` and some honest answer is at least `z`. -/
theorem between_honest {n : ℕ} (v : Fin n → ℝ) (faulty : Finset (Fin n)) (f : ℕ) (hn : 2 * f + 1 ≤ n)
    (hf : faulty.card ≤ f) (z : ℝ) (habove : (univ.filter fun i => z < v i).card ≤ f)
    (hatleast : f + 1 ≤ (univ.filter fun i => z ≤ v i).card) :
    ∃ i j, i ∉ faulty ∧ j ∉ faulty ∧ v i ≤ z ∧ z ≤ v j := by
  sorry

end Chances

/-! ### 4. What a clean record says of use without end (Section S5.8, after "What a prior belief changes") -/

section Prior

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **For all time a clean record adds nothing (Section S5.8, after "What a prior belief changes").** A system fails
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
  sorry

/-- (definition) The chance of a failure ever after `n` clean uses, where with chance `1 − P` each use fails with one
chance `x`, independently given `x`, and with chance `P` the system cannot fail. -/
noncomputable def everAfter (P x : ℝ) (n : ℕ) : ℝ := (1 - P) * (1 - x) ^ n / (P + (1 - P) * (1 - x) ^ n)

/-- **The formula for one rate (Section S5.8).** In the setting of `clean_record_adds_nothing`, let `X` be `0` or
`x ∈ (0, 1]`. After `n` clean uses the chance of a failure ever is
`(1 − P)(1 − x)^n / (P + (1 − P)(1 − x)^n)`. -/
theorem ever_after_one_rate [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hXx : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = x) (F : ℕ → Set Ω) (hF : ∀ n, MeasurableSet (F n))
    (hclean : ∀ n, μ⟦noneOf F n|MeasurableSpace.comap X inferInstance⟧ =ᵐ[μ] fun ω => (1 - X ω) ^ n) (n : ℕ)
    (hn : 0 < μ.real (noneOf F n)) :
    μ.real (noneOf F n ∩ ⋃ i, F i) / μ.real (noneOf F n) = everAfter (μ.real {ω | X ω = 0}) x n := by
  sorry

/-- **It comes as close to `1 − P` as one likes, whatever the record (Section S5.8).** For every number `n` of clean
uses, the chance of a failure ever tends to `1 − P` as the rate `x > 0` falls to zero. So for each `n` and each `ε > 0`
some rate `x ∈ (0, 1)` leaves it above `1 − P − ε`. -/
theorem ever_after_near (P : ℝ) (n : ℕ) :
    Filter.Tendsto (fun x => everAfter P x n) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - P)) ∧
      ∀ ε > 0, ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 1 - P - ε < everAfter P x n := by
  sorry

end Prior

/-! ### 5. A quiet record (Section 5; Proposition 10.16(a) with one unit a round) -/

/-- (helper) What a record of `N ≥ 1` clean draws certifies at level `δ`, `1 − δ^{1/N}`, is between `a/(N + a)` and
`a/N`, with `a = ln(1/δ)`. -/
theorem record_order (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℝ) (hN : 0 < N) :
    Real.log (1 / δ) / (N + Real.log (1 / δ)) ≤ 1 - δ ^ (1 / N) ∧ 1 - δ ^ (1 / N) ≤ Real.log (1 / δ) / N := by
  sorry

/-- **A quiet record gives no finite sum (Section 5; Proposition 10.16(a) with one unit a round).** Let the certificate
of round `t` be at least the smaller of a no-record value `u₀ > 0` and what a clean record of `N t ≥ 1` draws allows at
a level `δ < 1`, `1 − δ^{1/N t}`. While the watch grows no faster than time, `N t ≤ E₀ + K (t + 1)`, the certificates
have no finite sum. That what `t` clean rounds certify is of order `1/t` is `record_order`. -/
theorem quiet_record_not_summable (δ u₀ E₀ K : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu0 : 0 < u₀) (hE0 : 0 ≤ E₀) (hK : 0 < K)
    (N u : ℕ → ℝ) (hN1 : ∀ t, 1 ≤ N t) (hN : ∀ t : ℕ, N t ≤ E₀ + K * (t + 1))
    (hu : ∀ t, min u₀ (1 - δ ^ (1 / N t)) ≤ u t) : ¬Summable u := by
  sorry

/-- **Unless the watch grows faster than time (Section 5).** With `N t = (t + 1)²` clean draws behind round `t`, what
the record certifies, `1 − δ^{1/N t}`, has a finite sum. -/
theorem faster_watch_summable (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Summable fun t : ℕ => 1 - δ ^ (1 / ((t : ℝ) + 1) ^ 2) := by
  sorry

end Veil.ShortBoundsIII
