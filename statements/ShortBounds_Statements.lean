/- veil: release 57, short bounds that the catalog uses, bounds 1, 9, and 10. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ShortBounds.lean` repeats every statement word for word. Helper
lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof
with `sorry`.
-/
import Mathlib
import Veil.TopSum
import Veil.ReleaseCharge
import Veil.CaptureHorizon

/-!
# Veil.ShortBounds: a certificate of the checks that fails, a capture that seats others, work labeled low

Section S9.13 of the supplement, short bounds (1), (10), and (9), in this order.

**(1) A certificate of the checks that fails.** A `ClassLedger` charges the units of each class `j` at an escape level
that is never below `ῑ_j ∈ (0, 1]`, and its charges stay within `L₀` on every path. `Covered` is premise (H) unit by
unit: at most the level charged escapes where the class's certificates hold, and at most a cap (`1`) where they are
false.
1. `false_certificates`: `L₀ + δ' + ∑ δ_j min(1, L₀ (1 − ῑ_j)/ῑ_j)`, for any dependence between the failures, which
   may come and go from round to round. `shared_certificates`: a certificate that several classes share counts in
   each. `shared_certificate_once`, beside the text and sharper: it need count only once, at the least `ῑ_j` of the
   classes that rest on it; `once_le_each` compares the two.
2. `every_certificate_false`: `L₀/min_j ῑ_j + δ'`, whichever certificates of the checks are false.
3. `found_and_closed`: a class whose false certificate is found with chance at least `w_j` a round, and that is closed
   at most `l_j` rounds later, adds at most `δ_j γ (1 − ῑ_j) T̄_j (1/w_j + l_j)`.
4. `one_count`, "The same for one count": a class certified by one count of `n` clean draws adds at most the chance of
   a clean count times `L₀ (x − s̄)(1 − ρ²)/ῑ`; `count_peak`: its most over `x`, and the `x` that attains it.
5. `own_rise_covered`, `every_certificate_false_own_rise`, beside the text: the parties' own hazards need not be
   certified apart from the checks as long as they rise to at most `1/ῑ_j` times what is charged where the
   certificates are false.

**(10) Work labeled low.** `labeled_low_le`, the bound; `labeled_low_attained`, that work of the high class attains
it, at every exposure and every share; `pooled_charge_too_low`, that charging the pooled share by the unit is too low
wherever some of the exposure lies outside the `m` largest parties; `own_share_covered`, that it is enough where the
share was bounded on each party's own work.

**(9) A capture that seats others.** `seated_capture_charge`, for all time, and `seated_capture_over_horizon`, over the
first `T` rounds as in Proposition 10.24(e). The recorded relation is closed under chains by `Relation.ReflTransGen`.

Premises, not proved here: premise (H) unit by unit, with the levels as certified; the chances `δ_j`, `δ'`, `π_f`, and
`h_g`; that every tie by which one function seats another is recorded. Controls: `Veil.ShortBoundsControls`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Veil.ShortBounds

/-! ## 1. A certificate of the checks that fails (Section S9.13, short bound 1) -/

section Core
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) **The sum over the rounds.** In round `t`, given `info t`, a harm while the other premises hold has
chance at most a stated charge `s t` and, for each class `j` whose certificates are false, an excess `x j t`. Each
class is counted either by the chance that its certificates are ever false, or by its mean total excess where they
are. -/
theorem ever_le [IsProbabilityMeasure μ] {J : Type*} [Fintype J] (info : ℕ → MeasurableSpace Ω)
    (hinfo : ∀ t, info t ≤ mΩ) (S D : ℕ → Set Ω) (hS : ∀ t, MeasurableSet (S t)) (hD : ∀ t, MeasurableSet (D t))
    (B : J → ℕ → Set Ω) (hB : ∀ j t, MeasurableSet[info t] (B j t)) (s : ℕ → Ω → ℝ) (x : J → ℕ → Ω → ℝ)
    (hs : ∀ t, Measurable (s t)) (hx : ∀ j t, Measurable (x j t)) (hs0 : ∀ t ω, 0 ≤ s t ω) (hx0 : ∀ j t ω, 0 ≤ x j t ω)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S t ∩ (D t)ᶜ|info t⟧) ω ≤ s t ω + ∑ j, (B j t).indicator (x j t) ω)
    (L₀ δ' : ℝ) (hL : ∀ ω T, ∑ t ∈ range T, s t ω ≤ L₀) (hδ : μ.real (⋃ t, D t) ≤ δ') (c : J → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hcl : ∀ j, μ (⋃ t, B j t) ≤ ENNReal.ofReal (c j) ∨
      ∑' t, ∫⁻ ω in B j t, ENNReal.ofReal (x j t ω) ∂μ ≤ ENNReal.ofReal (c j)) :
    μ.real (⋃ t, S t) ≤ L₀ + δ' + ∑ j, c j := by
  sorry

/-- (helper) A class whose excess adds up to at most `r` on every path adds at most `r` times the chance that its
certificates are ever false. -/
theorem excess_le_chance [IsFiniteMeasure μ] (B : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hx0 : ∀ t ω, 0 ≤ x t ω) (r δ : ℝ) (hr0 : 0 ≤ r)
    (hr : ∀ ω T, ∑ t ∈ range T, x t ω ≤ r) (hδ : μ.real (⋃ t, B t) ≤ δ) :
    ∑' t, ∫⁻ ω in B t, ENNReal.ofReal (x t ω) ∂μ ≤ ENNReal.ofReal (δ * r) := by
  sorry

end Core

section Classes
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ι J : Type} [Fintype ι] [Fintype J]

/-- (definition) **A ledger whose charge reads classes of units, with their certificates (Section S9.13(1)).** In
round `t` party `p` runs the exposure `e t j p` in class `j`, whose units are charged at the escape level `lev t j p`,
never below `ib j` (the text's `ῑ_j`, in `(0, 1]`). `u t p` is the party's own hazard a unit, `γ` the potency, `m` the
adversary's parties. `S t` is a severe harm through the bottleneck in round `t`; `B j t`, that the certificates of
class `j` are false in round `t`; `D t`, that some other premise has failed by round `t`. `info t` is what is given in
round `t`: what the bottleneck has observed and which certificates of the checks are false. `L₀` is the allowance. -/
structure ClassLedger (μ : Measure Ω) (ι J : Type) [Fintype ι] [Fintype J] where
  /-- the potency -/
  γ : ℝ
  /-- the number of the adversary's parties -/
  m : ℕ
  /-- the exposures of a round, by class and party -/
  e : ℕ → J → ι → Ω → ℝ
  /-- the escape levels charged -/
  lev : ℕ → J → ι → Ω → ℝ
  /-- the least level that a class is ever charged -/
  ib : J → ℝ
  /-- the parties' own hazards a unit -/
  u : ℕ → ι → Ω → ℝ
  /-- the allowance -/
  L₀ : ℝ
  /-- a severe harm through the bottleneck in a round -/
  S : ℕ → Set Ω
  /-- some other premise has failed -/
  D : ℕ → Set Ω
  /-- the certificates of a class are false in a round -/
  B : J → ℕ → Set Ω
  /-- what is given in a round -/
  info : ℕ → MeasurableSpace Ω
  /-- the chance that the certificates of a class are ever false -/
  δ : J → ℝ
  /-- the chance that some other premise ever fails -/
  δ' : ℝ
  /-- the potency, the exposures, and the own hazards are at least `0`, and the parties of the adversary among the
parties -/
  γ_nonneg : 0 ≤ γ
  m_le : m ≤ Fintype.card ι
  e_nonneg : ∀ t j p ω, 0 ≤ e t j p ω
  u_nonneg : ∀ t p ω, 0 ≤ u t p ω
  /-- a level is never below the least of its class, which lies in `(0, 1]` -/
  ib_pos : ∀ j, 0 < ib j
  ib_le_one : ∀ j, ib j ≤ 1
  lev_ge : ∀ t j p ω, ib j ≤ lev t j p ω
  /-- everything is measurable; what is given in a round tells which certificates are false -/
  e_meas : ∀ t j p, Measurable (e t j p)
  lev_meas : ∀ t j p, Measurable (lev t j p)
  u_meas : ∀ t p, Measurable (u t p)
  S_meas : ∀ t, MeasurableSet (S t)
  D_meas : ∀ t, MeasurableSet (D t)
  info_le : ∀ t, info t ≤ mΩ
  B_info : ∀ j t, MeasurableSet[info t] (B j t)
  /-- the certificates of class `j` are ever false with chance at most `δ j` -/
  false_le : ∀ j, μ.real (⋃ t, B j t) ≤ δ j
  /-- another premise ever fails with chance at most `δ'` -/
  other_le : μ.real (⋃ t, D t) ≤ δ'
  /-- the charges, `charge` below, stay within the allowance on every path -/
  spend : ∀ ω T, ∑ t ∈ range T, (γ * topSum m (fun p => ∑ j, lev t j p ω * e t j p ω) +
    ∑ p, u t p ω * ∑ j, e t j p ω) ≤ L₀

/-- (definition) **The charge of round `t`**: `γ Top_m` of the exposures, each times its level, plus `∑ u_p e_p`. -/
noncomputable def ClassLedger.charge (X : ClassLedger μ ι J) (t : ℕ) (ω : Ω) : ℝ :=
  X.γ * topSum X.m (fun p => ∑ j, X.lev t j p ω * X.e t j p ω) + ∑ p, X.u t p ω * ∑ j, X.e t j p ω

/-- (definition) **The true hazard of a round, premise (H) unit by unit.** In every round there are at most `m`
parties of the adversary, `A ω`, and chances of escape `esc`: at most the level charged where the certificates of the
class hold, and at most `cap j` where they are false (`1` when nothing else is known). Given `info t`, a severe harm
through the bottleneck while every other premise holds has chance at most `γ` times the adversary's exposure that
escapes, plus the parties' own hazards, `v t j p` a unit in class `j`. Own hazards certified apart from the checks are
the charged `u`, whichever certificates of the checks are false. -/
def ClassLedger.Covered (X : ClassLedger μ ι J) (cap : J → ℝ) (v : ℕ → J → ι → Ω → ℝ) : Prop :=
  ∀ t, ∃ (A : Ω → Finset ι) (esc : J → ι → Ω → ℝ), (∀ ω, (A ω).card ≤ X.m) ∧
    (∀ j p ω, ω ∉ X.B j t → esc j p ω ≤ X.lev t j p ω) ∧ (∀ j p ω, ω ∈ X.B j t → esc j p ω ≤ cap j) ∧
      ∀ᵐ ω ∂μ, (μ⟦X.S t ∩ (X.D t)ᶜ|X.info t⟧) ω ≤
        X.γ * ∑ p ∈ A ω, ∑ j, esc j p ω * X.e t j p ω + ∑ p, ∑ j, v t j p ω * X.e t j p ω

/-- (helper) A coalition of at most `m` parties holds at most `Top_m`. -/
theorem coalition_le_topSum {m : ℕ} (hm : m ≤ Fintype.card ι) {e : ι → ℝ} (he : ∀ p, 0 ≤ e p) {A : Finset ι}
    (hA : A.card ≤ m) : ∑ p ∈ A, e p ≤ topSum m e := by
  sorry

/-- (helper) `Top_m` of exposures that are at least `0` is at least `0`. -/
theorem topSum_nonneg {m : ℕ} (hm : m ≤ Fintype.card ι) {e : ι → ℝ} (he : ∀ p, 0 ≤ e p) : 0 ≤ topSum m e := by
  sorry

/-- (helper) `Top_m` of measurable exposures is measurable. -/
theorem measurable_topSum (m : ℕ) {f : ι → Ω → ℝ} (hf : ∀ p, Measurable (f p)) :
    Measurable fun ω => topSum m fun p => f p ω := by
  sorry

variable (X : ClassLedger μ ι J)

/-- (helper) The charge is measurable. -/
theorem charge_measurable (t : ℕ) : Measurable (X.charge t) := by
  sorry

/-- (helper) What the levels charge is at least `0`. -/
theorem leveled_nonneg (t : ℕ) (ω : Ω) (p : ι) : 0 ≤ ∑ j, X.lev t j p ω * X.e t j p ω := by
  sorry

/-- (helper) The own hazards charged are at least `0`. -/
theorem own_nonneg (t : ℕ) (ω : Ω) : 0 ≤ ∑ p, X.u t p ω * ∑ j, X.e t j p ω := by
  sorry

/-- (helper) The charge is at least `0`. -/
theorem charge_nonneg (t : ℕ) (ω : Ω) : 0 ≤ X.charge t ω := by
  sorry

/-- (helper) One class's part of the charge: `γ ῑ_j Top_m(e^j)` and its own hazards are within the charge. -/
theorem class_le_charge (j : J) (t : ℕ) (ω : Ω) :
    X.γ * (X.ib j * topSum X.m fun p => X.e t j p ω) + ∑ p, X.u t p ω * X.e t j p ω ≤ X.charge t ω := by
  sorry

/-- (definition) What a class whose certificates are false adds to a round at most: with its units escaping with
chance at most `cap j` in place of `ῑ_j`, and its own hazards larger by the share `w j`. -/
noncomputable def ClassLedger.excess (X : ClassLedger μ ι J) (cap w : J → ℝ) (j : J) (t : ℕ) (ω : Ω) : ℝ :=
  X.γ * (max (cap j - X.ib j) 0 * topSum X.m fun p => X.e t j p ω) + w j * ∑ p, X.u t p ω * X.e t j p ω

/-- (helper) The excess is measurable. -/
theorem excess_measurable (cap w : J → ℝ) (j : J) (t : ℕ) : Measurable (X.excess cap w j t) := by
  sorry

/-- (helper) The excess is at least `0`. -/
theorem excess_nonneg (cap : J → ℝ) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (j : J) (t : ℕ) (ω : Ω) :
    0 ≤ X.excess cap w j t ω := by
  sorry

/-- (helper) The true charge of a round is at most the stated one plus the excess of each class whose certificates are
false. -/
theorem covered_le {cap w : J → ℝ} {v : ℕ → J → ι → Ω → ℝ} (h : X.Covered cap v)
    (hv : ∀ t ω, ∑ p, ∑ j, v t j p ω * X.e t j p ω ≤ ∑ p, X.u t p ω * ∑ j, X.e t j p ω +
      ∑ j, (X.B j t).indicator (fun ω => w j * ∑ p, X.u t p ω * X.e t j p ω) ω) (t : ℕ) :
    ∀ᵐ ω ∂μ, (μ⟦X.S t ∩ (X.D t)ᶜ|X.info t⟧) ω ≤
      X.charge t ω + ∑ j, (X.B j t).indicator (X.excess cap w j t) ω := by
  sorry

/-- (helper) On every path a class's excess adds up to at most a share of the allowance. -/
theorem excess_total {cap w : J → ℝ} {j : J} {r : ℝ} (hr0 : 0 ≤ r) (hr : max (cap j - X.ib j) 0 ≤ r * X.ib j)
    (hw : w j ≤ r) (ω : Ω) (T : ℕ) : ∑ t ∈ range T, X.excess cap w j t ω ≤ r * X.L₀ := by
  sorry

/-- (helper) The chance that a class's certificates are ever false is at least `0`, and so is its bound. -/
theorem false_nonneg (j : J) : 0 ≤ X.δ j := by
  sorry

/-- (helper) The allowance is at least `0`. -/
theorem allowance_nonneg [IsProbabilityMeasure μ] : 0 ≤ X.L₀ := by
  sorry

/-- (helper) One term for each class: the chance that its certificates are ever false, times the smaller of `1` and what
the class can add over all rounds. -/
theorem ever_le_classes [IsProbabilityMeasure μ] {cap w : J → ℝ} {v : ℕ → J → ι → Ω → ℝ} (h : X.Covered cap v)
    (hw : ∀ j, 0 ≤ w j)
    (hv : ∀ t ω, ∑ p, ∑ j, v t j p ω * X.e t j p ω ≤ ∑ p, X.u t p ω * ∑ j, X.e t j p ω +
      ∑ j, (X.B j t).indicator (fun ω => w j * ∑ p, X.u t p ω * X.e t j p ω) ω) (r : J → ℝ) (hr0 : ∀ j, 0 ≤ r j)
    (hr : ∀ j, max (cap j - X.ib j) 0 ≤ r j * X.ib j) (hwr : ∀ j, w j ≤ r j) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * r j) := by
  sorry

/-- (helper) Own hazards certified apart from the checks add nothing where the checks' certificates are false. -/
theorem own_apart (t : ℕ) (ω : Ω) : ∑ p, ∑ j, X.u t p ω * X.e t j p ω ≤ ∑ p, X.u t p ω * ∑ j, X.e t j p ω +
    ∑ j, (X.B j t).indicator (fun ω => (0 : ℝ) * ∑ p, X.u t p ω * X.e t j p ω) ω := by
  sorry

/-- (helper) `(1 − ῑ)/ῑ` in the form the helpers use. -/
theorem ratio_eq (j : J) : max (1 - X.ib j) 0 ≤ (1 - X.ib j) / X.ib j * X.ib j ∧ 0 ≤ (1 - X.ib j) / X.ib j := by
  sorry

/-- **A certificate of the checks that fails, one term for each class (Section S9.13(1)).** Let units escape with
chance at most the level charged for their class, never below `ῑ_j ∈ (0, 1]`, where the class's certificates hold, and
with any chance where they are false; let the parties' own hazards be certified apart from the checks; let the charges
stay within `L₀` on every path. Let the certificates of class `j` ever be false with chance at most `δ_j`, whatever
the dependence, and some other premise ever fail with chance at most `δ'`. Then the chance of a severe harm through
the bottleneck, ever, is at most `L₀ + δ' + ∑ δ_j min(1, L₀ (1 − ῑ_j)/ῑ_j)`. -/
theorem false_certificates [IsProbabilityMeasure μ] (h : X.Covered (fun _ => 1) fun t _ p => X.u t p) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
  sorry

/-- **A certificate that several classes share (Section S9.13(1)).** Let the certificates be `c : C`, each ever false
with chance at most `d c`, and let class `j` rest on those in `rests j`: its certificates are false only where one of
them is. Then a certificate that several classes share counts in each of them: class `j` has `δ_j = ∑ d_c` over `rests
j`. -/
theorem shared_certificates [IsProbabilityMeasure μ] {C : Type*} (rests : J → Finset C) (false' : C → ℕ → Set Ω)
    (d : C → ℝ) (hd : ∀ c, μ.real (⋃ t, false' c t) ≤ d c) (hB : ∀ j t, X.B j t ⊆ ⋃ c ∈ rests j, false' c t)
    (h : X.Covered (fun _ => 1) fun t _ p => X.u t p) :
    μ.real (⋃ t, X.S t) ≤
      X.L₀ + X.δ' + ∑ j, (∑ c ∈ rests j, d c) * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
  sorry

open Classical in
/-- **A shared certificate need count only once (sharper than Section S9.13(1)).** Let each certificate `c : C`, ever
false with chance at most `d c`, have a level `b c` in `(0, 1]` that is at most the `ῑ_j` of every class that rests on
it. Then it is enough to count it once, at `b c`: the chance of a severe harm through the bottleneck, ever, is at most
`L₀ + δ' + ∑_c d_c min(1, L₀ (1 − b_c)/b_c)`. Given, besides, that which certificates are false is part of `info t`.
-/
theorem shared_certificate_once [IsProbabilityMeasure μ] {C : Type*} [Fintype C] (rests : J → Finset C)
    (false' : C → ℕ → Set Ω) (d b : C → ℝ) (hd : ∀ c, μ.real (⋃ t, false' c t) ≤ d c)
    (hinf : ∀ c t, MeasurableSet[X.info t] (false' c t)) (hB : ∀ j t, X.B j t ⊆ ⋃ c ∈ rests j, false' c t)
    (hb0 : ∀ c, 0 < b c) (hb1 : ∀ c, b c ≤ 1) (hb : ∀ j, ∀ c ∈ rests j, b c ≤ X.ib j)
    (h : X.Covered (fun _ => 1) fun t _ p => X.u t p) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' + ∑ c, d c * min 1 (X.L₀ * ((1 - b c) / b c)) := by
  sorry

/-- **Counting a shared certificate once gives the lower bound (beside Section S9.13(1)).** With `b c` the least `ῑ_j`
of the classes that rest on `c`, the sum of `shared_certificate_once` is at most that of `shared_certificates`. -/
theorem once_le_each [IsProbabilityMeasure μ] {C : Type*} [Fintype C] [DecidableEq C] (rests : J → Finset C)
    (d b : C → ℝ) (hd : ∀ c, 0 ≤ d c) (hb : ∀ c, ∃ j, c ∈ rests j ∧ X.ib j = b c) :
    ∑ c, d c * min 1 (X.L₀ * ((1 - b c) / b c)) ≤
      ∑ j, (∑ c ∈ rests j, d c) * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
  sorry

/-- **Own hazards that rise with a false certificate, up to a point (beside Section S9.13(1)).** The bound still holds
when the own hazards in a class rise where its certificates are false, as long as they rise to at most `1/ῑ_j` times
what is charged: so when what the checks remove of them is no more than what they remove of an escape. Past that the
bound can fail (`Veil.ShortBoundsControls.own_hazards_need_apart`). -/
theorem own_rise_covered [IsProbabilityMeasure μ] {v : ℕ → J → ι → Ω → ℝ} (h : X.Covered (fun _ => 1) v)
    (hhold : ∀ t j p ω, ω ∉ X.B j t → v t j p ω ≤ X.u t p ω)
    (hfalse : ∀ t j p ω, ω ∈ X.B j t → v t j p ω ≤ X.u t p ω / X.ib j) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
  sorry

/-- (helper) Every certificate false in every round, with own hazards at most `1/min_j ῑ_j` times what is charged. -/
theorem every_false_aux [IsProbabilityMeasure μ] [Nonempty J] {v : ℕ → J → ι → Ω → ℝ} (h : X.Covered (fun _ => 1) v)
    (hv : ∀ t j p ω, v t j p ω ≤ X.u t p ω / univ.inf' univ_nonempty X.ib) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ / univ.inf' univ_nonempty X.ib + X.δ' := by
  sorry

/-- (helper) The least of the least levels lies in `(0, 1]`. -/
theorem least_level [Nonempty J] : 0 < univ.inf' univ_nonempty X.ib ∧ univ.inf' univ_nonempty X.ib ≤ 1 := by
  sorry

/-- **Every certificate of the checks false in every round (Section S9.13(1)).** Whichever certificates of the checks
are false, and in whichever rounds, every one in every round included, the chance of a severe harm through the
bottleneck, ever, is at most `L₀ / min_j ῑ_j + δ'`. -/
theorem every_certificate_false [IsProbabilityMeasure μ] [Nonempty J]
    (h : X.Covered (fun _ => 1) fun t _ p => X.u t p) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ / univ.inf' univ_nonempty X.ib + X.δ' := by
  sorry

/-- **The same with own hazards that rise (beside Section S9.13(1)).** The bound of `every_certificate_false` still
holds when the own hazards rise with the false certificates to at most `1/min_j ῑ_j` times what is charged. -/
theorem every_certificate_false_own_rise [IsProbabilityMeasure μ] [Nonempty J] {v : ℕ → J → ι → Ω → ℝ}
    (h : X.Covered (fun _ => 1) v) (hv : ∀ t j p ω, v t j p ω ≤ X.u t p ω / univ.inf' univ_nonempty X.ib) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ / univ.inf' univ_nonempty X.ib + X.δ' := by
  sorry

/-- (helper) Rounds in which a false certificate has not been found are at most `1/w` in mean, on the event that it is
ever false: each such round finds it with chance at least `w` given the past. -/
theorem unfound_rounds [IsProbabilityMeasure μ] (info : ℕ → MeasurableSpace Ω) (hinfo : ∀ t, info t ≤ mΩ)
    (B Found : ℕ → Set Ω) (hB : ∀ t, MeasurableSet[info t] (B t)) (hF : ∀ t, MeasurableSet (Found t))
    (hFi : ∀ s t, s < t → MeasurableSet[info t] (Found s)) (w : ℝ) (hw : 0 < w)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B t → (∀ s < t, ω ∉ Found s) → w ≤ (μ⟦Found t|info t⟧) ω) :
    ENNReal.ofReal w * ∑' t, μ (B t ∩ ⋂ s ∈ Set.Iio t, (Found s)ᶜ) ≤ μ (⋃ t, B t) := by
  sorry

open Classical in
/-- (helper) At most `l` rounds come after the first finding and no more than `l` after any. -/
theorem rounds_after (P : ℕ → Prop) (l T : ℕ) :
    ((range T).filter fun t => (∃ s < t, P s) ∧ ∀ s, P s → t ≤ s + l).card ≤ l := by
  sorry

/-- (helper) A class whose false certificates are found and that closes at most `l` rounds later adds at most `c` a
round for `1/w + l` rounds in mean. -/
theorem found_excess [IsProbabilityMeasure μ] (info : ℕ → MeasurableSpace Ω) (hinfo : ∀ t, info t ≤ mΩ)
    (B Found : ℕ → Set Ω) (hB : ∀ t, MeasurableSet[info t] (B t)) (hF : ∀ t, MeasurableSet (Found t))
    (hFi : ∀ s t, s < t → MeasurableSet[info t] (Found s)) (w : ℝ) (hw : 0 < w)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B t → (∀ s < t, ω ∉ Found s) → w ≤ (μ⟦Found t|info t⟧) ω)
    (x : ℕ → Ω → ℝ) (l : ℕ) (c δ : ℝ) (hc : 0 ≤ c) (hx : ∀ t ω, x t ω ≤ c)
    (hclose : ∀ s t ω, ω ∈ Found s → s + l < t → x t ω = 0) (hδ : μ.real (⋃ t, B t) ≤ δ) :
    ∑' t, ∫⁻ ω in B t, ENNReal.ofReal (x t ω) ∂μ ≤ ENNReal.ofReal (δ * (c * (1 / w + l))) := by
  sorry

/-- **A false certificate that is found, and its class closed (Section S9.13(1)).** In the setting of
`false_certificates`, take a set `F` of classes. For `j` in `F`, let a false certificate of the class be found in each
round with chance at least `w_j > 0` given every past at which it is false and not yet found, let the class hold no
exposure from more than `l_j` rounds after a finding on, and let `Top_m(e^j)` be at most `T̄_j` in every round. Such a
class adds at most `δ_j γ (1 − ῑ_j) T̄_j (1/w_j + l_j)`; every other class adds its term of `false_certificates`. -/
theorem found_and_closed [IsProbabilityMeasure μ] [DecidableEq J] (h : X.Covered (fun _ => 1) fun t _ p => X.u t p)
    (F : Finset J) (Found : J → ℕ → Set Ω) (hFi : ∀ j ∈ F, ∀ s t, s < t → MeasurableSet[X.info t] (Found j s))
    (w Tbar : J → ℝ) (l : J → ℕ) (hw : ∀ j ∈ F, 0 < w j)
    (hfound : ∀ j ∈ F, ∀ t, ∀ᵐ ω ∂μ, ω ∈ X.B j t → (∀ s < t, ω ∉ Found j s) → w j ≤ (μ⟦Found j t|X.info t⟧) ω)
    (hclose : ∀ j ∈ F, ∀ s t ω, ω ∈ Found j s → s + l j < t → ∀ p, X.e t j p ω = 0)
    (hT : ∀ j ∈ F, ∀ t ω, topSum X.m (fun p => X.e t j p ω) ≤ Tbar j) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' +
      ∑ j ∈ F, X.δ j * (X.γ * (1 - X.ib j) * Tbar j * (1 / w j + l j)) +
        ∑ j ∈ Fᶜ, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
  sorry

/-- (helper) The most of `(1 − x)^n (x − s)`, by the inequality of the means. -/
theorem count_peak_le (n : ℕ) {s x : ℝ} (hx1 : x ≤ 1) (hsx : s ≤ x) :
    (1 - x) ^ n * (x - s) ≤ (1 - s) ^ (n + 1) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1) := by
  sorry

/-- **The most that a wrong count can add (Section S9.13(1), "The same for one count").** Let `s < 1` be the certified
chance `s̄` that the checks miss together, `k = ρ²` at most `1`, and `ῑ = s + (1 − s) k > 0`. Over every true chance
`x` in `[0, 1]`, the chance `(1 − x)^n` of a clean count of `n` draws times `L₀ (x − s)(1 − k)/ῑ` is at most `L₀ (1 −
k)/ῑ · (1 − s)^(n+1) n^n/(n + 1)^(n+1)`; and `x = (1 + n s)/(n + 1)`, which lies between `s` and `1`, attains it. -/
theorem count_peak (n : ℕ) {L₀ s k ib : ℝ} (hL : 0 ≤ L₀) (hs1 : s < 1) (hk : k ≤ 1) (hib : 0 < ib) :
    (∀ x, 0 ≤ x → x ≤ 1 → (1 - x) ^ n * (L₀ * (max (x - s) 0 * (1 - k)) / ib) ≤
      L₀ * (1 - k) / ib * ((1 - s) ^ (n + 1) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1))) ∧
    s < (1 + n * s) / (n + 1) ∧ (1 + n * s) / (n + 1) ≤ 1 ∧
      (1 - (1 + n * s) / (n + 1)) ^ n * (L₀ * (max ((1 + n * s) / (n + 1) - s) 0 * (1 - k)) / ib) =
        L₀ * (1 - k) / ib * ((1 - s) ^ (n + 1) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)) := by
  sorry

open Classical in
/-- **A class certified by one count of clean draws (Section S9.13(1), "The same for one count").** In the setting of
`false_certificates`, let the class `j₀` be charged at `ῑ = s̄ + (1 − s̄) ρ²` or more, and let its checks miss
together with one fixed chance `x`: a unit of it then escapes with chance at most `x + (1 − x) ρ²`. Let `n` draws,
each a miss with chance `x` and independent of one another, be taken before the class opens, and let it open (`Op t`:
it is open in round `t`) only if all are clean. Then what a wrong `s̄` adds is at most the chance `(1 − x)^n` of a
clean count times `L₀ (x − s̄)(1 − ρ²)/ῑ`, or nothing when `x ≤ s̄`; and that is at most `L₀ (1 − ρ²)/ῑ · (1 −
s̄)^(n+1) n^n/(n + 1)^(n+1)`, whatever `x` is. Every other class has its term as before. -/
theorem one_count [IsProbabilityMeasure μ] (j₀ : J) (Op : ℕ → Set Ω) (hOp : ∀ t, MeasurableSet[X.info t] (Op t))
    (hclosed : ∀ t p ω, ω ∉ Op t → X.e t j₀ p ω = 0) (n : ℕ) (M : Fin n → Set Ω) (hM : ∀ i, MeasurableSet (M i))
    (hind : iIndepSet M μ) (x s ρ : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hs1 : s < 1) (hρ : ρ ^ 2 ≤ 1)
    (hx : ∀ i, μ.real (M i) = x) (hclean : ∀ t, Op t ⊆ ⋂ i, (M i)ᶜ) (hib : X.ib j₀ = s + (1 - s) * ρ ^ 2)
    (h : ∀ t, ∃ (A : Ω → Finset ι) (esc : J → ι → Ω → ℝ), (∀ ω, (A ω).card ≤ X.m) ∧
      (∀ j, j ≠ j₀ → ∀ p ω, ω ∉ X.B j t → esc j p ω ≤ X.lev t j p ω) ∧
      (∀ j, j ≠ j₀ → ∀ p ω, ω ∈ X.B j t → esc j p ω ≤ 1) ∧ (∀ p ω, esc j₀ p ω ≤ x + (1 - x) * ρ ^ 2) ∧
        ∀ᵐ ω ∂μ, (μ⟦X.S t ∩ (X.D t)ᶜ|X.info t⟧) ω ≤
          X.γ * ∑ p ∈ A ω, ∑ j, esc j p ω * X.e t j p ω + ∑ p, ∑ j, X.u t p ω * X.e t j p ω) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' + ∑ j ∈ univ.erase j₀, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) +
        (1 - x) ^ n * (X.L₀ * (max (x - s) 0 * (1 - ρ ^ 2)) / X.ib j₀) ∧
      (1 - x) ^ n * (X.L₀ * (max (x - s) 0 * (1 - ρ ^ 2)) / X.ib j₀) ≤
        X.L₀ * (1 - ρ ^ 2) / X.ib j₀ * ((1 - s) ^ (n + 1) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)) := by
  sorry

end Classes

/-! ## 2. Work labeled low (Section S9.13, short bound 10) -/

section Labels
variable {ι : Type} [Fintype ι]

open Classical in
/-- (helper) `Top_m` of work that is at least `0` is at most its sum. -/
theorem topSum_le_sum {m : ℕ} (hm : m ≤ Fintype.card ι) {H : ι → ℝ} (hH : ∀ p, 0 ≤ H p) : topSum m H ≤ ∑ p, H p := by
  sorry

/-- **Work labeled low: the bound (Section S9.13(10)).** In a round let `e p` be the exposure of party `p` that is
labeled low, and `H p`, between `0` and `e p`, the part of it whose true class is high, with `∑ H_p ≤ r̄ ∑ e_p` for
the certified bound `r̄`. At `c_low` a unit of truly low work and `c_high ≥ c_low` a unit of truly high work, the
deliberate charge of that work, `Top_m` of what each party's work costs, is at most `c_low Top_m(e) + (c_high − c_low)
min(Top_m(e), r̄ E_low)`. -/
theorem labeled_low_le {m : ℕ} (hm : m ≤ Fintype.card ι) (e H : ι → ℝ) (cl ch rb : ℝ) (hcl : 0 ≤ cl) (hch : cl ≤ ch)
    (hH0 : ∀ p, 0 ≤ H p) (hHe : ∀ p, H p ≤ e p) (hr : ∑ p, H p ≤ rb * ∑ p, e p) :
    topSum m (fun p => cl * (e p - H p) + ch * H p) ≤
      cl * topSum m e + (ch - cl) * min (topSum m e) (rb * ∑ p, e p) := by
  sorry

/-- **Work labeled low: the bound is attained (Section S9.13(10)).** Whatever the exposures labeled low and the bound
`r̄ ≥ 0`, there is work of the high class within them, `∑ H_p ≤ r̄ ∑ e_p`, whose deliberate charge is exactly
`c_low Top_m(e) + (c_high − c_low) min(Top_m(e), r̄ E_low)`: the `m` largest parties hold all of it. -/
theorem labeled_low_attained {m : ℕ} (hm : m ≤ Fintype.card ι) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (cl ch rb : ℝ)
    (hcl : 0 ≤ cl) (hch : cl ≤ ch) (hrb : 0 ≤ rb) :
    ∃ (A : Finset ι) (H : ι → ℝ), A.card = m ∧ (∀ p, 0 ≤ H p) ∧ (∀ p, H p ≤ e p) ∧ (∀ p ∉ A, H p = 0) ∧
      ∑ p, H p = min (topSum m e) (rb * ∑ p, e p) ∧ ∑ p, H p ≤ rb * ∑ p, e p ∧
        topSum m (fun p => cl * (e p - H p) + ch * H p) =
          cl * topSum m e + (ch - cl) * min (topSum m e) (rb * ∑ p, e p) := by
  sorry

/-- **Charging the pooled share by the unit is too low (Section S9.13(10)).** Whenever some truly high work is allowed
for (`0 < r̄ < 1`), the two classes are charged differently, and some of the exposure labeled low lies outside the `m`
largest parties, there is work of the high class within the certified share whose deliberate charge is above `c_low +
r̄ (c_high − c_low)` a unit of `Top_m(e)`. -/
theorem pooled_charge_too_low {m : ℕ} (hm : m ≤ Fintype.card ι) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (cl ch rb : ℝ)
    (hcl : 0 ≤ cl) (hch : cl < ch) (hr0 : 0 < rb) (hr1 : rb < 1) (hT : 0 < topSum m e)
    (hTE : topSum m e < ∑ p, e p) :
    ∃ H : ι → ℝ, (∀ p, 0 ≤ H p) ∧ (∀ p, H p ≤ e p) ∧ ∑ p, H p ≤ rb * ∑ p, e p ∧
      (cl + rb * (ch - cl)) * topSum m e < topSum m (fun p => cl * (e p - H p) + ch * H p) := by
  sorry

/-- **A share bounded on each party's own work (Section S9.13(10)).** Where `H_p ≤ r̄ e_p` for each party, and not
only in all, `c_low + r̄ (c_high − c_low)` a unit of `Top_m(e)` covers the deliberate charge. -/
theorem own_share_covered {m : ℕ} (e H : ι → ℝ) (cl ch rb : ℝ) (hcl : 0 ≤ cl) (hch : cl ≤ ch) (hrb : 0 ≤ rb)
    (hr : ∀ p, H p ≤ rb * e p) :
    topSum m (fun p => cl * (e p - H p) + ch * H p) ≤ (cl + rb * (ch - cl)) * topSum m e := by
  sorry

end Labels

/-! ## 3. A capture that seats others (Section S9.13, short bound 9) -/

section Seats
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι]

open Classical in
/-- (helper) The sum over first captures, for any relation that is reflexive and transitive, and up to any time `T`. -/
theorem seated_capture_upto [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (σ : ι → Ω → WithTop ℕ)
    (hσ : ∀ f, IsStoppingTime F (σ f)) (R : ι → ι → Prop) (hrefl : ∀ f, R f f) (htrans : ∀ f g h, R f g → R g h → R f h)
    (H : ι → Set Ω) (hH : ∀ g, MeasurableSet (H g)) (h π : ι → ℝ) (h0 : ∀ g, 0 ≤ h g)
    (hharm : ∀ g, ∀ᵐ ω ∂μ, σ g ω ≠ ⊤ → (μ⟦H g|(hσ g).measurableSpace⟧) ω ≤ h g) (T : WithTop ℕ)
    (hπ : ∀ f, μ.real {ω | σ f ω < T ∧ ∀ g, R g f → σ f ω ≤ σ g ω} ≤ π f) :
    μ.real (⋃ g, H g ∩ {ω | σ g ω < T}) ≤ ∑ f, π f * ∑ g ∈ univ.filter (R f), h g := by
  sorry

open Classical in
/-- **A capture that seats others (Section S9.13(9); Proposition 10.24(e), last sentence).** `seats f g` says that
holding `f` lets its holder take `g` beyond the entries that `g` is certified at; the relation is closed under chains,
each function with itself. `σ f` is the round in which `f` is captured, `⊤` if never, decided by what is known then.
`H g` is a severe harm through `g`, which needs `g` captured, and given every history at that capture has chance at
most `h g` (Proposition 10.24). Let `π f` bound the chance that `f` is ever captured while no function that reaches it
was captured in an earlier round. Then the chance of a severe harm through a captured function, ever, is at most the
sum over `f` of `π_f` times the sum of `h_g` over the functions `g` that `f` reaches. -/
theorem seated_capture_charge [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (σ : ι → Ω → WithTop ℕ)
    (hσ : ∀ f, IsStoppingTime F (σ f)) (seats : ι → ι → Prop) (H : ι → Set Ω) (hH : ∀ g, MeasurableSet (H g))
    (hcap : ∀ g, ∀ ω ∈ H g, σ g ω ≠ ⊤) (h π : ι → ℝ) (h0 : ∀ g, 0 ≤ h g)
    (hharm : ∀ g, ∀ᵐ ω ∂μ, σ g ω ≠ ⊤ → (μ⟦H g|(hσ g).measurableSpace⟧) ω ≤ h g)
    (hπ : ∀ f, μ.real {ω | σ f ω ≠ ⊤ ∧ ∀ g, g ≠ f → Relation.ReflTransGen seats g f → ¬ σ g ω < σ f ω} ≤ π f) :
    μ.real (⋃ g, H g) ≤ ∑ f, π f * ∑ g ∈ univ.filter (Relation.ReflTransGen seats f), h g := by
  sorry

open Classical in
/-- **The same over a horizon (Section S9.13(9) with Proposition 10.24(e)).** If `π_f(T)` bounds the chance that `f`
is captured in the first `T` rounds while no function that reaches it was captured in an earlier round, the chance of
a severe harm, ever, through a function captured in those rounds is at most the same sum with `π_f(T)` in place of
`π_f`. -/
theorem seated_capture_over_horizon [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (σ : ι → Ω → WithTop ℕ)
    (hσ : ∀ f, IsStoppingTime F (σ f)) (seats : ι → ι → Prop) (H : ι → Set Ω) (hH : ∀ g, MeasurableSet (H g))
    (h : ι → ℝ) (T : ℕ) (πT : ι → ℝ) (h0 : ∀ g, 0 ≤ h g)
    (hharm : ∀ g, ∀ᵐ ω ∂μ, σ g ω ≠ ⊤ → (μ⟦H g|(hσ g).measurableSpace⟧) ω ≤ h g)
    (hπ : ∀ f, μ.real {ω | σ f ω < T ∧ ∀ g, g ≠ f → Relation.ReflTransGen seats g f → ¬ σ g ω < σ f ω} ≤ πT f) :
    μ.real (⋃ g, H g ∩ {ω | σ g ω < T}) ≤
      ∑ f, πT f * ∑ g ∈ univ.filter (Relation.ReflTransGen seats f), h g := by
  sorry

end Seats

end Veil.ShortBounds
