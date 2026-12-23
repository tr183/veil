/-
veil: release 57, short statements that the text proves and marks as not Lean-checked (after Propositions 7.3, 7.8, 8.2,
8.7, and 9.10; Section 9.1; Section 11; after Proposition 13.4; Section 14.8; Section D.8). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/TextRemarks.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Panels
import Veil.Panels3
import Veil.LevelsII
import Veil.Risk
import Veil.TopSum
import Veil.Rest
import Veil.Spillover
import Veil.CaptureHorizon
import Veil.SharesApart

/-!
# Veil.TextRemarks: remarks of the text that follow from its propositions in a few steps

1. **States that are blind in part (after Proposition 7.3):** `blind_in_part`.
2. **A seat that can tell in part (after Proposition 7.8):** `seat_tells_in_part` and `seat_tells_in_part_bound`.
3. **Who may raise a total (after Proposition 8.7):** `worth`, `raise_when_open`, `raise_once_closed`,
   `raise_not_kept`, and `closing_pays_iff`, which is all of them; `least_rule_service` for the rule with no total.
4. **Two parties that decide apart (after Proposition 9.10):** `reporting_dominates`, `two_equilibria`.
5. **Section 11, the entry.** On a probability space with the lasting facts `𝓕` and what the bottleneck has observed
   before round `t`, `𝓞 t`. The three ways to enter an uncertain potency: `entered_anew`, `entered_once`,
   `entered_at_the_mean`,
   `entered_once_sum_capped`, `sum_capped_lt_two`. The two rules for evidence that lowers an entry: `reserve_first` (any
   number of tests), `reserve_first_one_level`, `mean_with_prior`, `enter_the_mean`, `bayes_odds`, `certain_stays`,
   `reserve_the_chance`, `worked_one_in_a_hundred`.
6. **Only ratios matter where hazards are linear (Section 11):** `linear_scales`, `risk_scales`, `ratios_only`.
7. **A regime and its strongest rival (Section 14.8):** `four_part_bound`, `four_part_bound_capture`,
   `regime_better_iff`, `hidden_use`, `worked_rival`.
8. **The least escape bound is least at every plan (Section D.8):** `least_bound_everywhere`.
9. **From the supplement:** a margin in place of a lump sum (`margin_caps_exposure`), optimistic projections (after
   Proposition 8.2, `optimistic_projections`), and the honest work that an added review refuses (after Proposition 13.4,
   `own_refused_eq`, `review_change_with_refusals`, `review_bound_with_refusals`, `review_whole_class_with_refusals`).
-/

open Finset MeasureTheory ProbabilityTheory

namespace Veil.TextRemarks

/-! ### 1. After Proposition 7.3: states blind with chance at least `c` -/

/-- (helper) A plant passes a panel drawn without replacement, in a state whose honest seats pass it with chance at
least `c`, with chance at least `c (1 − q̄_k)^k`. -/
theorem plant_passes_ge (N A k : ℕ) (Q : (Fin N → Bool) → ℝ) (Adv : Finset (Fin N)) (hQ : ∀ σ, 0 ≤ Q σ)
    (hA : Adv.card ≤ A) (hk : k ≤ N) (hq : Panels.qbarK N A k < 1) (c : ℝ) (hc : 0 ≤ c)
    (hblind : c * ((univ \ Adv).card.choose k : ℝ) ≤ ∑ S ∈ (univ \ Adv).powersetCard k, Panels.plantPass Q S) :
    c * (1 - Panels.qbarK N A k) ^ k ≤
      (∑ S ∈ (univ : Finset (Fin N)).powersetCard k, Panels.plantPass Q S) / (N.choose k : ℝ) := by
  sorry

/-- **States that are blind in part (after Proposition 7.3).** Under the premises of Proposition 7.3 let a state count
as blind at `c`, `0 < c`, if `k` distinct honest seats all pass a plant in it with chance at least `c`: on average over
the sets of `k` honest seats, which holds if it does for each set. If `q̄_k < 1`, those states have chance at most
`π_k/(c (1 − q̄_k)^k)`. At `c = 1` this is Proposition 7.3(b). -/
theorem blind_in_part {Ω : Type*} [Fintype Ω] (N A k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hA : ∀ ω, (Adv ω).card ≤ A) (hk : k ≤ N)
    (hq : Panels.qbarK N A k < 1) (c : ℝ) (hc : 0 < c) (blind : Ω → Bool)
    (hblind : ∀ ω, blind ω = true → c * ((univ \ Adv ω).card.choose k : ℝ) ≤
      ∑ S ∈ (univ \ Adv ω).powersetCard k, Panels.plantPass (Q ω) S) :
    (∑ ω, if blind ω = true then w ω else 0) ≤
      Panels.plantMoment N k w Q / (c * (1 - Panels.qbarK N A k) ^ k) := by
  sorry

/-- **The premise of `blind_in_part`, set by set:** it holds in a state in which any `k` distinct honest seats all pass
a plant with chance at least `c`. -/
theorem blind_set_by_set (N k : ℕ) (Q : (Fin N → Bool) → ℝ) (Adv : Finset (Fin N)) (c : ℝ)
    (h : ∀ S ⊆ univ \ Adv, S.card = k → c ≤ Panels.plantPass Q S) :
    c * ((univ \ Adv).card.choose k : ℝ) ≤ ∑ S ∈ (univ \ Adv).powersetCard k, Panels.plantPass Q S := by
  sorry

/-! ### 2. After Proposition 7.8: a seat that can tell in part -/

section Seat

open Panels3

variable {β : Type} [Fintype β]

/-- (helper) A quantity that does not rise in expectation at any history is, when the seat stops being counted, at most
its first value in expectation. -/
theorem seatTerm_super {α : Type} [Fintype α] (P : Process α) (stop : List α → Bool) (F : List α → ℝ)
    (hF : ∀ h, ∑ x, P.law h x * F (x :: h) ≤ F h) : ∀ n h, seatTerm P stop F n h ≤ F h := by
  sorry

/-- (helper) Two laws at total variation distance at most `a` give any event chances at most `a` apart. -/
theorem event_le_of_tv (x y : β → ℝ) (a : ℝ) (hx : ∑ o, x o = 1) (hy : ∑ o, y o = 1) (h : ∑ o, |x o - y o| ≤ 2 * a)
    (B : β → Bool) : ∑ o, x o * (if B o then 1 else 0) ≤ ∑ o, y o * (if B o then 1 else 0) + a := by
  sorry

/-- (helper) One request: given the past, the seat refuses an honest request with chance at most `a` more than a plant.
-/
theorem seat_step (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ a : ℝ) (hψ0 : 0 < ψ) (hψ1 : ψ < 1)
    (h : List (Bool × β)) (hplant : ∑ o, P.law h (true, o) = ψ)
    (htv : ∑ o, |P.law h (false, o) / (1 - ψ) - P.law h (true, o) / ψ| ≤ 2 * a) :
    ∑ o, P.law h (false, o) * (if W h o then 1 else 0) ≤
      (1 - ψ) / ψ * ∑ o, P.law h (true, o) * (if W h o then 1 else 0) + a * (1 - ψ) := by
  sorry

/-- **A seat that can tell a plant from an honest request in part (after Proposition 7.8).** Let each request be a plant
with chance `ψ ∈ (0, 1)` given the past, and let what the seat observes of an honest and of a planted request differ by
at most `a` in total variation given every past (half the sum of the absolute differences of the two laws). The seat
decides on the past and on what it observes. Up to any time `T_S` fixed by what has happened, within a horizon of `n`
requests, the expected number of honest requests it refuses is at most `(1 − ψ)/ψ` times the expected number of plants
it refuses, plus `a` times the expected number of honest requests it sees. At `a = 0` this is the ratio of Proposition
7.8(c), as an upper bound. -/
theorem seat_tells_in_part (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ a : ℝ) (hψ0 : 0 < ψ)
    (hψ1 : ψ < 1)
    (hplant : ∀ h, ∑ o, P.law h (true, o) = ψ)
    (htv : ∀ h, ∑ o, |P.law h (false, o) / (1 - ψ) - P.law h (true, o) / ψ| ≤ 2 * a) (stop : List (Bool × β) → Bool)
    (n : ℕ) :
    seatTerm P stop (fun h => (seatRefused (reqRefuse W) h : ℝ) - seatPlantsRefused reqPlant (reqRefuse W) h) n [] ≤
      (1 - ψ) / ψ * seatTerm P stop (fun h => (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n [] +
        a * seatTerm P stop (fun h => (h.length : ℝ) - seatPlants reqPlant h) n [] := by
  sorry

/-- **What the test still bounds (after Proposition 7.8).** Under the premises of `seat_tells_in_part`, with `λ > 0`, `0
≤ f̄`, `λ f̄ < 1`, `0 < ε_S ≤ 1`, and `a ≥ 0`, let the count stop no later than the seat's failure. Within a horizon of
`n` requests the expected number of honest requests the seat refuses is at most `(1 − ψ)(ℓ₀/ℓ₁ + a) n + ((1 − ψ)/ψ)(1 +
ln(1/ε_S)/ℓ₁)`: the long-run share `ℓ₀/ℓ₁` of the honest requests becomes `ℓ₀/ℓ₁ + a`, which is how the text's `2.9%`
becomes `12.9%` at `a = 1/10`. -/
theorem seat_tells_in_part_bound (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ a lam fbar eps : ℝ)
    (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (ha : 0 ≤ a) (hlam : 0 < lam) (hf0 : 0 ≤ fbar) (hlf : lam * fbar < 1) (heps0 : 0 < eps)
    (heps1 : eps ≤ 1) (hplant : ∀ h, ∑ o, P.law h (true, o) = ψ)
    (htv : ∀ h, ∑ o, |P.law h (false, o) / (1 - ψ) - P.law h (true, o) / ψ| ≤ 2 * a) (stop : List (Bool × β) → Bool)
    (hstop : ∀ h, 1 / eps ≤ seatM lam fbar reqPlant (reqRefuse W) h → stop h = true) (n : ℕ) :
    seatTerm P stop (fun h => (seatRefused (reqRefuse W) h : ℝ) - seatPlantsRefused reqPlant (reqRefuse W) h) n [] ≤
      (1 - ψ) * (seatL0 lam fbar / seatL1 lam fbar + a) * n +
        (1 - ψ) / ψ * (1 + Real.log (1 / eps) / seatL1 lam fbar) := by
  sorry

end Seat

/-! ### 3. After Proposition 8.7: who may raise a total -/

/-- (definition) What a choice is worth to those who can close the routes outside: service after the date is worth `v`,
closing the routes costs `k`, and `service c` says whether there is service after the date when the routes are closed
(`c = true`) or open (`c = false`). -/
def worth (v k : ℝ) (service : Bool → Bool) (c : Bool) : ℝ := (if service c then v else 0) - (if c then k else 0)

/-- **What decides (after Proposition 8.7).** Whatever the rule, closing is worth more than leaving the routes open
exactly when what it adds to the service exceeds its cost: `v` if there is service only once they are closed, nothing if
there is the same service in both cases, and `−v` if there is service only while they are open. -/
theorem closing_pays_iff (v k : ℝ) (service : Bool → Bool) :
    worth v k service false < worth v k service true ↔
      k < (if service true then v else 0) - (if service false then v else 0) := by
  sorry

/-- **A total raised exactly when the routes are still open (after Proposition 8.7).** Leaving them open is worth `v >
0` and closing them `−k`, so for every cost `k ≥ 0` they stay open. The same rule describes service under the
least-hazard rule alone, with no total, where service lasts while the routes are open and ends once they are closed. -/
theorem raise_when_open (v k : ℝ) (hv : 0 < v) (hk : 0 ≤ k) (service : Bool → Bool) (hopen : service false = true)
    (hclosed : service true = false) :
    worth v k service false = v ∧ worth v k service true = -k ∧ worth v k service true < worth v k service false := by
  sorry

/-- **A total raised only once the routes are closed (after Proposition 8.7).** Closing is worth `v − k` and leaving
them open nothing, so closing is worth more exactly when `v > k`. -/
theorem raise_once_closed (v k : ℝ) (service : Bool → Bool) (hopen : service false = false)
    (hclosed : service true = true) :
    worth v k service true = v - k ∧ worth v k service false = 0 ∧
      (worth v k service false < worth v k service true ↔ k < v) := by
  sorry

/-- **A raise that would not be kept (after Proposition 8.7).** If a body would refuse the raise on the day, whatever
was done, closing is worth `−k` and leaving the routes open nothing: they stay open at every cost `k > 0`, and at `k =
0` the two are worth the same. -/
theorem raise_not_kept (v k : ℝ) (service : Bool → Bool) (hno : ∀ c, service c = false) :
    worth v k service true = -k ∧ worth v k service false = 0 ∧
      (worth v k service true < worth v k service false ↔ 0 < k) := by
  sorry

/-- **With no total (after Proposition 8.7).** Under the least-hazard rule alone, let party `q`'s work be more dangerous
elsewhere than served, `0 < u_q < u°_q`, and the checks refuse less than all of it. While the routes outside are open,
every refused unit running there, every least plan serves `q` in full; once they are closed every least plan refuses it.
So service follows the rule of `raise_when_open`: whoever gains from it loses by closing them. -/
theorem least_rule_service {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv : ℝ)
    (u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hfv : 0 ≤ fv) (hfv1 : fv < 1) (hu : 0 < u q)
    (huo : u q < uo q) :
    (SharesApart.LeastPlan m g ib fv (fun _ => 1) u uo D e → e q = D q) ∧
      (SharesApart.LeastPlan m g ib fv (fun _ => 0) u uo D e → e q = 0) := by
  sorry

/-! ### 4. After Proposition 9.10: two parties that decide apart -/

/-- (definition) The expected loss of one of two parties answerable for a defect, by its own report (first argument) and
the other's: a defect that neither reports is found with chance `pv` and then costs each `S`; a report costs the
reporter `r`; a party that is silent while the other reports loses `S`; if both report, each pays `r` where each may
join, and where only the first is spared each is first with chance one half and the second loses `S`. -/
noncomputable def reportLoss (S r pv : ℝ) (joins : Bool) : Bool → Bool → ℝ
  | false, false => pv * S + (1 - pv) * 0
  | true, false => r
  | false, true => S
  | true, true => if joins then r else 1 / 2 * r + 1 / 2 * S

/-- (definition) No party gains by changing its own report alone. -/
def Equilibrium (loss : Bool → Bool → ℝ) (a b : Bool) : Prop := (∀ a', loss a b ≤ loss a' b) ∧ ∀ b', loss b a ≤ loss b'
    a

/-- **Each does better to report, whatever the other does (after Proposition 9.10),** when `r < p_v S`, with `S ≥ 0` and
`p_v ≤ 1`, whether each may join or only the first is spared. So both reporting is then the only equilibrium. -/
theorem reporting_dominates (S r pv : ℝ) (joins : Bool) (hS : 0 ≤ S) (hpv : pv ≤ 1) (hr : r < pv * S) :
    (∀ other, reportLoss S r pv joins true other < reportLoss S r pv joins false other) ∧
      ∀ a b, Equilibrium (reportLoss S r pv joins) a b ↔ a = true ∧ b = true := by
  sorry

/-- **Two equilibria (after Proposition 9.10).** Whether each may join or only the first is spared: both concealing is
an equilibrium exactly when `p_v S ≤ r`, and both reporting exactly when `r ≤ S`. So when `p_v S ≤ r < S` both are, and
then one reporting while the other conceals is not. -/
theorem two_equilibria (S r pv : ℝ) (joins : Bool) :
    (Equilibrium (reportLoss S r pv joins) false false ↔ pv * S ≤ r) ∧
      (Equilibrium (reportLoss S r pv joins) true true ↔ r ≤ S) ∧
      (r < S → ¬ Equilibrium (reportLoss S r pv joins) true false ∧
        ¬ Equilibrium (reportLoss S r pv joins) false true) := by
  sorry

/-! ### 5. Section 11: the entry of an uncertain potency -/

section Entry

/-- (helper) The set on which one measurable function is at most another. -/
theorem measurable_le_set {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | f ω ≤ g ω} := by
  sorry

/-- (helper) An entry of one value on a measurable set and another off it. -/
theorem measurable_two_values {Ω : Type*} [MeasurableSpace Ω] {N : Set Ω} [DecidablePred (· ∈ N)]
    (hN : MeasurableSet N) (a b : ℝ) : Measurable fun ω => if ω ∈ N then a else b := by
  sorry

variable {Ω : Type*} {m 𝓕 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) An event whose chance given `m` is at most `c` on the event `A` of `m` has, on `A`, a chance of at most the
mean of `c` there. -/
theorem chance_le_charge [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {E A : Set Ω}
    (hE : MeasurableSet E) (hA : MeasurableSet[m] A) (c : Ω → ℝ) (h : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦E|m⟧) ω ≤ c ω) :
    μ (E ∩ A) ≤ ∫⁻ ω in A, ENNReal.ofReal (c ω) ∂μ := by
  sorry

/-- (helper) Charges that never pass `φ` in the sum over the rounds, as extended reals. -/
theorem tsum_charge_le (c : ℕ → ℝ) (φ : ℝ) (hc : ∀ t, 0 ≤ c t) (h : ∀ T, ∑ t ∈ range T, c t ≤ φ) :
    ∑' t, ENNReal.ofReal (c t) ≤ ENNReal.ofReal φ := by
  sorry

omit mΩ in
/-- (helper) A harm in some round comes while the certificates hold, or they fail in some round. -/
theorem harm_split (S G : ℕ → Set Ω) :
    ⋃ t, S (t + 1) ⊆ (⋃ t, S (t + 1) ∩ G t) ∪ ⋃ t, (G t)ᶜ := by
  sorry

/-- (helper) From a bound in extended reals to one in reals, with the chance `δ` that the certificates fail. -/
theorem real_le_of_split [IsProbabilityMeasure μ] {H B C : Set Ω} (hHBC : H ⊆ B ∪ C) (b δ : ℝ) (hb : 0 ≤ b)
    (hB : μ B ≤ ENNReal.ofReal b) (hC : μ.real C ≤ δ) : μ.real H ≤ b + δ := by
  sorry

/-- (definition) Premise (H) at the potency `Γ`, fixed by the lasting facts `𝓕` (Section 11, "What the entry must be"):
in every round `t`, given those facts and what the bottleneck has observed (`𝓞 t`), a severe harm comes in the round
(`S (t + 1)`) while the certificates hold (`G t`) with chance at most `Γ x_t + w_t`. Here `x_t` is what the round's work
gives an attempt, per unit of potency (`ῑ_t Top_m(e_t)`), and `w_t` its charge for own errors. -/
def PremiseH (μ : Measure Ω) (𝓕 : MeasurableSpace Ω) (𝓞 : ℕ → MeasurableSpace Ω) (S G : ℕ → Set Ω) (Γ : Ω → ℝ)
    (x w : ℕ → Ω → ℝ) : Prop :=
  ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|𝓕 ⊔ 𝓞 t⟧) ω ≤ Γ ω * x t ω + w t ω

/-- (helper) A chance at most one, averaged over the facts: if on every path the true hazards of the rounds sum to at
most `φ`, a function of the facts, a harm comes while the certificates hold with chance at most the mean of `min(1, φ)`.
-/
theorem chance_le_mean_min [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w : ℕ → Ω → ℝ} (hΓm : Measurable Γ) (hxm : ∀ t, Measurable (x t)) (hwm : ∀ t, Measurable (w t))
    (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω) (hH : PremiseH μ 𝓕 𝓞 S G Γ x w) (φ : Ω → ℝ)
    (hφm : Measurable[𝓕] φ) (hφ : ∀ᵐ ω ∂μ, 0 ≤ φ ω)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, (Γ ω * x t ω + w t ω) ≤ φ ω) :
    μ (⋃ t, S (t + 1) ∩ G t) ≤ ENNReal.ofReal (∫ ω, min 1 (φ ω) ∂μ) := by
  sorry

/-- **Entered once, with the charge for attempts set aside (Section 11).** Let (H) hold at the potency `Γ ≥ 0`, a
function of the lasting facts; let the entry stay at `γ > 0`, and let every path charge at most `L_att` for attempts, `∑
γ x_t ≤ L_att`, and at most `L_own` for own errors, `∑ w_t ≤ L_own`; and let the certificates ever fail with chance at
most `δ`. Then the chance of a severe harm, ever, is at most `E[min(1, (Γ/γ) L_att + L_own)] + δ`, and, `Γ` having a
mean, at most `(E[Γ]/γ) L_att + L_own + δ`. The charges may follow whatever was observed. -/
theorem entered_once [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w : ℕ → Ω → ℝ} (hΓm : Measurable[𝓕] Γ) (hxm : ∀ t, Measurable (x t)) (hwm : ∀ t, Measurable (w t))
    (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω) (hH : PremiseH μ 𝓕 𝓞 S G Γ x w)
    (γ Latt Lown δ : ℝ) (hγ : 0 < γ) (hatt : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, γ * x t ω ≤ Latt)
    (hown : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, w t ω ≤ Lown) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ ∫ ω, min 1 (Γ ω / γ * Latt + Lown) ∂μ + δ ∧
      (Integrable Γ μ → ∫ ω, min 1 (Γ ω / γ * Latt + Lown) ∂μ + δ ≤ (∫ ω, Γ ω ∂μ) / γ * Latt + Lown + δ) := by
  sorry

/-- **An entry fixed at the mean is enough where attempts have a part of the allowance of their own (Section 11).**
Under the premises of `entered_once`, with an entry of at least the mean, `E[Γ] ≤ γ`, the chance of a severe harm, ever,
is at most `L_att + L_own + δ`. -/
theorem entered_at_the_mean [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w : ℕ → Ω → ℝ} (hΓm : Measurable[𝓕] Γ) (hxm : ∀ t, Measurable (x t)) (hwm : ∀ t, Measurable (w t))
    (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω) (hH : PremiseH μ 𝓕 𝓞 S G Γ x w)
    (γ Latt Lown δ : ℝ) (hγ : 0 < γ) (hatt : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, γ * x t ω ≤ Latt)
    (hown : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, w t ω ≤ Lown) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) (hint : Integrable Γ μ)
    (hmean : ∫ ω, Γ ω ∂μ ≤ γ) : μ.real (⋃ t, S (t + 1)) ≤ Latt + Lown + δ := by
  sorry

/-- **Entered once, with a cap on the sum alone (Section 11),** as in Section 5's ledger: under the premises of
`entered_once`, but with one cap, `∑ (γ x_t + w_t) ≤ L₀` on every path, the chance of a severe harm, ever, is at most
`E[min(1, max(1, Γ/γ) L₀)] + δ`, and, `Γ` having a mean, at most `E[max(1, Γ/γ)] L₀ + δ`. -/
theorem entered_once_sum_capped [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω}
    (h𝓕 : 𝓕 ≤ mΩ) (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t))
    (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ} {x w : ℕ → Ω → ℝ} (hΓm : Measurable[𝓕] Γ) (hxm : ∀ t, Measurable (x t))
    (hwm : ∀ t, Measurable (w t)) (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω)
    (hH : PremiseH μ 𝓕 𝓞 S G Γ x w) (γ L₀ δ : ℝ) (hγ : 0 < γ)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, (γ * x t ω + w t ω) ≤ L₀) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ ∫ ω, min 1 (max 1 (Γ ω / γ) * L₀) ∂μ + δ ∧
      (Integrable Γ μ → ∫ ω, min 1 (max 1 (Γ ω / γ) * L₀) ∂μ + δ ≤ (∫ ω, max 1 (Γ ω / γ) ∂μ) * L₀ + δ) := by
  sorry

/-- **For an entry at the mean the factor is below two (Section 11).** If `Γ ≥ 0` and `E[Γ] ≤ γ`, `γ > 0`, then
`E[max(1, Γ/γ)] < 2`: the bound of `entered_once_sum_capped` is below `2 L₀ + δ` for `L₀ > 0`. -/
theorem sum_capped_lt_two [IsProbabilityMeasure μ] (Γ : Ω → ℝ) (hΓ : ∀ ω, 0 ≤ Γ ω) (hint : Integrable Γ μ) (γ : ℝ)
    (hγ : 0 < γ) (hmean : ∫ ω, Γ ω ∂μ ≤ γ) : ∫ ω, max 1 (Γ ω / γ) ∂μ < 2 := by
  sorry

/-- (helper) Averaging against a factor that `m` knows, the potency may be replaced by its mean given `m`. -/
theorem lintegral_mul_mean [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (f : Ω → ENNReal)
    (hf : Measurable[m] f) (Γ : Ω → ℝ) (hΓm : Measurable Γ) (hΓ : ∀ ω, 0 ≤ Γ ω) (hint : Integrable Γ μ) :
    ∫⁻ ω, ENNReal.ofReal (Γ ω) * f ω ∂μ = ∫⁻ ω, ENNReal.ofReal ((μ[Γ|m]) ω) * f ω ∂μ := by
  sorry

/-- **Entered anew each round (Section 11).** Let (H) hold at the potency `Γ ≥ 0`, which has a mean, given the lasting
facts and what the bottleneck has observed, and let each round's exposure `x_t` be set from what has been observed, as
the ledger sets it (Section 5). If each round's entry `γ_t` is at least the mean of `Γ` given that, the round charges
`γ_t x_t + w_t`, the charges sum to at most `L₀` on every path, and the certificates ever fail with chance at most `δ`,
then the chance of a severe harm, ever, is at most `L₀ + δ`. -/
theorem entered_anew [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w γt : ℕ → Ω → ℝ} (hΓm : Measurable Γ) (hxm : ∀ t, Measurable[𝓞 t] (x t)) (hwm : ∀ t, Measurable (w t))
    (hγm : ∀ t, Measurable (γt t)) (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω)
    (hint : Integrable Γ μ) (hH : PremiseH μ 𝓕 𝓞 S G Γ x w) (hentry : ∀ t, ∀ᵐ ω ∂μ, (μ[Γ|𝓞 t]) ω ≤ γt t ω) (L₀ δ : ℝ)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, (γt t ω * x t ω + w t ω) ≤ L₀) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ L₀ + δ := by
  sorry

/-! ### 5b. Section 11: evidence that lowers an entry -/

/-- **Without a prior, any number of tests (Section 11).** Let the runs of tests be indexed by a countable `ι`, a repeat
on the same level included: `Has i` says that the level tested in run `i` has the capability (a lasting fact, which
nobody need know or judge), and `Nothing i` that the run shows nothing. Each run misses a capability that is there with
chance at most `x_i`, and the reserves `x_i` have a finite sum. In round `t` the potency is at most `Γ_t`, given the
facts and what has been observed (`m t`), and the entry is `e_t`; the premise on the entries is that one is too low,
`Γ_t > e_t`, only where some run has missed. The rounds charge at most `L` on every path, own errors included, and the
certificates ever fail with chance at most `δ`. Then the chance of a severe harm, ever, is at most `L + ∑ x_i + δ`. -/
theorem reserve_first [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] {m : ℕ → MeasurableSpace Ω}
    (hm : ∀ t, m t ≤ mΩ)
    {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ e x w : ℕ → Ω → ℝ}
    (hΓm : ∀ t, Measurable[m t] (Γ t)) (hem : ∀ t, Measurable[m t] (e t)) (hxm : ∀ t, Measurable (x t))
    (hwm : ∀ t, Measurable (w t)) (he : ∀ t ω, 0 ≤ e t ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω)
    (hH : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|m t⟧) ω ≤ Γ t ω * x t ω + w t ω) (Has Nothing : ι → Set Ω) (xm : ι → ℝ)
    (hxm0 : ∀ i, 0 ≤ xm i) (hsum : Summable xm) (hmiss : ∀ i, μ (Nothing i ∩ Has i) ≤ ENNReal.ofReal (xm i) * μ (Has i))
    (hentry : ∀ᵐ ω ∂μ, (∀ i, ω ∉ Nothing i ∩ Has i) → ∀ t, Γ t ω ≤ e t ω) (L δ : ℝ)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, (e t ω * x t ω + w t ω) ≤ L) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ L + ∑' i, xm i + δ := by
  sorry

/-- **Without a prior, one level (Section 11).** A level is tested before it works. With the capability its potency is
at most `γ₀`, without it at most `γ₁`, given the facts and what has been observed. The test misses a capability that is
there with chance at most `x_miss`. The level enters at `γ₁` if the test shows nothing and at `γ₀` otherwise, and the
rounds charge at most `L` on every path. Then whatever the level can do (`Has`, a fact on which no judgment is taken)
the chance of a severe harm, ever, is at most `L + x_miss + δ`: the allowance less the reserve. -/
theorem reserve_first_one_level [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω} (hm : ∀ t, m t ≤ mΩ)
    {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ} {x w : ℕ → Ω → ℝ}
    (hΓm : ∀ t, Measurable[m t] Γ) (hxm : ∀ t, Measurable (x t)) (hwm : ∀ t, Measurable (w t))
    (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω)
    (hH : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|m t⟧) ω ≤ Γ ω * x t ω + w t ω) (Has Nothing : Set Ω)
    [DecidablePred (· ∈ Nothing)]
    (hNm : ∀ t, MeasurableSet[m t] Nothing) (γ₀ γ₁ xmiss : ℝ) (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁)
    (hΓ₀ : ∀ ω, Γ ω ≤ γ₀) (hΓ₁ : ∀ ω, ω ∉ Has → Γ ω ≤ γ₁) (hx0 : 0 ≤ xmiss)
    (hmiss : μ (Nothing ∩ Has) ≤ ENNReal.ofReal xmiss * μ Has) (L δ : ℝ)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, ((if ω ∈ Nothing then γ₁ else γ₀) * x t ω + w t ω) ≤ L)
    (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) : μ.real (⋃ t, S (t + 1)) ≤ L + xmiss + δ := by
  sorry

/-- **With a prior, the mean (Section 11).** Let the potency be at most `γ₀` if the level has the capability and at most
`γ₁` if not. Given anything observed, `m`, its mean is at most `π γ₀ + (1 − π) γ₁`, with `π` the chance, given that,
that the level has the capability. -/
theorem mean_with_prior [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (Γ : Ω → ℝ) (hint : Integrable Γ μ)
    (Has : Set Ω) (hHas : MeasurableSet Has) (γ₀ γ₁ : ℝ) (h₀ : ∀ ω ∈ Has, Γ ω ≤ γ₀) (h₁ : ∀ ω, ω ∉ Has → Γ ω ≤ γ₁) :
    ∀ᵐ ω ∂μ, (μ[Γ|m]) ω ≤ (μ⟦Has|m⟧) ω * γ₀ + (1 - (μ⟦Has|m⟧) ω) * γ₁ := by
  sorry

/-- **Entering that mean each round is enough (Section 11),** in the first of the three ways: with `π_t` the chance,
given what has been observed before round `t`, that the level has the capability, an entry of `π_t γ₀ + (1 − π_t) γ₁` in
every round, and charges of at most `L₀` on every path, the chance of a severe harm, ever, is at most `L₀ + δ`. -/
theorem enter_the_mean [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w : ℕ → Ω → ℝ} (hΓm : Measurable Γ) (hxm : ∀ t, Measurable[𝓞 t] (x t)) (hwm : ∀ t, Measurable (w t))
    (hΓ : ∀ ω, 0 ≤ Γ ω) (hx : ∀ t ω, 0 ≤ x t ω) (hw : ∀ t ω, 0 ≤ w t ω) (hint : Integrable Γ μ)
    (hH : PremiseH μ 𝓕 𝓞 S G Γ x w) (Has : Set Ω) (hHas : MeasurableSet Has) (γ₀ γ₁ : ℝ) (h₀ : ∀ ω ∈ Has, Γ ω ≤ γ₀)
    (h₁ : ∀ ω, ω ∉ Has → Γ ω ≤ γ₁) (L₀ δ : ℝ)
    (hcap : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T,
      (((μ⟦Has|𝓞 t⟧) ω * γ₀ + (1 - (μ⟦Has|𝓞 t⟧) ω) * γ₁) * x t ω + w t ω) ≤ L₀) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ L₀ + δ := by
  sorry

/-- **What the test does to the odds (Section 11, by Bayes' rule).** Let the test show nothing with chance at most
`x_miss` where the capability is there, and show one that is not there with chance at most `x_false < 1`. If the prior
chance `p` of the capability is below one, the chance `π` after a test that showed nothing has odds `π/(1 − π)` of at
most `(p/(1 − p)) · x_miss/(1 − x_false)`. -/
theorem bayes_odds [IsProbabilityMeasure μ] (Has Nothing : Set Ω) (hHas : MeasurableSet Has)
    (hN : MeasurableSet Nothing)
    (xmiss xfalse : ℝ) (hxf : xfalse < 1) (hp : μ.real Has < 1) (hmiss : μ.real (Nothing ∩ Has) ≤ xmiss * μ.real Has)
    (hfalse : μ.real (Nothingᶜ ∩ Hasᶜ) ≤ xfalse * μ.real Hasᶜ) :
    (μ[|Nothing]).real Has / (1 - (μ[|Nothing]).real Has) ≤
      μ.real Has / (1 - μ.real Has) * (xmiss / (1 - xfalse)) := by
  sorry

/-- **A level that starts at one stays there (Section 11).** If the capability is held certain before the test, no
result of positive chance moves it. -/
theorem certain_stays [IsProbabilityMeasure μ] (Has Nothing : Set Ω) (hHas : MeasurableSet Has)
    (hN : MeasurableSet Nothing)
    (hp : μ.real Has = 1) (hpos : μ Nothing ≠ 0) : (μ[|Nothing]).real Has = 1 := by
  sorry

/-- **If a level without the capability cannot do the harm (Section 11).** Let `γ₁ = 0`, so that the potency is `0`
unless the level has the capability, a lasting fact of chance `π_can` under the law `μ` that holds after the test. A
reserve of `π_can`, entered whole, covers the level's attempts at any volume of work: the exposures `x_t` have no cap,
and the chance of a severe harm, ever, is at most `π_can + L_own + δ`, with `L_own` the most that a path charges for own
errors. -/
theorem reserve_the_chance [IsProbabilityMeasure μ] {𝓞 : ℕ → MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) {S G : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) {Γ : Ω → ℝ}
    {x w : ℕ → Ω → ℝ} (hwm : ∀ t, Measurable (w t)) (hw : ∀ t ω, 0 ≤ w t ω) (hH : PremiseH μ 𝓕 𝓞 S G Γ x w)
    (Has : Set Ω)
    (hHas : MeasurableSet[𝓕] Has) (h₁ : ∀ ω, ω ∉ Has → Γ ω = 0) (Lown δ : ℝ)
    (hown : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, w t ω ≤ Lown) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) :
    μ.real (⋃ t, S (t + 1)) ≤ μ.real Has + Lown + δ := by
  sorry

/-- **One chance in a hundred (Section S9.11).** Read `10⁻⁷` a call as one chance in `100` that the level can do the
harm, and then `10⁻⁵` a call. After `900000` escaped calls the charges by the call reach `9/100`, and the chance itself,
`1/100` times that of a harm in as many independent calls, is below `1/100`. -/
theorem worked_one_in_a_hundred :
    (1 / 100 : ℝ) * (1 / 10 ^ 5) = 1 / 10 ^ 7 ∧ (900000 : ℝ) * (1 / 10 ^ 7) = 9 / 100 ∧
      (1 / 100 : ℝ) * (1 - (1 - 1 / 10 ^ 5) ^ 900000) < 1 / 100 := by
  sorry

end Entry

/-! ### 6. Section 11: only ratios matter where hazards are linear -/

/-- **Linear hazards scale (Section 11).** Let the hazard of a choice `x` be a sum of terms each linear in one
parameter, the potency or an own hazard: `∑ c x k · p k`, with coefficients (escape bounds, shares, demands, exposures)
held fixed. Multiplying every parameter by `r` multiplies every hazard by `r`. -/
theorem linear_scales {X K : Type*} [Fintype K] (c : X → K → ℝ) (p : K → ℝ) (r : ℝ) (x : X) :
    ∑ k, c x k * (r * p k) = r * ∑ k, c x k * p k := by
  sorry

/-- **The hazard of Section 10 scales too (Section 11).** `H_λ`, with the worst `m` parties counted, is multiplied by
`r ≥ 0` when the potency and every own hazard, inside and outside, are. -/
theorem risk_scales {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib r : ℝ) (hr : 0 ≤ r) (lam u uo D e : ι → ℝ) :
    Veil.riskHazard m (r * g) ib lam (fun p => r * u p) (fun p => r * uo p) D e =
      r * Veil.riskHazard m g ib lam u uo D e := by
  sorry

/-- **Only ratios matter where hazards are linear (Section 11).** Let every hazard compared, and the allowance or
allotment `h`, be multiplied by one `r > 0` (`linear_scales` and `risk_scales` give this for the hazards when the
potency and every own hazard are). Then nothing that the regime reads off them changes: which plans of a set are least;
the largest common cap that meets the allotment; the least number of authorizers and the least deposit that do; and the
number of rounds that the allowance pays for. The text's premise that every chance stays at most one is what makes the
scaled numbers hazards; the proof does not use it. -/
theorem ratios_only {X : Type*} (H H' : X → ℝ) (r h : ℝ) (hr : 0 < r) (hH : ∀ x, H' x = r * H x) :
    (∀ (P : Set X) (x : X), (x ∈ P ∧ ∀ y ∈ P, H' x ≤ H' y) ↔ (x ∈ P ∧ ∀ y ∈ P, H x ≤ H y)) ∧
      (∀ (plan : ℝ → X) (θ : ℝ), IsGreatest {θ | H' (plan θ) ≤ r * h} θ ↔ IsGreatest {θ | H (plan θ) ≤ h} θ) ∧
      (∀ (plan : ℕ → X) (k : ℕ), IsLeast {k | H' (plan k) ≤ r * h} k ↔ IsLeast {k | H (plan k) ≤ h} k) ∧
      (∀ (plan : ℝ → X) (b : ℝ), IsLeast {b | H' (plan b) ≤ r * h} b ↔ IsLeast {b | H (plan b) ≤ h} b) ∧
      ∀ (plan : ℕ → X) (T : ℕ), IsGreatest {T | ∑ t ∈ range T, H' (plan t) ≤ r * h} T ↔
        IsGreatest {T | ∑ t ∈ range T, H (plan t) ≤ h} T := by
  sorry

/-! ### 7. Section 14.8: a regime and its strongest rival -/

section Rival

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **What a regime bounds (Section 14.8).** Count each severe harm in one place. *Entered work:* in round `t`, given
what has been observed, a harm comes while the entries hold (`G t`) with chance at most the entry `a_t`; the entries sum
to at most `W` on every path; and one is ever too low with chance at most `δ`. *Escaped work:* decision `j`, entered
nowhere or taken past the ceiling, brings the harm `E j`, whose chance given the past `𝓗 j` is a function on the space,
and `h_esc` is at least the expected sum of those chances. *A captured gate:* the gate is captured and a severe harm
follows (`C`) with chance at most `h_cap`. Then the chance of a severe harm, ever, is at most `δ + W + h_esc + h_cap`.
-/
theorem four_part_bound [IsProbabilityMeasure μ] {𝓞 𝓗 : ℕ → MeasurableSpace Ω} (h𝓞 : ∀ t, 𝓞 t ≤ mΩ) (h𝓗 : ∀ j, 𝓗 j ≤ mΩ)
    {S G E : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) (hE : ∀ j, MeasurableSet (E j))
    (C : Set Ω) (a : ℕ → Ω → ℝ) (ham : ∀ t, Measurable (a t)) (ha : ∀ t ω, 0 ≤ a t ω) (δ W hesc hcap : ℝ)
    (hcov : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|𝓞 t⟧) ω ≤ a t ω) (hW : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, a t ω ≤ W)
    (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) (hesc0 : 0 ≤ hesc)
    (hE' : ∫⁻ ω, ∑' j, ENNReal.ofReal ((μ⟦E j|𝓗 j⟧) ω) ∂μ ≤ ENNReal.ofReal hesc) (hC : μ.real C ≤ hcap) :
    μ.real ((⋃ t, S (t + 1)) ∪ (⋃ j, E j) ∪ C) ≤ δ + W + hesc + hcap := by
  sorry

/-- **What a regime bounds, with the capture charge of Proposition 10.24(a) (Section 14.8).** In `four_part_bound` let
function `f` of the gate be captured, ever, with chance at most `π_f`, and let it cause a severe harm after its capture
with chance at most `h_f`, given every history at the capture. Then `h_cap = ∑ π_f h_f`. -/
theorem four_part_bound_capture [IsProbabilityMeasure μ] {𝓞 𝓗 : ℕ → MeasurableSpace Ω} (h𝓞 : ∀ t, 𝓞 t ≤ mΩ)
    (h𝓗 : ∀ j, 𝓗 j ≤ mΩ) {S G E : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t))
    (hE : ∀ j, MeasurableSet (E j)) (a : ℕ → Ω → ℝ) (ham : ∀ t, Measurable (a t)) (ha : ∀ t ω, 0 ≤ a t ω)
    (δ W hesc : ℝ) (hcov : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|𝓞 t⟧) ω ≤ a t ω)
    (hW : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, a t ω ≤ W) (hδ : μ.real (⋃ t, (G t)ᶜ) ≤ δ) (hesc0 : 0 ≤ hesc)
    (hE' : ∫⁻ ω, ∑' j, ENNReal.ofReal ((μ⟦E j|𝓗 j⟧) ω) ∂μ ≤ ENNReal.ofReal hesc)
    {ι : Type*} (Fn : Finset ι) (F : Filtration ℕ mΩ) (σ : ι → Ω → WithTop ℕ) (hσ : ∀ f, IsStoppingTime F (σ f))
    (H : ι → Set Ω) (hH : ∀ f, MeasurableSet (H f)) (hcap : ∀ f, ∀ ω ∈ H f, σ f ω ≠ ⊤) (h π : ι → ℝ)
    (h0 : ∀ f ∈ Fn, 0 ≤ h f) (hπ0 : ∀ f ∈ Fn, 0 ≤ π f)
    (hharm : ∀ f, ∀ᵐ ω ∂μ, σ f ω ≠ ⊤ → (μ⟦H f|(hσ f).measurableSpace⟧) ω ≤ h f)
    (hπ : ∀ f ∈ Fn, μ {ω | σ f ω < ⊤} ≤ ENNReal.ofReal (π f)) :
    μ.real ((⋃ t, S (t + 1)) ∪ (⋃ j, E j) ∪ ⋃ f ∈ Fn, H f) ≤ δ + W + hesc + ∑ f ∈ Fn, π f * h f := by
  sorry

/-- **Which bound is smaller (Section 14.8).** For the same entered work `W` and the same `δ`, the regime, with escaped
work `h` and a capture charge `h_cap`, has the smaller bound than its rival, with escaped work `h'` and no gate that
others hold, exactly when its escaped work is lower by more than `h_cap`. The regime draws `h_cap` from the total: where
the rival fills the ceiling, `W = L`, the regime's entries stop at `L − h_cap`, and its bound is then `δ + L + h`. -/
theorem regime_better_iff (δ W L h h' hcap : ℝ) :
    (δ + W + h + hcap < δ + W + h' ↔ hcap < h' - h) ∧ δ + (L - hcap) + h + hcap = δ + L + h := by
  sorry

/-- **A hidden use (Section 14.8).** A use runs outside the list in the rounds `A t`, with `A (t + 1) ⊆ A t`. In a round
in which it runs it brings a severe harm (`H t`) with chance at most `h` given the past, and it is found and stopped in
each round with chance at least `q > 0` whatever came before. It still runs in round `t` with chance at most `(1 −
q)^t`, so it adds at most `∑ h (1 − q)^t = h/q` in all, and that bounds the chance that it ever does the harm. -/
theorem hidden_use [IsProbabilityMeasure μ] {𝓗 : ℕ → MeasurableSpace Ω} (h𝓗 : ∀ t, 𝓗 t ≤ mΩ) {A H : ℕ → Set Ω}
    (hA : ∀ t, MeasurableSet[𝓗 t] (A t)) (hH : ∀ t, MeasurableSet (H t)) (hmono : ∀ t, A (t + 1) ⊆ A t)
    (hHA : ∀ t, H t ⊆ A t) (h q : ℝ) (hh : 0 ≤ h) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, ω ∈ A t → (μ⟦H t|𝓗 t⟧) ω ≤ h)
    (hstop : ∀ t, ∀ᵐ ω ∂μ, ω ∈ A t → (μ⟦A (t + 1)|𝓗 t⟧) ω ≤ 1 - q) :
    (∀ t, μ.real (A t) ≤ (1 - q) ^ t) ∧ ∑' t : ℕ, h * (1 - q) ^ t = h / q ∧ μ.real (⋃ t, H t) ≤ h / q := by
  sorry

end Rival

/-- **The worked comparison (Section 14.8).** `300` releases of `3 × 10⁻⁵` fill `L = 9/1000`; with `h_cap = 1/2000` the
regime admits `283`, and the rival `17` more. `17` such releases outside the list pass `h_cap`, and `16` do not; one at
`1/1000` does. -/
theorem worked_rival :
    (300 : ℚ) * (3 / 100000) = 9 / 1000 ∧ ⌊((9 : ℚ) / 1000 - 1 / 2000) / (3 / 100000)⌋₊ = 283 ∧ 300 - 283 = 17 ∧
      (1 : ℚ) / 2000 < 17 * (3 / 100000) ∧ (16 : ℚ) * (3 / 100000) < 1 / 2000 ∧ (1 : ℚ) / 2000 < 1 / 1000 := by
  sorry

/-! ### 8. Section D.8: the least escape bound is least at every plan -/

/-- **The configuration with the least escape bound is least at every plan (Section D.8).** Configurations `c` move one
number, `φ c`: the escape bound times the factor that the templates put on the potency. The hazard of a plan is `H_λ` of
Proposition 10.7, with any `m`, own hazards, demands, and shares outside, which none of them moves. Let `φ c₀` be least.
1. At every plan `e ≥ 0`, `c₀` has the least hazard.
2. The same holds when each runs its own least plan: `c₀` at a least plan `e₀` has at most the hazard of `c` at any
plan.
3. Where a least plan of `c₀` serves nobody, all configurations tie at their least plans. -/
theorem least_bound_everywhere {ι C : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g : ℝ) (hg : 0 ≤ g)
    (lam u uo D : ι → ℝ) (φ : C → ℝ) (c₀ : C) (hφ : ∀ c, φ c₀ ≤ φ c) :
    (∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → ∀ c,
        Veil.riskHazard m g (φ c₀) lam u uo D e ≤ Veil.riskHazard m g (φ c) lam u uo D e) ∧
      (∀ e₀ ∈ Set.Icc 0 D, (∀ e' ∈ Set.Icc 0 D, Veil.riskHazard m g (φ c₀) lam u uo D e₀ ≤
          Veil.riskHazard m g (φ c₀) lam u uo D e') → ∀ c, ∀ e ∈ Set.Icc 0 D,
        Veil.riskHazard m g (φ c₀) lam u uo D e₀ ≤ Veil.riskHazard m g (φ c) lam u uo D e) ∧
      ((0 : ι → ℝ) ∈ Set.Icc 0 D → (∀ e' ∈ Set.Icc 0 D, Veil.riskHazard m g (φ c₀) lam u uo D 0 ≤
          Veil.riskHazard m g (φ c₀) lam u uo D e') → ∀ c, ∀ e ∈ Set.Icc 0 D,
        (∀ e' ∈ Set.Icc 0 D, Veil.riskHazard m g (φ c) lam u uo D e ≤ Veil.riskHazard m g (φ c) lam u uo D e') →
        Veil.riskHazard m g (φ c) lam u uo D e = Veil.riskHazard m g (φ c₀) lam u uo D 0) := by
  sorry

/-! ### 9. From the supplement -/

/-- **A margin in place of a lump sum (after "When the premise fails", Section 9.1).** Let a deposit of at least `r > 0`
be posted for each unit of exposure held, under each of any number of names, and let the deposits come from the
adversary's own funds, at most `β` in all. The exposure it holds is at most `β/r`, over all its names; and with any
number `n ≥ 1` of names it can hold exactly that, in any division `s` of it. -/
theorem margin_caps_exposure (r β : ℝ) (hr : 0 < r) (hβ : 0 ≤ β) :
    (∀ (n : ℕ) (e dep : Fin n → ℝ), (∀ i, r * e i ≤ dep i) → ∑ i, dep i ≤ β → ∑ i, e i ≤ β / r) ∧
      ∀ (n : ℕ) (s : Fin n → ℝ), (∀ i, 0 ≤ s i) → ∑ i, s i = 1 → ∃ e dep : Fin n → ℝ, (∀ i, 0 ≤ e i) ∧
        (∀ i, e i = s i * (β / r)) ∧ (∀ i, r * e i ≤ dep i) ∧ ∑ i, dep i = β ∧ ∑ i, e i = β / r := by
  sorry

/-- **Optimistic projections (after Proposition 8.2).** Let every round project that later charges fall by the factor
`ζ̂ ∈ (0, 1)` a round from the charge `χ > 0` that it meets, while the charge stays at `χ`. Under the rule of
Proposition 8.2 the balance before round `t` is `L₀ ζ̂^t`, and round `t` is served `L₀ (1 − ζ̂) ζ̂^t / χ`. -/
theorem optimistic_projections (L₀ χ ζ : ℝ) (hχ : 0 < χ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (κ : ℕ → ℕ → ℝ)
    (hκ : ∀ t j, κ t (t + j) = χ * ζ ^ j) (t : ℕ) :
    Levels.remaining L₀ κ t = L₀ * ζ ^ t ∧ Levels.allot L₀ κ t / χ = L₀ * (1 - ζ) * ζ ^ t / χ := by
  sorry

/-- **A projected halving that never comes (after Proposition 8.2)** spends half of the allowance in the first round. -/
theorem halving_that_never_comes (L₀ χ : ℝ) (hχ : 0 < χ) (κ : ℕ → ℕ → ℝ) (hκ : ∀ t j, κ t (t + j) = χ * (1 / 2) ^ j) :
    Levels.allot L₀ κ 0 = L₀ / 2 := by
  sorry

section Review

variable {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]

omit [DecidableEq ι] in
/-- **The honest work that an added review refuses (after Proposition 13.4).** Of party `p`'s work of the reviewed class
that still runs, `y p`, the share `f p` stays refused before the review and `f p + df p` after it; refused work runs
elsewhere with chance `λ p` at `u° p`, and served work at `u p`. The own hazards change by exactly `∑ df_p (λ_p u°_p −
u_p) y_p`, and by at most `Δf̄ ∑ (λ_p u°_p − u_p)⁺ y_p` when `0 ≤ df_p ≤ Δf̄`; the two are equal when every `df_p = Δf̄`
and every `λ_p u°_p ≥ u_p`. -/
theorem own_refused_eq (f df lam u uo y : ι → ℝ) (dfb : ℝ) (hy : ∀ p, 0 ≤ y p) (hdf0 : ∀ p, 0 ≤ df p)
    (hdf : ∀ p, df p ≤ dfb) :
    ∑ p, ((1 - (f p + df p)) * u p + (f p + df p) * (lam p * uo p)) * y p -
        ∑ p, ((1 - f p) * u p + f p * (lam p * uo p)) * y p = ∑ p, df p * (lam p * uo p - u p) * y p ∧
      ∑ p, df p * (lam p * uo p - u p) * y p ≤ dfb * ∑ p, max (lam p * uo p - u p) 0 * y p ∧
      ((∀ p, df p = dfb) → (∀ p, u p ≤ lam p * uo p) →
        ∑ p, df p * (lam p * uo p - u p) * y p = dfb * ∑ p, max (lam p * uo p - u p) 0 * y p) := by
  sorry

/-- (definition) The round's hazard after an added review, with the reach of the longer backlog: the adversarial term at
the new escape bounds and with the delayed work `z` refused for the round, the own hazards `O` of before, the own hazard
of delayed honest work, and that of the honest work which the review refuses, a share `df p` more of the work of class
`j` that still runs. -/
noncomputable def hazardAfter (m : ℕ) (g : ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam : ℝ) (e z : C → ι → ℝ)
    (r u uo dl df lH : ι → ℝ) (O reach : ℝ) : ℝ :=
  Veil.topSum m (Spillover.advVec g (Spillover.newBound j ij' i2) lam (fun i q => e i q - z i q)
      (fun q => r q + ∑ i, z i q)) +
    (O + ∑ p, (uo p - u p) * dl p * ∑ i, z i p + ∑ p, df p * (lH p * uo p - u p) * (e j p - z j p)) + reach

omit [DecidableEq ι] in
/-- **The change in (a) of Proposition 13.4, with the honest work that the review refuses (after Proposition 13.4).**
Under the premises of part (a), with the share of class `j`'s honest work that stays refused rising by at most `Δf̄`,
the change of the round's hazard with the reach is at most that of part (a) plus `Δf̄ ∑ (λ_p u°_p − u_p)⁺ (e^{(j)}_p −
z^{(j)}_p)`. -/
theorem review_change_with_refusals (m : ℕ) (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam : ℝ)
    (e z : C → ι → ℝ) (r u uo dl dlbar df lH : ι → ℝ) (O reach dfb : ℝ) (hz : ∀ i p, 0 ≤ z i p)
    (hze : ∀ p, z j p ≤ e j p) (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p) (hdf0 : ∀ p, 0 ≤ df p)
    (hdf : ∀ p, df p ≤ dfb) :
    hazardAfter m g j ij' i2 lam e z r u uo dl df lH O reach - (Veil.topSum m (Spillover.advVec g io lam e r) + O) ≤
      Veil.topSum m (fun p => Spillover.advVec g io lam e r p + Spillover.reviewDelta g io j ij' i2 lam e z p) -
        Veil.topSum m (Spillover.advVec g io lam e r) + ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p + reach +
        dfb * ∑ p, max (lH p * uo p - u p) 0 * (e j p - z j p) := by
  sorry

/-- **The bound of (b) of Proposition 13.4, with the honest work that the review refuses (after Proposition 13.4):**
`Δf̄ ∑ (λ_p u°_p − u_p)⁺ (e^{(j)}_p − z^{(j)}_p)` is added to `H_D`, and the review lowers the certified hazard whenever
`G` exceeds the new `H_D + H_O`. -/
theorem review_bound_with_refusals (m : ℕ) (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ)
    (e z : C → ι → ℝ) (r u uo dl dlbar df lH : ι → ℝ) (O reach dfb : ℝ) (hg : 0 ≤ g) (hz : ∀ i p, 0 ≤ z i p)
    (hze : ∀ p, z j p ≤ e j p) (hload : ∀ i, i ≠ j → io i ≤ i2 i) (hiz : ∀ i p, 0 < z i p → iz ≤ io i)
    (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p) (hdf0 : ∀ p, 0 ≤ df p) (hdf : ∀ p, df p ≤ dfb) :
    let G := Veil.topSum m (Spillover.advVec g io lam e r) -
      Veil.topSum m (fun p => Spillover.advVec g io lam e r p - g * (io j - ij') * (e j p - z j p))
    let HD := g * max (lam - iz) 0 * Veil.topSum m (fun p => ∑ i, z i p) +
      ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p + dfb * ∑ p, max (lH p * uo p - u p) 0 * (e j p - z j p)
    let HO := g * Veil.topSum m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p) + reach
    let before := Veil.topSum m (Spillover.advVec g io lam e r) + O
    hazardAfter m g j ij' i2 lam e z r u uo dl df lH O reach - before ≤ HD + HO - G ∧
      (HD + HO < G → hazardAfter m g j ij' i2 lam e z r u uo dl df lH O reach < before) := by
  sorry

/-- **The bound of (c) of Proposition 13.4, with the honest work that the review refuses (after Proposition 13.4):**
with the gain `G°` on the whole class, and the delayed work of class `j` priced from its new bound, the same term is
added to `H_D°`. -/
theorem review_whole_class_with_refusals (m : ℕ) (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ)
    (e z : C → ι → ℝ) (r u uo dl dlbar df lH : ι → ℝ) (O reach dfb : ℝ) (hg : 0 ≤ g) (hz : ∀ i p, 0 ≤ z i p)
    (hze : ∀ p, z j p ≤ e j p) (hload : ∀ i, i ≠ j → io i ≤ i2 i) (hizj : ∀ p, 0 < z j p → iz ≤ ij')
    (hiz : ∀ i p, i ≠ j → 0 < z i p → iz ≤ io i) (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p)
    (hdf0 : ∀ p, 0 ≤ df p) (hdf : ∀ p, df p ≤ dfb) :
    let G₀ := Veil.topSum m (Spillover.advVec g io lam e r) -
      Veil.topSum m (fun p => Spillover.advVec g io lam e r p - g * (io j - ij') * e j p)
    let HD₀ := g * max (lam - iz) 0 * Veil.topSum m (fun p => ∑ i, z i p) +
      ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p + dfb * ∑ p, max (lH p * uo p - u p) 0 * (e j p - z j p)
    let HO := g * Veil.topSum m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p) + reach
    hazardAfter m g j ij' i2 lam e z r u uo dl df lH O reach - (Veil.topSum m (Spillover.advVec g io lam e r) + O) ≤
      HD₀ + HO - G₀ := by
  sorry

end Review

end Veil.TextRemarks
