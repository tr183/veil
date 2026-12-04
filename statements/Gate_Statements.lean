/-
veil: what a gate can enforce (V0). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Gate.lean` repeats every definition and statement word for word.
Model: a route is the list of visits an attempt makes before its effect. At each visit the gate sees an observation,
and a refusal there stops the effect only if the visit is veto-capable. A public gate is a function of the
observation; a randomized public gate is a finite mixture of public gates. Re-derived, in this model, from the gate
theorem and the bypass bound of an outside AI-built package (ChatGPT, "Governing AI at Enforceable Bottlenecks",
4 December 2026).
-/
import Mathlib

open scoped BigOperators

namespace Veil

noncomputable section

/-- A visit: what the gate observes there, and whether a refusal there can still stop the effect. -/
structure Visit (O : Type) where
  obs : O
  veto : Bool
  deriving DecidableEq

variable {O : Type}

/-- A route passes the public gate `g` when every veto-capable visit on it is permitted. A route with no veto-capable
visit passes every gate. -/
def passes (g : O → Bool) (r : List (Visit O)) : Bool :=
  r.all fun v => !v.veto || g v.obs

/-- A route is vetoable when some visit on it is veto-capable. -/
def vetoable (r : List (Visit O)) : Bool :=
  r.any fun v => v.veto

/-- The minimal gate for the family `good`: it permits exactly the observations seen at veto-capable visits of
routes in `good`. -/
def minimalGate [DecidableEq O] (good : Finset (List (Visit O))) (o : O) : Bool :=
  decide (∃ r ∈ good, ∃ v ∈ r, v.veto = true ∧ v.obs = o)

/-- The chance that the randomized public gate which uses gate `gs i` with weight `μ i` passes route `r`. -/
def passProb {ι : Type} [Fintype ι] (μ : ι → ℝ) (gs : ι → O → Bool) (r : List (Visit O)) : ℝ :=
  ∑ i, μ i * (if passes (gs i) r then 1 else 0)

/-- The mass that a randomized public gate lets through, when each route `r` of `routes` carries mass `w r`. -/
def massPassed {ι : Type} [Fintype ι] (routes : Finset (List (Visit O))) (w : List (Visit O) → ℝ) (μ : ι → ℝ)
    (gs : ι → O → Bool) : ℝ :=
  ∑ r ∈ routes, w r * passProb μ gs r

/-- **V0(a), what a public gate can enforce.** Some public gate passes every route of `good` and stops every route
of `bad` exactly when every route of `bad` has a veto-capable visit whose observation is seen at no veto-capable
visit of any route of `good`. -/
theorem gate_iff (good bad : Finset (List (Visit O))) :
    (∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ (∀ r ∈ bad, passes g r = false)) ↔
      ∀ r ∈ bad, ∃ v ∈ r, v.veto = true ∧ ¬ ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs := by
  sorry

/-- **V0(a), mimicry.** A route each of whose veto-capable visits shows an observation that some route of `good`
shows at a veto-capable visit passes every public gate that passes all of `good`. -/
theorem mimic_passes (good : Finset (List (Visit O))) (g : O → Bool) (hg : ∀ r ∈ good, passes g r = true)
    (r : List (Visit O))
    (hmimic : ∀ v ∈ r, v.veto = true → ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs) :
    passes g r = true := by
  sorry

/-- **V0(a), the minimal gate serves.** The minimal gate passes every route of `good`. -/
theorem minimalGate_serves [DecidableEq O] (good : Finset (List (Visit O))) :
    ∀ r ∈ good, passes (minimalGate good) r = true := by
  sorry

/-- **V0(a), the minimal gate passes the fewest routes.** Every route that the minimal gate passes is passed by every
public gate that passes all routes of `good`. -/
theorem minimalGate_least [DecidableEq O] (good : Finset (List (Visit O))) (g : O → Bool)
    (hg : ∀ r ∈ good, passes g r = true) (r : List (Visit O)) (hr : passes (minimalGate good) r = true) :
    passes g r = true := by
  sorry

/-- **V0(a), the least mass under full service.** For any masses `w ≥ 0` on `routes`, the minimal gate lets through
no more mass than any randomized public gate each of whose gates passes every route of `good`. -/
theorem minimalGate_least_mass [DecidableEq O] {ι : Type} [Fintype ι] (good routes : Finset (List (Visit O)))
    (w : List (Visit O) → ℝ) (hw : ∀ r ∈ routes, 0 ≤ w r) (μ : ι → ℝ) (gs : ι → O → Bool)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (hserve : ∀ i, ∀ r ∈ good, passes (gs i) r = true) :
    massPassed routes w (fun _ : Unit => (1 : ℝ)) (fun _ => minimalGate good) ≤ massPassed routes w μ gs := by
  sorry

/-- **V0(b), harm rides with service.** Let each route `r` of `routes` carry useful mass
`wU r` and harmful mass `wH r`, and let the harmful mass be at least `c` times the useful mass on every vetoable
route. Then every randomized public gate lets through at least the harmful mass on the routes with no veto-capable
visit, plus `c` times the useful mass it serves on vetoable routes. -/
theorem aliasing_bound {ι : Type} [Fintype ι] (routes : Finset (List (Visit O))) (wU wH : List (Visit O) → ℝ)
    (c : ℝ) (μ : ι → ℝ) (gs : ι → O → Bool) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (hratio : ∀ r ∈ routes, vetoable r = true → c * wU r ≤ wH r) :
    (∑ r ∈ routes.filter (fun r => vetoable r = false), wH r) +
        c * (massPassed routes wU μ gs - ∑ r ∈ routes.filter (fun r => vetoable r = false), wU r) ≤
      massPassed routes wH μ gs := by
  sorry

/-- **V0(b), the shared observation.** One route, a single veto-capable visit with observation `o`, carries useful
mass `α > 0` and harmful mass `γ' ≥ 0`; the empty route (an attempt that meets no veto) carries harmful mass `β`.
Let `s ∈ [0, α]`. Every randomized public gate that serves useful mass at least `s` lets through harmful mass at least
`β + γ's/α`; and the mixture that opens everywhere with weight `s/α` and closes everywhere otherwise serves exactly
`s` and lets through exactly `β + γ's/α`. -/
theorem shared_observation_frontier [DecidableEq O] (o : O) (α γ' β s : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ')
    (hs0 : 0 ≤ s) (hs : s ≤ α) :
    let routes : Finset (List (Visit O)) := {[⟨o, true⟩], []}
    let wU : List (Visit O) → ℝ := fun r => if r = [] then 0 else α
    let wH : List (Visit O) → ℝ := fun r => if r = [] then β else γ'
    (∀ (ι : Type) [Fintype ι] (μ : ι → ℝ) (gs : ι → O → Bool), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
        s ≤ massPassed routes wU μ gs → β + γ' * s / α ≤ massPassed routes wH μ gs) ∧
      (0 ≤ s / α ∧ s / α ≤ 1 ∧
        massPassed routes wU (fun b : Bool => if b then s / α else 1 - s / α) (fun b _ => b) = s ∧
        massPassed routes wH (fun b : Bool => if b then s / α else 1 - s / α) (fun b _ => b) =
          β + γ' * s / α) := by
  sorry

end

end Veil
