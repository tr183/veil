/-
veil: what a gate that remembers can enforce (V0(c)). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/History.lean` repeats every definition and statement word for word.
The model is `Veil.Gate`'s: a route is the list of visits an attempt makes before its effect, each visit carries the
observation the gate sees there and whether a refusal there can still stop the effect, and a public gate is a function of
the observation. `gate_iff` holds for any type of observations. Here the observations are compared: a gate that sees
more (a finer observation) can separate whatever a coarser one separates, a gate that sees the route's history so far
(the attempt's own visits) sees more than one that sees only the current visit, and the gain can be strict.
-/
import Mathlib
import Veil.Gate

namespace Veil

variable {O O' : Type}

/-- A route seen through `f`: each visit's observation `o` becomes `f o`, and which visits are veto-capable is
unchanged. -/
def relabel (f : O' → O) (r : List (Visit O')) : List (Visit O) :=
  r.map fun v => ⟨f v.obs, v.veto⟩

/-- **V0(c), a coarse gate run on fine observations.** The gate `g ∘ f` on the fine observations passes a route
exactly when `g` passes the route seen through `f`. -/
theorem passes_relabel (f : O' → O) (g : O → Bool) (r : List (Visit O')) :
    passes (g ∘ f) r = passes g (relabel f r) := by
  sorry

/-- **V0(c), finer observations separate whatever coarser ones separate.** If some public gate on the observations reported by `f`
passes every route of `good` and stops every route of `bad`, seen through `f`, then some public gate on the finer
observations passes every route of `good` and stops every route of `bad`. -/
theorem refine_separates (f : O' → O) (good bad : Finset (List (Visit O')))
    (h : ∃ g : O → Bool, (∀ r ∈ good, passes g (relabel f r) = true) ∧
      (∀ r ∈ bad, passes g (relabel f r) = false)) :
    ∃ g' : O' → Bool, (∀ r ∈ good, passes g' r = true) ∧ (∀ r ∈ bad, passes g' r = false) := by
  sorry

/-- The history seen so far, given the observations `acc` already seen (newest first): at each visit the gate sees
the observations of every visit of the route up to and including this one, newest first, followed by `acc`; the veto
flags are unchanged. -/
def historyFrom (acc : List O) : List (Visit O) → List (Visit (List O))
  | [] => []
  | v :: vs => ⟨v.obs :: acc, v.veto⟩ :: historyFrom (v.obs :: acc) vs

/-- A route with each visit's observation replaced by the history of the route up to and including that visit,
newest first; the veto flags are unchanged. -/
def withHistory (r : List (Visit O)) : List (Visit (List O)) :=
  historyFrom [] r

/-- **V0(c), the history refines the current observation.** For every public gate `g` on single observations there is
a public gate on histories that, run on each route with its histories, passes exactly the routes `g` passes. -/
theorem history_refines (g : O → Bool) :
    ∃ g' : List O → Bool, ∀ r : List (Visit O), passes g' (withHistory r) = passes g r := by
  sorry

/-- **V0(c), a gate that remembers does no worse.** If some public gate on single observations passes every route of
`good` and stops every route of `bad`, then some public gate on histories does the same for the routes with their
histories. -/
theorem history_no_worse (good bad : Finset (List (Visit O)))
    (h : ∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ (∀ r ∈ bad, passes g r = false)) :
    ∃ g' : List O → Bool, (∀ r ∈ good, passes g' (withHistory r) = true) ∧
      (∀ r ∈ bad, passes g' (withHistory r) = false) := by
  sorry

/-- **V0(c), and can do strictly better.** Take two observations, `true` (written `a`) and `false` (written `c`), a
required route through a veto-capable visit showing `a` and then one showing `c`, and a prohibited route through a
single veto-capable visit showing `c`. No public gate on single observations passes the first and stops the second;
a public gate on histories, run on the routes with their histories, does. -/
theorem history_strict :
    (¬ ∃ g : Bool → Bool, (∀ r ∈ ({[⟨true, true⟩, ⟨false, true⟩]} : Finset (List (Visit Bool))), passes g r = true) ∧
        (∀ r ∈ ({[⟨false, true⟩]} : Finset (List (Visit Bool))), passes g r = false)) ∧
      ∃ g' : List Bool → Bool,
        (∀ r ∈ ({[⟨true, true⟩, ⟨false, true⟩]} : Finset (List (Visit Bool))), passes g' (withHistory r) = true) ∧
        (∀ r ∈ ({[⟨false, true⟩]} : Finset (List (Visit Bool))), passes g' (withHistory r) = false) := by
  sorry

end Veil
