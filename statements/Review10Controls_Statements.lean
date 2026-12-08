/-
veil: negative controls for `Veil.Review10` and Proposition 7.20(3). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Review10Controls.lean` repeats every statement word for word. This
file was made from the proof file by replacing each proof with `sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed, or its
conclusion changed to a form a reader might expect.
-/
import Veil.Review10
import Veil.GuaranteeStopped

open scoped BigOperators

namespace Veil.Review10Controls

open Veil Veil.GuaranteeStopped

noncomputable section

/-- The process of the control: at every history, each of the two outcomes with chance `1/2`. -/
def coinProcess : Process (Fin 2) :=
  ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, fun _ => by simp⟩

/-- The identity backed by deposit `c` harms in the first round when the coin shows `c`. -/
def coinHarm (c : Fin 2) (h : List (Fin 2)) (x : Fin 2) : Bool := decide (h = [] ∧ x = c)

/-- The identity backed by deposit `c` is caught in the first round when the coin shows the other outcome. -/
def coinCaught (c : Fin 2) (h : List (Fin 2)) (x : Fin 2) : Bool := decide (h = [] ∧ x ≠ c)

/-- (helper) After the first round, exactly the deposit whose identity the coin did not pick is forfeited. -/
theorem coin_forfeited : ∀ h : List (Fin 2), h ≠ [] → ∃ y : Fin 2, ∀ c,
    forfeited (coinCaught c) h = decide (y ≠ c) := by
  sorry

/-- **A bound on the deposits forfeited does not give Proposition 7.20(3) (control).** Two deposits whose identities
act in one round, a fair coin deciding which one harms and which is caught: each meets the premise of the race with
`η = κ = 1/2` at every history while its deposit is not forfeited, at most one deposit is forfeited at any reachable
history, and yet a harm comes with chance `1`, above one forfeit times `η/(η + κ) = 1/2`. Part 3 counts the deposit
chains (two here), not the forfeits. -/
theorem forfeits_do_not_bound_chains :
    ∃ (P : Process (Fin 2)) (harm caught : Fin 2 → List (Fin 2) → Fin 2 → Bool),
      (∀ c h, forfeited (caught c) h = false →
        (1 / 2 : ℝ) * raceHarmNext P.law (harm c) h ≤ (1 / 2) * raceCatchNext P.law (harm c) (caught c) h) ∧
      (∀ h, Reach P h → (Finset.univ.filter fun c => forfeited (caught c) h = true).card ≤ 1) ∧
      harmWithin P (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true)) 1 [] = 1 ∧
      (1 : ℝ) * ((1 / 2) / (1 / 2 + 1 / 2)) <
        harmWithin P (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true)) 1 [] := by
  sorry

end

end Veil.Review10Controls
