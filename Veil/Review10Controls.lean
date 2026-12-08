/-
veil: negative controls for `Veil.Review10` and Proposition 7.20(3). PROOFS, 5 December 2026.
The statements are those of statements/Review10Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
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
  intro h
  induction h with
  | nil => intro hne; exact absurd rfl hne
  | cons x h ih =>
    intro _
    by_cases h0 : h = []
    · subst h0
      exact ⟨x, fun c => by simp [forfeited, coinCaught]⟩
    · obtain ⟨y, hy⟩ := ih h0
      exact ⟨y, fun c => by simp [forfeited, coinCaught, h0, hy c]⟩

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
  have hv : harmWithin coinProcess
      (fun h x => decide (∃ c, forfeited (coinCaught c) h = false ∧ coinHarm c h x = true)) 1 [] = 1 := by
    simp [harmWithin, coinProcess, coinHarm, forfeited]
  refine ⟨coinProcess, coinHarm, coinCaught, ?_, ?_, hv, by rw [hv]; norm_num⟩
  · intro c h _
    by_cases h0 : h = []
    · subst h0
      fin_cases c <;> simp [raceHarmNext, raceCatchNext, coinProcess, coinHarm, coinCaught, Fin.sum_univ_two]
    · simp [raceHarmNext, raceCatchNext, coinHarm, coinCaught, h0]
  · intro h _
    by_cases h0 : h = []
    · subst h0; simp [forfeited]
    · obtain ⟨y, hy⟩ := coin_forfeited h h0
      simp only [hy, decide_eq_true_eq]
      fin_cases y <;> decide

end

end Veil.Review10Controls
