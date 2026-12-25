/-
veil: how hard the advice is, part 6: the same for Turing machines (Proposition 10.32). PROOFS, 24 December 2026.
The statements are those of statements/AdviceNPTuring_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.HardProblems
import Veil.TuringLink
import Veil.AdviceNPTools
import Veil.AdviceNP
import Veil.AdviceNPSearch
import Veil.AdviceNPReadOnce

/-!
# Veil.AdviceNPTuring: Proposition 10.32 for Turing machines

The main theorems of `Veil.AdviceNPSearch`, `Veil.AdviceNP`, and `Veil.AdviceNPReadOnce`, with polynomial time in Mathlib's sense
(`Veil.TuringLink.ByMachine`). Each has the premise `MachinesAgree` of `Veil.TuringLink`, that programs and machines compute the same
maps in polynomial time, which is standard and not proved; and, but for part (e), a textbook theorem about Turing machines.
-/

open Veil.PolyTime Veil.HardProblems Veil.TuringLink Veil.AdviceNP Veil.AdviceNPSearch Veil.AdviceNPReadOnce

namespace Veil.AdviceNPTuring

/-- **Proposition 10.32(a) for Turing machines**: strong NP-completeness. -/
theorem zero_npComplete (link : MachinesAgree) (cover_hard : NPHard ByMachine (lang HasCover)) :
    NPComplete ByMachine (lang fun c => (OneTwo (plain c) ∧ Small c) ∧ WLeastZero c) := by
  rw [byMachine_eq link] at *; exact wzero_strong cover_hard

/-- **Proposition 10.32(a) for Turing machines**: no algorithm for the advice. -/
theorem no_advice_algorithm (link : MachinesAgree) (cover_hard : NPHard ByMachine (lang HasCover)) (hne : ¬ PEqNP ByMachine) :
    ¬ ∃ F, ByMachine F ∧ ∀ x, (read x : WCirc).2.2.1.val ≤ (read x : WCirc).2.2.2.val →
      IsAdvice (read x) (read (F x) : List Datum).toFinset := by
  rw [byMachine_eq link] at *; exact AdviceNPSearch.no_advice_algorithm cover_hard hne

/-- **Proposition 10.32(b) for Turing machines.** -/
theorem no_ratio_algorithm (link : MachinesAgree) (cover_hard : NPHard ByMachine (lang HasCover)) (hne : ¬ PEqNP ByMachine) {K : ℝ}
    (hK : 1 ≤ K) : ¬ ∃ F, ByMachine F ∧ ∀ x, (read x : WCirc).2.2.1.val ≤ (read x : WCirc).2.2.2.val →
      WithinFactor K (read x) (read (F x) : List Datum).toFinset := by
  rw [byMachine_eq link] at *; exact AdviceNPSearch.no_ratio_algorithm cover_hard hne hK

/-- **Proposition 10.32(c) for Turing machines.** -/
theorem dense_npComplete (link : MachinesAgree) (clique_hard : NPHard ByMachine (lang HasClique)) :
    NPComplete ByMachine (lang RemovesAll) := by
  rw [byMachine_eq link] at *; exact AdviceNP.dense_npComplete clique_hard

/-- **Proposition 10.32(d) for Turing machines**: strong NP-completeness, each term set by exactly two safeguards. -/
theorem leastCost_npComplete (link : MachinesAgree) (cover_hard : NPHard ByMachine (lang HasCover)) :
    NPComplete ByMachine (lang fun c => (OneByTwo (plain c) ∧ Small c) ∧ WLeastCost c) := by
  rw [byMachine_eq link] at *; exact wleastCost_strong cover_hard

/-- **Proposition 10.32(e) for Turing machines.** -/
theorem readOnce_byMachine (link : MachinesAgree) : ∃ f : RO × ℕ → List Val, FnC ByMachine f ∧ ∀ (R : RO) (B : ℕ),
    R.route.Once → Proper R → (f (R, B)).length = B + 1 ∧ ∀ b ≤ B, ∃ v, (f (R, B))[b]? = some v ∧
      IsLeast (R.route.eval R.term '' {σ | (∀ i, σ i ≤ R.levels i) ∧ R.route.cost R.price σ ≤ b}) (toRat v) := by
  rw [byMachine_eq link]; exact readOnce_inPolyTime

end Veil.AdviceNPTuring
