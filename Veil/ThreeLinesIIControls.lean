/-
veil: negative controls for `Veil.ThreeLinesII` (Propositions 10.8 and 10.12 to 10.16 on a general probability
space). PROOFS, 5 December 2026.
The definitions and statements are those of statements/ThreeLinesIIControls_Statements.lean, word for word. Helper
lemmas carry docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the
axiom audit and a replay.
Each control shows that a premise of a theorem of `Veil.ThreeLinesII` cannot be dropped, or that a nearby claim a reader
might expect is false, by a counterexample on two outcomes.
-/
import Veil.ThreeLinesII

open scoped BigOperators ENNReal
open MeasureTheory

namespace Veil.ThreeLinesIIControls

open Veil.ThreeLinesII

/-- (helper) The fair coin on `Bool`. -/
noncomputable def coin : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- (helper) Each side of the fair coin has chance one half. -/
theorem coin_true : coin {true} = 1 / 2 := by
  simp [coin, Measure.dirac_apply']

/-- (helper) Each side of the fair coin has chance one half. -/
theorem coin_false : coin {false} = 1 / 2 := by
  simp [coin, Measure.dirac_apply']

/-- **Control for `nested_attains`: without nesting the Fréchet bound need not be attained.** On the fair coin, lines
that fail on `{true}`, on `{false}` and always fail all together with chance `0`, below the least of their chances,
`1/2`. -/
theorem frechet_not_attained_without_nesting :
    coin ({true} ∩ {false} ∩ Set.univ) < min (coin {true}) (min (coin {false}) (coin Set.univ)) := by
  have h : ({true} ∩ {false} ∩ Set.univ : Set Bool) = ∅ := by ext x; cases x <;> simp
  have hu : coin Set.univ = 1 := by simp [coin, ENNReal.inv_two_add_inv_two]
  rw [h, coin_true, coin_false, hu, measure_empty]
  norm_num

/-- **Control for `lines_multiply`: bounds on each line alone do not multiply.** On the fair coin, three lines that fail
together on `{true}` each fail with chance `1/2`, and all three fail together with chance `1/2`, above
`(1/2)^3`: the conditional bounds of `lines_multiply` (each line given the others' failure) are needed. -/
theorem multiply_needs_conditional_bounds :
    coin.real {true} ≤ 1 / 2 ∧ (1 / 2 : ℝ) * (1 / 2) * (1 / 2) < coin.real ({true} ∩ {true} ∩ {true}) := by
  have h : coin.real {true} = 1 / 2 := by
    rw [measureReal_def, coin_true, ENNReal.toReal_div]
    norm_num
  simp only [Set.inter_self, h]
  norm_num

/-- **Control for `certain_iff_not_summable`: the hazards must stay below one.** On the point mass at `true`, a harm
in round `0` for certain (hazard `1`) and none after (hazard `0`) has exact hazards whose sum is finite, and yet a harm
is certain. -/
theorem exact_hazard_needs_lt_one :
    let G : ℕ → Set Bool := fun t => if t = 0 then Set.univ else ∅
    let q : ℕ → ℝ := fun t => if t = 0 then 1 else 0
    (∀ t, (Measure.dirac true).real (G t ∩ Free G t) = q t * (Measure.dirac true).real (Free G t)) ∧
      Summable q ∧ Measure.dirac true {ω | ∀ t, ω ∉ G t} = 0 := by
  intro G q
  have hF0 : Free G 0 = Set.univ := by ext ω; simp [Free, FreeFrom]
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      rw [hF0]
      simp [G, q]
    · have hG : G t = ∅ := by simp [G, h.ne']
      have hq : q t = 0 := by simp [q, h.ne']
      rw [hG, hq, Set.empty_inter]
      simp
  · exact summable_of_ne_finset_zero (s := {0}) fun t ht => by simp at ht; simp [q, ht]
  · have : {ω : Bool | ∀ t, ω ∉ G t} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
      exact ⟨0, by simp [G]⟩
    rw [this, measure_empty]

end Veil.ThreeLinesIIControls
