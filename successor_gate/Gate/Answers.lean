import Mathlib

/-! Theorem 14: answers without opening.  One probability space `Ω` holds everything that chance decides: the state of the world, the
questions and their right answers, and the system with all its tricks.  Batch `t` has the questions `i < k t`.
`right t i ω`: the right answer.  `said t i ω`: what the system answers; it may depend on everything, also on what it knows about
the world and on earlier answers.  `pass t i`: the event that the checker lets this answer through.
Batches leave at fixed times, so the released text carries nothing but its batches. -/
namespace Gate.Answers
open MeasureTheory
open scoped ENNReal

variable {Ω A : Type*} {k : ℕ → ℕ}

/-- What the outside sees: for each batch the released answers, or nothing. -/
abbrev Text (k : ℕ → ℕ) (A : Type*) := (t : ℕ) → Option (Fin (k t) → A)

/-- Batch `t` is complete: the checker passes every answer in it. -/
def Complete (pass : (t : ℕ) → Fin (k t) → Set Ω) (t : ℕ) (ω : Ω) : Prop := ∀ i, ω ∈ pass t i

/-- Batch `t` leaves only if it and all batches before it are complete: the first incomplete batch ends the use for good. -/
def Leaves (pass : (t : ℕ) → Fin (k t) → Set Ω) (t : ℕ) (ω : Ω) : Prop := ∀ s ≤ t, Complete pass s ω

open Classical in
/-- The released text of the system. -/
noncomputable def released (said : (t : ℕ) → Fin (k t) → Ω → A) (pass : (t : ℕ) → Fin (k t) → Set Ω) (ω : Ω) : Text k A :=
  fun t => if Leaves pass t ω then some fun i => said t i ω else none

/-- The text of a trusted source that gives all the right answers. -/
def trusted (right : (t : ℕ) → Fin (k t) → Ω → A) (ω : Ω) : Text k A := fun t => some fun i => right t i ω

open Classical in
/-- A text cut off after the first `n` batches; `n = ⊤` cuts nothing. -/
noncomputable def cut (n : ℕ∞) (x : Text k A) : Text k A := fun t => if (t : ℕ∞) < n then x t else none

/-- The checker errs: a wrong answer is in a batch that leaves.  (Refusing right answers is not even counted.) -/
def Err (right said : (t : ℕ) → Fin (k t) → Ω → A) (pass : (t : ℕ) → Fin (k t) → Set Ω) : Set Ω :=
  {ω | ∃ t, Leaves pass t ω ∧ ∃ i, said t i ω ≠ right t i ω}

/-- **It can only choose when to stop.**  Unless the checker errs, what is released is the trusted text, cut off at some point. -/
theorem only_stops (right said : (t : ℕ) → Fin (k t) → Ω → A) (pass : (t : ℕ) → Fin (k t) → Set Ω) {ω : Ω}
    (h : ω ∉ Err right said pass) : ∃ n : ℕ∞, released said pass ω = cut n (trusted right ω) := by
  classical
  have ok : ∀ t, Leaves pass t ω → (fun i => said t i ω) = fun i => right t i ω := by
    intro t ht; funext i; by_contra hne; exact h ⟨t, ht, i, hne⟩
  by_cases hall : ∀ t, Complete pass t ω
  · refine ⟨⊤, funext fun t => ?_⟩
    have ht : Leaves pass t ω := fun s _ => hall s
    simp [released, cut, trusted, ht, ok t ht]
  · have ex : ∃ t, ¬ Complete pass t ω := not_forall.1 hall
    refine ⟨(Nat.find ex : ℕ), funext fun t => ?_⟩
    by_cases hlt : t < Nat.find ex
    · have ht : Leaves pass t ω := fun s hs => not_not.1 (Nat.find_min ex (lt_of_le_of_lt hs hlt))
      have : (t : ℕ∞) < (Nat.find ex : ℕ) := by exact_mod_cast hlt
      simp only [released, cut, trusted, if_pos ht, if_pos this, ok t ht]
    · have ht : ¬ Leaves pass t ω := fun hl => Nat.find_spec ex (hl _ (not_lt.1 hlt))
      have : ¬ (t : ℕ∞) < (Nat.find ex : ℕ) := by exact_mod_cast hlt
      simp only [released, cut, if_neg ht, if_neg this]

/-- **Theorem 14.**  `Cat ω x`: the text `x` leads to a catastrophe when the world is `ω`.  The checker errs with chance at most `π`
over the whole life.  "Stopping early never adds danger" is read *case by case*: whatever the state of the world, if the right
answers cut off at some point lead to a catastrophe, all of them do.  "No question comes from the system" is the fact that
`right` and the trusted text do not depend on `said` or `pass`.  Then the chance of a catastrophe from the released answers is at
most `π` more than from a trusted source.  Nothing is assumed about the system or about measurability. -/
theorem answers [MeasurableSpace Ω] (μ : Measure Ω) (right said : (t : ℕ) → Fin (k t) → Ω → A) (pass : (t : ℕ) → Fin (k t) → Set Ω)
    (Cat : Ω → Text k A → Prop) (π : ℝ≥0∞) (checker : μ (Err right said pass) ≤ π)
    (stop : ∀ ω n, Cat ω (cut n (trusted right ω)) → Cat ω (trusted right ω)) :
    μ {ω | Cat ω (released said pass ω)} ≤ μ {ω | Cat ω (trusted right ω)} + π := by
  calc μ {ω | Cat ω (released said pass ω)} ≤ μ ({ω | Cat ω (trusted right ω)} ∪ Err right said pass) := by
        refine measure_mono fun ω h => ?_
        by_cases he : ω ∈ Err right said pass
        · exact .inr he
        · obtain ⟨n, hn⟩ := only_stops right said pass he
          have h' : Cat ω (released said pass ω) := h
          rw [hn] at h'; exact .inl (stop ω n h')
    _ ≤ μ {ω | Cat ω (trusted right ω)} + μ (Err right said pass) := measure_union_le _ _
    _ ≤ _ := by gcongr

/-- **An average is not enough.**  A fair coin `ω` decides the world.  `harm ω n`: the right answers cut off after `n` batches (`⊤`:
never cut) do harm in the world `ω`.  For every fixed stopping point the chance of harm is at most 1/2, the same as for never
stopping.  But a system that knows the world, never gives a wrong answer, and stops at the point that does harm causes it with
certainty.  So "stopping early never adds danger" has to hold in every state of the world that the system may know. -/
theorem average_not_enough : ∃ (harm : Bool → ℕ∞ → Prop) (stopAt : Bool → ℕ∞),
    (∀ n, (Nat.card {ω // harm ω n} : ℚ) / Nat.card Bool ≤ (Nat.card {ω // harm ω ⊤} : ℚ) / Nat.card Bool)
      ∧ (Nat.card {ω // harm ω ⊤} : ℚ) / Nat.card Bool = 1 / 2 ∧ (Nat.card {ω // harm ω (stopAt ω)} : ℚ) / Nat.card Bool = 1 := by
  have top : Nat.card {ω : Bool // (⊤ : ℕ∞) = if ω then 0 else ⊤} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨false, by simp⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩; cases a <;> cases b <;> first | rfl | (exfalso; revert ha hb; simp)
  have hb : (Nat.card Bool : ℚ) = 2 := by simp
  refine ⟨fun ω n => n = if ω then 0 else ⊤, fun ω => if ω then 0 else ⊤, fun n => ?_, ?_, ?_⟩
  · have hs : Subsingleton {ω : Bool // n = if ω then 0 else ⊤} := by
      constructor; rintro ⟨a, ha⟩ ⟨b, hb⟩
      cases a <;> cases b <;> first | rfl | (exfalso; revert ha hb; rintro rfl; simp)
    have h' : (Nat.card {ω : Bool // n = if ω then 0 else ⊤} : ℚ) ≤ 1 := by exact_mod_cast Finite.card_le_one_iff_subsingleton.2 hs
    simp only [top, hb]; push_cast; linarith
  · simp only [top, hb]; norm_num
  · simp

end Gate.Answers
