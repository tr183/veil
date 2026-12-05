/-
veil: negative controls for `Veil.LedgerForever`. PROOFS, 5 December 2026.
The statements are those of statements/LedgerForeverControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.LedgerForever

open scoped BigOperators ENNReal NNReal

namespace Veil.LedgerForeverControls

open Veil Veil.LedgerForever Veil.Viability

noncomputable section

/-- (definition) The process with one outcome, which occurs every round. -/
def one : Process Unit where
  law _ _ := 1
  nonneg _ _ := zero_le_one
  total _ := by simp

/-- (helper) Under the one-outcome process, a harm in the first round has chance one ever. -/
theorem one_harmEver_first (harm : List Unit → Unit → Bool) (h : harm [] () = true) :
    harmEver one harm [] = 1 := by
  apply le_antisymm
  · exact ciSup_le fun n => harmWithin_le_one one harm n []
  · have : harmWithin one harm 1 [] = 1 := by
      simp [harmWithin, one, h]
    rw [← this]
    exact harmWithin_le_harmEver one harm 1 []

/-- (helper) A certificate that always holds never fails. -/
theorem one_failEver_true : failEver one (fun _ => true) [] = 0 := by
  have h0 : ∀ n h, failWithin one (fun _ => true) n h = 0 := by
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih => intro h; simp [failWithin, ih]
  simp [failEver, h0]

/-! ### Premises -/

/-- `ledger_ever` needs the spending rule: one outcome, a harm in every round, the certificate always holding, the
allotment `1` covering each round's hazard `1`, and allowance `L₀ = 0`. The chance of a harm ever is `1`, while the
certificate never fails and the allowance is `0`. -/
theorem ledger_ever_needs_hspend :
    ¬ ∀ (P : Process Unit) (harm : List Unit → Unit → Bool) (G : List Unit → Bool) (L₀ : ℝ) (a : List Unit → ℝ),
      (∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h) →
      ∀ h, Reach P h → G h = true → harmEver P harm h ≤ failEver P G h + remaining L₀ a h := by
  intro H
  have := H one (fun _ _ => true) (fun _ => true) 0 (fun _ => 1)
    (fun h _ _ => by simp [harmNext, one]) [] trivial rfl
  rw [one_harmEver_first _ rfl, one_failEver_true] at this
  norm_num [remaining] at this

/-- `ledger_total_ever` needs the failure chances to be summable: one outcome; the certificate holds at the start and
fails after the first round (chance `1 ≤ ε 0`, with `ε ≡ 1`); a harm in every round after the first; allotments and
allowance `0`. The chance of a harm ever is `1`, while `∑' t, ε t` is `0` (Lean's value for a series that does not
converge) and `L₀ = 0`: without summability the sum is not a bound. -/
theorem ledger_total_ever_needs_hsum :
    ¬ ∀ (P : Process Unit) (harm : List Unit → Unit → Bool) (G : List Unit → Bool) (L₀ : ℝ)
      (a : List Unit → ℝ) (ε : ℕ → ℝ),
      (∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h) →
      (∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h) →
      (∀ t, 0 ≤ ε t) →
      (∀ h, Reach P h → G h = true → failNext P G h ≤ ε h.length) →
      G [] = true →
      harmEver P harm [] ≤ (∑' t, ε t) + L₀ := by
  intro H
  have hrem : ∀ h : List Unit, remaining 0 (fun _ => 0) h = 0 := by
    intro h
    induction h with
    | nil => rfl
    | cons x h ih => simp [remaining, ih]
  have := H one (fun h _ => !h.isEmpty) (fun h => h.isEmpty) 0 (fun _ => 0) (fun _ => 1)
    (fun h _ hG => by
      cases h with
      | nil => simp [harmNext, one]
      | cons x h => simp at hG)
    (fun h _ _ => by rw [hrem])
    (fun _ => zero_le_one)
    (fun h _ _ => by
      unfold failNext
      simp [one])
    rfl
  have h2 : harmWithin one (fun h _ => !h.isEmpty) 2 [] = 1 := by
    simp [harmWithin, one]
  have hle := harmWithin_le_harmEver one (fun h _ => !h.isEmpty) 2 []
  rw [h2] at hle
  have hts : ∑' _ : ℕ, (1 : ℝ) = 0 := tsum_eq_zero_of_not_summable (by
    rw [summable_const_iff]
    norm_num)
  rw [hts] at this
  linarith

/-- `strata_debit_round` needs the stratum law in `W`: two strata of chance `1/2` each, the harm in the second (its
hazard `u = 1`), none in the first (`u = 0`), and `W` the single law that puts all weight on the first. Every law in
`W` asks for `0`, so `a = 0` passes the check, while the joint chance of the harm is `1/2`. -/
theorem strata_debit_needs_hW :
    ¬ ∀ (P : Bool → ℝ) (Z : Bool → Bool) (j : Bool → ℝ) (u : Bool → ℝ) (W : Set (Bool → ℝ)) (a : ℝ),
      (∀ z, ∑ ω, (if Z ω = z then P ω * j ω else 0) ≤ u z * ∑ ω, (if Z ω = z then P ω else 0)) →
      (∀ w ∈ W, ∑ z, w z * u z ≤ a) →
      ∑ ω, P ω * j ω ≤ a := by
  intro H
  have := H (fun _ => 1 / 2) id (fun ω => if ω then 1 else 0) (fun z => if z then 1 else 0)
    {fun z => if z then 0 else 1} 0
    (fun z => by cases z <;> simp)
    (fun w hw => by
      rw [Set.mem_singleton_iff] at hw
      subst hw
      simp)
  norm_num at this

/-! ### Conclusions -/

/-- `seq_viable_iff` is not the round check: with only the pause on the menu, the schedule that carries hazard `1` in
every round passes the check of the first round against allowance `1` (`r 0 ≤ 1`), yet it is not viable, since what
it carries over all rounds is unbounded. -/
theorem seq_round_check_admits_endless :
    ∃ (r : ℕ → ℝ≥0) (ℓ : ℝ≥0), r 0 ≤ ℓ ∧ ¬ Viable (seqGame (fun _ => {0})) r ℓ := by
  refine ⟨fun _ => 1, 1, le_rfl, ?_⟩
  rw [seq_viable_iff _ (fun _ => Finset.mem_singleton_self _)]
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simp)]
  simp

/-- `ledger_ever` bounds the chance ever, not only the chance within each `T`: one outcome, a harm in the first
round, the certificate always holding, allotment `1` from allowance `1`. The bound `harmEver ≤ 0 + 1` holds with
equality, so it cannot be lowered to the allowance left after the first round (`0`). -/
theorem ledger_ever_tight :
    harmEver one (fun _ _ => true) [] =
      failEver one (fun _ => true) [] + remaining (1 : ℝ) (fun _ : List Unit => 1) [] := by
  rw [one_harmEver_first _ rfl, one_failEver_true]
  simp [remaining]

end

end Veil.LedgerForeverControls
