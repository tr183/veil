/-
veil: negative controls for `Veil.InBriefII` and `Veil.InBriefIIB`. PROOFS, 9 December 2026.
The statements are those of statements/InBriefIIControls_Statements.lean, word for word. The statements file was
made from this module by replacing each proof with `sorry`. The proofs are checked here: the word-for-word check, a
build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.InBriefII
import Veil.InBriefIIB
import Veil.Review8

open scoped BigOperators

namespace Veil.InBriefIIControls

open Veil

/-! ## A. The blind-round floor -/

/-- **Control for `blind_floor_any_checks`: the checks must all miss in a blind round.** Two states of weight `1/2`,
the first blind; one check that catches the attempt in every state, the blind one included (it fails for a different
reason). The round is blind with chance `1/2`, yet the check misses with chance `0`, below the floor. -/
theorem floor_needs_common_miss :
    (1 / 2 : ℝ) ≤ Rest.massOf (fun _ : Bool => (1 / 2 : ℝ)) (fun ω => ω = true) ∧
      ¬ (1 / 2 : ℝ) ≤ Rest.massOf (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => ∀ _i : Fin 1, (false : Bool) = true) := by
  norm_num [Rest.massOf, Fintype.sum_bool]

/-- **Control for `only_diverse_lower`: a law needs nonnegative weights.** Weight `1` on a blind state and `−1` on a
clear one, and one check that misses in both: all checks miss with "chance" `0`, below the blind chance `1`, yet no
check catches the attempt anywhere. -/
theorem only_diverse_needs_nonneg :
    Rest.massOf (fun ω : Bool => if ω then (1 : ℝ) else -1) (fun _ => ∀ _i : Fin 1, (true : Bool) = true) <
        Rest.massOf (fun ω : Bool => if ω then (1 : ℝ) else -1) (fun ω => ω = true) ∧
      ¬ ∃ ω : Bool, ω = true ∧ 0 < (if ω then (1 : ℝ) else -1) ∧ ∃ _i : Fin 1, (true : Bool) = false := by
  constructor
  · norm_num [Rest.massOf, Fintype.sum_bool]
  · simp

/-! ## B. Evidence that outgrows use -/

/-- **Control for `lasts_needs_faster`: the certified bound must be at least the clean-record bound.** With potency,
share and exposure `1`, the true floor `0`, one draw in every round, and a certified bound and charge of `0` (below the
clean-record bound `a/(1 + a)`), the charges stay within the allowance `0` at every horizon, yet `γ·σ·W/N = 1` in every
round has no finite sum. -/
theorem lasts_needs_clean_record :
    (∀ T : ℕ, ∑ _t ∈ Finset.range T, (0 : ℝ) ≤ 0) ∧ (∀ _t : ℕ, (1 : ℝ) * 1 * 1 * 0 ≤ 0) ∧
      ¬ Summable (fun _t : ℕ => (1 : ℝ) * 1 * 1 / 1) := by
  refine ⟨fun T => by simp, fun _ => by norm_num, ?_⟩
  intro h
  have h0 := h.tendsto_atTop_zero
  have h1 : Filter.Tendsto (fun _t : ℕ => (1 : ℝ) * 1 * 1 / 1) Filter.atTop (nhds 1) :=
    Filter.Tendsto.congr (fun _ => by norm_num) tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-! ## C. Lives and capital -/

/-- The trace in which deposit `i` backs identity `i`, which is then removed, for `i = 0, 1, 2`: one deposit in use at a
time. -/
def serialTrace : List (PanelsII.DepEvent (Fin 3) (Fin 3)) :=
  [.back 0 0, .remove 0, .back 1 1, .remove 1, .back 2 2, .remove 2]

/-- **Control for `removals_le_capital` and `harm_le_capital`: capital at one time does not bound the lives.** With the
price `b = 1` and capital `β = 1`, enough for one deposit at a time, the trace `serialTrace` is accepted with each
deposit backing one identity (`j = 1`), each forfeited before the next is posted from new income; it forfeits three
deposits and makes three removals, above `j·⌊β/b⌋ = 1`. The premise on capital over all time fails: the three
forfeited deposits cost `3 > β`. -/
theorem one_time_capital_not_lives :
    (PanelsII.depRun 1 PanelsII.depInit serialTrace).map
        (fun s => (Finset.univ.filter (fun d => s.forfeited d = true)).card) = some 3 ∧
      PanelsII.removals serialTrace = 3 ∧ ¬ (PanelsII.removals serialTrace ≤ 1 * ⌊(1 : ℝ) / 1⌋₊) := by
  have hr : PanelsII.removals serialTrace = 3 := by decide
  refine ⟨by decide, hr, ?_⟩
  rw [hr]
  norm_num

/-! ## D. Commit, then draw -/

/-- **Control for `commit_then_draw`: the draw must be uniform given each record, not only on average.** Two seats,
panels of one, the adversary holding seat `h` in record `h`, honest seats never passing. If the record is chosen after
the draw (record `h` goes with the panel `{h}`), each seat is drawn with chance `1/2` averaged over the records, yet
the attempt passes with chance `1`, not the `1/2` of `Veil.Panels.attemptPass`. -/
theorem steered_draw_not_independent :
    (∀ u : Fin 2, ∑ h : Fin 2, (1 / 2 : ℝ) * (if u = h then (1 : ℝ) else 0) = 1 / 2) ∧
      ¬ (∑ h : Fin 2, (1 / 2 : ℝ) * ∑ u : Fin 2, (if u = h then (1 : ℝ) else 0) *
          ∑ σ : Fin 2 → Bool, (if σ = (fun _ => false) then (1 : ℝ) else 0) *
            (if ∀ i ∈ ({u} : Finset (Fin 2)), i ∉ ({h} : Finset (Fin 2)) → σ i = true then (1 : ℝ) else 0) =
        Panels.attemptPass 2 1 (fun _ : Fin 2 => (1 / 2 : ℝ))
          (fun _ σ => if σ = (fun _ => false) then (1 : ℝ) else 0) (fun h => {h})) := by
  have hin : ∀ (S T : Finset (Fin 2)),
      ∑ σ : Fin 2 → Bool, (if σ = (fun _ => false) then (1 : ℝ) else 0) *
        (if ∀ i ∈ S, i ∉ T → σ i = true then (1 : ℝ) else 0) = if ∀ i ∈ S, i ∈ T then 1 else 0 := by
    intro S T
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro σ _ hσ
      simp [hσ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨fun u => by fin_cases u <;> norm_num [Fin.sum_univ_two], ?_⟩
  unfold Panels.attemptPass
  simp only [hin]
  simp only [Finset.powersetCard_one, Finset.sum_map, Fin.sum_univ_two, Finset.mem_singleton, forall_eq]
  norm_num

/-! ## E. The least plan by enumeration -/

/-- **Control for `least_in_candidates`: the crossing services are needed; no service and full service are not
enough.** In the worked round of Proposition 10.7(e) at `ῑ = 1/4` (`Veil.Review8.escape_lowers_floor`), with demands
`(1, 2)`, the only least plan is `(1, 3/4)`, so no plan that gives each party no service or its full demand is a
least plan. -/
theorem vertices_not_enough :
    ∀ e : Fin 2 → ℝ, (∀ p, e p = 0 ∨ e p = (![1, 2] : Fin 2 → ℝ) p) →
      ¬ Rule.LeastPlan 1 (1 / 10) (1 / 4) ![1 / 4, 1 / 20] (fun _ => 0) ![1 / 20, 1 / 20] ![1, 2] e := by
  intro e he hl
  have hbox : ∀ p, (0 : ℝ) ≤ (![1, 3 / 4] : Fin 2 → ℝ) p ∧ (![1, 3 / 4] : Fin 2 → ℝ) p ≤ (![1, 2] : Fin 2 → ℝ) p := by
    intro p
    fin_cases p <;> norm_num
  have h1 := hl.2 ![1, 3 / 4] hbox
  have hb : ∀ p, 0 ≤ e p ∧ e p ≤ (![1, 2] : Fin 2 → ℝ) p := by
    intro p
    rcases he p with h | h <;> rw [h] <;> fin_cases p <;> norm_num
  have hIcc : e ∈ Set.Icc (0 : Fin 2 → ℝ) ![1, 2] := ⟨fun p => (hb p).1, fun p => (hb p).2⟩
  have hne : e ≠ ![1, 3 / 4] := by
    intro h
    have := he 1
    rw [h] at this
    norm_num at this
  have h2 := Review8.escape_lowers_floor.1 e hIcc hne
  unfold Review8.hEx at h2
  linarith

/-- **Control for `least_in_candidates`: the demands must be nonnegative.** With one party of demand `−1` no plan lies
in `0 ≤ e ≤ D`, and no candidate is a least plan. -/
theorem least_in_candidates_needs_hD :
    ¬ ∃ c ∈ InBriefII.candidates (1 : ℝ) 0 (fun _ : Fin 1 => (0 : ℝ)) (fun _ => -1),
      Rule.LeastPlan 1 1 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => -1) c := by
  rintro ⟨c, _, hl⟩
  have := hl.1 0
  linarith [this.1, this.2]

/-! ## F. The durable record -/

/-- A bottleneck that admits an action before recording its debit: `act r` is admitted whether or not a debit for `r`
is recorded (debits as in `Veil.InBriefIIB.reqStep`). -/
def actFirstStep (s : InBriefIIB.Book) : InBriefIIB.ReqStep → Option InBriefIIB.Book
  | .debit r x => InBriefIIB.reqStep s (.debit r x)
  | .act r => if r ∉ s.acted then some { s with acted := r :: s.acted } else none

/-- **Control for `durable_debit`: the debit must be recorded before the action is admitted.** A bottleneck that admits
the action of request `0` before recording its debit, and fails then, has an admitted action with no debit in its
record, and recovers from that record the whole allowance `1`, though the action was admitted. -/
theorem act_before_debit_overstates :
    ∃ s : InBriefIIB.Book, actFirstStep ⟨1, [], []⟩ (.act 0) = some s ∧
      ¬ (∀ r ∈ s.acted, r ∈ s.record.map Prod.fst) ∧ (⟨1, s.record, []⟩ : InBriefIIB.Book).left = 1 := by
  refine ⟨⟨1, [], [0]⟩, by simp [actFirstStep], by simp, by simp [InBriefIIB.Book.left]⟩

end Veil.InBriefIIControls
