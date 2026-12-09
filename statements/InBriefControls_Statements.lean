/-
veil: negative controls for `Veil.InBrief`. STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/InBriefControls.lean` repeats every statement word for word. This file was
made from the proof file by replacing each proof with `sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.InBrief

open scoped BigOperators

namespace Veil.InBriefControls

open Veil Veil.InBrief

noncomputable section

/-- **Certified independence gives a smaller bound (`sum_needed`, control).** On four equally likely cases, two
independent harms each have chance `1/2`, and some harm has chance `3/4`, below `min(1, 1/2 + 1/2) = 1`.
`sum_needed` asks that nothing be certified about how the harms depend on each other; where independence is
certified, a smaller bound holds (Section 8). -/
theorem independent_below_sum :
    Rest.massOf (fun _ : Bool × Bool => (1 / 4 : ℝ)) (fun x => x.1 = true) = 1 / 2 ∧
    Rest.massOf (fun _ : Bool × Bool => (1 / 4 : ℝ)) (fun x => x.2 = true) = 1 / 2 ∧
    Rest.massOf (fun _ : Bool × Bool => (1 / 4 : ℝ)) (fun x => x.1 = true ∨ x.2 = true) = 3 / 4 ∧
    (3 / 4 : ℝ) < min 1 (1 / 2 + 1 / 2) := by
  sorry

/-- **One restarted round stays within its allotment (`restart_earn_back`, control).** Over a single round the chance
of a harm is `a`, the allotment itself: a restarted allowance is exceeded only from two rounds on. -/
theorem restart_one_round (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    harmWithin (everyRound a ha0.le ha1.le) (fun _ x => x) 1 [] = a := by
  sorry

end

/-- **The kernel alone admits without a decision (`kernel_admit_refused`, control).** `Veil.Kernel` accepts an
admission after a sound round with no decision anywhere: the decision layer is what refuses it. -/
theorem kernel_alone_admits :
    (Kernel.run Kernel.P0 Kernel.s0 [.newRound 60 4 Kernel.D1, .admit 0 1]).isSome = true := by
  sorry

/-- **An unrevoked decision's end can move (`revoked_final`, control).** Without a revocation, a renewal moves the end
of a decision's term from `2` to `6`: only a revoked decision's end is final. -/
theorem renewal_moves_end :
    (drun Kernel.P0 ds0 [.issue 7 0 2, .tick, .renew 7 5]).map (fun s => (s.reg 7).map Decision.expiry) =
      some (some 6) := by
  sorry

/-- **A slowed count outlasts the term (`own_count_lapse`, control).** A count that runs at a rate `r < 1` of real time,
`C t = r t`, lets a use through after the term's end `T`, at any time before `T / r`: the bound `t₀ + T / r` is the
term's end only at `r = 1`. -/
theorem slowed_count_outlasts_term (T r : ℝ) (hT : 0 < T) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ t : ℝ, T < t ∧ (fun s : ℝ => r * s) t < (fun s : ℝ => r * s) 0 + T := by
  sorry

/-- **A count that stops never lapses (`signed_time_lapse`, control).** If the chip's count stands still, rate `0`,
it lets a use through at times as late as one likes, so long as `L < E`: the rate premise carries the bound. -/
theorem stopped_count_never_lapses (L E I t₀ : ℝ) (hLE : L < E) (hI : 0 < I) (B : ℝ) :
    ∃ t, t₀ ≤ t ∧ B ≤ t ∧ L + (fun _ : ℝ => (0 : ℝ)) t < E ∧ (fun _ : ℝ => (0 : ℝ)) t < I := by
  sorry

/-- **Without an honest answer there is no bound (`signed_time_lapse`, control).** An answer whose interval
`[M - R, M + R]` contains its own signing time, but which was signed before the nonce (a replay), lets a chip whose
count runs at exactly the rate `r` act at a real time `B` as late as one likes: the honest answer carries the bound. -/
theorem no_honest_answer_unbounded (R E I r : ℝ) (hR : 0 ≤ R) (hI : 0 < I) (B : ℝ) :
    ∃ M σ t₀ t : ℝ, M - R ≤ σ ∧ σ ≤ M + R ∧ B ≤ t ∧ t₀ ≤ t ∧ (M - R) + r * (t - t₀) < E ∧ r * (t - t₀) < I := by
  sorry

/-- **`f` answers may all be faulty (`honest_answer`, control).** With exactly `f` answers and `f` faulty servers, every
answer may come from a faulty server: the chip needs more than `f`. -/
theorem f_answers_may_all_be_faulty (f : ℕ) :
    ∃ A F : Finset ℕ, A.card = f ∧ F.card ≤ f ∧ ∀ h ∈ A, h ∈ F := by
  sorry

end Veil.InBriefControls
