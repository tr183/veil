/-
veil: negative controls for `Veil.Review9`. PROOFS, 6 December 2026.
The statements are those of statements/Review9Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.Review9

open scoped BigOperators ENNReal

open MeasureTheory

namespace Veil.Review9Controls

open Veil Veil.Review9 Veil.Frontier

noncomputable section

/-- (helper) The process of fair coins: each round brings `true` or `false` with chance `1/2`, whatever came before. -/
def coin : Process Bool := ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, fun _ => by simp⟩

/-- (helper) Half the paths all `true`, half all `false`. -/
def mixConst : Measure (ℕ → Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ => true) + (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ => false)

/-- **`pathLaw_exists` asks for the laws of whole histories, not of single rounds.** The law `mixConst`, which draws
one fair coin and repeats it in every round, gives every round the fair coin's chance `1/2` of `true`, yet it is not a
law of the paths of the fair coins: it gives the history "`true`, then `false`" chance `0`, not `1/4`. -/
theorem marginals_not_path_law :
    (∀ t, mixConst {ω : ℕ → Bool | ω t = true} = 1 / 2) ∧ ¬ LedgerForever.IsPathLaw coin mixConst := by
  constructor
  · intro t
    have hs : MeasurableSet {ω : ℕ → Bool | ω t = true} :=
      measurableSet_eq_fun (measurable_pi_apply t) measurable_const
    simp [mixConst, Measure.dirac_apply' _ hs]
  · intro h
    have h1 := h [false, true]
    have hs : MeasurableSet {ω : ℕ → Bool | LedgerForever.pathHist ω [false, true].length = [false, true]} :=
      LedgerForever.measurableSet_hist _ (fun l => l = [false, true])
    rw [mixConst, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ hs] at h1
    simp [Set.indicator, LedgerForever.pathHist, Measured.mass, coin] at h1

/-- **`between` needs the supersolution positive.** With one state and `P = 2`, `T = −1` solves `T = 1 + P T` and
`V = −2` meets `1 + P V ≤ V`, yet `T > V`. -/
theorem between_needs_pos :
    ∃ (P : Fin 1 → Fin 1 → ℝ) (T V : Fin 1 → ℝ), (∀ i j, 0 ≤ P i j) ∧ (∀ i, T i = 1 + ∑ j, P i j * T j) ∧
      (∀ i, 1 + ∑ j, P i j * V j ≤ V i) ∧ V 0 < T 0 := by
  exact ⟨fun _ _ => 2, fun _ => -1, fun _ => -2, fun _ _ => by norm_num, fun _ => by simp; norm_num,
    fun _ => by simp; norm_num, by norm_num⟩

/-- **`worked_cap_rule_best`: which end of the cap rule is least turns on `h̄`.** At `h̄ = 3 × 10⁻⁶` serving all is not
the cap rule's least (serving no one costs less), and at `h̄ = 5 × 10⁻⁶` serving no one is not (serving all costs
less). -/
theorem cap_rule_end_depends (c : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) :
    totalHazard 6 c recB (fun _ => 3 / 10 ^ 6) (fun _ => 1) (fun _ => 0) <
        totalHazard 6 c recB (fun _ => 3 / 10 ^ 6) (fun _ => 1) (fun _ => 1) ∧
      totalHazard 6 c recB (fun _ => 5 / 10 ^ 6) (fun _ => 1) (fun _ => 1) <
        totalHazard 6 c recB (fun _ => 5 / 10 ^ 6) (fun _ => 1) (fun _ => 0) := by
  rw [cap_total, cap_total, cap_total, cap_total, hc]
  constructor <;> norm_num

/-- **`worked_total_at_allotment` is not a least total.** The round at the allotment `9 × 10⁻⁵`, every party served at
`θ = 1125000/3873413`, has a larger total at `h̄ = 5 × 10⁻⁶` than the plan serving the ninety good records in full
(`Veil.Frontier.worked_least_attained`): the allotment is an illustrative ledger, not the least-hazard rule's. -/
theorem allotment_not_least (c : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) :
    ¬ totalHazard 6 c recB (fun _ => 5 / 10 ^ 6) (fun _ => 1) (fun _ => 1125000 / 3873413) ≤
      totalHazard 6 c recB (fun _ => 5 / 10 ^ 6) (fun _ => 1) (fun p => if p.val < 90 then 1 else 0) := by
  rw [(worked_least_attained c (5 / 10 ^ 6)).1, cap_total, hc]
  norm_num

/-- **`exists_subgrad_normal` needs `H` convex.** On one coordinate, `H(e) = −e²` has the least plan `e* = 1` over the
box `[0, 1]`, yet no `g` is a subgradient of `H` there: `−1 + g·(t − 1) ≤ −t²` fails at `t = |g| + 2`. -/
theorem subgrad_needs_convex :
    (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) → -((fun _ : Fin 1 => (1 : ℝ)) 0) ^ 2 ≤ -(e 0) ^ 2) ∧
      ¬ ∃ g : Fin 1 → ℝ, ∀ e : Fin 1 → ℝ,
        -((fun _ : Fin 1 => (1 : ℝ)) 0) ^ 2 + ∑ p, g p * (e p - (fun _ : Fin 1 => (1 : ℝ)) p) ≤ -(e 0) ^ 2 := by
  refine ⟨fun e he => ?_, fun ⟨g, hg⟩ => ?_⟩
  · have h0 := (he 0).1
    have h1 := (he 0).2
    nlinarith
  · have h := hg (fun _ => |g 0| + 2)
    simp only [Fin.sum_univ_one] at h
    have ha := le_abs_self (g 0)
    have hb := neg_abs_le (g 0)
    have hc := abs_nonneg (g 0)
    nlinarith

end

end Veil.Review9Controls
