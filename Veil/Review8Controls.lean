/-
veil: negative controls for `Veil.Review8`. PROOFS, 5 December 2026.
The statements are those of statements/Review8Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Review8

open scoped BigOperators

namespace Veil.Review8Controls

open Veil Veil.Review8 Veil.Guarantee3

noncomputable section

/-- **`recovery_iff_strict` is strict: `f_N(x) ≤ δ` is not enough.** At `x = 1/2` and `δ = 3/8`, after an event at the
first draw and two clean draws (`N = 2`, `m = 3`, `k = 1 ≤ m·x`), `f_2(1/2) = 3/8 = δ`, and no adapted sequence valid for
every `n` at once lies below `1/2` both after `2` clean draws and after that record. -/
theorem recovery_needs_strict :
    fTwo 2 3 1 (1 / 2) = 3 / 8 ∧
      ¬ ∃ U, Adapted U ∧ AnytimeValid (3 / 8) U ∧ U 2 (fun _ => false) < 1 / 2 ∧
        U 3 (fun i => decide (i = 0)) < 1 / 2 := by
  have hk : evCount (fun i => decide (i = 0)) 3 = 1 := by decide
  refine ⟨by norm_num [fTwo], ?_⟩
  rw [recovery_iff_strict (3 / 8) (1 / 2) (by norm_num) (by norm_num) 2 3 _ ⟨0, by norm_num, by norm_num, rfl⟩
    (by rw [hk]; norm_num), hk]
  norm_num [fTwo]

/-- **`recovery_iff_strict` needs `x ≥ k/m`.** After a record of two events in two draws (`k/m = 1 > x = 1/2`) and with
`N = 4`, `f_4(1/2) = 5/16 < 3/8`, yet no adapted sequence valid for every `n` at once at `3/8` lies below `1/2` both after
`4` clean draws and after that record: `f_4(1) = 1`. -/
theorem strict_needs_mode :
    fTwo 4 2 2 (1 / 2) < 3 / 8 ∧
      ¬ ∃ U, Adapted U ∧ AnytimeValid (3 / 8) U ∧ U 4 (fun _ => false) < 1 / 2 ∧
        U 2 (fun i => decide (i < 2)) < 1 / 2 := by
  have hk : evCount (fun i => decide (i < 2)) 2 = 2 := by decide
  refine ⟨by norm_num [fTwo], ?_⟩
  rw [recovery_iff_sup (3 / 8) (1 / 2) (by norm_num) (by norm_num) 4 2 _ ⟨0, by norm_num, by norm_num, rfl⟩, hk]
  rintro ⟨v, hv, hf⟩
  have := hf 1 (by linarith) le_rfl
  norm_num [fTwo] at this

/-- **`affine_slope_subgrad` needs every demand positive.** With one party of demand `0`, `H(e) = |e|` is convex and
equal on the box `{0}` to the affine function `2e`, but the slope `2` is no subgradient at `0`: `0 + 2·(1 − 0) > |1|`. -/
theorem affine_slope_needs_pos_demand :
    ConvexOn ℝ Set.univ (fun e : Fin 1 → ℝ => |e 0|) ∧
      (∀ e ∈ planBox (fun _ : Fin 1 => (0 : ℝ)), |e 0| = 0 + ∑ p, (fun _ => (2 : ℝ)) p * e p) ∧
      ¬ ∀ e es : Fin 1 → ℝ, es ∈ planBox (fun _ : Fin 1 => (0 : ℝ)) →
        |es 0| + ∑ p, (fun _ => (2 : ℝ)) p * (e p - es p) ≤ |e 0| := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩, fun e he => ?_, fun h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  · have : e 0 = 0 := le_antisymm (he 0).2 (he 0).1
    simp [this]
  · have := h (fun _ => 1) (fun _ => 0) (fun _ => ⟨le_rfl, le_rfl⟩)
    norm_num at this

/-- **The cap-only installations do not give the equal share.** At `h = a = q̄ = 2/5`, `h + a ≤ 1`, so
`honest_not_identified_cap` gives the three-seat installations; but no seats and draw chances give an installation in
which the adversary holds the share `2/5` of the draws while the honest seats contribute `4/5`. -/
theorem cap_only_not_equal_share :
    (∃ w : Fin 3 → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧ ∃ I₁ I₂ : Installation 3,
      wAdvWeight w I₁ ≤ 2 / 5 ∧ wAdvWeight w I₂ ≤ 2 / 5 ∧
      wHonestShare w I₁ = 2 / 5 ∧ wAdvShare w I₁ = 2 / 5 ∧ wHonestShare w I₂ = 2 / 5 + 2 / 5 ∧ wAdvShare w I₂ = 0) ∧
      ¬ ∃ (M : ℕ) (w : Fin M → ℝ) (I : Installation M), (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧
        wAdvWeight w I = 2 / 5 ∧ wHonestShare w I = 4 / 5 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw0, hw1, I₁, I₂, a1, a2, s1, b1, s2, b2, -⟩ :=
      honest_not_identified_cap (2 / 5) (2 / 5) (2 / 5) (1 / 2) (1 / 10) (by norm_num) (by norm_num) le_rfl
        (by norm_num) (by norm_num)
    exact ⟨w, hw0, hw1, I₁, I₂, a1, a2, s1, b1, s2, b2⟩
  · rintro ⟨M, w, I, hw0, hw1, hq, hs⟩
    have := equal_share_needs_fit w hw0 hw1 I (2 / 5) (2 / 5) (2 / 5) hq (by rw [hs]; norm_num)
    norm_num at this

/-- **The least over all rules is not the admission charge (`joint_admit_committed`).** In the example of
`joint_reassign_undercharges`, some rules keep both obligations within `2`, but no rule for the newcomer does so with
the first obligation kept on its route. -/
theorem admission_needs_committed :
    (∃ rules : Unit ⊕ Unit → Unit → Fin 2, Panels4.JointKeeps 2 (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) rules) ∧
      ¬ ∃ rN : Unit → Unit → Fin 2, Panels4.JointKeeps 2 (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) (Sum.elim (fun _ _ => 0) rN) := by
  obtain ⟨-, ⟨hfree, -⟩, ⟨-, hkeep⟩⟩ := joint_reassign_undercharges
  refine ⟨hfree, fun ⟨rN, h⟩ => ?_⟩
  have := hkeep rN 2 h
  norm_num at this

/-- **A fresh level at each attempt does not keep it (`attempts_share_level`).** With 20 independent attempts, each
qualifying falsely with chance `(19/20)^59` (no errors in 59 grades at a `5%` error rate), the chance of at least one
false qualification exceeds `3/5` (`examples/validation_program.py`: `0.629979`). The chance is named `q` so that the
statement with its proof replaced by `sorry` elaborates (Lean 4.36 reaches its recursion limit on the closed form). -/
theorem fresh_level_inflates :
    ∀ q : ℝ, q = (19 / 20 : ℝ) ^ 59 → 1 - (1 - q) ^ 20 > 3 / 5 := by
  rintro q rfl
  norm_num

end

end Veil.Review8Controls
