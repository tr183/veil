/-
veil: negative controls for `Veil.Trials`. PROOFS, 4 December 2026.
The statements are those of statements/TrialsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Trials

namespace Veil.TrialsControls

/-- **`trials_cap_sufficient` needs `hp`.** One trial with chance `1` above a certificate `w = 0`: the sum exceeds
`ε_W = 0`, though `J w ≤ ε_W`. -/
theorem cap_sufficient_needs_hp :
    ((1 : ℕ) : ℝ) * 0 ≤ 0 ∧ ¬ (∑ _j ∈ Finset.range 1, (1 : ℝ) ≤ 0) := by
  norm_num

/-- **`wrongful_le_of_certificate` needs `hw`.** The cause drawn once with chance `1/2` gives a wrongful finding
within one trial with chance `1/2`, above `1 · 0`. -/
theorem certificate_needs_hw :
    ¬ (Veil.harmWithin (Veil.Trials.onceProc (1 / 2) (by norm_num) (by norm_num)) (fun _ x => x) 1 [] ≤
      ((1 : ℕ) : ℝ) * 0) := by
  rw [Veil.harmWithin, Fintype.sum_bool, Veil.Trials.onceProc_harm_false]
  norm_num [Veil.Trials.onceProc, Veil.Trials.onceLaw]

/-- **`panel_above_floor` needs `s_J < 1`.** At `s_J = 1` the panel's chance equals the floor. -/
theorem panel_above_needs_s_lt_one : ¬ ((1 : ℝ) < 1 + (1 - 1) * (1 / 2) ^ 1) := by
  norm_num

/-- **`panel_above_floor` needs `q_J > 0`.** At `q_J = 0` and `k = 1` the panel's chance equals the floor. -/
theorem panel_above_needs_q_pos : ¬ ((1 / 1000 : ℝ) < 1 / 1000 + (1 - 1 / 1000) * 0 ^ 1) := by
  norm_num

/-- **`trials_below_ratio` needs `J ≥ 1`.** No trial and `ε_W = 0`: the cover holds and `0 < ε_W / s_J` fails. -/
theorem below_ratio_needs_J_pos :
    ((0 : ℕ) : ℝ) * (1 / 1000 + (1 - 1 / 1000) * (1 / 4 : ℝ) ^ 10) ≤ 0 ∧ ¬ (((0 : ℕ) : ℝ) < 0 / (1 / 1000)) := by
  norm_num

/-- **`trials_below_ratio` needs `s_J < 1`.** `s_J = 1`, one trial, `ε_W = 1`: covered, and `1 < 1/1` fails. -/
theorem below_ratio_needs_s_lt_one :
    ((1 : ℕ) : ℝ) * (1 + (1 - 1) * (1 / 2 : ℝ) ^ 1) ≤ 1 ∧ ¬ (((1 : ℕ) : ℝ) < 1 / 1) := by
  norm_num

/-- **`trials_below_ratio` needs `q_J > 0`.** `q_J = 0`, `k = 1`, `s_J = 1/1000`, `ε_W = 1/100`: ten trials are
covered and `10 < ε_W / s_J = 10` fails. -/
theorem below_ratio_needs_q_pos :
    ((10 : ℕ) : ℝ) * (1 / 1000 + (1 - 1 / 1000) * (0 : ℝ) ^ 1) ≤ 1 / 100 ∧
      ¬ (((10 : ℕ) : ℝ) < (1 / 100) / (1 / 1000)) := by
  norm_num

/-- **`trials_below_ratio` needs `s_J > 0`.** At `s_J = 0`, `ε_W / s_J` is `0` in Lean's division, and one trial
covered at `q_J = 1/2`, `k = 1`, `ε_W = 1` is not below it. -/
theorem below_ratio_needs_s_pos :
    ((1 : ℕ) : ℝ) * (0 + (1 - 0) * (1 / 2 : ℝ) ^ 1) ≤ 1 ∧ ¬ (((1 : ℕ) : ℝ) < 1 / 0) := by
  norm_num

/-- **`onRounds_no_delay` needs `J ≥ 1`.** With cap `0` the party is never tried. -/
theorem no_delay_needs_J_pos : Veil.Trials.onRounds 0 0 1 ≠ 1 := by
  decide

/-- **`onRounds_mono` is not strict.** One round away, three rounds: caps `1` and `2` both give two trials. So "a
larger cap gives more trials" holds as "at least as many". -/
theorem mono_not_strict : Veil.Trials.onRounds 1 1 3 = 2 ∧ Veil.Trials.onRounds 2 1 3 = 2 := by
  decide

end Veil.TrialsControls
