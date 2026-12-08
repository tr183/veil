/-
veil: wrongful findings, the three claims and the premise each needs (Proposition 7.18(1), Proposition 7.22(b), supplement Section S1). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Trials.lean` repeats every definition and statement word for word.
A. Proposition 7.18(1). A floor `s_J` under every trial's chance gives a limit that is necessary: a lifetime tolerance
kept by the union bound allows at most `ε_W / s_J` trials (`Veil.trials_cap_union`). It does not make that many trials
safe. What covers `J` trials is an upper certificate `w` on each trial's chance with `J w ≤ ε_W`; with the paper's
panels `w > s_J`, so `ε_W / s_J` is never reached.
B. supplement Section S1, on findings. The lifetime floor `1 − (1 − s_J)^J` needs the floor `s_J` given every past with no wrongful
finding so far (independent trials are a case). A cause that persists gives every trial the chance `s_J` and the
lifetime chance `s_J`.
C. Proposition 7.22(b). The bound `w E[N_t]` holds for the trials counted under the rule in force. The count does not
depend on the cap only when a party that exits returns at once: with any delay before return a larger cap gives more
trials in the same rounds.
-/
import Mathlib
import Veil.Ledger
import Veil.Removal

open scoped BigOperators

namespace Veil.Trials

/-! ## A. Proposition 7.18(1): the certificate covers the trials, the floor only limits them -/

/-- **Proposition 7.18(1), the count an upper certificate covers.** If each of the first `J` trials finds wrongly with
chance (or charge) at most `w`, and `J w ≤ ε_W`, the chances sum to at most `ε_W`: by the union bound the lifetime
chance of a wrongful finding is within the tolerance, whatever the dependence between trials. -/
theorem trials_cap_sufficient (w εW : ℝ) (p : ℕ → ℝ) (J : ℕ) (hp : ∀ j < J, p j ≤ w) (hJ : (J : ℝ) * w ≤ εW) :
    ∑ j ∈ Finset.range J, p j ≤ εW := by
  sorry

/-- **Proposition 7.18(1), the same for a process.** Trials follow a process of `Veil.Ledger`, one trial a round;
`wrong h x` says that the trial extending history `h` by `x` finds wrongly. If at every reachable history the next
trial finds wrongly with chance at most `w`, the chance of a wrongful finding within `J` trials is at most `J w`. -/
theorem wrongful_le_of_certificate {α : Type} [Fintype α] (P : Veil.Process α) (wrong : List α → α → Bool) (w : ℝ)
    (hw : ∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w) (J : ℕ) :
    Veil.harmWithin P wrong J [] ≤ (J : ℝ) * w := by
  sorry

/-- **Control for Proposition 7.18(1): the floor's count is not safe.** With floor `s_J = 1/1000` and tolerance
`ε_W = 1/100`, ten trials are `ε_W / s_J`. Ten independent trials that each find wrongly with chance `2/1000`, above
the floor, have a lifetime chance `1 − (1 − 2/1000)^10` of a wrongful finding, which is `0.019821` to six places and
exceeds the tolerance. -/
theorem floor_count_not_safe :
    (10 : ℝ) * (1 / 1000) ≤ 1 / 100 ∧ (1 / 1000 : ℝ) ≤ 2 / 1000 ∧
      (1 / 100 : ℝ) < 1 - (1 - 2 / 1000) ^ 10 ∧ |1 - (1 - 2 / 1000 : ℝ) ^ 10 - 19821 / 10 ^ 6| ≤ 1 / 10 ^ 6 := by
  sorry

/-- **Proposition 7.18, a panel's chance is above the floor.** With a common failure of chance `s_J < 1` and judges who
are otherwise wrong independently with chance `q_J > 0`, a panel of `k` finds wrongly with chance
`s_J + (1 − s_J) q_J^k`, strictly above `s_J` for every `k`. -/
theorem panel_above_floor (sJ qJ : ℝ) (hs1 : sJ < 1) (hq : 0 < qJ) (k : ℕ) :
    sJ < sJ + (1 - sJ) * qJ ^ k := by
  sorry

/-- **Proposition 7.18(1), the count stays below `ε_W / s_J`.** With `s_J ∈ (0, 1)` and `q_J > 0`, any number `J ≥ 1`
of trials that panels of `k` cover by the union bound, `J (s_J + (1 − s_J) q_J^k) ≤ ε_W`, is strictly below
`ε_W / s_J`. -/
theorem trials_below_ratio (sJ qJ εW : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) (hq : 0 < qJ) (k J : ℕ) (hJ : 0 < J)
    (hcov : (J : ℝ) * (sJ + (1 - sJ) * qJ ^ k) ≤ εW) :
    (J : ℝ) < εW / sJ := by
  sorry

/-- **The worked trial counts (Section 7, after Proposition 7.18).** With `s_J = 10⁻⁶`, `q_J = 1/4` and
`ε_W = 1/100` (`ε_W / s_J = 10,000`): panels of ten have a chance within `2 s_J`, so `5,000` trials at the charge
`2 s_J` spend exactly the tolerance; at their own chance panels of ten cover `5,118` trials and not `5,119`; panels of
sixteen do not cover `9,998`; panels of seventeen cover `9,999`. -/
theorem worked_panel_counts :
    (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4 : ℝ) ^ 10 ≤ 2 * (1 / 10 ^ 6)) ∧
      ((5000 : ℝ) * (2 * (1 / 10 ^ 6)) = 1 / 100) ∧
      ((5118 : ℝ) * (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4 : ℝ) ^ 10) ≤ 1 / 100) ∧
      ((1 / 100 : ℝ) < 5119 * (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4 : ℝ) ^ 10)) ∧
      ((1 / 100 : ℝ) < 9998 * (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4 : ℝ) ^ 16)) ∧
      ((9999 : ℝ) * (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4 : ℝ) ^ 17) ≤ 1 / 100) := by
  sorry

/-! ## B. supplement Section S1 "Findings": the lifetime floor and the premise it needs -/

/-- (definition) No wrongful finding along the history `h` (newest outcome first): `wrong h' x` is false at every
step. The same predicate as `Veil.Panels.clean` and `Veil.Turnover.Free`. -/
def noneSoFar {α : Type} (wrong : List α → α → Bool) : List α → Prop
  | [] => True
  | x :: h => noneSoFar wrong h ∧ wrong h x = false

/-- **supplement Section S1 "Findings", the lifetime floor.** Trials follow a process of `Veil.Ledger`. If, given every reachable
history with no wrongful finding so far, the next trial finds wrongly with chance at least `s_J ∈ [0, 1]`, the chance
of a wrongful finding within `J` trials is at least `1 − (1 − s_J)^J`. Independent trials satisfy the premise; a floor
on each trial's chance taken alone does not (`persistent_cause`). -/
theorem lifetime_floor_of_conditional {α : Type} [Fintype α] (P : Veil.Process α) (wrong : List α → α → Bool)
    (sJ : ℝ) (hs0 : 0 ≤ sJ) (hs1 : sJ ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → noneSoFar wrong h → sJ ≤ Veil.harmNext P wrong h) (J : ℕ) :
    1 - (1 - sJ) ^ J ≤ Veil.harmWithin P wrong J [] := by
  sorry

/-- **Control for supplement Section S1 "Findings": a cause that persists.** For `s_J ∈ (0, 1)` there is a process on `Bool`
(`true`: the trial finds wrongly) in which every trial finds wrongly with chance exactly `s_J` (the expected number of
wrongful findings in the first `t + 1` trials exceeds that in the first `t` by `s_J`), and the chance of a wrongful
finding within `J` trials is `s_J` for every `J ≥ 1`, below `1 − (1 − s_J)^J` for every `J ≥ 2`: the cause is drawn
once and every judge is wrong at every trial or at none. -/
theorem persistent_cause (sJ : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) :
    ∃ P : Veil.Process Bool,
      (∀ t : ℕ, Veil.expTotal P.law (fun _ x => if x = true then (1 : ℝ) else 0) (t + 1) [] -
          Veil.expTotal P.law (fun _ x => if x = true then (1 : ℝ) else 0) t [] = sJ) ∧
        ∀ J : ℕ, 1 ≤ J → Veil.harmWithin P (fun _ x => x) J [] = sJ ∧ (2 ≤ J → sJ < 1 - (1 - sJ) ^ J) := by
  sorry

/-! ## C. Proposition 7.22(b): the count of trials depends on the cap unless return is immediate -/

/-- (definition) The rounds, among the first `t`, in which a party is tried, when it is referred in every round it is
present, exits after `J` trials (its trial cap) and is away for `d` rounds before it returns as a newcomer: the rounds
`i < t` with `i mod (J + d) < J`. -/
def onRounds (J d t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i => i % (J + d) < J)).card

/-- **Proposition 7.22(b), immediate return.** If a party that exits at its cap returns at once (`d = 0`), it is tried
in every round, whatever the cap `J ≥ 1`: the cap changes how often it exits, not how often it is tried. -/
theorem onRounds_no_delay (J t : ℕ) (hJ : 0 < J) :
    onRounds J 0 t = t := by
  sorry

/-- **Proposition 7.22(b), with a delay a larger cap gives at least as many trials.** For every delay `d` before
return and every number of rounds `t`, the trials counted under the cap `J` are at most those under a larger cap
`J'`. -/
theorem onRounds_mono (J J' d t : ℕ) (hJ : J ≤ J') :
    onRounds J d t ≤ onRounds J' d t := by
  sorry

/-- **Proposition 7.22(b), the count depends on the cap.** With one round away before return, four rounds hold `2`
trials at cap `1`, `3` at cap `2` and `4` at cap `4`. So "a larger cap costs the honest no wrongful findings" needs
immediate return: under a delay the bound `w E[N_t]` is larger at a larger cap. -/
theorem worked_onRounds :
    onRounds 1 1 4 = 2 ∧ onRounds 2 1 4 = 3 ∧ onRounds 4 1 4 = 4 := by
  sorry

end Veil.Trials
