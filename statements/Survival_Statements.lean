/-
veil: a hazard floor on the tree of histories, and what is and is not a floor (Proposition 10.8(a), its proof, and the times the paper quotes). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Survival.lean` repeats every definition and statement word for word.
The process, histories (newest outcome first), `Reach`, `harmWithin` and `harmNext` are those of `Veil.Ledger`:
`harmWithin P harm n h` is the chance, from history `h`, of a harm within the next `n` rounds, the first harm ending the
count. `Veil.survival_floor` proves the floor of Proposition 10.8(a) from a recursion on the survival chances (premise
`S (t + 1) ≤ (1 − q)·S t`) and leaves the step from histories to that recursion to the paper's proof. This module states
that step on the tree: if after every reachable history free of harm the next round harms with chance at least `q`, the
survival chance loses at least the share `q` each round, and the chance of a harm within `n` rounds is at least
`1 − (1 − q)^n`; with a floor that varies by round, at least `1 − Π(1 − q t)`. Three controls mark what the proof may
not use. The mean, over all histories, of the product of the rounds' survival factors is not the survival chance. A
floor at the start only does not give the bound. And an upper bound on every round's chance of harm (a certificate) is
not a floor: a process can meet it and never harm.
The last part is about one round: chances of harm that are equal party by party fix the chance of at least one harm only
between the largest of them and their sum, with both ends attained (harms that coincide, harms that never do).
-/
import Veil.Ledger

open scoped BigOperators

namespace Veil.Survival

open Veil

/-- No harm along the history `h` (newest outcome first): `harm h' x` is false at every step of it. -/
def HarmFree {α : Type} (harm : List α → α → Bool) : List α → Prop
  | [] => True
  | x :: h => HarmFree harm h ∧ harm h x = false

/-! ## The floor on the tree (Proposition 10.8(a)) -/

/-- **Proposition 10.8(a), the step from histories to the survival recursion.** If, at every reachable history free of
harm, the next round harms with chance at least `q`, then from every such history the chance of no harm within `n + 1`
rounds is at most `1 − q` times the chance of no harm within `n` rounds. With `S t = 1 − harmWithin P harm t []` this is
the premise `S (t + 1) ≤ (1 − q)·S t` of `Veil.survival_floor`. -/
theorem survival_step {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (q : ℝ)
    (hfloor : ∀ h, Reach P h → HarmFree harm h → q ≤ harmNext P harm h) :
    ∀ n h, Reach P h → HarmFree harm h →
      1 - harmWithin P harm (n + 1) h ≤ (1 - q) * (1 - harmWithin P harm n h) := by
  sorry

/-- **Proposition 10.8(a) on the tree.** If, at every reachable history free of harm, the next round harms with chance
at least `q`, then from every such history the chance of a harm within `n` rounds is at least `1 − (1 − q)^n`. No
independence is assumed: the law of each round may depend on the whole history. -/
theorem harm_floor {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (q : ℝ)
    (hfloor : ∀ h, Reach P h → HarmFree harm h → q ≤ harmNext P harm h) :
    ∀ n h, Reach P h → HarmFree harm h → 1 - (1 - q) ^ n ≤ harmWithin P harm n h := by
  sorry

/-- **A floor that varies by round (Proposition 10.14).** If, at every reachable history free of harm with `t` rounds
behind it, the next round harms with chance at least `q t ≤ 1`, then from every such history `h` the chance of a harm
within `n` rounds is at least `1 − Π_{t<n} (1 − q (|h| + t))`. -/
theorem harm_floor_varying {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (q : ℕ → ℝ)
    (hq1 : ∀ t, q t ≤ 1)
    (hfloor : ∀ h, Reach P h → HarmFree harm h → q h.length ≤ harmNext P harm h) :
    ∀ n h, Reach P h → HarmFree harm h →
      1 - ∏ t ∈ Finset.range n, (1 - q (h.length + t)) ≤ harmWithin P harm n h := by
  sorry

/-- **Proposition 10.8(a), every lifetime budget below one is exceeded.** Under the floor's premise with `q > 0`, for
every `L < 1` the chance of a harm within some number of rounds exceeds `L`. -/
theorem harm_exceeds_budget_on_tree {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (q L : ℝ)
    (hq0 : 0 < q) (hL : L < 1)
    (hfloor : ∀ h, Reach P h → HarmFree harm h → q ≤ harmNext P harm h) :
    ∃ n : ℕ, L < harmWithin P harm n [] := by
  sorry

/-! ## What the proof may not use -/

/-- The mean, over all continuations of `h` under the process's own law (harmed histories included), of the product
of the next `n` rounds' survival factors `1 − harmNext`. -/
noncomputable def prodMean {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) : ℕ → List α → ℝ
  | 0, _ => 1
  | n + 1, h => (1 - harmNext P harm h) * ∑ x, P.law h x * prodMean P harm n (x :: h)

/-- **Negative control: the product formula needs the right measure.** There is a process on two outcomes in which every
reachable history free of harm has hazard `1/2`, the hazard after a harm is `0`, the chance of no harm within two rounds
is `1/4`, and the mean over all histories of the product of the two survival factors is `3/8`. So "the chance of no harm
is the expectation, over histories, of the product of the `1 − h`" is false for the law of all histories; it holds for
the law conditioned, round by round, on no harm. -/
theorem product_mean_not_survival :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool),
      (∀ h, Reach P h → HarmFree harm h → harmNext P harm h = 1 / 2) ∧
      (∀ h, Reach P h → ¬ HarmFree harm h → harmNext P harm h = 0) ∧
      1 - harmWithin P harm 2 [] = 1 / 4 ∧ prodMean P harm 2 [] = 3 / 8 := by
  sorry

/-- **Negative control: the floor is asked after every history free of harm.** There is a process whose first round
harms with chance `1/2` and which never harms afterwards: the floor `1/2` holds at the start, and the chance of a harm
within `n` rounds stays at most `1/2`, below `1 − (1 − 1/2)^2`. -/
theorem floor_needs_every_history :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool),
      harmNext P harm [] = 1 / 2 ∧ ∀ n : ℕ, harmWithin P harm n [] ≤ 1 / 2 := by
  sorry

/-- **Negative control: a certificate is not a floor.** For every `a ≥ 0` there is a process in which every round's
chance of harm is at most `a` at every history, as an upper certificate asks, and no harm ever occurs. An upper bound on
the hazard gives no time by which harm is likely. -/
theorem certificate_is_not_a_floor (a : ℝ) (ha : 0 ≤ a) :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool),
      (∀ h, harmNext P harm h ≤ a) ∧ ∀ n : ℕ, harmWithin P harm n [] = 0 := by
  sorry

/-! ## One round: harms that coincide and harms that add -/

/-- **A round's chance of at least one harm is at least each party's.** On a finite space of outcomes with weights
`w ≥ 0`, the chance that at least one of the events `A j` occurs is at least the chance of each `A i`. -/
theorem union_ge_each {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {m : ℕ} (A : Fin m → Ω → Bool)
    (i : Fin m) :
    ∑ ω, (if A i ω = true then w ω else 0) ≤ ∑ ω, (if ∃ j, A j ω = true then w ω else 0) := by
  sorry

/-- **And at most their sum (the union bound behind (H)).** -/
theorem union_le_sum {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {m : ℕ} (A : Fin m → Ω → Bool) :
    ∑ ω, (if ∃ j, A j ω = true then w ω else 0) ≤ ∑ j, ∑ ω, (if A j ω = true then w ω else 0) := by
  sorry

/-- **Harms that coincide do not add.** If every party's harm is the same event as party `i`'s, the chance of at
least one harm is the chance of that event, however many parties there are. -/
theorem union_coincide {Ω : Type} [Fintype Ω] (w : Ω → ℝ) {m : ℕ} (A : Fin m → Ω → Bool) (i : Fin m)
    (hA : ∀ j ω, A j ω = A i ω) :
    ∑ ω, (if ∃ j, A j ω = true then w ω else 0) = ∑ ω, (if A i ω = true then w ω else 0) := by
  sorry

/-- **Harms that never coincide add.** If no outcome has two parties' harms at once, the chance of at least one harm
is the sum of the parties' chances: the case in which `γ·s·m·D` is attained. -/
theorem union_disjoint {Ω : Type} [Fintype Ω] (w : Ω → ℝ) {m : ℕ} (A : Fin m → Ω → Bool)
    (hd : ∀ j j' ω, j ≠ j' → ¬ (A j ω = true ∧ A j' ω = true)) :
    ∑ ω, (if ∃ j, A j ω = true then w ω else 0) = ∑ j, ∑ ω, (if A j ω = true then w ω else 0) := by
  sorry

/-! ## The worked example -/

/-- **The round's chance under three couplings (Section 10).** With `γ = 1/1000`, `s = 1/100` and six units of
adversarial exposure (`m = 6`, `D = 1`), each unit harms with chance `γ·s = 10⁻⁵` a round. The round's chance of at
least one harm is `γ·s·m·D = 3/50000` if the harms never coincide, `s·(1 − (1 − γ)^6)`, about `5.985 × 10⁻⁵`, if the
units harm independently in a blind round, and `10⁻⁵` if they coincide. The allowance `9/1000` is spent by a charge of
`3/50000` a round in `150` rounds. -/
theorem worked_couplings :
    (1 / 1000 : ℝ) * (1 / 100) * 6 * 1 = 3 / 50000 ∧
      |(1 / 100 : ℝ) * (1 - (1 - 1 / 1000) ^ 6) - 5985 / 10 ^ 8| ≤ 1 / 10 ^ 9 ∧
      (1 / 100 : ℝ) * (1 - (1 - 1 / 1000) ^ 6) < 3 / 50000 ∧
      (1 / 100000 : ℝ) < (1 / 100) * (1 - (1 - 1 / 1000) ^ 6) ∧
      (9 / 1000 : ℝ) / (3 / 50000) = 150 := by
  sorry

/-- **The crossing times at a constant hazard.** At a hazard of exactly `q = 3/50000` a round, the chance
`1 − (1 − q)^t` of a harm within `t` rounds first reaches `1/100` at `t = 168` and `1/10` at `t = 1756`. At
`q = s·(1 − (1 − γ)^6)` it first reaches `1/100` at `t = 168` and `1/10` at `t = 1761`. At `q = 10⁻⁵` it first reaches
`1/100` at `t = 1006`. -/
theorem worked_crossings :
    ((1 - 3 / 50000 : ℝ) ^ 168 ≤ 99 / 100 ∧ (99 / 100 : ℝ) < (1 - 3 / 50000) ^ 167) ∧
      ((1 - 3 / 50000 : ℝ) ^ 1756 ≤ 9 / 10 ∧ (9 / 10 : ℝ) < (1 - 3 / 50000) ^ 1755) ∧
      ((1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6) : ℝ) ^ 168 ≤ 99 / 100 ∧
        (99 / 100 : ℝ) < (1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6)) ^ 167) ∧
      ((1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6) : ℝ) ^ 1761 ≤ 9 / 10 ∧
        (9 / 10 : ℝ) < (1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6)) ^ 1760) ∧
      ((1 - 1 / 100000 : ℝ) ^ 1006 ≤ 99 / 100 ∧ (99 / 100 : ℝ) < (1 - 1 / 100000) ^ 1005) := by
  sorry

/-- **The crossing time of one half.** At a hazard of exactly `3/50000` a round, the chance of a harm within `t` rounds
first reaches `1/2` at `t = 11553`. -/
theorem worked_crossing_half :
    (1 - 3 / 50000 : ℝ) ^ 11553 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (1 - 3 / 50000) ^ 11552 := by
  sorry

end Veil.Survival
