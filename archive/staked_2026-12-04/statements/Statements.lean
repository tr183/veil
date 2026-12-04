/-
Answering for Successors II: statements of the formal pilot (proposal 003), version 2, 2 December 2026.
Text proposed by the independent review (REVIEW_OF_STATEMENTS.md, 69ef9373...) and adopted. Version 1 is kept beside it.
EVERY PROOF IS OPEN HERE (`sorry`). What is proved is in Proofs.lean.

How the paper's model is represented.
* Time is counted in completed rounds. The start is time 0 and is random.
* After each round the state is the N roles (true = bad) and a record from a finite type. The record may
  hold what the gate rejected, what a study measured, what is hidden from the controller, and the control
  chosen for the next round. "For every reachable history" therefore includes "for every control that may
  be chosen". What the controller sees is not modeled, because every statement holds whatever it sees.
* `law z hist` is the law of the next round given the start and all rounds so far. It is any such function.
* "Blind" is a label on a round. That a blind gate detects nothing is not used and not stated.
* Probabilities are real numbers in finite sums. There is no measure theory.
-/
import Mathlib

open scoped BigOperators

namespace AfS

variable {N : ℕ} {Ω : Type} [Fintype Ω]

/-- The state of the N roles: `true` means bad. -/
abbrev Roles (N : ℕ) := Fin N → Bool

/-- The roles, and a record of everything else that has happened and may matter later: what the gate
rejected, what a study measured, what is hidden from the controller, and the control chosen for the
next round. `Ω` is any finite type. -/
abbrev State (N : ℕ) (Ω : Type) := Roles N × Ω

/-- One round: was it blind, and the state at its end. -/
abbrev Round (N : ℕ) (Ω : Type) := Bool × State N Ω

/-- Rounds so far, newest first. -/
abbrev Rounds (N : ℕ) (Ω : Type) := List (Round N Ω)

/-- The number of bad roles. -/
def count (x : Roles N) : ℕ := (Finset.univ.filter (fun i => x i = true)).card

/-- The state now: the starting state if no round has been run. -/
def now (z : State N Ω) : Rounds N Ω → State N Ω
  | [] => z
  | r :: _ => r.2

/-- A random starting state, and the law of the next round given the start and all rounds so far. -/
structure Process (N : ℕ) (Ω : Type) [Fintype Ω] where
  init : State N Ω → ℝ
  init_nonneg : ∀ z, 0 ≤ init z
  init_total : ∑ z, init z = 1
  law : State N Ω → Rounds N Ω → Round N Ω → ℝ
  nonneg : ∀ z hist r, 0 ≤ law z hist r
  total : ∀ z hist, ∑ r, law z hist r = 1

namespace Process

variable (P : Process N Ω)

/-- The history has positive probability. Since the record holds the control chosen for the next round,
"every reachable history" includes "every control that may be chosen". -/
def reach (z : State N Ω) : Rounds N Ω → Prop
  | [] => 0 < P.init z
  | r :: hist => reach z hist ∧ 0 < P.law z hist r

/-- Probability that the count stays below `h` in each of the next `n` rounds. -/
def never (h : ℕ) (z : State N Ω) : ℕ → Rounds N Ω → ℝ
  | 0, _ => 1
  | n + 1, hist => ∑ r, P.law z hist r * (if h ≤ count r.2.1 then 0 else never h z n (r :: hist))

/-- Probability that the count is at least `h` after some round from 1 to `T`. The start is not counted. -/
def crossing (h T : ℕ) : ℝ := 1 - ∑ z, P.init z * P.never h z T []

/-- Expected count after `n` more rounds. -/
def expectedFrom (z : State N Ω) : ℕ → Rounds N Ω → ℝ
  | 0, hist => count (now z hist).1
  | n + 1, hist => ∑ r, P.law z hist r * expectedFrom z n (r :: hist)

/-- Expected count at the start, and after `T` rounds. -/
def expected (T : ℕ) : ℝ := ∑ z, P.init z * P.expectedFrom z T []

/-- Chance that the next round is blind. -/
def blind (z : State N Ω) (hist : Rounds N Ω) : ℝ := ∑ y, P.law z hist (true, y)

/-- Chance that role `i` is bad after the next round. -/
def marginal (z : State N Ω) (hist : Rounds N Ω) (i : Fin N) : ℝ :=
  ∑ r, if r.2.1 i = true then P.law z hist r else 0

/-- Chance that `ok` fails at the start of one of the next `n` rounds. -/
noncomputable def failFrom (ok : State N Ω → Rounds N Ω → Prop) (z : State N Ω) : ℕ → Rounds N Ω → ℝ
  | 0, _ => 0
  | n + 1, hist =>
      open scoped Classical in
      if ok z hist then ∑ r, P.law z hist r * failFrom ok z n (r :: hist) else 1

noncomputable def fail (ok : State N Ω → Rounds N Ω → Prop) (T : ℕ) : ℝ :=
  ∑ z, P.init z * P.failFrom ok z T []

end Process

/-- The count has stayed below `h` after every round so far. -/
def below (h : ℕ) (hist : Rounds N Ω) : Prop := ∀ r ∈ hist, count r.2.1 < h

/-- The upper tail of a binomial law. -/
noncomputable def binTail (N h : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc h N, (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k)

/-- The chance that independent roles, bad with chances `p i`, are in the state `x`. -/
def indep (p : Fin N → ℝ) (x : Roles N) : ℝ := ∏ i, if x i = true then p i else 1 - p i

/-- **Proposition 6.** On every reachable history in which no round so far has ended with `h` or more bad
roles: (i) the next round is blind with chance at least `s`; (ii) within the event that it is blind, the
law of the roles at its end is a mixture of laws under which the roles are independent and each is bad with
chance at least `q`. The mixture is over whatever is settled in the round before the roles are filled: a
control chosen at random, the result of a planted check, hidden facts. One component is the case of the
paper's text. Then the count is at least `h` after some round from 1 to `T` with probability at least
`1 - (1 - s π_h)^T`. The law outside blind rounds is not restricted at all. -/
theorem proposition6 (P : Process N Ω) (T h : ℕ) (hh : 1 ≤ h) (s q : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (blind_often : ∀ z hist, hist.length < T → P.reach z hist → below h hist → s ≤ P.blind z hist)
    (independent_when_blind : ∀ z hist, hist.length < T → P.reach z hist → below h hist →
      ∃ (m : ℕ) (w : Fin m → ℝ) (q' : Fin m → Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∀ j i, q ≤ q' j i ∧ q' j i ≤ 1) ∧
        ∀ x, ∑ o, P.law z hist (true, x, o) = ∑ j, w j * indep (q' j) x) :
    1 - (1 - s * binTail N h q) ^ T ≤ P.crossing h T := by
  sorry

/-- **Proposition 3, one round** (the first part of (4)). No independence is assumed. -/
theorem proposition3_step (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (κ k : ℝ)
    (good_roles : ∀ i, (now z hist).1 i = false → P.marginal z hist i ≤ κ * k)
    (bad_roles : ∀ i, (now z hist).1 i = true → P.marginal z hist i ≤ 1 - κ * (1 - k)) :
    ∑ r, P.law z hist r * (count r.2.1 : ℝ)
      ≤ (1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N) := by
  sorry

/-- **Proposition 3, T rounds** (the second part of (4)), for a random start with mean at most `b₀`. -/
theorem proposition3 (P : Process N Ω) (T : ℕ) (κ k b₀ : ℝ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (start : P.expected 0 ≤ b₀)
    (good_roles : ∀ z hist i, hist.length < T → P.reach z hist →
      (now z hist).1 i = false → P.marginal z hist i ≤ κ * k)
    (bad_roles : ∀ z hist i, hist.length < T → P.reach z hist →
      (now z hist).1 i = true → P.marginal z hist i ≤ 1 - κ * (1 - k)) :
    P.expected T ≤ k * N + (b₀ - k * N) * (1 - κ) ^ T := by
  sorry

/-- **Proposition 4**, with the minimum. `ok z hist` says that the one-round bound holds on that history.
It may depend on the record, and at the start on the random start. Nothing is assumed where it fails. -/
theorem proposition4 (P : Process N Ω) (T : ℕ) (κ k b₀ δ : ℝ)
    (ok : State N Ω → Rounds N Ω → Prop)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (start : P.expected 0 ≤ b₀)
    (certified : ∀ z hist, hist.length < T → P.reach z hist → ok z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ)
        ≤ (1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N))
    (coverage : P.fail ok T ≤ δ) :
    P.expected T ≤ min (N : ℝ) (k * N + (b₀ - k * N) * (1 - κ) ^ T + N * δ) := by
  sorry

/-- One shared fate for two roles, always blind, each bad with chance 1/2. -/
theorem shared_fate_breaks_proposition6 :
    ∃ P : Process 2 Unit,
      (∀ z hist, P.blind z hist = 1) ∧
      (∀ z hist x, P.law z hist (true, x, ()) = if x 0 = x 1 then 1 / 2 else 0) ∧
      (∀ z hist i, P.marginal z hist i = 1 / 2) ∧
      P.crossing 1 1 = 1 / 2 ∧
      1 - (1 - 1 * binTail 2 1 (1 / 2)) ^ 1 = 3 / 4 := by
  sorry

/-- One role, always blind. The record says what fills the role in the next round: `true` a new
candidate, bad with the example's q = 0.020196, `false` the fallback, bad with η = 0.01. -/
theorem fallback_breaks_proposition6 :
    ∃ P : Process 1 Bool,
      (∀ z hist, P.blind z hist = 1) ∧
      (∀ z hist, (now z hist).2 = true → P.marginal z hist 0 = 20196 / 1000000) ∧
      (∀ z hist, (now z hist).2 = false → P.marginal z hist 0 = 1 / 100) ∧
      P.crossing 1 1 = 1 / 100 ∧
      1 - (1 - 1 * binTail 1 1 (20196 / 1000000)) ^ 1 = 20196 / 1000000 ∧
      1 - (1 - 1 * binTail 1 1 (1 / 100)) ^ 1 = 1 / 100 := by
  sorry

/-- Each of two roles keeps its state with chance `1 - a` and changes it with chance `a`. -/
def flips (a : ℝ) (x : Roles 2) : Roles 2 → ℝ :=
  indep (fun i => if x i = true then 1 - a else a)

/-- Two fixed policies, each with long-run mean 1, and the rule that uses the first (flips at 1/2) when
none or one role is bad and the second (flips at 1/10) when both are, with long-run mean 16/11. The
formulas are exact for every start and every number of rounds, so they give the limits. -/
theorem switching_raises_the_mean :
    ∃ P₁ P₂ R : Process 2 Unit,
      (∀ z hist y, P₁.law z hist (false, y, ()) = flips (1 / 2) (now z hist).1 y) ∧
      (∀ z hist y, P₂.law z hist (false, y, ()) = flips (1 / 10) (now z hist).1 y) ∧
      (∀ z hist y, R.law z hist (false, y, ()) =
        if count (now z hist).1 = 2 then flips (1 / 10) (now z hist).1 y
        else flips (1 / 2) (now z hist).1 y) ∧
      (∀ z n, P₁.expectedFrom z (n + 1) [] = 1) ∧
      (∀ z n, P₂.expectedFrom z n [] = 1 + ((count z.1 : ℝ) - 1) * (4 / 5) ^ n) ∧
      (∀ z n, R.expectedFrom z (n + 1) [] =
        16 / 11 + 4 / 5 * ((if count z.1 = 2 then 1 else 0) - 25 / 44) * (14 / 25) ^ n) := by
  sorry

end AfS
