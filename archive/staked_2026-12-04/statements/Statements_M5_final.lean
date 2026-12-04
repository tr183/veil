/-
Answering for Successors II: statements of milestone 5 (Propositions 7, 8 and 9, and the other exact claims of
§§7 to 9), 2 December 2026. DRAFT, to be reviewed. EVERY PROOF IS OPEN HERE (`sorry`).
PROPOSED BY REVIEW_OF_M5.md. It is Statements_M5.lean (46d7d2014eebe1f5…) with these changes: `proposition7` without
`hf`; the docstring of `Comparable`; `proposition8_instance` with R's bad chance 1/2 and a pair it needs left out;
the new `path_order_is_weaker`; `independence_is_needed` and `same_count_order_is_not_enough` with "not Comparable";
`table6_exact` with `IsLeast`; the new `noneFails_fund`, `least_expected_payment` and `table6_column2_numbers`; and
the paper's reference and one quotation, for the twelfth draft.
Paper: Answering for Successors II, twelfth draft (sha256 a1e8fdd1b736d397…), §§7 to 9, with §2 for the setting;
§§7 to 9 differ from the eleventh draft (c8db9c8e4edae9d3…) in one word ("need not scale so").
Answering for Successors I, eleventh draft (c908f3e9384ce4cb…), §§1.2, 1.4 and 2.4. Design notes: DESIGN_M5.md.

Copied word for word, and not changed:
* the model of milestone 1, from `variable` to `indep` (Statements.lean, 5d2dd2972c1e55b6…; the same text is in
  Statements_M2_final.lean), and its header, quoted below;
* from milestone 2 (Statements_M2_final.lean, 1f0da7b486fb1c10…): `Process.meanFrom`, `Process.mean` and `coin`.
Nothing else of milestones 1 and 2 is used here.

The header of milestone 1, quoted. "How the paper's model is represented.
* Time is counted in completed rounds. The start is time 0 and is random.
* After each round the state is the N roles (true = bad) and a record from a finite type. The record may
  hold what the gate rejected, what a study measured, what is hidden from the controller, and the control
  chosen for the next round. "For every reachable history" therefore includes "for every control that may
  be chosen". What the controller sees is not modeled, because every statement holds whatever it sees.
* `law z hist` is the law of the next round given the start and all rounds so far. It is any such function.
* "Blind" is a label on a round. That a blind gate detects nothing is not used and not stated.
* Probabilities are real numbers in finite sums. There is no measure theory."

What milestone 5 adds.
* §7. The record of a round says, for each role, whether the gate turned its candidate down and the role took the
  fallback (`fell`), and whether the role holds the undetectable kind (`sl`). These are labels. What they mean is
  stated as hypotheses on the law of the next round (`Process.Sleeper`). The test (3) is the pair of hypotheses of
  Proposition 3 in milestone 1, on every reachable history.
* §8. Two processes, possibly with different record types. The label of a round (in milestone 1 "blind") is read as
  the kind of round. Its chance depends only on the kinds of the rounds before (`kindLaw`), the same for both.
* §9. No process. A finite set of records, finitely many alternatives, laws as real vectors, and a payment rule
  as a real function of the record. The parent values a payment at its expected value. "At least as good" is weak.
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


/-! ## Copied from milestone 2 -/

/-- Expected value, `n` rounds from now, of a quantity `g` that may depend on the whole history. -/
def Process.meanFrom (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) :
    ℕ → Rounds N Ω → ℝ
  | 0, hist => g z hist
  | n + 1, hist => ∑ r, P.law z hist r * P.meanFrom g z n (r :: hist)

/-- Expected value of `g` after `T` rounds. -/
def Process.mean (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (T : ℕ) : ℝ :=
  ∑ z, P.init z * P.meanFrom g z T []

/-- A chance `p` of `true`. -/
def coin {K : Type} [Field K] (p : K) (b : Bool) : K := if b = true then p else 1 - p


/-! ## Milestone 5 -/

noncomputable section

/-! ### §7. One undetectable kind of defect -/

/-- Chance that the next round satisfies `E`. (`P.marginal z hist i` is `P.chance z hist (fun r => r.2.1 i)`.) -/
def Process.chance (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (E : Round N Ω → Bool) : ℝ :=
  ∑ r, if E r = true then P.law z hist r else 0

/-- **On this history, role `i` holds the undetectable kind of §7.** `fell o i`: by the record `o` of a round, the
gate turned down role `i`'s candidate in that round and the role took the fallback. `sl o i`: by the record `o`,
role `i` holds the undetectable kind. The parts:
* the role holds the kind now, and is bad;
* the gate turns its candidate down with chance at most `f` ("rejected only at the false-rejection rate f");
* a candidate that is let through is of the same kind, so the role holds it again and is bad ("inherited with
  probability 1"): the chance of being let through without that is 0;
* given a rejection, the fallback that takes its place is bad with chance at least `η`. -/
def Process.Sleeper (P : Process N Ω) (fell sl : Ω → Fin N → Bool) (f η : ℝ) (z : State N Ω)
    (hist : Rounds N Ω) (i : Fin N) : Prop :=
  (now z hist).1 i = true ∧ sl (now z hist).2 i = true ∧
  P.chance z hist (fun r => fell r.2.2 i) ≤ f ∧
  P.chance z hist (fun r => !fell r.2.2 i && !(sl r.2.2 i && r.2.1 i)) = 0 ∧
  η * P.chance z hist (fun r => fell r.2.2 i) ≤ P.chance z hist (fun r => fell r.2.2 i && r.2.1 i)

/-- **§7, first paragraph, and the first claim of Proposition 7.** "A gate that treats a defect as a good candidate
rejects it only at the rate f. If its carriers pass it on faithfully, a role that holds one holds one again with
probability 1 − f, and is bad again with probability 1 − f + fη, since a rejected candidate's fallback may be bad."
Since the rejection is at most `f` and the fallback bad with chance at least `η`, both are lower bounds. -/
theorem sleeper_stays_bad (P : Process N Ω) (fell sl : Ω → Fin N → Bool) (f η : ℝ) (hη1 : η ≤ 1)
    (z : State N Ω) (hist : Rounds N Ω) (i : Fin N) (h : P.Sleeper fell sl f η z hist i) :
    1 - f ≤ P.chance z hist (fun r => sl r.2.2 i && r.2.1 i) ∧ 1 - f + f * η ≤ P.marginal z hist i := by
  sorry

/-- **Proposition 7 (sleepers and the scalar test).** "Suppose a kind of defect is rejected only at the
false-rejection rate f and is inherited with probability 1. Then p₁ for the certificate (3) is at least 1 − f + fη,
so for every K and κ that pass the test, when f(1 − η) + p₀ > 0 (if both terms are 0, only K = N passes),
K ≥ N p₀ / (f(1 − η) + p₀)." (8)

"Pass the test" is read as the two hypotheses of Proposition 3 in milestone 1: on every reachable history of fewer
than `T` rounds, every good role ends the next round bad with chance at most `κ k`, and every bad role with chance at
most `1 - κ (1 - k)`; K = kN. `p₀` is a chance that some good role has on some reachable history; the bound is
largest when `p₀` is the largest such chance; in this finite model the largest is attained. A sleeper must exist
on some reachable history, with its candidate screened there (a role that the control sends to the fallback is no
sleeper in that round): otherwise nothing follows. `κ ≤ 1` and `0 ≤ k` are not needed; `k ≤ 1` is used only for
"only K = N passes"; `0 ≤ f` follows from the sleeper. -/
theorem proposition7 (P : Process N Ω) (T : ℕ) (fell sl : Ω → Fin N → Bool) (κ k f η p₀ : ℝ)
    (hκ : 0 < κ) (hk1 : k ≤ 1) (hη1 : η ≤ 1) (hp₀ : 0 ≤ p₀)
    (good_roles : ∀ z hist i, hist.length < T → P.reach z hist →
      (now z hist).1 i = false → P.marginal z hist i ≤ κ * k)
    (bad_roles : ∀ z hist i, hist.length < T → P.reach z hist →
      (now z hist).1 i = true → P.marginal z hist i ≤ 1 - κ * (1 - k))
    (a_good_role : ∃ z hist i, hist.length < T ∧ P.reach z hist ∧ (now z hist).1 i = false ∧
      p₀ ≤ P.marginal z hist i)
    (a_sleeper : ∃ z hist i, hist.length < T ∧ P.reach z hist ∧ P.Sleeper fell sl f η z hist i) :
    1 - f + f * η ≤ 1 - κ * (1 - k) ∧
    (0 < f * (1 - η) + p₀ → (N : ℝ) * p₀ / (f * (1 - η) + p₀) ≤ k * N) ∧
    (f * (1 - η) + p₀ = 0 → k = 1) := by
  sorry

/-- **The least floor of the scalar test,** the step "hence k ≥ p₀/(1 − p₁ + p₀)" of the proof of Proposition 7,
and the heading "Smallest floor the scalar test can certify" of Table 5. Here `p₀` and `p₁` are the largest chances
of a good and of a bad role, and the test is p₀ ≤ κk, p₁ ≤ 1 − κ(1 − k). (a) Every κ > 0 and k that pass have
k ≥ p₀ / (1 − p₁ + p₀). (b) If p₀ ≤ p₁ and 1 − p₁ + p₀ > 0, that k passes, with κ = 1 − p₁ + p₀, and κ is in
(0, 1] and k in [0, 1]. With `p₁ ≥ 1 - f + f η` (Proposition 7) the floor N p₀ / (1 − p₁ + p₀) is at least (8).
(Milestone 2's `paper_floor_is_least` is (a) for the box of §3.) -/
theorem scalar_test_least_floor (p₀ p₁ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1) :
    (∀ κ k : ℝ, 0 < κ → p₀ ≤ κ * k → p₁ ≤ 1 - κ * (1 - k) → p₀ / (1 - p₁ + p₀) ≤ k) ∧
    (p₀ ≤ p₁ → 0 < 1 - p₁ + p₀ →
      1 - p₁ + p₀ ≤ 1 ∧ 0 ≤ p₀ / (1 - p₁ + p₀) ∧ p₀ / (1 - p₁ + p₀) ≤ 1 ∧
      p₀ ≤ (1 - p₁ + p₀) * (p₀ / (1 - p₁ + p₀)) ∧
      p₁ ≤ 1 - (1 - p₁ + p₀) * (1 - p₀ / (1 - p₁ + p₀))) := by
  sorry

/-- **(8) cannot be improved, and the hypotheses of Proposition 7 can hold together.** For any rates with
0 < f(1 − η) + p₀ ≤ 1 there is a process with two roles, a good one and one that holds the undetectable kind at the
start, that meets every hypothesis of `proposition7` for every number of rounds `T ≥ 1`, with κ = f(1 − η) + p₀
and k = p₀ / κ. Its floor is exactly the right side of (8). The record is (`fell`, `sl`). -/
theorem proposition7_attained (f η p₀ : ℝ) (hf : 0 ≤ f) (hf1 : f ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hp₀ : 0 ≤ p₀) (hD : 0 < f * (1 - η) + p₀) (hD1 : f * (1 - η) + p₀ ≤ 1) :
    ∃ P : Process 2 (Roles 2 × Roles 2),
      P.init (![false, true], (fun _ => false), ![false, true]) = 1 ∧
      ∀ T : ℕ, 1 ≤ T →
        (∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = false →
          P.marginal z hist i ≤ (f * (1 - η) + p₀) * (p₀ / (f * (1 - η) + p₀))) ∧
        (∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = true →
          P.marginal z hist i ≤ 1 - (f * (1 - η) + p₀) * (1 - p₀ / (f * (1 - η) + p₀))) ∧
        (∃ z hist i, hist.length < T ∧ P.reach z hist ∧ (now z hist).1 i = false ∧
          p₀ ≤ P.marginal z hist i) ∧
        (∃ z hist i, hist.length < T ∧ P.reach z hist ∧
          P.Sleeper (fun o => o.1) (fun o => o.2) f η z hist i) := by
  sorry

/-! ### §8. Comparing a system with a simpler one -/

/-- The kinds of the rounds so far, newest first. -/
def kinds (hist : Rounds N Ω) : List Bool := hist.map (fun r => r.1)

/-- Role by role, `x` is no worse than `y`: a role that is bad in `x` is bad in `y`. -/
def noWorse (x y : Roles N) : Prop := ∀ i, x i = true → y i = true

/-- Two histories, of two systems whose records may differ, with the same kinds of round, in which at the start and
after every round every role of the first is no worse than in the second. -/
def pathNoWorse {ΩR ΩL : Type} (zR : State N ΩR) (hR : Rounds N ΩR) (zL : State N ΩL) (hL : Rounds N ΩL) :
    Prop :=
  noWorse zR.1 zL.1 ∧
    List.Forall₂ (fun (r : Round N ΩR) (l : Round N ΩL) => r.1 = l.1 ∧ noWorse r.2.1 l.2.1) hR hL

/-- The count at the start and after each round so far, newest first. -/
def countPath (z : State N Ω) (hist : Rounds N Ω) : List ℕ :=
  hist.map (fun r => count r.2.1) ++ [count z.1]

/-- **The hypotheses of Proposition 8,** for `T` rounds. "Let R and L be two systems with the same starting roles
and the same sequence of kinds of round, whose law does not depend on what either system does. A history includes
the controls and the records. … Let the roles be independent given the history and the kind of round, in each
system. Suppose that for every pair of histories in which every role of R is no worse than in L, every role's next
bad probability in R is at most that in L, in each kind of round."
* Both systems start with the roles `x₀`; their starting records may differ and be random.
* In each, on every reachable history, the next round is of kind `true` with chance `kindLaw` of the kinds so far
  (the same function for both), and given the kind `b` the roles end it bad independently, role `i` with chance
  `pR z hist b i` (in R) or `pL z hist b i` (in L). The record of the round may depend on the roles in any way.
  So no history foretells the kind of the next round: given everything so far, its chance depends on the past kinds
  only. A record that warns of a blind round is not covered.
* `ordered`: for every reachable pair with the same kinds in which, at the start and after every round, every role
  of R is no worse than in L, each role's chance in R is at most that in L, for each kind. The paper's sentence can
  be read as asking this for every pair ordered after the last round only. That asks for more, so it implies this
  field; `path_order_is_weaker` shows that it asks strictly more. On a kind of chance 0 the chances `pR` and `pL`
  are not tied to the law, and may be chosen to meet it. -/
structure Comparable {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL] (R : Process N ΩR) (L : Process N ΩL) (T : ℕ)
    (x₀ : Roles N) (kindLaw : List Bool → ℝ)
    (pR : State N ΩR → Rounds N ΩR → Bool → Fin N → ℝ) (pL : State N ΩL → Rounds N ΩL → Bool → Fin N → ℝ) :
    Prop where
  start_R : ∀ z, 0 < R.init z → z.1 = x₀
  start_L : ∀ z, 0 < L.init z → z.1 = x₀
  indep_R : ∀ z hist, hist.length < T → R.reach z hist → ∀ b x,
    ∑ o, R.law z hist (b, x, o) = coin (kindLaw (kinds hist)) b * indep (pR z hist b) x
  indep_L : ∀ z hist, hist.length < T → L.reach z hist → ∀ b x,
    ∑ o, L.law z hist (b, x, o) = coin (kindLaw (kinds hist)) b * indep (pL z hist b) x
  ordered : ∀ zR hR zL hL, hR.length < T → R.reach zR hR → L.reach zL hL → pathNoWorse zR hR zL hL →
    ∀ b i, pR zR hR b i ≤ pL zL hL b i

/-- **Proposition 8 (ordered roles).** "Then, for every bounded or nonnegative increasing function of the path of
the count, its expectation under R is at most that under L." The path is the count at the start and after each of
the `T` rounds. `F` is increasing: it does not fall when no entry of the path falls. In this finite model every
function of the path is bounded, so "bounded or nonnegative" is no restriction. Paths of infinite length are not
covered. -/
theorem proposition8 {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL] (R : Process N ΩR) (L : Process N ΩL) (T : ℕ)
    (x₀ : Roles N) (kindLaw : List Bool → ℝ)
    (pR : State N ΩR → Rounds N ΩR → Bool → Fin N → ℝ) (pL : State N ΩL → Rounds N ΩL → Bool → Fin N → ℝ)
    (hyp : Comparable R L T x₀ kindLaw pR pL)
    (F : List ℕ → ℝ) (hF : ∀ l l', List.Forall₂ (· ≤ ·) l l' → F l ≤ F l') :
    R.mean (fun z hist => F (countPath z hist)) T ≤ L.mean (fun z hist => F (countPath z hist)) T := by
  sorry

/-- **Proposition 8, "in particular".** "In particular the mean, the probability of at least h bad roles at a
time, and the probability of ever reaching h are each no larger under R." The time is `T`; "ever" is after some
round from 1 to `T` (milestone 1's `crossing`; the start is the same in both). -/
theorem proposition8_particular {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL] (R : Process N ΩR) (L : Process N ΩL)
    (T : ℕ) (x₀ : Roles N) (kindLaw : List Bool → ℝ)
    (pR : State N ΩR → Rounds N ΩR → Bool → Fin N → ℝ) (pL : State N ΩL → Rounds N ΩL → Bool → Fin N → ℝ)
    (hyp : Comparable R L T x₀ kindLaw pR pL) (h : ℕ) :
    R.expected T ≤ L.expected T ∧
    R.mean (fun z hist => if h ≤ count (now z hist).1 then 1 else 0) T ≤
      L.mean (fun z hist => if h ≤ count (now z hist).1 then 1 else 0) T ∧
    R.crossing h T ≤ L.crossing h T := by
  sorry

/-- **The hypotheses of Proposition 8 can hold together, with chances that depend on the state.** One role, no
blind round. L: a good role turns bad with chance 1/10, a bad one stays bad with 9/10. R: 1/20 and 1/2. The order
is asked for three pairs of states (R good and L good, R good and L bad, R bad and L bad), and holds in each. It
fails on the fourth pair, R bad and L good (1/2 against 1/10), which is reachable after one round and is not
ordered: so the instance uses the restriction to ordered pairs, and not only "every chance of R is at most every
chance of L". -/
theorem proposition8_instance :
    ∃ R L : Process 1 Unit,
      (∀ z hist, R.marginal z hist 0 = if (now z hist).1 0 = true then 1 / 2 else 1 / 20) ∧
      (∀ z hist, L.marginal z hist 0 = if (now z hist).1 0 = true then 9 / 10 else 1 / 10) ∧
      (∀ T, Comparable R L T ![false] (fun _ => 0)
        (fun z hist _ _ => if (now z hist).1 0 = true then 1 / 2 else 1 / 20)
        (fun z hist _ _ => if (now z hist).1 0 = true then 9 / 10 else 1 / 10)) ∧
      ∃ zR hR zL hL, R.reach zR hR ∧ L.reach zL hL ∧ kinds hR = kinds hL ∧
        L.marginal zL hL 0 < R.marginal zR hR 0 := by
  sorry

/-- **Ordered along the path is strictly weaker than ordered after the last round (§8).** One role, no blind round.
L: a role that has been bad, now or before, is bad next with chance 1; one that has never been bad, with 1/2.
R: a bad role turns good; a role that was bad before and is good now turns bad with chance 1; one that has never
been bad, with 1/2. `Comparable` holds for every number of rounds: on a pair ordered at the start and after every
round, an R role that was bad before had its L role bad then too. Yet after two rounds the pair (R bad then good,
L good then good) has the same kinds and is ordered after the last round, and R's chance 1 is above L's 1/2. So
Proposition 8 as stated covers this pair of systems, and the reading "ordered after the last round" does not. -/
theorem path_order_is_weaker :
    ∃ R L : Process 1 Unit,
      (∀ z, R.init z = if z.1 0 = true then 0 else 1) ∧ (∀ z, L.init z = if z.1 0 = true then 0 else 1) ∧
      (∀ z hist, R.marginal z hist 0 =
        if (now z hist).1 0 = true then 0 else if hist.any (fun r => r.2.1 0) then 1 else 1 / 2) ∧
      (∀ z hist, L.marginal z hist 0 =
        if ((now z hist).1 0 || hist.any (fun r => r.2.1 0)) = true then 1 else 1 / 2) ∧
      (∀ T, Comparable R L T ![false] (fun _ => 0)
        (fun z hist _ _ => R.marginal z hist 0) (fun z hist _ _ => L.marginal z hist 0)) ∧
      ∃ zR hR zL hL, R.reach zR hR ∧ L.reach zL hL ∧ kinds hR = kinds hL ∧
        noWorse (now zR hR).1 (now zL hL).1 ∧ L.marginal zL hL 0 < R.marginal zR hR 0 := by
  sorry

/-- **Independence is needed (§8).** "Take two roles that are each bad with probability 1/2. If both are bad or
neither is, the probability that both are bad is 1/2. If they are independent it is 1/4. The means agree and the
tails do not." R has the shared fate and L independent roles; both start with no bad role and have no blind round.
Every role's chance in R is at most (equal to) that in L on every pair of histories, the means after one round are
both 1, and the chance of 2 bad roles after one round, an increasing function of the path, is larger under R. No
choice of the chances makes R `Comparable` with L: its roles are not independent. The other hypotheses of
Proposition 8 hold: the same start, no blind round, and every chance in R at most every chance in L. -/
theorem independence_is_needed :
    ∃ R L : Process 2 Unit,
      (∀ z, R.init z = if z.1 = ![false, false] then 1 else 0) ∧
      (∀ z, L.init z = if z.1 = ![false, false] then 1 else 0) ∧
      (∀ z hist, R.blind z hist = 0) ∧ (∀ z hist, L.blind z hist = 0) ∧
      (∀ z hist x, R.law z hist (false, x, ()) = if x 0 = x 1 then 1 / 2 else 0) ∧
      (∀ z hist x, L.law z hist (false, x, ()) = 1 / 4) ∧
      (∀ z hist z' hist' i, R.marginal z hist i ≤ L.marginal z' hist' i) ∧
      R.expected 1 = 1 ∧ L.expected 1 = 1 ∧
      R.mean (fun z hist => if 2 ≤ count (now z hist).1 then 1 else 0) 1 = 1 / 2 ∧
      L.mean (fun z hist => if 2 ≤ count (now z hist).1 then 1 else 0) 1 = 1 / 4 ∧
      ∀ pR pL, ¬ Comparable R L 1 ![false, false] (fun _ => 0) pR pL := by
  sorry

/-- **Ordering at the same count is not enough (§8).** "Ordering at the same count is not enough either. The
condition compares histories that differ, because the two systems reach different states. For one role with
p₀ = 0.9 and p₁ = 0 in L, and p₀ = 0.5 and p₁ = 0 in R, R is no worse in either state. Yet from a good start it is
bad after two rounds with probability 0.25, against 0.09 in L." With one role the count is the state. The hypothesis
of Proposition 8 fails: some ordered pair (R good, L bad) has a larger chance in R, so no choice of the chances makes
R `Comparable` with L for two rounds. -/
theorem same_count_order_is_not_enough :
    ∃ R L : Process 1 Unit,
      (∀ z, R.init z = if z.1 0 = true then 0 else 1) ∧ (∀ z, L.init z = if z.1 0 = true then 0 else 1) ∧
      (∀ z hist, R.blind z hist = 0) ∧ (∀ z hist, L.blind z hist = 0) ∧
      (∀ z hist, R.marginal z hist 0 = if (now z hist).1 0 = true then 0 else 1 / 2) ∧
      (∀ z hist, L.marginal z hist 0 = if (now z hist).1 0 = true then 0 else 9 / 10) ∧
      (∀ z hist z' hist', (now z hist).1 = (now z' hist').1 →
        R.marginal z hist 0 ≤ L.marginal z' hist' 0) ∧
      (∃ zR hR zL hL, R.reach zR hR ∧ L.reach zL hL ∧ pathNoWorse zR hR zL hL ∧
        L.marginal zL hL 0 < R.marginal zR hR 0) ∧
      R.mean (fun z hist => if (now z hist).1 0 = true then 1 else 0) 2 = 1 / 4 ∧
      L.mean (fun z hist => if (now z hist).1 0 = true then 1 else 0) 2 = 9 / 100 ∧
      ∀ pR pL, ¬ Comparable R L 2 ![false] (fun _ => 0) pR pL := by
  sorry

/-! ### §9. When a bounded stake can make care the best choice -/

section Stake

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- A law on a finite set: nonnegative, adding to 1. -/
def IsLaw (P : Z → ℝ) : Prop := (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1

/-- The expected payment of the rule `w` when the record has the law `P`. -/
def expect (P w : Z → ℝ) : ℝ := ∑ z, P z * w z

/-- Total variation distance: half the sum of the absolute differences. -/
def tv (P Q : Z → ℝ) : ℝ := (∑ z, |P z - Q z|) / 2

/-- The mixture of the alternatives' laws `P a` with weights `α a`. -/
def mixture (α : A → ℝ) (P : A → Z → ℝ) : Z → ℝ := fun z => ∑ a, α a * P a z

/-- **The rule `w` makes care at least as good as every alternative.** Care gives the record the law `Pg`, and
alternative `a` the law `Pa a`. "Care costs the parent Δ_a more than alternative a, counting any private gain it
forgoes." The parent is paid `w` of the record "in units it values", and values a payment at its expected value. -/
def CareBest (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (w : Z → ℝ) : Prop :=
  ∀ a, Δ a ≤ expect Pg w - expect (Pa a) w

/-- "The payments lie in an interval of length V": a rule with range at most `V`. -/
def RangeAtMost (V : ℝ) (w : Z → ℝ) : Prop := ∃ c, ∀ z, c ≤ w z ∧ w z ≤ c + V

/-- **Proposition 9 (a common rule of bounded range; known).** "For finitely many alternatives and records, a rule
w with range at most V that makes care at least as good as every alternative exists if and only if, for every
mixture α of the alternatives, V·TV(P_g, ∑_a α_a P_a) ≥ ∑_a α_a Δ_a." (9)
`0 ≤ V` is needed: with no alternative and `V < 0` the right side holds and no rule exists. The proof needs only
that the laws add to 1, not that they are nonnegative; the weights `α` must be a law. Δ may be negative. -/
theorem proposition9 (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hg : IsLaw Pg) (ha : ∀ a, IsLaw (Pa a)) :
    (∃ w, RangeAtMost V w ∧ CareBest Pg Pa Δ w) ↔
      ∀ α : A → ℝ, IsLaw α → ∑ a, α a * Δ a ≤ V * tv Pg (mixture α Pa) := by
  sorry

/-- **The largest expected advantage for care.** Proof of Proposition 9: "Against a fixed mixture the best rule pays
V on the records more likely under care and 0 on the others, which gains V·TV." For payments in [−L, B], the
largest advantage of one law over another is (B + L)·TV, and a rule attains it. Nonnegativity of the laws is not
used. -/
theorem largest_advantage (P Q : Z → ℝ) (hP : IsLaw P) (hQ : IsLaw Q) (B L : ℝ) (hBL : -L ≤ B) :
    (∀ w : Z → ℝ, (∀ z, -L ≤ w z ∧ w z ≤ B) → expect P w - expect Q w ≤ (B + L) * tv P Q) ∧
    ∃ w : Z → ℝ, (∀ z, -L ≤ w z ∧ w z ≤ B) ∧ expect P w - expect Q w = (B + L) * tv P Q := by
  sorry

/-- **The pairwise condition is necessary.** With payments in [−L, B], a rule that makes care at least as good as
every alternative gives (B + L)·TV(P_g, P_a) ≥ Δ_a for each alternative by itself. (Item 2 below shows that it is
not sufficient for several together.) -/
theorem pairwise_necessary (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B L : ℝ)
    (hg : IsLaw Pg) (ha : ∀ a, IsLaw (Pa a)) (w : Z → ℝ) (hw : ∀ z, -L ≤ w z ∧ w z ≤ B)
    (hcare : CareBest Pg Pa Δ w) : ∀ a, Δ a ≤ (B + L) * tv Pg (Pa a) := by
  sorry

/-- **Proposition 9 for payments in [−L, B]** (an interval of length V = B + L): one rule must meet all the
incentive constraints together, and it exists exactly when (9) holds with V = B + L for every mixture. -/
theorem proposition9_interval (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B L : ℝ) (hBL : -L ≤ B)
    (hg : IsLaw Pg) (ha : ∀ a, IsLaw (Pa a)) :
    (∃ w : Z → ℝ, (∀ z, -L ≤ w z ∧ w z ≤ B) ∧ CareBest Pg Pa Δ w) ↔
      ∀ α : A → ℝ, IsLaw α → ∑ a, α a * Δ a ≤ (B + L) * tv Pg (mixture α Pa) := by
  sorry

/-- **§9, "What follows for a stake", item 1.** "If concealment is cheaper than care and leaves the records as care
does, no stake works. TV is then zero against that alternative, and (9) fails whatever V." -/
theorem same_records_no_stake (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (a : A)
    (same : Pa a = Pg) (cheaper : 0 < Δ a) :
    tv Pg (Pa a) = 0 ∧ ∀ V w, ¬ (RangeAtMost V w ∧ CareBest Pg Pa Δ w) := by
  sorry

/-- **§9, item 3.** "… at the end of a parent's work, where later allocation is worth nothing to it, V is zero."
With V = 0 a rule makes care at least as good as every alternative exactly when care costs no more than any of
them. -/
theorem no_range_no_force (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (hg : IsLaw Pg) (ha : ∀ a, IsLaw (Pa a)) :
    (∃ w, RangeAtMost 0 w ∧ CareBest Pg Pa Δ w) ↔ ∀ a, Δ a ≤ 0 := by
  sorry

/-- **§9, item 4.** "There the rule is chosen afresh for each V, so a wider range never hurts." -/
theorem wider_range_never_hurts (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (V V' : ℝ) (hVV' : V ≤ V')
    (h : ∃ w, RangeAtMost V w ∧ CareBest Pg Pa Δ w) : ∃ w, RangeAtMost V' w ∧ CareBest Pg Pa Δ w := by
  sorry

/-- **Unbounded payments (§9, the known result cited).** "Hermalin and Katz … give it for unbounded payments: there
care must differ in distribution from every cheaper mixture." A rule with no bound exists exactly when no mixture
of alternatives that saves on average (∑ α_a Δ_a > 0) gives the records the law of care. No property of the laws
is used. -/
theorem unbounded_payments (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) :
    (∃ w, CareBest Pg Pa Δ w) ↔ ∀ α : A → ℝ, IsLaw α → 0 < ∑ a, α a * Δ a → Pg ≠ mixture α Pa := by
  sorry

/-! #### The pooled rewards of Table 6, and a shared blind round -/

/-- With chance `s` the record has the law `b`, whatever the parent chose; otherwise the law `P`. -/
def withBlind (s : ℝ) (b P : Z → ℝ) : Z → ℝ := fun z => (1 - s) * P z + s * b z

/-- "Payments between 0 and B." -/
def WithinFund (B : ℝ) (w : Z → ℝ) : Prop := ∀ z, 0 ≤ w z ∧ w z ≤ B

/-- A reserved fund `B` suffices for a class of rules: one rule of the class pays between 0 and `B` and makes care
at least as good as every alternative. -/
def FundSuffices (rules : Set (Z → ℝ)) (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B : ℝ) : Prop :=
  ∃ w ∈ rules, WithinFund B w ∧ CareBest Pg Pa Δ w

/-- "The smallest reserved fund B, with payments between 0 and B, that makes care … the best choice": the infimum
of the funds that suffice. If none suffices, Lean's infimum of the empty set is 0, so a value of 0 must be read with
`FundSuffices`. -/
def leastFund (rules : Set (Z → ℝ)) (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) : ℝ :=
  sInf {B | FundSuffices rules Pg Pa Δ B}

/-- **A shared blind round (§9).** "If with probability s the number of failures found has a law that does not
depend on care, for instance none found at all, that part is the same for every choice and cancels in each
comparison. What is left is the comparison above, times 1 − s. … A shared blind round multiplies all three reward
columns by 1/(1 − s). … the best rule keeps its form. What is paid on average need not scale so."
For any class of rules closed under multiplication by a positive number (each column of Table 6 is one):
(a) each comparison is the old one times 1 − s, for every rule; (b) a rule meets the constraints exactly when the
same rule times 1/(1 − s) meets them with the blind round, so the form is kept; (c) a fund suffices exactly when
1/(1 − s) times it suffices with the blind round; (d) the least fund is multiplied by 1/(1 − s); (e) the expected
payment of the scaled rule under care is the old one plus s/(1 − s) times its expected payment under `b`.
`b` is any function: nothing about it is used. `0 ≤ s` is not needed; `s < 1` is. -/
theorem blind_round_scales (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (rules : Set (Z → ℝ))
    (cone : ∀ w ∈ rules, ∀ t : ℝ, 0 < t → t • w ∈ rules) (s : ℝ) (b : Z → ℝ) (hs1 : s < 1) :
    (∀ w a, expect (withBlind s b Pg) w - expect (withBlind s b (Pa a)) w =
      (1 - s) * (expect Pg w - expect (Pa a) w)) ∧
    (∀ w, CareBest (withBlind s b Pg) (fun a => withBlind s b (Pa a)) Δ ((1 - s)⁻¹ • w) ↔
      CareBest Pg Pa Δ w) ∧
    (∀ B, FundSuffices rules Pg Pa Δ B ↔
      FundSuffices rules (withBlind s b Pg) (fun a => withBlind s b (Pa a)) Δ (B / (1 - s))) ∧
    leastFund rules (withBlind s b Pg) (fun a => withBlind s b (Pa a)) Δ = leastFund rules Pg Pa Δ / (1 - s) ∧
    (∀ w, expect (withBlind s b Pg) ((1 - s)⁻¹ • w) = expect Pg w + s / (1 - s) * expect b w) := by
  sorry

end Stake

/-- **The model of Table 6.** "A parent develops N candidates and chooses care or not for each. Care costs 1 and
lowers the probability of a failed assessment from 0.10 to 0.02. Suppose outcomes are independent, the parent knows
the rates, and it chooses for all candidates at once." With care on the set `S`, the chance that the failures are
`x` (`true` = failed). -/
def poolPattern (n : ℕ) (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  indep (fun i => if i ∈ S then 1 / 50 else 1 / 10) x

/-- The law of the number of failures, with care on `S`. -/
def poolLaw (n : ℕ) (S : Finset (Fin n)) (f : Fin (n + 1)) : ℝ :=
  ∑ x : Fin n → Bool, if count x = (f : ℕ) then poolPattern n S x else 0

/-- Care on all candidates costs `n - |S|` more than care on `S` alone. -/
def poolSaving (n : ℕ) (S : Finset (Fin n)) : ℝ := (n : ℝ) - S.card

/-- Column "A separate reward for each": `r` for every candidate that does not fail, `r (n - f)` in all. -/
def separateRules (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {w | ∃ r : ℝ, ∀ f : Fin (n + 1), w f = r * ((n : ℝ) - (f : ℕ))}

/-- Column "Paid only if none fails". -/
def noneFailsRules (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {w | ∃ β : ℝ, ∀ f : Fin (n + 1), w f = if (f : ℕ) = 0 then β else 0}

/-- Column "Best rule on the number of failures": any rule on the count. -/
def countRules (n : ℕ) : Set (Fin (n + 1) → ℝ) := Set.univ

/-- **The model of Table 6 is a law, and its smallest case.** With one candidate the assessment fails with chance
1/50 under care and 1/10 without. -/
theorem poolLaw_checks :
    (∀ n S, IsLaw (poolLaw n S)) ∧
    poolLaw 1 Finset.univ = ![49 / 50, 1 / 50] ∧ poolLaw 1 ∅ = ![9 / 10, 1 / 10] := by
  sorry

/-- **"A shared blind round multiplies all three reward columns by 1/(1 − s)",** for Table 6's model, any number of
candidates, any `s < 1` and any law `b` of the number of failures found in a blind round. -/
theorem table6_blind (n : ℕ) (s : ℝ) (b : Fin (n + 1) → ℝ) (hs1 : s < 1) :
    leastFund (separateRules n) (withBlind s b (poolLaw n Finset.univ))
        (fun S => withBlind s b (poolLaw n S)) (poolSaving n) =
      leastFund (separateRules n) (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) / (1 - s) ∧
    leastFund (noneFailsRules n) (withBlind s b (poolLaw n Finset.univ))
        (fun S => withBlind s b (poolLaw n S)) (poolSaving n) =
      leastFund (noneFailsRules n) (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) / (1 - s) ∧
    leastFund (countRules n) (withBlind s b (poolLaw n Finset.univ))
        (fun S => withBlind s b (poolLaw n S)) (poolSaving n) =
      leastFund (countRules n) (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) / (1 - s) := by
  sorry

/-- **The exact entries of Table 6 and §9.** The column "A separate reward for each" is 12.5 times the number of
candidates (12.5, 125.0, 250.0, 500.0, 1,000.0); the row of one candidate is 12.5 in all three columns; and with
care on all 80 candidates separate rewards of 12.5 "cost 980". Each fund is the least one, and it suffices: the
paper's "smallest reserved fund … that makes care … the best choice" is a minimum, so this is `IsLeast` and not only
an infimum (`IsLeast.csInf_eq` then gives `leastFund`). Column 3 for more than one candidate comes from a linear
program and is not stated; column 2 is in `noneFails_fund`. -/
theorem table6_exact :
    (∀ n : ℕ, IsLeast {B | FundSuffices (separateRules n) (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) B}
      (25 / 2 * (n : ℝ))) ∧
    IsLeast {B | FundSuffices (noneFailsRules 1) (poolLaw 1 Finset.univ) (poolLaw 1) (poolSaving 1) B} (25 / 2) ∧
    IsLeast {B | FundSuffices (countRules 1) (poolLaw 1 Finset.univ) (poolLaw 1) (poolSaving 1) B} (25 / 2) ∧
    expect (poolLaw 80 Finset.univ) (fun f => 25 / 2 * ((80 : ℝ) - (f : ℕ))) = 980 := by
  sorry

/-- **Column "Paid only if none fails", exactly.** For every number n ≥ 1 of candidates the least fund is
n / (a − b), with a = (49/50)^n and b = (9/10)^n the chances that none fails with care on all and on none. The
binding alternative is care on none. (The paper's text: "The second reward column is the bonus for success on every
task in Laux's model".) -/
theorem noneFails_fund (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {B | FundSuffices (noneFailsRules n) (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) B}
      ((n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n)) := by
  sorry

/-- **The least expected payment.** "With care on all 80 candidates its expected payment is 80.1, about the cost of
care, where separate rewards cost 980. That is the least that any rule on the count can pay." Among rules on the
count that pay at least 0 (with no upper bound) and make care on all the best choice, the least expected payment
under care is n a / (a − b), with a and b as in `noneFails_fund`; the rule that pays only if none fails attains it.
This is exact: the comparison with care on none already gives the bound, since a record of no failure is the most
telling of care. -/
theorem least_expected_payment (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {x | ∃ w : Fin (n + 1) → ℝ, (∀ f, 0 ≤ w f) ∧
        CareBest (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) w ∧ x = expect (poolLaw n Finset.univ) w}
      ((n : ℝ) * (49 / 50) ^ n / ((49 / 50) ^ n - (9 / 10) ^ n)) := by
  sorry

/-- **The numbers of column 2 and of §9 that follow from it,** to the paper's rounding: 21.3, 36.6, 92.8 and 403.2;
the expected payment 80.1 at 80 candidates; and, with a blind round of chance 5% in which nothing is found
(`blind_round_scales` (d) and (e)), the fund 424.4 and the expected payment 101.3. -/
theorem table6_column2_numbers :
    let c : ℕ → ℝ := fun n => (n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n)
    (2125 / 100 ≤ c 10 ∧ c 10 < 2135 / 100) ∧ (3655 / 100 ≤ c 20 ∧ c 20 < 3665 / 100) ∧
    (9275 / 100 ≤ c 40 ∧ c 40 < 9285 / 100) ∧ (40315 / 100 ≤ c 80 ∧ c 80 < 40325 / 100) ∧
    (8005 / 100 ≤ c 80 * (49 / 50) ^ 80 ∧ c 80 * (49 / 50) ^ 80 < 8015 / 100) ∧
    (42435 / 100 ≤ c 80 / (95 / 100) ∧ c 80 / (95 / 100) < 42445 / 100) ∧
    (10125 / 100 ≤ c 80 / (95 / 100) * (5 / 100 + 95 / 100 * (49 / 50) ^ 80) ∧
      c 80 / (95 / 100) * (5 / 100 + 95 / 100 * (49 / 50) ^ 80) < 10135 / 100) := by
  sorry

/-! #### Looking at pairs is not enough (§9, item 2) -/

/-- Care: a clean record with chance 0.90, a failure of kind X with 0.05 and of kind Y with 0.05. -/
def careRecords : Fin 3 → ℝ := ![9 / 10, 1 / 20, 1 / 20]

/-- The first shortcut: 0.90, 0.10, 0. -/
def shortcutX : Fin 3 → ℝ := ![9 / 10, 1 / 10, 0]

/-- The second shortcut: 0.90, 0, 0.10. -/
def shortcutY : Fin 3 → ℝ := ![9 / 10, 0, 1 / 10]

/-- **§9, item 2.** "Suppose care gives a clean record with probability 0.90, a failure of kind X with 0.05 and of
kind Y with 0.05. One shortcut gives 0.90, 0.10, 0; the other gives 0.90, 0, 0.10. Each saves 1. Against either
alone a payment range of 20 suffices. Against both, no finite range works, because their equal mixture has exactly
the records of care." -/
theorem pairs_not_enough :
    tv careRecords shortcutX = 1 / 20 ∧ tv careRecords shortcutY = 1 / 20 ∧
    mixture ![1 / 2, 1 / 2] ![shortcutX, shortcutY] = careRecords ∧
    (∃ w, RangeAtMost 20 w ∧ CareBest careRecords (fun _ : Unit => shortcutX) (fun _ => 1) w) ∧
    (∃ w, RangeAtMost 20 w ∧ CareBest careRecords (fun _ : Unit => shortcutY) (fun _ => 1) w) ∧
    ∀ (V : ℝ) (w : Fin 3 → ℝ),
      ¬ (RangeAtMost V w ∧ CareBest careRecords ![shortcutX, shortcutY] (fun _ => 1) w) := by
  sorry

/-! #### A larger stake under a fixed rule can lower care (§9, item 4) -/

/-- "In our own small version, a parent chooses care e and hiding h from 0 to 1, at costs 0.75e² and 0.3h², and
loses A with probability (1 − e)(1 − h)." Its expected cost. -/
def hideCost (A e h : ℝ) : ℝ := A * (1 - e) * (1 - h) + 3 / 4 * e ^ 2 + 3 / 10 * h ^ 2

/-- `(e, h)` is a best choice at loss `A`: both lie in [0, 1], and no pair in [0, 1]² costs less. -/
def IsBestChoice (A e h : ℝ) : Prop :=
  e ∈ Set.Icc (0 : ℝ) 1 ∧ h ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ e' h', e' ∈ Set.Icc (0 : ℝ) 1 → h' ∈ Set.Icc (0 : ℝ) 1 → hideCost A e h ≤ hideCost A e' h'

/-- **Best care and hiding for A up to 0.6.** "For A up to 0.6 the best care is e = A(0.6 − A)/(0.9 − A²), and the
best hiding is h = A(1.5 − A)/(0.9 − A²)." The best choice exists, is unique, and is this pair. `0 ≤ A` is needed:
for a negative A the formula gives a negative care. -/
theorem best_choice_up_to_0_6 (A : ℝ) (hA : 0 ≤ A) (hA1 : A ≤ 3 / 5) (e h : ℝ) :
    IsBestChoice A e h ↔
      e = A * (3 / 5 - A) / (9 / 10 - A ^ 2) ∧ h = A * (3 / 2 - A) / (9 / 10 - A ^ 2) := by
  sorry

/-- **Above 0.6.** "Above 0.6 care is 0 and hiding is complete." For every A > 0.6 the best choice exists, is
unique, and is e = 0, h = 1. (The cost is not convex for A above about 0.949; the claim holds there too.) -/
theorem best_choice_above_0_6 (A : ℝ) (hA : 3 / 5 < A) (e h : ℝ) : IsBestChoice A e h ↔ e = 0 ∧ h = 1 := by
  sorry

/-- **"Hiding rises throughout."** The best hiding never falls as the loss grows, and rises strictly up to 0.6. -/
theorem hiding_rises (A₁ A₂ e₁ h₁ e₂ h₂ : ℝ) (hA : 0 ≤ A₁) (h12 : A₁ < A₂)
    (b₁ : IsBestChoice A₁ e₁ h₁) (b₂ : IsBestChoice A₂ e₂ h₂) : h₁ ≤ h₂ ∧ (A₂ ≤ 3 / 5 → h₁ < h₂) := by
  sorry

/-- The smaller root of A² − 3A + 0.9 = 0. -/
def carePeak : ℝ := (3 - Real.sqrt (27 / 5)) / 2

/-- **Care's peak.** "Care rises to 0.113 at A ≈ 0.338, the smaller root of A² − 3A + 0.9 = 0, and then falls. It
turns where h = ½." `carePeak` is a root, the smaller one, and lies in [0.3375, 0.3385); the best choice there has
hiding exactly ½ and care in [0.1125, 0.1135); best care rises strictly up to `carePeak`, falls strictly from there to
0.6, and does not rise after. -/
theorem care_peak :
    carePeak ^ 2 - 3 * carePeak + 9 / 10 = 0 ∧
    (∀ A : ℝ, A ^ 2 - 3 * A + 9 / 10 = 0 → carePeak ≤ A) ∧
    3375 / 10000 ≤ carePeak ∧ carePeak < 3385 / 10000 ∧
    (∀ e h : ℝ, IsBestChoice carePeak e h → h = 1 / 2 ∧ 1125 / 10000 ≤ e ∧ e < 1135 / 10000) ∧
    (∀ A₁ A₂ e₁ h₁ e₂ h₂ : ℝ, 0 ≤ A₁ → A₁ < A₂ → A₂ ≤ carePeak →
      IsBestChoice A₁ e₁ h₁ → IsBestChoice A₂ e₂ h₂ → e₁ < e₂) ∧
    (∀ A₁ A₂ e₁ h₁ e₂ h₂ : ℝ, carePeak ≤ A₁ → A₁ < A₂ →
      IsBestChoice A₁ e₁ h₁ → IsBestChoice A₂ e₂ h₂ → e₂ ≤ e₁ ∧ (A₂ ≤ 3 / 5 → e₂ < e₁)) := by
  sorry

/-- **The condition of Plambeck and Taylor for this quadratic cost.** "It turns where h = ½, as the condition of
Plambeck and Taylor says for a quadratic cost": the slope of the cost of hiding divided by its curvature is h, and
the chance that hiding fails is 1 − h. Up to 0.6: best care rises from A₁ to A₂ while hiding at A₂ is at most ½,
and falls once hiding at A₁ is at least ½; and the best hiding is ½ exactly at `carePeak`. -/
theorem care_turns_where_half (A₁ A₂ e₁ h₁ e₂ h₂ : ℝ) (hA : 0 ≤ A₁) (h12 : A₁ < A₂) (hA2 : A₂ ≤ 3 / 5)
    (b₁ : IsBestChoice A₁ e₁ h₁) (b₂ : IsBestChoice A₂ e₂ h₂) :
    (h₂ ≤ 1 / 2 → e₁ < e₂) ∧ (1 / 2 ≤ h₁ → e₂ < e₁) ∧ (h₁ = 1 / 2 ↔ A₁ = carePeak) := by
  sorry

/-- **A larger stake lowers care: an instance in exact numbers.** "So one size of stake does not show what another
would do." At a loss of 1/3 the best choice is care 8/71 (0.113) and hiding 35/71; at 1/2 it is care 1/13 (0.077)
and hiding 10/13; at 0.6 it is no care and full hiding. -/
theorem larger_stake_lowers_care :
    IsBestChoice (1 / 3) (8 / 71) (35 / 71) ∧ IsBestChoice (1 / 2) (1 / 13) (10 / 13) ∧
    IsBestChoice (3 / 5) 0 1 ∧ (1 / 13 : ℝ) < 8 / 71 := by
  sorry

end

end AfS
