/-
Answering for Successors II: statements of milestone 2 (a certificate checker), 2 December 2026. Adopted.
The model is the text of milestone 1 (Statements.lean, reviewed in REVIEW_OF_STATEMENTS.md, 69ef9373...). These statements
were reviewed in REVIEW_OF_M2.md and BLIND_READ_M2_2026-12-02.md.
EVERY PROOF IS OPEN HERE (`sorry`). What is proved is in Proofs_M2_final.lean.

How the paper's model is represented.
* Time is counted in completed rounds. The start is time 0 and is random.
* After each round the state is the N roles (true = bad) and a record from a finite type. The record may
  hold what the gate rejected, what a study measured, what is hidden from the controller, and the control
  chosen for the next round. "For every reachable history" therefore includes "for every control that may
  be chosen". What the controller sees is not modeled, because every statement holds whatever it sees.
* `law z hist` is the law of the next round given the start and all rounds so far. It is any such function.
* "Blind" is a label on a round. Milestone 1 neither uses nor states that a blind gate detects nothing. In the law
  of events of milestone 2 (`eventLaw`), a blind round turns down no bad candidate.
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


/-! ## Milestone 2: a certificate checker -/

/-- The six rates of one role in one round, in this order: `0` μ (a good parent's candidate is bad),
`1` ν (a bad parent's candidate is good), `2` d (detection outside blind rounds), `3` f (false rejection),
`4` η (the fallback is bad), `5` s (the next round is blind, given the history). -/
abbrev Rates (K : Type) := Fin 6 → K

/-- The chance that the candidate is bad, by the parent: `x = true` is a bad parent. -/
def candBad {K : Type} [Field K] (x : Bool) (v : Rates K) : K := if x = true then 1 - v 1 else v 0

/-- The lifecycle law (1) of the paper for a gate that detects with chance `d`. -/
def lifecycle {K : Type} [Field K] (x : Bool) (v : Rates K) (d : K) : K :=
  candBad x v * (1 - d) + candBad x v * d * v 4 + (1 - candBad x v) * v 3 * v 4

/-- The chance that the role ends the next round bad, averaged over its kind: a blind round has chance
`s` and detects nothing, and it rejects a good candidate at `f` like any other round. -/
def badNext {K : Type} [Field K] (x : Bool) (v : Rates K) : K :=
  (1 - v 5) * lifecycle x v (v 2) + v 5 * lifecycle x v 0

/-- Expected useful work of the role in the next round, averaged over its kind: 1 for a good candidate
let through, `w` for a good fallback, 0 for a bad configuration. -/
def workNext {K : Type} [Field K] (w : K) (x : Bool) (v : Rates K) : K :=
  (1 - v 5) * ((1 - candBad x v) * (1 - v 3) + ((1 - candBad x v) * v 3 + candBad x v * v 2) * (1 - v 4) * w)
  + v 5 * ((1 - candBad x v) * (1 - v 3) + (1 - candBad x v) * v 3 * (1 - v 4) * w)

/-- A certificate: a box of rates with rational ends, the claimed κ and k of (3), the value `w` of a good
fallback, and the claimed least work of a role with a good (`W0`) and a bad (`W1`) parent. -/
structure Cert where
  lo : Rates ℚ
  hi : Rates ℚ
  κ : ℚ
  k : ℚ
  w : ℚ
  W0 : ℚ
  W1 : ℚ

/-- A corner of the box: for each rate, its upper end where `c i` is true. -/
def Cert.corner (C : Cert) (c : Fin 6 → Bool) : Rates ℚ := fun i => if c i = true then C.hi i else C.lo i

/-- What the checker tests, in rational arithmetic: the ends are in order and in [0, 1], the constants are
in range, and at each of the 64 corners the two inequalities (3) and the two claims on work hold. -/
def Cert.Valid (C : Cert) : Prop :=
  (∀ i, 0 ≤ C.lo i ∧ C.lo i ≤ C.hi i ∧ C.hi i ≤ 1) ∧
  (0 < C.κ ∧ C.κ ≤ 1 ∧ 0 ≤ C.k ∧ C.k ≤ 1 ∧ 0 ≤ C.w ∧ C.w ≤ 1 ∧ C.W1 ≤ C.W0) ∧
  ∀ c : Fin 6 → Bool,
    badNext false (C.corner c) ≤ C.κ * C.k ∧ badNext true (C.corner c) ≤ 1 - C.κ * (1 - C.k) ∧
    C.W0 ≤ workNext C.w false (C.corner c) ∧ C.W1 ≤ workNext C.w true (C.corner c)

instance (C : Cert) : Decidable C.Valid := by unfold Cert.Valid; infer_instance

/-- The checker. It runs. -/
def Cert.check (C : Cert) : Bool := decide C.Valid

/-- The rates lie in the box. -/
def Cert.inBox (C : Cert) (v : Rates ℝ) : Prop := ∀ i, (C.lo i : ℝ) ≤ v i ∧ v i ≤ (C.hi i : ℝ)

/-- **Acceptance is sound for every rate in the box,** and not only at the corners. -/
theorem check_sound (C : Cert) (h : C.check = true) (v : Rates ℝ) (hv : C.inBox v) :
    badNext false v ≤ C.κ * C.k ∧ badNext true v ≤ 1 - C.κ * (1 - C.k) ∧
    (C.W0 : ℝ) ≤ workNext (C.w : ℝ) false v ∧ (C.W1 : ℝ) ≤ workNext (C.w : ℝ) true v := by
  sorry

/-- **What an accepted certificate buys for the count.** Suppose that on every reachable history every role
ends the next round bad with a chance at most `badNext` at SOME rates in the box, which may differ between
roles and histories and may depend on everything that has happened. Then the bound of Proposition 3 holds. -/
theorem accepted_count (C : Cert) (h : C.check = true) (P : Process N Ω) (T : ℕ) (b₀ : ℝ)
    (start : P.expected 0 ≤ b₀)
    (rates : ∀ z hist i, hist.length < T → P.reach z hist →
      ∃ v : Rates ℝ, C.inBox v ∧ P.marginal z hist i ≤ badNext ((now z hist).1 i) v) :
    P.expected T ≤ C.k * N + (b₀ - C.k * N) * (1 - C.κ) ^ T := by
  sorry

/-- Expected value, `n` rounds from now, of a quantity `g` that may depend on the whole history. -/
def Process.meanFrom (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) :
    ℕ → Rounds N Ω → ℝ
  | 0, hist => g z hist
  | n + 1, hist => ∑ r, P.law z hist r * P.meanFrom g z n (r :: hist)

/-- Expected value of `g` after `T` rounds. -/
def Process.mean (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (T : ℕ) : ℝ :=
  ∑ z, P.init z * P.meanFrom g z T []

/-- **Expected work, with `work` a free function not tied to the process: not cited (REVIEW_OF_M2.md, section 1.1).** `work z hist`
is the expected useful work of the NEXT round given the history, summed over the roles. Suppose that it is at
least the sum of `workNext` at rates in the box, and that the count's rates are as in `accepted_count`. Then the
expected work of round `T + 1` is at least `N W₀ - (W₀ - W₁) m_T`, with `m_T` the bound on the expected count
after `T` rounds. Both are expectations: nothing is said of one run. -/
theorem accepted_work (C : Cert) (h : C.check = true) (P : Process N Ω) (T : ℕ) (b₀ : ℝ)
    (work : State N Ω → Rounds N Ω → ℝ)
    (start : P.expected 0 ≤ b₀)
    (rates : ∀ z hist i, hist.length < T → P.reach z hist →
      ∃ v : Rates ℝ, C.inBox v ∧ P.marginal z hist i ≤ badNext ((now z hist).1 i) v)
    (works : ∀ z hist, hist.length = T → P.reach z hist →
      ∃ v : Fin N → Rates ℝ, (∀ i, C.inBox (v i)) ∧
        ∑ i, workNext (C.w : ℝ) ((now z hist).1 i) (v i) ≤ work z hist) :
    N * (C.W0 : ℝ) - ((C.W0 : ℝ) - C.W1) * (C.k * N + (b₀ - C.k * N) * (1 - C.κ) ^ T) ≤ P.mean work T := by
  sorry

/-- The paper's box of section 3: μ in [0.015, 0.025], ν in [0.15, 0.25], d in [0.88, 0.92],
f in [0.015, 0.025], η in [0.005, 0.015], s in [0.03, 0.07], a good fallback worth 0.75. -/
def paperCert : Cert where
  lo := ![15/1000, 15/100, 88/100, 15/1000, 5/1000, 3/100]
  hi := ![25/1000, 25/100, 92/100, 25/1000, 15/1000, 7/100]
  κ := 840361675/1000000000
  k := 208501/33614467
  w := 3/4
  W0 := 983/1000
  W1 := 662/1000

/-- The checker accepts the paper's certificate. With 100 roles its floor is 20850100/33614467 (0.6203),
and from 25 bad roles the bound after five rounds is below 0.6229. -/
theorem paper_certificate :
    paperCert.check = true ∧ (paperCert.k * 100 = 20850100/33614467) ∧
    paperCert.k * 100 + (25 - paperCert.k * 100) * (1 - paperCert.κ) ^ 5 < 6229/10000 := by
  sorry

/-- The checker can say no: the same box with a floor of a tenth of that size is refused. -/
theorem paper_certificate_refused : ({ paperCert with k := 208501/336144670 } : Cert).check = false := by
  sorry

/-! ### Block A. Where the two formulas come from -/

/-- A chance `p` of `true`. -/
def coin {K : Type} [Field K] (p : K) (b : Bool) : K := if b = true then p else 1 - p

/-- What happens to one role in one round: the round is blind, the candidate is bad, the gate turns it down,
the fallback is bad (drawn also where it is not used). -/
abbrev Events := Bool × Bool × Bool × Bool

/-- The law of these events given the parent. The gate turns down a bad candidate with chance `d` outside blind
rounds and never in one, and a good candidate with chance `f` in both. The fallback's rate is the same after
either kind of rejection, and all rates but `d` are the same in both kinds of round. -/
def eventLaw {K : Type} [Field K] (x : Bool) (v : Rates K) (e : Events) : K :=
  coin (v 5) e.1 * coin (candBad x v) e.2.1 *
    coin (if e.2.1 = true then (if e.1 = true then 0 else v 2) else v 3) e.2.2.1 * coin (v 4) e.2.2.2

/-- The role ends bad: a bad fallback after a rejection, a bad candidate otherwise. -/
def endsBad (e : Events) : Bool := if e.2.2.1 = true then e.2.2.2 else e.2.1

/-- Useful work of a role in a round: 0 if it ends bad, `w` if it holds a good fallback, 1 if it holds a good
new candidate. -/
def roleWork {K : Type} [Field K] (w : K) (bad fell : Bool) : K :=
  if bad = true then 0 else if fell = true then w else 1

/-- **Proposition 1, averaged over the kind of round, with useful work.** `badNext` and `workNext` are the chance
of a bad role and the expected useful work under `eventLaw`. -/
theorem role_law {K : Type} [Field K] (w : K) (x : Bool) (v : Rates K) :
    ∑ e, eventLaw x v e = 1 ∧
    (∑ e, if endsBad e = true then eventLaw x v e else 0) = badNext x v ∧
    ∑ e, eventLaw x v e * roleWork w (endsBad e) e.2.2.1 = workNext w x v := by
  sorry

/-- The second form of (1), and the average over the kind of round: only the product of `d` and `1 - s` enters. -/
theorem lifecycle_forms {K : Type} [Field K] (x : Bool) (v : Rates K) (d : K) :
    lifecycle x v d = v 3 * v 4 + (1 - d * (1 - v 4) - v 3 * v 4) * candBad x v ∧
    badNext x v = lifecycle x v (v 2 * (1 - v 5)) := by
  sorry

/-! ### Block B. The checker -/

/-- The corner that is worst for all four claims at once: μ, f, η and s at their upper ends, ν and d at their
lower ends. -/
def Cert.worst (C : Cert) : Rates ℚ := ![C.hi 0, C.lo 1, C.lo 2, C.hi 3, C.hi 4, C.hi 5]

/-- **What acceptance means, in both directions.** With the ends in order and in [0, 1] and the constants in range,
the checker accepts exactly when the four claims hold at every real point of the box. So it refuses a
certificate whose ends and constants are in range only when a claim fails somewhere in its box. -/
theorem check_iff (C : Cert) :
    C.check = true ↔
      (∀ i, 0 ≤ C.lo i ∧ C.lo i ≤ C.hi i ∧ C.hi i ≤ 1) ∧
      (0 < C.κ ∧ C.κ ≤ 1 ∧ 0 ≤ C.k ∧ C.k ≤ 1 ∧ 0 ≤ C.w ∧ C.w ≤ 1 ∧ C.W1 ≤ C.W0) ∧
      ∀ v : Rates ℝ, C.inBox v →
        badNext false v ≤ C.κ * C.k ∧ badNext true v ≤ 1 - C.κ * (1 - C.k) ∧
        (C.W0 : ℝ) ≤ workNext (C.w : ℝ) false v ∧ (C.W1 : ℝ) ≤ workNext (C.w : ℝ) true v := by
  sorry

/-- The rates may differ between the two kinds of round, and the gate may be blind with any chance in the box:
if, on a history, the role ends a round of each kind bad with a chance at most the lifecycle law at rates in the
box, then the hypothesis of `accepted_count` holds there. Here `v 5` is the process's own chance of a blind round. -/
theorem rates_of_kinds (C : Cert) (h : C.check = true) (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω)
    (i : Fin N) (vN vB : Rates ℝ) (hN : C.inBox vN) (hB : C.inBox vB)
    (hs : (C.lo 5 : ℝ) ≤ P.blind z hist ∧ P.blind z hist ≤ C.hi 5)
    (normal : (∑ y : State N Ω, if y.1 i = true then P.law z hist (false, y) else 0)
      ≤ (1 - P.blind z hist) * lifecycle ((now z hist).1 i) vN (vN 2))
    (blindRound : (∑ y : State N Ω, if y.1 i = true then P.law z hist (true, y) else 0)
      ≤ P.blind z hist * lifecycle ((now z hist).1 i) vB 0) :
    ∃ v : Rates ℝ, C.inBox v ∧ v 5 = P.blind z hist ∧
      P.marginal z hist i ≤ badNext ((now z hist).1 i) v := by
  sorry

/-! ### Block C. Useful work of the process itself -/

/-- Useful work of the configurations that now fill the roles. `fell o i = true` means that, by the record `o`,
role `i` holds the fallback. -/
noncomputable def usefulWork (w : ℝ) (fell : Ω → Fin N → Bool) (y : State N Ω) : ℝ :=
  ∑ i, roleWork w (y.1 i) (fell y.2 i)

/-- Expected useful work of role `i` in the next round. -/
noncomputable def Process.roleMean (P : Process N Ω) (w : ℝ) (fell : Ω → Fin N → Bool) (z : State N Ω) (hist : Rounds N Ω)
    (i : Fin N) : ℝ := ∑ r, P.law z hist r * roleWork w (r.2.1 i) (fell r.2.2 i)

/-- **What an accepted certificate buys, in expectation, for one and the same round `T + 1`.** On every reachable
history of at most `T` rounds and for every role, there are rates in the box at which the chance that the role ends
the next round bad is at most `badNext` and its expected useful work at least `workNext`. Then the expected count
after `T + 1` rounds is at most `m_(T+1)`, and the expected useful work of round `T + 1` at least
`N W₀ - (W₀ - W₁) m_T`. These are two statements about averages over runs. Nothing is said of the two together in
one run. `fell` is any labeling of a round's record: the work counted is useful work only if `fell` marks the
roles that hold the fallback. -/
theorem accepted_round (C : Cert) (h : C.check = true) (P : Process N Ω) (T : ℕ) (b₀ : ℝ)
    (fell : Ω → Fin N → Bool)
    (start : P.expected 0 ≤ b₀)
    (rates : ∀ z hist i, hist.length ≤ T → P.reach z hist →
      ∃ v : Rates ℝ, C.inBox v ∧ P.marginal z hist i ≤ badNext ((now z hist).1 i) v ∧
        workNext (C.w : ℝ) ((now z hist).1 i) v ≤ P.roleMean C.w fell z hist i) :
    P.expected (T + 1) ≤ C.k * N + (b₀ - C.k * N) * (1 - C.κ) ^ (T + 1) ∧
    N * (C.W0 : ℝ) - ((C.W0 : ℝ) - C.W1) * (C.k * N + (b₀ - C.k * N) * (1 - C.κ) ^ T)
      ≤ P.mean (fun z hist => usefulWork (C.w : ℝ) fell (now z hist)) (T + 1) := by
  sorry

omit [Fintype Ω] in
/-- **Useful work and the count in one run, with no probability.** A bad role does 0, a good role marked by
`fell` (on the fallback) does `w`, and any other good role 1. So the work is at least `w` times the number of
good roles, and at least the number of good roles less `1 - w` times the number of roles marked by `fell`. -/
theorem work_in_every_run (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (fell : Ω → Fin N → Bool) (y : State N Ω) :
    w * (N - count y.1) ≤ usefulWork w fell y ∧
    (N : ℝ) - count y.1 - (1 - w) * (Finset.univ.filter (fun i => fell y.2 i = true)).card
      ≤ usefulWork w fell y := by
  sorry

/-- The hypotheses of `accepted_round` can be met at any rates, for any number of roles and any starting roles, held with certainty: there is a
process whose blind rounds have chance `v 5` and whose roles have exactly the chances and the work of the formulas. -/
theorem rates_realized (w : ℝ) (v : Rates ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (x₀ : Roles N) :
    ∃ (P : Process N (Fin N → Bool)), P.init (x₀, fun _ => false) = 1 ∧
      (∀ z hist, P.blind z hist = v 5) ∧
      (∀ z hist i, P.marginal z hist i = badNext ((now z hist).1 i) v) ∧
      (∀ z hist i, P.roleMean w (fun o => o) z hist i = workNext w ((now z hist).1 i) v) := by
  sorry

/-! ### Block D. The paper's numbers -/

/-- The box of section 3 with its κ and k. The value 3/4 of a good fallback is the one of section 5, and the two
claims on work are NOT in section 3: they are 0.98374685625 and 0.6629243625, their values at the worst corner
(`Cert.worst`), rounded down to three places. -/
theorem paper_certificate' :
    paperCert.check = true ∧ paperCert.k * 100 = 20850100/33614467 ∧
    (badNext false paperCert.worst = 5212525/1000000000 ∧ badNext true paperCert.worst = 16485085/100000000 ∧
      workNext (3/4) false paperCert.worst = 98374685625/100000000000 ∧
      workNext (3/4) true paperCert.worst = 6629243625/10000000000) ∧
    (62275/100000 ≤ paperCert.k * 100 + (25 - paperCert.k * 100) * (1 - paperCert.κ) ^ 5 ∧
      paperCert.k * 100 + (25 - paperCert.k * 100) * (1 - paperCert.κ) ^ 5 < 62285/100000) := by
  sorry

/-- No certificate on the paper's box has a smaller floor, whatever its κ: 0.6203 of 100 roles is the best that the
test (3) can certify there. (This replaces `paper_certificate_refused`, which is one case of it.) -/
theorem paper_floor_is_least (C : Cert) (hlo : C.lo = paperCert.lo) (hhi : C.hi = paperCert.hi)
    (h : C.check = true) : 208501/33614467 ≤ C.k := by
  sorry

/-- If the history can show that the next round will be blind, the chance `s` on that history is 1, and the box has
to reach it. For the box of section 3 with `s` reaching 1, no accepted certificate has a floor below 0.1446, that is
14.46 of 100 roles, and not 0.62. (The least such floor is 8117/56099, about 14.47; that is not proved here.) -/
theorem paper_box_with_warning (C : Cert) (hlo : C.lo = paperCert.lo)
    (hhi : C.hi = ![25/1000, 25/100, 92/100, 25/1000, 15/1000, 1]) (h : C.check = true) :
    1446/10000 ≤ C.k := by
  sorry

/-! ### Block E. Several controls, and a certificate that may be wrong -/

/-- **One box for each control.** "Under every control that may be chosen" needs a box for each kind of control, with
the same κ and k. The fallback for a role is the box with `d = f = 1` and `s = 0`: every candidate is turned down. That box is a
modeling device: its `s = 0` is not the process's chance of a blind round. No floor for a pair of boxes is stated
here. -/
theorem accepted_count_list (Cs : List Cert) (hne : Cs ≠ []) (κ k : ℚ)
    (h : ∀ C ∈ Cs, C.check = true ∧ C.κ = κ ∧ C.k = k) (P : Process N Ω) (T : ℕ) (b₀ : ℝ)
    (start : P.expected 0 ≤ b₀)
    (rates : ∀ z hist i, hist.length < T → P.reach z hist →
      ∃ C ∈ Cs, ∃ v : Rates ℝ, C.inBox v ∧ P.marginal z hist i ≤ badNext ((now z hist).1 i) v) :
    P.expected T ≤ k * N + (b₀ - k * N) * (1 - κ) ^ T := by
  sorry

/-- **A box that may be wrong,** by Proposition 4: the rates are in the box only where `ok` holds, and `ok` fails at
the start of some round with a chance of at most `δ`. -/
theorem accepted_count_delta (C : Cert) (h : C.check = true) (P : Process N Ω) (T : ℕ) (b₀ δ : ℝ)
    (ok : State N Ω → Rounds N Ω → Prop)
    (start : P.expected 0 ≤ b₀)
    (rates : ∀ z hist i, hist.length < T → P.reach z hist → ok z hist →
      ∃ v : Rates ℝ, C.inBox v ∧ P.marginal z hist i ≤ badNext ((now z hist).1 i) v)
    (coverage : P.fail ok T ≤ δ) :
    P.expected T ≤ min (N : ℝ) (C.k * N + (b₀ - C.k * N) * (1 - C.κ) ^ T + N * δ) := by
  sorry

end AfS
