/-
Answering for Successors II: statements of milestone 4, 2 December 2026, version 2 (Statements_M4_v2.lean, built by
build_m4_final.py from Statements_M4_final.lean, 8c1a28c15b688f4d...).
Paper: Answering for Successors II, the draft of 2 December 2026 with sha256 6dca094ed5ba4af1... (it still calls
itself the twelfth draft), sections 2 to 6. Design notes: DESIGN_M4.md.
REVIEWED AND BLIND-READ. An AI reviewer compared the statements with an earlier twelfth draft (a1e8fdd1b736d397...);
the statements carry the changes it proposed (REVIEW_OF_M4.md), and each changed or added one says "Review M4" in its
docstring. A second AI reader then read them, first from the statements alone and then against a later draft
(f0262efbd9751d17...), whose sections 2 to 6 are those of the draft named above. It found none of the 46 false or
vacuous (BLIND_READ_M4_2026-12-02.md). At its request, version 2 changes the docstrings of `roleOut_law`,
`corollary5_1_random` and `corollary5_1_fixed`, and this header. No statement and no definition is changed, and no
hypothesis is dropped.
EVERY PROOF IS OPEN HERE (`sorry`).

Targets: Proposition 2 (mean), Corollary 3.1 (detection required), Proposition 5 (crossing), Corollary 5.1 (count
and work in one run), Corollary 6.1 (what can and cannot lower the floor), the link from μ, f and η to q, and the
other exact claims of sections 3 to 6 that had no Lean statement (DESIGN_M4.md lists them and those left out).

COPIED TEXT. Files of this folder do not import one another. The model of milestone 1 and the definitions of
milestone 2 that are used here are copied word for word from Statements_M2_final.lean. The copied text runs from
`import Mathlib` to `indep`, and then the blocks `Rates` to `badNext`, `coin` to `roleWork`, and `usefulWork`. Each
block is equal, character for character, to the one in Statements_M2_final.lean as the paper now cites it
(1f0da7b486fb1c10...), to the one in its earlier version b49389906f32d8a2... (whose header and one docstring outside
these blocks differ), and, for the model part, to Statements.lean (5d2dd2972c1e55b6...). A build script checks this
(DESIGN_M4.md, section 1). Nothing in the copied text is changed. Everything after the line "Milestone 4" is new.

How the paper's model is represented (milestone 1, unchanged).
* Time is counted in completed rounds. The start is time 0 and is random.
* After each round the state is the N roles (true = bad) and a record from a finite type. The record may
  hold what the gate rejected, what a study measured, what is hidden from the controller, and the control
  chosen for the next round. "For every reachable history" therefore includes "for every control that may
  be chosen". What the controller sees is not modeled, because every statement holds whatever it sees.
* `law z hist` is the law of the next round given the start and all rounds so far. It is any such function.
* "Blind" is a label on a round. Milestone 1 neither uses nor states that a blind gate detects nothing. In the law
  of events of milestone 2 (`eventLaw`), a blind round turns down no bad candidate.
* Probabilities are real numbers in finite sums. There is no measure theory.

What milestone 4 adds to the representation.
* A kernel on counts is a function `K t b b'`: the chance that round `t + 1` leaves `b'` bad roles when `t` rounds
  are done and `b` roles are bad. Proposition 5 and Corollary 5.1 do not assume that the count is a Markov chain:
  they assume, or derive from a stated law of the roles, that the next round's law of the count depends on the
  history only through the round and the count.
* A law of the roles "within a round of one kind" is the part of `law z hist` with that label, summed over the
  record. Products over roles (`indep`, `∏`) are how independence of the roles is written.
* Useful work is computed from the state, by `usefulWork` of milestone 2: the record says which roles hold the
  fallback (`fell`).
* Rates enter through the events of `eventLaw` (milestone 2) wherever a statement links a rate to a chance.
  `blindEnd` is the law of one role's end in a round that is blind for certain.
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

/-! ## Copied from milestone 2 (Statements_M2_final.lean), word for word -/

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

/-- Useful work of the configurations that now fill the roles. `fell o i = true` means that, by the record `o`,
role `i` holds the fallback. -/
noncomputable def usefulWork (w : ℝ) (fell : Ω → Fin N → Bool) (y : State N Ω) : ℝ :=
  ∑ i, roleWork w (y.1 i) (fell y.2 i)


/-! ## Milestone 4

Everything from here on is new. -/

/-! ### Definitions of milestone 4 -/

/-- The chance that `n` independent trials, each a success with chance `a`, give exactly `i` successes. -/
noncomputable def binPmf (n : ℕ) (a : ℝ) (i : ℕ) : ℝ := (n.choose i : ℝ) * a ^ i * (1 - a) ^ (n - i)

/-- The chance that the sum of two independent counts, `Bin(n, a)` and `Bin(m, c)`, is `G`. -/
noncomputable def binConv (n : ℕ) (a : ℝ) (m : ℕ) (c : ℝ) (G : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (G + 1), binPmf n a i * binPmf m c (G - i)

/-- The mass left after `n` more rounds, from the state `s` when `t` rounds are done. `K t s s'` is the chance that
round `t + 1` passes and leaves the state `s'`. States run from 0 to `M`. This is the product of `n` kernels, each
restricted to the passing outcomes, applied to the vector of ones. -/
def massLeft (K : ℕ → ℕ → ℕ → ℝ) (M : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | n + 1, t, s => ∑ s' ∈ Finset.range (M + 1), K t s s' * massLeft K M n (t + 1) s'

/-- A kernel on counts restricted to the counts below `h`. -/
def restrictBelow (h : ℕ) (K : ℕ → ℕ → ℕ → ℝ) (t b b' : ℕ) : ℝ := if b' < h then K t b b' else 0

namespace Process

variable (P : Process N Ω)

/-- Chance that the next round ends with exactly `b'` bad roles. -/
def countLaw (z : State N Ω) (hist : Rounds N Ω) (b' : ℕ) : ℝ :=
  ∑ r, if count r.2.1 = b' then P.law z hist r else 0

/-- Chance that each of the next `n` rounds ends in a state that `pass` accepts. -/
def keep (pass : State N Ω → Bool) (z : State N Ω) : ℕ → Rounds N Ω → ℝ
  | 0, _ => 1
  | n + 1, hist => ∑ r, P.law z hist r * (if pass r.2 = true then keep pass z n (r :: hist) else 0)

/-- Chance that some round from 1 to `T` ends in a state that `pass` refuses. The start is not tested. -/
def failWithin (pass : State N Ω → Bool) (T : ℕ) : ℝ := 1 - ∑ z, P.init z * P.keep pass z T []

/-- Chance that the next round passes and leaves a state whose statistic `stat` is `s'`. -/
def passLaw (pass : State N Ω → Bool) (stat : State N Ω → ℕ) (z : State N Ω) (hist : Rounds N Ω) (s' : ℕ) : ℝ :=
  ∑ r, if pass r.2 = true ∧ stat r.2 = s' then P.law z hist r else 0

/-- Chance that the next rounds end with the counts `cs`, in this order. (Review M4.) -/
def countPath (z : State N Ω) : List ℕ → Rounds N Ω → ℝ
  | [], _ => 1
  | c :: cs, hist => ∑ r, P.law z hist r * (if count r.2.1 = c then countPath z cs (r :: hist) else 0)

/-- Chance that rounds 1 to `n` end with the counts `cs = [B₁, ..., Bₙ]`. The start is not in the list. (Review M4.) -/
def countsProb (cs : List ℕ) : ℝ := ∑ z, P.init z * P.countPath z cs []

end Process

/-- Every round so far has ended in a state that `pass` accepts. -/
def allPass (pass : State N Ω → Bool) (hist : Rounds N Ω) : Prop := ∀ r ∈ hist, pass r.2 = true

/-- A law on a finite type: non-negative chances that add up to 1. -/
def IsLaw {α : Type} [Fintype α] (σ : α → ℝ) : Prop := (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = 1

/-- Under a law of one role's outcome in a round, (ends bad, holds the fallback), the chance that it ends bad. -/
def pBad (σ : Bool × Bool → ℝ) : ℝ := σ (true, true) + σ (true, false)

/-- Under a law of one role's outcome, the chance that a role that does not end bad holds the fallback: the
paper's `g_x` of Corollary 5.1. -/
noncomputable def gFell (σ : Bool × Bool → ℝ) : ℝ := σ (false, true) / (σ (false, true) + σ (false, false))

/-- The rule of Corollary 5.1 for one round: fewer than `h` bad roles, and useful work of at least `W` a role. The
work is `usefulWork` of milestone 2 (a bad role 0, a good one on the fallback `w`, any other good one 1), with
`fell` reading from the record which roles hold the fallback. -/
noncomputable def workPass (h : ℕ) (w W : ℝ) (fell : Ω → Fin N → Bool) (y : State N Ω) : Bool :=
  decide (count y.1 < h) && decide ((N : ℝ) * W ≤ usefulWork w fell y)

/-- The kernel of Corollary 5.1 for a round in which every role has one law of its outcome, `p` and `g` given by the
parent: from `c` bad roles, `b₀` roles with a good parent and `b₁` with a bad one end bad, the good fallbacks number
`Bin(N - c - b₀, g₀) + Bin(c - b₁, g₁)`, and the round passes if `b₀ + b₁ < h` and
`b₀ + b₁ + (1 - w) G ≤ N (1 - W)`. The value is the chance that the round passes and ends with `c'` bad roles. -/
noncomputable def workKernelOne (N h : ℕ) (w W : ℝ) (p g : Bool → ℝ) (c c' : ℕ) : ℝ :=
  ∑ b₀ ∈ Finset.range (N - c + 1), ∑ b₁ ∈ Finset.range (c + 1),
    if b₀ + b₁ = c' ∧ c' < h then
      binPmf (N - c) (p false) b₀ * binPmf c (p true) b₁ *
        ∑ G ∈ Finset.range (N + 1),
          (if (c' : ℝ) + (1 - w) * G ≤ N * (1 - W) then binConv (N - c - b₀) (g false) (c - b₁) (g true) G
          else 0)
    else 0

/-- The kernel of Corollary 5.1 for round `t + 1`: a mixture over the kind `k` of the round and over a finite
index `j` (a control drawn at random, the result of a planted check) of `workKernelOne`, with weights `wt t k j` and
the laws `σ t k j a` of a role's outcome by its parent `a`. -/
noncomputable def workKernel (N h : ℕ) (w W : ℝ) {m : ℕ} (wt : ℕ → Bool → Fin m → ℝ)
    (σ : ℕ → Bool → Fin m → Bool → Bool × Bool → ℝ) (t c c' : ℕ) : ℝ :=
  ∑ k : Bool, ∑ j, wt t k j * workKernelOne N h w W (fun a => pBad (σ t k j a)) (fun a => gFell (σ t k j a)) c c'

/-- The kernel of (6), mixed: in round `t + 1`, with weight `wt t k j`, the roles are independent and a role with
parent `a` ends bad with chance `p t k j a`, so that from `b` bad roles the next count is `Bin(N - b, p₀) + Bin(b, p₁)`. -/
noncomputable def productKernel (N : ℕ) {m : ℕ} (wt : ℕ → Bool → Fin m → ℝ) (p : ℕ → Bool → Fin m → Bool → ℝ)
    (t b b' : ℕ) : ℝ :=
  ∑ k : Bool, ∑ j, wt t k j * binConv (N - b) (p t k j false) b (p t k j true) b'

/-- The number of bad roles outside the set `F`. -/
def countOff (F : Finset (Fin N)) (x : Roles N) : ℕ := (Finset.univ.filter (fun i => i ∉ F ∧ x i = true)).card

/-- The law of one role's end in a round that is blind for certain: the events of `eventLaw` with `s = 1`. -/
noncomputable def blindEnd (x : Bool) (v : Rates ℝ) (b : Bool) : ℝ :=
  ∑ e, if endsBad e = b then eventLaw x (Function.update v 5 1) e else 0

/-- One role's end in a blind round. On the fallback (`fb = true`) it is bad with chance η, whatever its parent.
Otherwise it takes a new candidate, under the events of `eventLaw` in a blind round. -/
noncomputable def blindRole (fb x : Bool) (v : Rates ℝ) (b : Bool) : ℝ :=
  if fb = true then coin (v 4) b else blindEnd x v b

/-- The paper's `q = fη + (1 - fη) μ` of section 6, as a function of the chance `m` that the candidate is bad. -/
def qOf (m f η : ℝ) : ℝ := f * η + (1 - f * η) * m

/-- The floor (7): `1 - (1 - s π_h)^T` with `π_h = P(Bin(N, q) ≥ h)`. -/
noncomputable def floor7 (N h T : ℕ) (s q : ℝ) : ℝ := 1 - (1 - s * binTail N h q) ^ T

/-- The rates of the worked example of section 5 with the matched assessor, in the order of `Rates`:
μ = 0.02, ν = 0.2, d = 0.9, f = 0.02, η = 0.01, s = 0.05. -/
noncomputable def exampleRates : Rates ℝ := ![2/100, 2/10, 9/10, 2/100, 1/100, 5/100]

/-! ### Section 3: the lifecycle law, the gate, and Proposition 2 -/

/-- **ζ lies between 0 and 1** (section 3, after Proposition 1): "Since d(1 − η) + fη is a mean of d and f with weights
1 − η and η, ζ lies between 0 and 1." Here ζ = 1 − d(1 − η) − fη, with d, f and η in [0, 1]. -/
theorem zeta_range (d f η : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    0 ≤ 1 - d * (1 - η) - f * η ∧ 1 - d * (1 - η) - f * η ≤ 1 := by
  sorry

/-- **Each rate in its place** (section 3, after Proposition 1): "If the fallback rates differ, ... the first form of
p_x holds with each rate in its place." The events are those of `eventLaw`, except that the fallback is bad with chance
`ηB` after a bad candidate is turned down and `ηG` after a good one. The chance that the role ends bad is the first form
of (1) with these rates, averaged over the kind of round as in `badNext`; with `s = v 5 = 0` it is the first form itself.
That `d` may depend on the parent needs no statement: every formula here is for one parent, with its own rates. -/
theorem lifecycle_split (x : Bool) (v : Rates ℝ) (ηB ηG : ℝ) :
    (∑ e : Events, if endsBad e = true then
        coin (v 5) e.1 * coin (candBad x v) e.2.1 *
          coin (if e.2.1 = true then (if e.1 = true then 0 else v 2) else v 3) e.2.2.1 *
          coin (if e.2.1 = true then ηB else ηG) e.2.2.2
      else 0) =
      (1 - v 5) * (candBad x v * (1 - v 2) + candBad x v * v 2 * ηB + (1 - candBad x v) * v 3 * ηG) +
        v 5 * (candBad x v + (1 - candBad x v) * v 3 * ηG) := by
  sorry

/-- **The gate can do harm** (section 3): "Compared with admitting every candidate, it changes the bad probability by
p_x − m_x = ηf(1 − m_x) − d(1 − η)m_x." -/
theorem gate_change (x : Bool) (v : Rates ℝ) (d : ℝ) :
    lifecycle x v d - candBad x v = v 4 * v 3 * (1 - candBad x v) - d * (1 - v 4) * candBad x v := by
  sorry

/-- "Where almost every candidate is good, the false rejections can add more bad fallbacks than the detections
remove": with μ = 0.0001, d = 0.9, f = 0.02 and η = 0.01 a good parent's role ends bad with chance 0.00011088 more
than its candidate is bad. -/
theorem gate_can_do_harm :
    lifecycle false (![1/10000, 2/10, 9/10, 2/100, 1/100, 0] : Rates ℝ) (9/10) -
      candBad false (![1/10000, 2/10, 9/10, 2/100, 1/100, 0] : Rates ℝ) = 693/6250000 := by
  sorry

/-- **What the proof of Proposition 2 sums** ("Sum the conditional expectations of the N indicators"): the expected
count after the next round, given the history, is the sum of the roles' chances of ending it bad. No independence. -/
theorem sum_of_marginals (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) :
    ∑ r, P.law z hist r * (count r.2.1 : ℝ) = ∑ i, P.marginal z hist i := by
  sorry

/-- **Proposition 2 (mean).** "If, given the history and the control, all good parents have the same p₀ and all bad
parents the same p₁, then E[B_{t+1} | F_t] = (N − B_t) p₀ + B_t p₁, whatever the dependence between roles." The history
holds the control (milestone 1). The law of the next round is any law: roles may depend on one another in any way. -/
theorem proposition2 (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (p₀ p₁ : ℝ)
    (good_roles : ∀ i, (now z hist).1 i = false → P.marginal z hist i = p₀)
    (bad_roles : ∀ i, (now z hist).1 i = true → P.marginal z hist i = p₁) :
    ∑ r, P.law z hist r * (count r.2.1 : ℝ) =
      ((N : ℝ) - count (now z hist).1) * p₀ + (count (now z hist).1 : ℝ) * p₁ := by
  sorry

/-- **Proposition 2 under full dependence**, an instance: two roles that share one fate. Every round is blind, and in
it the two roles end bad together or good together, each with chance 1/2. Then (2) gives 1 whatever the count. -/
theorem proposition2_shared_fate :
    ∃ P : Process 2 Unit,
      (∀ z hist x, P.law z hist (true, x, ()) = if x 0 = x 1 then 1 / 2 else 0) ∧
      (∀ z hist i, P.marginal z hist i = 1 / 2) ∧
      (∀ z hist, ∑ r, P.law z hist r * (count r.2.1 : ℝ) =
        ((2 : ℝ) - count (now z hist).1) * (1 / 2) + (count (now z hist).1 : ℝ) * (1 / 2)) := by
  sorry

/-- **Proposition 2, taken over histories.** If on every reachable history of round `t + 1` all good parents have
`p₀ t` and all bad parents `p₁ t`, the expected count follows E[B_{t+1}] = (N − E[B_t]) p₀ + E[B_t] p₁. -/
theorem proposition2_mean_path (P : Process N Ω) (T : ℕ) (p₀ p₁ : ℕ → ℝ)
    (good_roles : ∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = false →
      P.marginal z hist i = p₀ hist.length)
    (bad_roles : ∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = true →
      P.marginal z hist i = p₁ hist.length)
    (t : ℕ) (ht : t < T) :
    P.expected (t + 1) = ((N : ℝ) - P.expected t) * p₀ t + P.expected t * p₁ t := by
  sorry

/-- **The mean ignores dependence** (section 5, third reading of Table 2): "With independent failures at the same
average rates, the mean is the same." Two processes, whose records may differ, with the same starting mean and the same
`p₀` and `p₁` in every round, have the same expected count in every round. -/
theorem mean_ignores_dependence {Ω' : Type} [Fintype Ω'] (P : Process N Ω) (P' : Process N Ω') (T : ℕ)
    (p₀ p₁ : ℕ → ℝ) (start : P.expected 0 = P'.expected 0)
    (good_P : ∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = false →
      P.marginal z hist i = p₀ hist.length)
    (bad_P : ∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = true →
      P.marginal z hist i = p₁ hist.length)
    (good_P' : ∀ z hist i, hist.length < T → P'.reach z hist → (now z hist).1 i = false →
      P'.marginal z hist i = p₀ hist.length)
    (bad_P' : ∀ z hist i, hist.length < T → P'.reach z hist → (now z hist).1 i = true →
      P'.marginal z hist i = p₁ hist.length)
    (t : ℕ) (ht : t ≤ T) :
    P.expected t = P'.expected t := by
  sorry

/-- **Bad candidates before screening** (section 3, after Proposition 2): "Bad candidates before screening number
μ(N − B_t) + (1 − ν)B_t on average. That number is below B_t exactly when νB_t > μ(N − B_t)." `L` is the law of the N
candidates given the history, with any dependence; `x` are the parents. -/
theorem candidates_mean (x : Roles N) (L : Roles N → ℝ) (μ ν : ℝ)
    (good : ∀ i, x i = false → ∑ c, (if c i = true then L c else 0) = μ)
    (bad : ∀ i, x i = true → ∑ c, (if c i = true then L c else 0) = 1 - ν) :
    ∑ c, L c * (count c : ℝ) = μ * ((N : ℝ) - count x) + (1 - ν) * count x ∧
    (∑ c, L c * (count c : ℝ) < count x ↔ μ * ((N : ℝ) - count x) < ν * count x) := by
  sorry

/-! ### Corollary 3.1 -/

/-- The least detection rate that Corollary 3.1 asks of a parent of kind `x` for a target `t`, a negative value read as
zero: `max 0 ((m + (1 - m) f η - t) / (m (1 - η)))`. It is meant for `m > 0` and `η < 1`. -/
noncomputable def needD (x : Bool) (v : Rates ℝ) (t : ℝ) : ℝ :=
  max 0 ((candBad x v + (1 - candBad x v) * v 3 * v 4 - t) / (candBad x v * (1 - v 4)))

/-- **Corollary 3.1, for one kind of parent, with its proof.** "By (1), p_x = m_x + (1 − m_x)fη − d·m_x(1 − η). This is
at most t_x exactly when d·m_x(1 − η) is at least m_x + (1 − m_x)fη − t_x." For `m_x > 0` and `η < 1` this is
`d ≥ needD`; "for m_x = 0 the condition is fη ≤ t_x", whatever `d`. -/
theorem corollary3_1_one (x : Bool) (v : Rates ℝ) (d t : ℝ) :
    lifecycle x v d = candBad x v + (1 - candBad x v) * v 3 * v 4 - d * candBad x v * (1 - v 4) ∧
    (0 < candBad x v → v 4 < 1 → 0 ≤ d → (lifecycle x v d ≤ t ↔ needD x v t ≤ d)) ∧
    (candBad x v = 0 → (lifecycle x v d ≤ t ↔ v 3 * v 4 ≤ t)) := by
  sorry

/-- **Corollary 3.1 (detection required), formula (5).** "For fixed μ, ν, f and η and targets t₀ = κk,
t₁ = 1 − κ(1 − k), condition (3) holds if and only if d ≥ max_x (m_x + (1 − m_x)fη − t_x)/(m_x(1 − η)), with negative
values read as zero, for m_x > 0 and η < 1." Here (3) is read for (1) at detection `d`, and `d ≥ 0`. (1) is `lifecycle`,
derived from events in milestone 2 (`role_law`). The `d` of the corollary is detection averaged over the kind of the next
round (blind or not), given the history: `corollary3_1_average` states (3) for the averaged chances `badNext` directly. -/
theorem corollary3_1 (v : Rates ℝ) (d κ k : ℝ) (hμ : 0 < v 0) (hν : v 1 < 1) (hη : v 4 < 1) (hd : 0 ≤ d) :
    (lifecycle false v d ≤ κ * k ∧ lifecycle true v d ≤ 1 - κ * (1 - k)) ↔
      max (needD false v (κ * k)) (needD true v (1 - κ * (1 - k))) ≤ d := by
  sorry

/-- **Corollary 3.1 with d averaged over the kind of round** (Review M4). Condition (3) is on chances averaged over the
kind of the next round. Under the events of `eventLaw` a blind round (chance `s = v 5`) detects nothing and differs from
a normal round in nothing else, so the averaged chance `badNext` is (1) at the averaged detection `d (1 - s)`, and (3)
holds exactly when `d (1 - s)` is at least (5). The average is over the kind of one round, given the history, not over
time: (3) must hold in every round. -/
theorem corollary3_1_average (v : Rates ℝ) (κ k : ℝ) (hμ : 0 < v 0) (hν : v 1 < 1) (hη : v 4 < 1)
    (hd : 0 ≤ v 2 * (1 - v 5)) :
    (badNext false v ≤ κ * k ∧ badNext true v ≤ 1 - κ * (1 - k)) ↔
      max (needD false v (κ * k)) (needD true v (1 - κ * (1 - k))) ≤ v 2 * (1 - v 5) := by
  sorry

/-- **Corollary 3.1 with the case m_x = 0.** For μ ≥ 0 and ν ≤ 1, each kind of parent either has `m_x = 0`, and then
its part of (3) is fη ≤ t_x, or `m_x > 0`, and then it is `d ≥ needD`. -/
theorem corollary3_1_cases (v : Rates ℝ) (d κ k : ℝ) (hμ : 0 ≤ v 0) (hν : v 1 ≤ 1) (hη : v 4 < 1) (hd : 0 ≤ d) :
    (lifecycle false v d ≤ κ * k ∧ lifecycle true v d ≤ 1 - κ * (1 - k)) ↔
      ((if candBad false v = 0 then v 3 * v 4 ≤ κ * k else needD false v (κ * k) ≤ d) ∧
        (if candBad true v = 0 then v 3 * v 4 ≤ 1 - κ * (1 - k) else needD true v (1 - κ * (1 - k)) ≤ d)) := by
  sorry

/-- "A value above 1 means that no detection rate meets (3)": then the role's chance (1) is above its target at
every detection rate up to 1. -/
theorem corollary3_1_none (x : Bool) (v : Rates ℝ) (t : ℝ) (hm : 0 < candBad x v) (hη : v 4 < 1)
    (h1 : 1 < needD x v t) (d : ℝ) (hd : d ≤ 1) :
    t < lifecycle x v d := by
  sorry

/-- **The numbers after Corollary 3.1.** "At μ = 0.02, ν = 0.2, f = 0.02, η = 0.01, a target of k = 1% and κ = 0.8, the
detection rate d must be at least 14801/19800, about 0.7475, on average over rounds. If detection is absent in 5% of
rounds, which nobody can foresee, it must be at least 779/990, about 0.7869, in the others." The requirement for a good
parent is 3049/4950; the larger, for a bad parent, is 14801/19800 = 0.747525.... "About" is rounding to the nearest
fourth place. 0.7475 itself is below the requirement, so "at least 0.7475" would not be right. The second requirement,
779/990 = 0.786868..., is stated for `badNext`, the chance averaged over a blind round of chance 0.05 that detects
nothing. (Review M4: the paper's present text, rounding to the nearest.) -/
theorem corollary3_1_example :
    needD false exampleRates (8/10 * (1/100)) = 3049/4950 ∧
    needD true exampleRates (1 - 8/10 * (1 - 1/100)) = 14801/19800 ∧
    ((74745/100000 : ℝ) ≤ 14801/19800 ∧ (14801/19800 : ℝ) < 74755/100000 ∧ (7475/10000 : ℝ) < 14801/19800) ∧
    (∀ d : ℝ, (badNext false (Function.update exampleRates 2 d) ≤ 8/10 * (1/100) ∧
        badNext true (Function.update exampleRates 2 d) ≤ 1 - 8/10 * (1 - 1/100)) ↔ 779/990 ≤ d) ∧
    ((78685/100000 : ℝ) ≤ 779/990 ∧ (779/990 : ℝ) < 78695/100000) := by
  sorry

/-! ### Section 4: labels -/

/-- A label from a study: `some true` certified bad, `some false` certified good, `none` unresolved. -/
abbrev Label := Option Bool

/-- The number of roles with the label `l`. -/
def nLabel (l : Label) (L : Fin N → Label) : ℕ := (Finset.univ.filter (fun i => L i = l)).card

/-- The labels are right: a role certified bad is bad, and a role certified good is good. -/
def labelsRight (x : Roles N) (L : Fin N → Label) : Bool :=
  decide (∀ i, (L i = (some true : Label) → x i = true) ∧ (L i = (some false : Label) → x i = false))

/-- **Labels bracket the count** (section 4, "Types are labeled, not seen"): where the labels are right, "the number
certified bad is at most B, and B is at most N minus the number certified good". -/
theorem labels_bracket_count (x : Roles N) (L : Fin N → Label) (right : labelsRight x L = true) :
    nLabel (some true : Label) L ≤ count x ∧ count x ≤ N - nLabel (some false : Label) L := by
  sorry

/-- "If all the labels are right together with probability at least 1 − δ, then, with that probability, the number
certified bad is at most B, and B is at most N minus the number certified good." `L` is any law of the roles and their
labels. -/
theorem labels_bracket (L : Roles N × (Fin N → Label) → ℝ) (hL : ∀ y, 0 ≤ L y) (δ : ℝ)
    (right : 1 - δ ≤ ∑ y, if labelsRight y.1 y.2 = true then L y else 0) :
    1 - δ ≤ ∑ y, if nLabel (some true : Label) y.2 ≤ count y.1 ∧ count y.1 ≤ N - nLabel (some false : Label) y.2
      then L y else 0 := by
  sorry

/-! ### Proposition 5 and the law (6) -/

/-- **The first-step recursion,** for any rule `pass` on the state at the end of a round and any statistic `stat` of
the state with values from 0 to `M`. If, on every reachable history in which every round so far has passed, the chance
that the next round passes and leaves `stat = s'` depends on the history only through its length and the current value
of `stat`, by a kernel `K`, then the chance that some round from 1 to `T` fails is one minus the mass left after the
`T` kernels. -/
theorem first_step (P : Process N Ω) (pass : State N Ω → Bool) (stat : State N Ω → ℕ) (M : ℕ)
    (hM : ∀ y, stat y ≤ M) (K : ℕ → ℕ → ℕ → ℝ) (T : ℕ)
    (kernel : ∀ z hist, hist.length < T → P.reach z hist → allPass pass hist →
      ∀ s', P.passLaw pass stat z hist s' = K hist.length (stat (now z hist)) s') :
    P.failWithin pass T = 1 - ∑ z, P.init z * massLeft K M T 0 (stat z) := by
  sorry

/-- The crossing probability of milestone 1 is the failure probability for the rule "fewer than `h` bad roles". -/
theorem crossing_eq_failWithin (P : Process N Ω) (h T : ℕ) :
    P.crossing h T = P.failWithin (fun y => decide (count y.1 < h)) T := by
  sorry

/-- **Proposition 5 (crossing; known).** "The probability of reaching h bad roles within T rounds is one minus the total
mass left after multiplying the kernels restricted to counts below h, from a starting count below h." The kernels may
change from round to round (in Table 2 the contexts alternate). The hypothesis is that the next count's law depends on
the history only through the round and the count; `proposition5_products` derives it for the policies of Table 2 and
the planted checks, and `records_break_count_state` shows that it can fail. The start is not tested (as in milestone 1),
so the formula holds for every start, and for a start below `h` it is the paper's. -/
theorem proposition5 (P : Process N Ω) (h T : ℕ) (K : ℕ → ℕ → ℕ → ℝ)
    (kernel : ∀ z hist, hist.length < T → P.reach z hist → below h hist →
      ∀ b', P.countLaw z hist b' = K hist.length (count (now z hist).1) b') :
    P.crossing h T = 1 - ∑ z, P.init z * massLeft (restrictBelow h K) N T 0 (count z.1) := by
  sorry

/-- **The law (6).** "Given b bad roles and the kind of round z, the next count has the exact law
Bin(N − b, p_{0,z}) + Bin(b, p_{1,z}), and the law over both kinds is the mixture of the two complete distributions."
Here, within the label `k` of the round, the law of the roles (summed over the record) is a mixture, with weights
`w k j`, of laws under which the roles are independent and a role with parent `a` ends bad with chance `p k j a`. One
component for each kind is the paper's case; more components allow a control drawn at random, or the result of a
planted check in the same round. -/
theorem count_law (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (m : ℕ) (w : Bool → Fin m → ℝ)
    (p : Bool → Fin m → Bool → ℝ)
    (form : ∀ k x, ∑ o, P.law z hist (k, x, o) =
      ∑ j, w k j * indep (fun i => p k j ((now z hist).1 i)) x) (b' : ℕ) :
    (∀ k, (∑ y : State N Ω, if count y.1 = b' then P.law z hist (k, y) else 0) =
        ∑ j, w k j * binConv (N - count (now z hist).1) (p k j false) (count (now z hist).1) (p k j true) b') ∧
    P.countLaw z hist b' =
      ∑ k : Bool, ∑ j, w k j * binConv (N - count (now z hist).1) (p k j false) (count (now z hist).1) (p k j true) b' := by
  sorry

/-- **Proposition 5 for the policies of Table 2 and the planted checks of section 6.** "This holds for the policies of
Table 2, which do not react to their records, and for the planted checks of §6, which react only to the same round's
check." On every reachable history in which the count has stayed below `h`, the law of the roles within each kind of
round is the mixture of `count_law`, with weights and chances that depend on the round only (not on the record or the
past counts). Then the crossing probability is one minus the mass left after the kernels of (6), restricted to counts
below `h`. Planted checks with "the fallback for every role when none is caught" are one more component in each kind.
Roles drawn at random for the fallback are not of this form; for them see `corollary5_1_random` with `W = 0`
and `0 ≤ w`, where the work rule always holds, and `crossing_eq_failWithin`. -/
theorem proposition5_products (P : Process N Ω) (h T m : ℕ) (wt : ℕ → Bool → Fin m → ℝ)
    (p : ℕ → Bool → Fin m → Bool → ℝ)
    (form : ∀ z hist, hist.length < T → P.reach z hist → below h hist → ∀ k x,
      ∑ o, P.law z hist (k, x, o) = ∑ j, wt hist.length k j * indep (fun i => p hist.length k j ((now z hist).1 i)) x) :
    P.crossing h T = 1 - ∑ z, P.init z * massLeft (restrictBelow h (productKernel N wt p)) N T 0 (count z.1) := by
  sorry

/-- **A policy that reacts to its record breaks the count as a state** (section 5): "For a policy that reacts to its
records over rounds, the count alone is not a Markov chain." One role. The record says whether the last round raised an
alarm. After an alarm the role takes a fallback that is good (η = 0 here) and the alarm is cleared; otherwise the role
ends bad with chance 1/2 and an alarm is raised with chance 1/2, independently. The start has no bad role, with
or without an alarm. No kernel on counts gives the next count's law on the reachable histories, so the hypothesis of
`proposition5` fails. (What is stated is that the count does not fix the law of the next count given the history.
`records_break_count_markov` adds that the count is not a Markov chain in its own past either.) -/
theorem records_break_count_state :
    ∃ P : Process 1 Bool,
      P.init (![false], true) = 1 / 2 ∧ P.init (![false], false) = 1 / 2 ∧
      (∀ z hist y, P.law z hist (true, y) = 0) ∧
      (∀ z hist y, (now z hist).2 = true → P.law z hist (false, y) = if y = (![false], false) then 1 else 0) ∧
      (∀ z hist y, (now z hist).2 = false → P.law z hist (false, y) = 1 / 4) ∧
      ¬ ∃ K : ℕ → ℕ → ℕ → ℝ, ∀ z hist, hist.length < 1 → P.reach z hist → below 1 hist →
          ∀ b', P.countLaw z hist b' = K hist.length (count (now z hist).1) b' := by
  sorry

/-- **The count is not a Markov chain in its own past either** (Review M4; section 5, "the count alone is not a Markov
chain"). The process of `records_break_count_state`. Rounds 1 and 2 end with counts 0 and 0 with chance 7/16, and then
round 3 ends with 1 with chance (9/64)/(7/16) = 9/28. After counts 1 and 0 that chance is (5/64)/(3/16) = 5/12. So the
law of B₃ given B₂ = 0 depends on B₁. -/
theorem records_break_count_markov :
    ∃ P : Process 1 Bool,
      P.init (![false], true) = 1 / 2 ∧ P.init (![false], false) = 1 / 2 ∧
      (∀ z hist y, P.law z hist (true, y) = 0) ∧
      (∀ z hist y, (now z hist).2 = true → P.law z hist (false, y) = if y = (![false], false) then 1 else 0) ∧
      (∀ z hist y, (now z hist).2 = false → P.law z hist (false, y) = 1 / 4) ∧
      P.countsProb [0, 0] = 7 / 16 ∧ P.countsProb [0, 0, 1] = 9 / 64 ∧
      P.countsProb [1, 0] = 3 / 16 ∧ P.countsProb [1, 0, 1] = 5 / 64 := by
  sorry

/-- **The hypotheses of `proposition5_products` and of the three forms of Corollary 5.1 can be met,** for any weights,
any laws of a role's outcome and any starting roles held with certainty. The record is the set of roles that hold the
fallback (`fell` is the identity). In component `j` a set `S` of roles is drawn with the law `ρ t k j`; the roles in
`S` have the outcome law `τ t k j`, the others `σ t k j a` by their parent `a`; given `S` the roles are independent.
`ρ` the point mass on the empty set gives the form of `corollary5_1` (and, summed over the record, of
`proposition5_products`); the point mass on `F` that of `corollary5_1_fixed`; the uniform law on the sets of one size
that of `corollary5_1_random`. -/
theorem outcomes_realized {m : ℕ} (wt : ℕ → Bool → Fin m → ℝ) (ρ : ℕ → Bool → Fin m → Finset (Fin N) → ℝ)
    (σ : ℕ → Bool → Fin m → Bool → Bool × Bool → ℝ) (τ : ℕ → Bool → Fin m → Bool × Bool → ℝ)
    (hwt : ∀ t k j, 0 ≤ wt t k j) (hwt1 : ∀ t, ∑ k : Bool, ∑ j, wt t k j = 1)
    (hρ : ∀ t k j, IsLaw (ρ t k j)) (laws : ∀ t k j a, IsLaw (σ t k j a)) (lawsF : ∀ t k j, IsLaw (τ t k j))
    (x₀ : Roles N) :
    ∃ P : Process N (Fin N → Bool), P.init (x₀, fun _ => false) = 1 ∧
      ∀ z hist k x φ, P.law z hist (k, x, φ) =
        ∑ j, wt hist.length k j * ∑ S, ρ hist.length k j S *
          ∏ i, if i ∈ S then τ hist.length k j (x i, φ i) else σ hist.length k j ((now z hist).1 i) (x i, φ i) := by
  sorry

/-- The law of one role's outcome (ends bad, holds the fallback) in a round of kind `k`, from the events of `eventLaw`:
`k = true` is a blind round. A role holds the fallback when the gate turned its candidate down. -/
noncomputable def roleOut (k x : Bool) (v : Rates ℝ) (o : Bool × Bool) : ℝ :=
  ∑ e, if endsBad e = o.1 ∧ e.2.2.1 = o.2 then eventLaw x (Function.update v 5 (if k = true then 1 else 0)) e
    else 0

/-- **The worked example's laws of a role's outcome, from events.** With rates in [0, 1], `roleOut` is a law; the role
ends bad with the chance (1) at detection `d` in a normal round and at detection 0 in a blind one, and with `badNext` on
average; and a role ends good on the fallback (it does not end bad and holds the fallback) with chance
((1 − m)f + md)(1 − η) in a normal round and (1 − m)f(1 − η) in a blind one. These two are joint chances, not g_x of
Corollary 5.1: g_x, the chance that a role that does not end bad holds a good fallback, is the joint chance divided by
the chance that the role does not end bad in a round of that kind (`gFell`, which `corollary5_1` uses). A note on
use, not part of the statement: with weight `1 - s` on `roleOut false` and `s` on `roleOut true`,
`outcomes_realized` (with no roles drawn for the fallback) gives the worked example with the matched assessor, to
which `corollary5_1` applies. -/
theorem roleOut_law (k x : Bool) (v : Rates ℝ) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) :
    IsLaw (roleOut k x v) ∧
    pBad (roleOut false x v) = lifecycle x v (v 2) ∧ pBad (roleOut true x v) = lifecycle x v 0 ∧
    (1 - v 5) * pBad (roleOut false x v) + v 5 * pBad (roleOut true x v) = badNext x v ∧
    roleOut false x v (false, true) = ((1 - candBad x v) * v 3 + candBad x v * v 2) * (1 - v 4) ∧
    roleOut true x v (false, true) = (1 - candBad x v) * v 3 * (1 - v 4) := by
  sorry

/-! ### Corollary 5.1 -/

/-- **Corollary 5.1 (count and work in one run).** "Let a good candidate do 1 unit of work, a good fallback w and a bad
configuration none, and let a run also fail when the work done in some round is below W a role. The count alone is still
enough of a state. Take a round of kind z that starts with b bad roles and in which b₀ roles with a good parent and b₁
with a bad one end bad. The number of good fallbacks is then Bin(N − b − b₀, g₀) + Bin(b − b₁, g₁), two independent
draws, with g_x the chance that a role that does not end bad holds a good fallback. The round passes if b₀ + b₁ is below
h and b₀ + b₁ + (1 − w) times the number of good fallbacks is at most N(1 − W). The probability of failing within T
rounds is one minus the mass left after T kernels that are restricted to the passing outcomes."
On every reachable history in which every round so far has passed, within each kind `k` the law of the roles and of
who holds the fallback (by the record, through `fell`) is a mixture over `j` of laws under which the roles are
independent and a role with parent `a` has the outcome law `σ t k j a`. Weights and laws depend on the round only.
Then the chance of passing with `c'` bad roles is the paper's kernel at the current count, and the failure probability
is one minus the mass left. The work is computed from the state (`usefulWork`), not typed in. -/
theorem corollary5_1 (P : Process N Ω) (fell : Ω → Fin N → Bool) (h T m : ℕ) (w W : ℝ)
    (wt : ℕ → Bool → Fin m → ℝ) (σ : ℕ → Bool → Fin m → Bool → Bool × Bool → ℝ)
    (laws : ∀ t k j a, IsLaw (σ t k j a))
    (form : ∀ z hist, hist.length < T → P.reach z hist → allPass (workPass h w W fell) hist →
      ∀ k x φ, (∑ o, if fell o = φ then P.law z hist (k, x, o) else 0) =
        ∑ j, wt hist.length k j * ∏ i, σ hist.length k j ((now z hist).1 i) (x i, φ i)) :
    (∀ z hist, hist.length < T → P.reach z hist → allPass (workPass h w W fell) hist → ∀ c',
      P.passLaw (workPass h w W fell) (fun y => count y.1) z hist c' =
        workKernel N h w W wt σ hist.length (count (now z hist).1) c') ∧
    P.failWithin (workPass h w W fell) T =
      1 - ∑ z, P.init z * massLeft (workKernel N h w W wt σ) N T 0 (count z.1) := by
  sorry

/-- **Corollary 5.1 with roles drawn at random for the fallback.** The paper, after the proof of Corollary 5.1: "The
same holds when some roles take the fallback, with their draws added, but the roles are then independent only given
which of them take it. If exactly m are drawn at random in each round, the number J of bad parents among them has the
hypergeometric law P(J = j) = C(b, j)C(N − b, m − j)/C(N, m). Given J, the m fallbacks, the N − b − m + J screened
roles with a good parent and the b − J with a bad one are three independent groups, and the kernel is the mixture
over J. The state is still the count, because the draw treats all roles alike." In component `j` of kind `k` of
round `t + 1`, a set of exactly `size t k j` roles (the paper's m; the `m` of the statement counts the components) is
drawn uniformly at random; each role in it has the outcome law `τ t k j`, which does not depend on its parent, and
each other role the law `σ t k j a` by its parent `a`; given the set, the roles are independent. Then a kernel on
counts exists, and the failure probability is one minus the mass left under it.
Only the existence of a kernel is checked: the count is still a state. No formula for the kernel is checked, and no
number: not the hypergeometric law, the three groups or the mixture over J, nor anything computed with them. The
hypotheses `laws`, `lawsF` and `hsize` are not used by the proof. The kernel exists because the uniform draw and the
pass rule treat all roles alike, so that the chance of passing depends on the parents only through their count. So
the result neither needs nor tells anything about `σ` and `τ` being laws or the number drawn being at most N. The
three are kept so that the statement is unchanged. -/
theorem corollary5_1_random (P : Process N Ω) (fell : Ω → Fin N → Bool) (h T m : ℕ) (w W : ℝ)
    (wt : ℕ → Bool → Fin m → ℝ) (σ : ℕ → Bool → Fin m → Bool → Bool × Bool → ℝ)
    (τ : ℕ → Bool → Fin m → Bool × Bool → ℝ) (size : ℕ → Bool → Fin m → ℕ)
    (laws : ∀ t k j a, IsLaw (σ t k j a)) (lawsF : ∀ t k j, IsLaw (τ t k j)) (hsize : ∀ t k j, size t k j ≤ N)
    (form : ∀ z hist, hist.length < T → P.reach z hist → allPass (workPass h w W fell) hist →
      ∀ k x φ, (∑ o, if fell o = φ then P.law z hist (k, x, o) else 0) =
        ∑ j, wt hist.length k j * ∑ S : Finset (Fin N),
          if S.card = size hist.length k j then
            (∏ i, if i ∈ S then τ hist.length k j (x i, φ i)
              else σ hist.length k j ((now z hist).1 i) (x i, φ i)) / (N.choose (size hist.length k j) : ℝ)
          else 0) :
    ∃ K : ℕ → ℕ → ℕ → ℝ,
      (∀ z hist, hist.length < T → P.reach z hist → allPass (workPass h w W fell) hist → ∀ c',
        P.passLaw (workPass h w W fell) (fun y => count y.1) z hist c' = K hist.length (count (now z hist).1) c') ∧
      P.failWithin (workPass h w W fell) T = 1 - ∑ z, P.init z * massLeft K N T 0 (count z.1) := by
  sorry

/-- **Corollary 5.1 with a fixed set on the fallback.** The paper, after the proof of Corollary 5.1: "If the fallback
roles are a fixed set used in every round, the state is the count among the other roles." The roles in `F`, the same
set in every round and every component, have the outcome law `τ t k j`, which does not depend on their parent; the
others have `σ t k j a`; the roles are independent within each component. Then the number of bad roles outside `F` is
a state: a kernel on it exists, and the failure probability (of the rule on all N roles) is one minus the mass left
under it.
Only the existence of a kernel is checked: the count outside `F` is still a state. No formula for the kernel is
checked, and no number; nor is the paper's next sentence, on a fixed set used only in some rounds. The hypotheses
`laws` and `lawsF` are not used by the proof. The kernel exists because the roles in `F` do not depend on their
parents and the law and the pass rule treat all the other roles alike, so that the chance of passing depends on the
parents only through the count outside `F`. So the result neither needs nor tells anything about `σ` and `τ` being
laws. The two are kept so that the statement is unchanged. That the count alone does not serve is
`fixed_set_count_not_enough`. -/
theorem corollary5_1_fixed (P : Process N Ω) (fell : Ω → Fin N → Bool) (F : Finset (Fin N)) (h T m : ℕ) (w W : ℝ)
    (wt : ℕ → Bool → Fin m → ℝ) (σ : ℕ → Bool → Fin m → Bool → Bool × Bool → ℝ)
    (τ : ℕ → Bool → Fin m → Bool × Bool → ℝ)
    (laws : ∀ t k j a, IsLaw (σ t k j a)) (lawsF : ∀ t k j, IsLaw (τ t k j))
    (form : ∀ z hist, hist.length < T → P.reach z hist → allPass (workPass h w W fell) hist →
      ∀ k x φ, (∑ o, if fell o = φ then P.law z hist (k, x, o) else 0) =
        ∑ j, wt hist.length k j * ∏ i, if i ∈ F then τ hist.length k j (x i, φ i)
          else σ hist.length k j ((now z hist).1 i) (x i, φ i)) :
    ∃ K : ℕ → ℕ → ℕ → ℝ,
      (∀ z hist, hist.length < T → P.reach z hist → allPass (workPass h w W fell) hist → ∀ c',
        P.passLaw (workPass h w W fell) (fun y => countOff F y.1) z hist c' =
          K hist.length (countOff F (now z hist).1) c') ∧
      P.failWithin (workPass h w W fell) T = 1 - ∑ z, P.init z * massLeft K N T 0 (countOff F z.1) := by
  sorry

/-- **With a fixed set, the count alone is not a state.** Two roles; role 0 is always on the fallback, bad with chance
1/2 whatever it was; role 1 takes a new candidate and keeps its kind (μ = ν = 0 and nothing is turned down).
From one bad role in role 0, or one in role 1, the next count has different laws, so no kernel on the count serves; the
count outside role 0 differs between the two starts. -/
theorem fixed_set_count_not_enough :
    ∃ P : Process 2 Unit,
      P.init (![true, false], ()) = 1 / 2 ∧ P.init (![false, true], ()) = 1 / 2 ∧
      (∀ z hist x, P.law z hist (true, x, ()) = 0) ∧
      (∀ z hist x, P.law z hist (false, x, ()) = coin (1 / 2 : ℝ) (x 0) * (if x 1 = (now z hist).1 1 then 1 else 0)) ∧
      count (![true, false] : Roles 2) = count (![false, true] : Roles 2) ∧
      countOff ({0} : Finset (Fin 2)) (![true, false] : Roles 2) ≠ countOff ({0} : Finset (Fin 2)) (![false, true] : Roles 2) ∧
      P.countLaw (![true, false], ()) [] 2 = 0 ∧ P.countLaw (![false, true], ()) [] 2 = 1 / 2 ∧
      ¬ ∃ K : ℕ → ℕ → ℕ → ℝ, ∀ z hist, hist.length < 1 → P.reach z hist →
          ∀ b', P.countLaw z hist b' = K hist.length (count (now z hist).1) b' := by
  sorry

/-! ### Section 6: the link from μ, f and η to q -/

/-- **The link from μ, f and η to q** (section 6): "In the example a blind round detects nothing, and a good parent's
role ends bad with probability q = fη + (1 − fη)μ." Under the events of `eventLaw` in a round that is blind for certain,
a role ends bad with chance `fη + (1 − fη) m_x`, which is (1) at detection 0, and good with the rest. -/
theorem blind_chance (x : Bool) (v : Rates ℝ) :
    blindEnd x v true = qOf (candBad x v) (v 3) (v 4) ∧
    blindEnd x v true = lifecycle x v 0 ∧
    blindEnd x v false = 1 - blindEnd x v true := by
  sorry

/-- "Since p₁ is larger than p₀ in a blind round, this q is the smaller of the two": a good parent's role has the smaller
chance in a blind round when `μ ≤ 1 − ν` and `fη ≤ 1`. -/
theorem blind_chance_least (v : Rates ℝ) (hfη : v 3 * v 4 ≤ 1) (hμν : v 0 ≤ 1 - v 1) :
    blindEnd false v true ≤ blindEnd true v true := by
  sorry

/-- **Proposition 6 with q computed from the rates.** Hypothesis (i) of Proposition 6, and (ii) derived from events: on
every reachable history in which no round so far has ended with `h` or more bad roles, the law of the roles within a
blind round (summed over the record) is a mixture, over whatever the controller settles before the roles are filled, of
laws under which the roles are independent and each role either takes a new candidate, under the events of `eventLaw` in
a blind round with rates that may differ by role, component and history, or the fallback. A role that takes a new
candidate has a candidate bad with chance at least `μ₀` (`μ₀ ≤ 1 − ν` for a bad parent), and `f ≥ f₀`, `η ≥ η₀`. A role
on the fallback has η at least `q`. Then (7) holds for every `q ≤ f₀η₀ + (1 − f₀η₀)μ₀`. With no role on the fallback,
`q = f₀η₀ + (1 − f₀η₀)μ₀`; with the fallback allowed, `q` = the smaller of that and the least η of a role on the fallback
(η₀ bounds only the fallback after a rejection): "then (7) holds with q = η" (Review M4: wording). Nothing is assumed
of rounds that are not blind, so the floor depends on detection there, on the choice of assessor and on adaptive rules
only through `s` and `q`. -/
theorem proposition6_from_rates (P : Process N Ω) (T h : ℕ) (hh : 1 ≤ h) (s q μ₀ f₀ η₀ : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hμ₀ : 0 ≤ μ₀) (hf₀ : 0 ≤ f₀) (hη₀ : 0 ≤ η₀)
    (hq_new : q ≤ qOf μ₀ f₀ η₀)
    (blind_often : ∀ z hist, hist.length < T → P.reach z hist → below h hist → s ≤ P.blind z hist)
    (blind_rounds : ∀ z hist, hist.length < T → P.reach z hist → below h hist →
      ∃ (m : ℕ) (w : Fin m → ℝ) (fb : Fin m → Fin N → Bool) (v : Fin m → Fin N → Rates ℝ),
        (∀ j, 0 ≤ w j) ∧ (∀ j i n, 0 ≤ v j i n ∧ v j i n ≤ 1) ∧
        (∀ j i, fb j i = false →
          μ₀ ≤ candBad ((now z hist).1 i) (v j i) ∧ f₀ ≤ v j i 3 ∧ η₀ ≤ v j i 4) ∧
        (∀ j i, fb j i = true → q ≤ v j i 4) ∧
        ∀ x, ∑ o, P.law z hist (true, x, o) =
          ∑ j, w j * ∏ i, blindRole (fb j i) ((now z hist).1 i) (v j i) (x i)) :
    1 - (1 - s * binTail N h q) ^ T ≤ P.crossing h T := by
  sorry

/-- **The link can be met:** for any rates in [0, 1] and any starting roles held with certainty, there is a process in
which every round is blind with chance `s = v 5`, every role takes a new candidate, the roles within a round of either
kind are independent, with the laws of `blindRole false` in a blind round and (1) at `d = v 2` in a normal one, and every
role ends each round bad with chance `badNext`, the chance of the certificate of milestone 2. With the example's rates
this is the worked example with the matched assessor. (Review M4: the normal rounds are now stated, so that the process
is the worked example and not only agrees with it in blind rounds.) -/
theorem blind_rounds_realized (v : Rates ℝ) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (x₀ : Roles N) :
    ∃ P : Process N Unit, P.init (x₀, ()) = 1 ∧
      (∀ z hist, P.blind z hist = v 5) ∧
      (∀ z hist x, ∑ o, P.law z hist (true, x, o) = v 5 * ∏ i, blindRole false ((now z hist).1 i) v (x i)) ∧
      (∀ z hist x, ∑ o, P.law z hist (false, x, o) =
        (1 - v 5) * indep (fun i => lifecycle ((now z hist).1 i) v (v 2)) x) ∧
      (∀ z hist i, P.marginal z hist i = badNext ((now z hist).1 i) v) := by
  sorry

/-- **The example's q** (section 6): "a good parent's role ends bad with probability q = fη + (1 − fη)μ = 0.02020".
Exactly, q = 0.020196, and a bad parent's role has 0.80004, so q is the smaller. (Review M4: split from the floors, so
that a slow proof of the floors cannot take q with it.) -/
theorem example_q :
    blindEnd false exampleRates true = 5049/250000 ∧
    blindEnd true exampleRates true = 20001/25000 := by
  sorry

/-- **The example's floors** (section 6): "With h = 5, π₅ = 5.26%, and with s = 0.05 and T = 40 the floor is 9.99%", and
with q = η, "a floor of 0.68%". Bounds of rounding to the nearest. Exact values: π₅ = 0.0525799..., the floor
0.0999440..., the floor at q = η 0.0068417.... Evaluated exactly, the two floors are fractions with about 21,600 and
8,000 digits; a proof should bound π_h by short fractions and use that (7) rises with π_h. (Review M4.) -/
theorem example_floor :
    (5255/100000 ≤ binTail 100 5 (5049/250000) ∧ binTail 100 5 (5049/250000) < 5265/100000) ∧
    (9985/100000 ≤ floor7 100 5 40 (5/100) (5049/250000) ∧ floor7 100 5 40 (5/100) (5049/250000) < 9995/100000) ∧
    (675/100000 ≤ floor7 100 5 40 (5/100) (1/100) ∧ floor7 100 5 40 (5/100) (1/100) < 685/100000) := by
  sorry

/-- **Proposition 6 with m roles** (section 6): "If in every blind round at least m roles meet (ii), Bin(m, q) replaces
Bin(N, q)." Within a blind round the law of the roles is a mixture of parts `L j`; in each part, the roles of a set
`S j` of at least `m` roles are independent of one another, each bad with chance at least `q`, while the other roles
may be anything and may depend on them. -/
theorem proposition6_m_roles (P : Process N Ω) (T h m : ℕ) (hh : 1 ≤ h) (s q : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (blind_often : ∀ z hist, hist.length < T → P.reach z hist → below h hist → s ≤ P.blind z hist)
    (some_roles_when_blind : ∀ z hist, hist.length < T → P.reach z hist → below h hist →
      ∃ (n : ℕ) (L : Fin n → Roles N → ℝ) (w : Fin n → ℝ) (S : Fin n → Finset (Fin N)) (q' : Fin n → Fin N → ℝ),
        (∀ j x, 0 ≤ L j x) ∧ (∀ j, m ≤ (S j).card) ∧ (∀ j i, i ∈ S j → q ≤ q' j i ∧ q' j i ≤ 1) ∧
        (∀ x, ∑ o, P.law z hist (true, x, o) = ∑ j, L j x) ∧
        ∀ j (y : Roles N), ∑ x, (if ∀ i ∈ S j, x i = y i then L j x else 0) =
          w j * ∏ i ∈ S j, coin (q' j i) (y i)) :
    1 - (1 - s * binTail m h q) ^ T ≤ P.crossing h T := by
  sorry

/-- **In the long run an outbreak is certain** (section 6, "Two limits"): "If sπ_h stays above some positive number,
the bound (7) tends to one as T grows, so a small steady risk in each round does not stay small: in the long run an
outbreak is certain." Here the hypotheses of Proposition 6 hold on every reachable history, with no last round, and
`s π_h > 0`. Then the bound and the crossing probability both tend to 1. `s` and `q` are lower bounds; the actual chance
of a blind round and the roles' chances may vary with the round and the history above them. This loses nothing (Review
M4): if bounds `s_t` and `q_t` by round have `s_t π_h(q_t) ≥ c > 0` with `s_t ≤ 1`, then `s_t ≥ c` and `π_h(q_t) ≥ c`,
so the fixed bounds `s = c` and the `q` with `π_h(q) = c` hold on every history, and `s π_h(q) = c² > 0`. -/
theorem outbreak_certain (P : Process N Ω) (h : ℕ) (hh : 1 ≤ h) (s q : ℝ) (hs1 : s ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hpos : 0 < s * binTail N h q)
    (blind_often : ∀ z hist, P.reach z hist → below h hist → s ≤ P.blind z hist)
    (independent_when_blind : ∀ z hist, P.reach z hist → below h hist →
      ∃ (m : ℕ) (w : Fin m → ℝ) (q' : Fin m → Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∀ j i, q ≤ q' j i ∧ q' j i ≤ 1) ∧
        ∀ x, ∑ o, P.law z hist (true, x, o) = ∑ j, w j * indep (q' j) x) :
    Filter.Tendsto (fun T : ℕ => 1 - (1 - s * binTail N h q) ^ T) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun T : ℕ => P.crossing h T) Filter.atTop (nhds 1) := by
  sorry

/-! ### Corollary 6.1 -/

/-- **Corollary 6.1(a)** (what cannot lower the floor). "The bound depends on s, q, h, N and T alone. Better detection
outside blind rounds leaves it unchanged. So do a choice of assessor and an adaptive rule that change neither s nor q."
Under the events, a role's law in a blind round does not involve the detection rate `d` or the chance `s` of a blind
round (they are `v 2` and `v 5`). So changing them changes neither hypothesis (ii) of `proposition6_from_rates` nor its
`q`; that theorem asks nothing of other rounds, and its bound is `floor7 N h T s q`. What carries the first half is the
definition of `eventLaw`: a blind round turns down no bad candidate, which is the paper's assumption. The second half
holds by the definition of `blindEnd`, which sets `s` to 1. The statement is about the bound, not the risk. (Review M4.) -/
theorem corollary6_1a (fb x : Bool) (v : Rates ℝ) (d s : ℝ) (b : Bool) :
    blindRole fb x (Function.update v 2 d) b = blindRole fb x v b ∧
    blindRole fb x (Function.update v 5 s) b = blindRole fb x v b := by
  sorry

/-- The upper tail of a binomial law grows with the chance `q`, strictly when `1 ≤ h ≤ N`. -/
theorem binTail_mono (N h : ℕ) (q' q : ℝ) (hq' : 0 ≤ q') (hle : q' ≤ q) (hq1 : q ≤ 1) :
    binTail N h q' ≤ binTail N h q ∧ (1 ≤ h → h ≤ N → q' < q → binTail N h q' < binTail N h q) := by
  sorry

/-- **Corollary 6.1(b), the floor.** "Less blindness lowers s." A smaller `s` or a smaller `q` gives a floor (7) no
higher, and a strictly lower one when `T ≥ 1`, `1 ≤ h ≤ N`, and the other of the two is positive. -/
theorem corollary6_1b_floor (N h T : ℕ) (s' s q' q : ℝ) (hs' : 0 ≤ s') (hs : s' ≤ s) (hs1 : s ≤ 1)
    (hq' : 0 ≤ q') (hq : q' ≤ q) (hq1 : q ≤ 1) :
    floor7 N h T s' q' ≤ floor7 N h T s q ∧
    (1 ≤ T → 1 ≤ h → h ≤ N → 0 < q' → s' < s → floor7 N h T s' q' < floor7 N h T s q) ∧
    (1 ≤ T → 1 ≤ h → h ≤ N → 0 < s' → q' < q → floor7 N h T s' q' < floor7 N h T s q) := by
  sorry

/-- **Corollary 6.1(b), the rates.** "Care that lowers the rate of defects that a blind gate would pass lowers q, as do
a smaller η and a smaller f." For rates in [0, 1], `q = fη + (1 − fη)m` does not rise when `m`, `f` or `η` falls, and
falls strictly with `m` when `fη < 1`, with `f` when `η > 0` and `m < 1`, and with `η` when `f > 0` and `m < 1`. -/
theorem corollary6_1b_rates (m' m f' f η' η : ℝ) (hm' : 0 ≤ m') (hm : m' ≤ m) (hm1 : m ≤ 1)
    (hf' : 0 ≤ f') (hf : f' ≤ f) (hf1 : f ≤ 1) (hη' : 0 ≤ η') (hη : η' ≤ η) (hη1 : η ≤ 1) :
    qOf m' f' η' ≤ qOf m f η ∧
    (f * η < 1 → m' < m → qOf m' f η < qOf m f η) ∧
    (0 < η → m < 1 → f' < f → qOf m f' η < qOf m f η) ∧
    (0 < f → m < 1 → η' < η → qOf m f η' < qOf m f η) := by
  sorry

/-- The upper tail of a binomial law with fewer trials is no larger, and strictly smaller when `1 ≤ h ≤ m` and
`0 < q < 1`. A lemma for `corollary6_1b_fallback`; it has no fallback in it. (Review M4: renamed from
`corollary6_1b_fallback`, strict part added.) -/
theorem binTail_fewer_roles (m' m h : ℕ) (q : ℝ) (hm : m' ≤ m) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    binTail m' h q ≤ binTail m h q ∧
      (m' < m → 1 ≤ h → h ≤ m → 0 < q → q < 1 → binTail m' h q < binTail m h q) := by
  sorry

/-- **Corollary 6.1(b), the fallback** (Review M4): "A fallback with η below q, used for more roles, lowers the floor as
well", where the floor is the bound that Proposition 6 certifies. In every blind round each role takes a new candidate,
under the events of `eventLaw` in a blind round with rates bounded as in `proposition6_from_rates`, or the fallback, bad
with chance at least `ηF`; in each component at most `k` roles take the fallback. Then (7) holds with `Bin(N − k, q)`
(the roles that take a new candidate, as in `proposition6_m_roles`) and with `Bin(N, min(q, ηF))` (every role, as in
`proposition6_from_rates`). The floor certified is the larger of the two. As `k` grows the first does not rise
(`binTail_fewer_roles`) and the second does not change, so the certified floor does not rise; it falls while the first is
the larger. In the example (q = 0.020196, ηF = 0.01, h = 5) it falls from 9.99% at k = 0 to the floor at q = η, 0.68%, at
k = 50, and stays there. That the risk falls is not stated. -/
theorem corollary6_1b_fallback (P : Process N Ω) (T h k : ℕ) (hh : 1 ≤ h) (s q μ₀ f₀ η₀ ηF : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hμ₀ : 0 ≤ μ₀) (hf₀ : 0 ≤ f₀) (hη₀ : 0 ≤ η₀)
    (hηF : 0 ≤ ηF) (hq_new : q ≤ qOf μ₀ f₀ η₀)
    (blind_often : ∀ z hist, hist.length < T → P.reach z hist → below h hist → s ≤ P.blind z hist)
    (blind_rounds : ∀ z hist, hist.length < T → P.reach z hist → below h hist →
      ∃ (m : ℕ) (w : Fin m → ℝ) (fb : Fin m → Fin N → Bool) (v : Fin m → Fin N → Rates ℝ),
        (∀ j, 0 ≤ w j) ∧ (∀ j i n, 0 ≤ v j i n ∧ v j i n ≤ 1) ∧
        (∀ j, (Finset.univ.filter (fun i => fb j i = true)).card ≤ k) ∧
        (∀ j i, fb j i = false →
          μ₀ ≤ candBad ((now z hist).1 i) (v j i) ∧ f₀ ≤ v j i 3 ∧ η₀ ≤ v j i 4) ∧
        (∀ j i, fb j i = true → ηF ≤ v j i 4) ∧
        ∀ x, ∑ o, P.law z hist (true, x, o) =
          ∑ j, w j * ∏ i, blindRole (fb j i) ((now z hist).1 i) (v j i) (x i)) :
    1 - (1 - s * binTail (N - k) h q) ^ T ≤ P.crossing h T ∧
    1 - (1 - s * binTail N h (min q ηF)) ^ T ≤ P.crossing h T := by
  sorry

/-- What happens to one role in one round when the parent takes care: the round is blind, the candidate has a defect
before care, care removes it, the gate turns the candidate down, the fallback is bad. -/
abbrev CareEvents := Bool × Bool × Bool × Bool × Bool

/-- The law of these events given the parent. The candidate has a defect with chance `m` (`candBad x v`). Care removes
a defect with chance `c` in a normal round, and in a blind round only if `careBlind` (care that does not fail with the
gate). The gate turns down a defect that care left with chance `dRest` in a normal round and never in a blind one, and a
candidate without a defect with chance `f`. `dRest` is the gate's detection of what care leaves: `d` for care that is
independent of the gate, and lower, down to 0, for care that finds only what a working gate would find. The fallback is
bad with chance `η`. -/
noncomputable def careLaw (x : Bool) (v : Rates ℝ) (c dRest : ℝ) (careBlind : Bool) (e : CareEvents) : ℝ :=
  coin (v 5) e.1 * coin (candBad x v) e.2.1 *
    coin (if e.2.1 = true ∧ (e.1 = false ∨ careBlind = true) then c else 0) e.2.2.1 *
    coin (if e.2.1 = true ∧ e.2.2.1 = false then (if e.1 = true then 0 else dRest) else v 3) e.2.2.2.1 *
    coin (v 4) e.2.2.2.2

/-- The role ends bad: a bad fallback after a rejection, a defect that care did not remove otherwise. -/
def careEndsBad (e : CareEvents) : Bool := if e.2.2.2.1 = true then e.2.2.2.2 else (e.2.1 && !e.2.2.1)

/-- **Corollary 6.1(c).** "Care that fails in the same rounds as the gate leaves q, and so the floor, unchanged. Care
that finds only what a working gate would find, but also finds it when the gate is blind, lowers q." Without care
(`c = 0`, `dRest = d`) the events give `badNext`, as in milestone 2. In a round that is blind for certain, care that fails
with the gate leaves the chance `blindEnd` of `blind_chance`, whatever `c` and `dRest`; care that works in blind rounds
gives `fη + (1 − fη) m (1 − c)`, whatever `dRest`, so also when care finds only what a working gate would find
(`dRest = 0`). That is strictly lower when `c > 0`, `m > 0` and `fη < 1`. -/
theorem corollary6_1c (x : Bool) (v : Rates ℝ) (c dRest : ℝ) (careBlind : Bool) :
    (∑ e, if careEndsBad e = true then careLaw x v 0 (v 2) careBlind e else 0) = badNext x v ∧
    (∑ e, if careEndsBad e = true then careLaw x (Function.update v 5 1) c dRest false e else 0) =
      blindEnd x v true ∧
    (∑ e, if careEndsBad e = true then careLaw x (Function.update v 5 1) c dRest true e else 0) =
      qOf (candBad x v * (1 - c)) (v 3) (v 4) ∧
    (0 < c → 0 < candBad x v → v 3 * v 4 < 1 →
      (∑ e, if careEndsBad e = true then careLaw x (Function.update v 5 1) c dRest true e else 0) <
        blindEnd x v true) := by
  sorry

end AfS
