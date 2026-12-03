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
/-
PROOF FILE, PART B (Proofs_M4b_v2.lean, 2 December 2026). The block above is the header of Statements_M4_v2.lean
(82b38e161283ef57...), copied word for word; "every proof is open here" describes that file, not this one. This file
proves the 15 theorems of section 6 and Corollary 6.1; sections 3 to 5 are proved in Proofs_M4a_v2.lean. Every
definition and structure of the statements file is copied here word for word, and each of the 15 statements is copied
word for word. Helper lemmas, some copied from the proofs of milestone 1 (Proofs.lean), stand before section 6.
PROOF_NOTES_M4b.md lists them. Version 2 changes this block and the header only; the proofs are those of
Proofs_M4b.lean (e348c080f90d3eb3...), where this block stood, by a slip, inside the copied header.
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

/-! ### Corollary 3.1 -/

/-- The least detection rate that Corollary 3.1 asks of a parent of kind `x` for a target `t`, a negative value read as
zero: `max 0 ((m + (1 - m) f η - t) / (m (1 - η)))`. It is meant for `m > 0` and `η < 1`. -/
noncomputable def needD (x : Bool) (v : Rates ℝ) (t : ℝ) : ℝ :=
  max 0 ((candBad x v + (1 - candBad x v) * v 3 * v 4 - t) / (candBad x v * (1 - v 4)))

/-! ### Section 4: labels -/

/-- A label from a study: `some true` certified bad, `some false` certified good, `none` unresolved. -/
abbrev Label := Option Bool

/-- The number of roles with the label `l`. -/
def nLabel (l : Label) (L : Fin N → Label) : ℕ := (Finset.univ.filter (fun i => L i = l)).card

/-- The labels are right: a role certified bad is bad, and a role certified good is good. -/
def labelsRight (x : Roles N) (L : Fin N → Label) : Bool :=
  decide (∀ i, (L i = (some true : Label) → x i = true) ∧ (L i = (some false : Label) → x i = false))

/-! ### Proposition 5 and the law (6) -/

/-- The law of one role's outcome (ends bad, holds the fallback) in a round of kind `k`, from the events of `eventLaw`:
`k = true` is a blind round. A role holds the fallback when the gate turned its candidate down. -/
noncomputable def roleOut (k x : Bool) (v : Rates ℝ) (o : Bool × Bool) : ℝ :=
  ∑ e, if endsBad e = o.1 ∧ e.2.2.1 = o.2 then eventLaw x (Function.update v 5 (if k = true then 1 else 0)) e
    else 0

/-! ### Corollary 5.1 -/

/-! ### Helper lemmas for section 6 and Corollary 6.1 (proof file M4b)

The lemmas `law_mul_le`, `init_mul_le`, `tailSum` to `binTail_bounds`, `one_round` and `proposition6_m1` are copied from
the proofs of milestone 1 (Proofs.lean); `proposition6_m1` is milestone 1's `proposition6`, renamed, and `never_le_gen`
and `prop6_gen` are milestone 1's `never_le` and `proposition6` with the binomial tail replaced by any `pr` in [0, 1].
The two `set_option` lines switch off the linters for deprecated names (`if_pos`, `mul_le_one₀`, ...) and for unused
variables (among them hypotheses of fixed statements that a proof does not need); they change no statement. -/

set_option linter.deprecated false
set_option linter.unusedVariables false

theorem law_mul_le (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (r : Round N Ω) (a b : ℝ)
    (h : 0 < P.law z hist r → a ≤ b) : P.law z hist r * a ≤ P.law z hist r * b := by
  rcases (P.nonneg z hist r).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h h0) h0.le

theorem init_mul_le (P : Process N Ω) (z : State N Ω) (a b : ℝ)
    (h : 0 < P.init z → a ≤ b) : P.init z * a ≤ P.init z * b := by
  rcases (P.init_nonneg z).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h h0) h0.le

/-- The chance that independent roles with chances `p` have at least `h` bad ones. -/
noncomputable def tailSum {n : ℕ} (p : Fin n → ℝ) (h : ℕ) : ℝ :=
  ∑ x : Roles n, if h ≤ count x then indep p x else 0

theorem count_cons {n : ℕ} (b : Bool) (y : Roles n) :
    count (Fin.cons b y : Roles (n + 1)) = (if b = true then 1 else 0) + count y := by
  simp only [count, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp

theorem indep_cons {n : ℕ} (p : Fin (n + 1) → ℝ) (b : Bool) (y : Roles n) :
    indep p (Fin.cons b y : Roles (n + 1)) = (if b = true then p 0 else 1 - p 0) * indep (fun i => p i.succ) y := by
  simp only [indep]
  rw [Fin.prod_univ_succ]
  simp

theorem tailSum_succ {n : ℕ} (p : Fin (n + 1) → ℝ) (h : ℕ) :
    tailSum p h = p 0 * tailSum (fun i => p i.succ) (h - 1) + (1 - p 0) * tailSum (fun i => p i.succ) h := by
  unfold tailSum
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
    (fun by' => if h ≤ count (Fin.cons by'.1 by'.2 : Roles (n + 1)) then indep p (Fin.cons by'.1 by'.2) else 0)
    _ (fun by' => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [count_cons, indep_cons, if_true, Bool.false_eq_true, if_false, zero_add]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hc : h - 1 ≤ count y
    · rw [if_pos (by omega), if_pos hc]
    · rw [if_neg (by omega), if_neg hc, mul_zero]
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hc : h ≤ count y
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc, mul_zero]

theorem indep_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x : Roles n) : 0 ≤ indep p x := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

theorem tailSum_anti {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {h h' : ℕ} (hh : h' ≤ h) :
    tailSum p h ≤ tailSum p h' := by
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hc : h ≤ count x
  · rw [if_pos hc, if_pos (hh.trans hc)]
  · rw [if_neg hc]
    split_ifs
    · exact indep_nonneg p hp x
    · exact le_rfl

theorem tailSum_zero {n : ℕ} (p : Fin n → ℝ) : tailSum p 0 = 1 := by
  induction n with
  | zero => simp [tailSum, indep]
  | succ n ih => rw [tailSum_succ, Nat.zero_sub, ih]; ring

theorem sum_indep {n : ℕ} (p : Fin n → ℝ) : ∑ x : Roles n, indep p x = 1 := by
  rw [← tailSum_zero p]
  simp [tailSum]

/-- Larger chances make a larger tail: the comparison with the binomial law. -/
theorem tailSum_const_le {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (p : Fin n → ℝ) (hp : ∀ i, q ≤ p i ∧ p i ≤ 1) (h : ℕ) :
    tailSum (fun _ : Fin n => q) h ≤ tailSum p h := by
  induction n generalizing h with
  | zero => simp [tailSum, indep]
  | succ n ih =>
    rw [tailSum_succ, tailSum_succ p]
    have hp' : ∀ i : Fin n, q ≤ p i.succ ∧ p i.succ ≤ 1 := fun i => hp i.succ
    have h1 := ih (fun i => p i.succ) hp' (h - 1)
    have h2 := ih (fun i => p i.succ) hp' h
    have h3 := tailSum_anti (fun i : Fin n => p i.succ) (fun i => ⟨hq.trans (hp' i).1, (hp' i).2⟩) (Nat.sub_le h 1)
    have h4 := hp 0
    have h5 : 0 ≤ 1 - q := by linarith [(hp 0).1.trans (hp 0).2]
    have a1 := mul_le_mul_of_nonneg_left h1 hq
    have a2 := mul_le_mul_of_nonneg_left h2 h5
    have a3 := mul_nonneg (sub_nonneg.2 h4.1) (sub_nonneg.2 h3)
    nlinarith

/-- A state of the roles is the set of the bad ones. -/
def badSet (n : ℕ) : Roles n ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun s := fun i => decide (i ∈ s)
  left_inv x := by funext i; simp
  right_inv s := by ext i; simp

theorem indep_const {n : ℕ} (q : ℝ) (x : Roles n) :
    indep (fun _ : Fin n => q) x = q ^ count x * (1 - q) ^ (n - count x) := by
  unfold indep count
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => x i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem tailSum_const (n h : ℕ) (q : ℝ) : tailSum (fun _ : Fin n => q) h = binTail n h q := by
  unfold tailSum binTail
  have e : ∀ x : Roles n, (if h ≤ count x then indep (fun _ : Fin n => q) x else 0)
      = (fun m : ℕ => if h ≤ m then q ^ m * (1 - q) ^ (n - m) else 0) (badSet n x).card := by
    intro x
    rw [indep_const]
    rfl
  simp only [e]
  rw [Equiv.sum_comp (badSet n) (fun s : Finset (Fin n) =>
    (fun m : ℕ => if h ≤ m then q ^ m * (1 - q) ^ (n - m) else 0) s.card)]
  have hpow := Finset.sum_powerset_apply_card
    (x := (Finset.univ : Finset (Fin n))) (fun m : ℕ => if h ≤ m then q ^ m * (1 - q) ^ (n - m) else 0)
  rw [Finset.powerset_univ] at hpow
  refine Eq.trans hpow ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun m _ => by ring
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

theorem binTail_bounds (n h : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ binTail n h q ∧ binTail n h q ≤ 1 := by
  rw [← tailSum_const]
  refine ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact indep_nonneg _ (fun _ => ⟨hq, hq1⟩) x
    · exact le_rfl
  · exact (tailSum_anti _ (fun _ => ⟨hq, hq1⟩) (Nat.zero_le h)).trans (tailSum_zero _).le

/-- In one round the count ends at `h` or more with chance at least `s π_h`. (Milestone 1.) -/
theorem one_round (P : Process N Ω) (h : ℕ) (s q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (z : State N Ω) (hist : Rounds N Ω) (hs : s ≤ P.blind z hist)
    (mix : ∃ (m : ℕ) (w : Fin m → ℝ) (q' : Fin m → Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∀ j i, q ≤ q' j i ∧ q' j i ≤ 1) ∧
        ∀ x, ∑ o, P.law z hist (true, x, o) = ∑ j, w j * indep (q' j) x) :
    s * binTail N h q ≤ ∑ r, if h ≤ count r.2.1 then P.law z hist r else 0 := by
  obtain ⟨m, w, q', hw, hq', hx⟩ := mix
  have hπ := binTail_bounds N h q hq hq1
  have hblind : P.blind z hist = ∑ j, w j := by
    unfold Process.blind
    rw [Fintype.sum_prod_type]
    simp only [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, sum_indep, mul_one]
  have hsplit : ∑ r : Round N Ω, (if h ≤ count r.2.1 then P.law z hist r else 0)
      = (∑ x : Roles N, ∑ o, if h ≤ count x then P.law z hist (true, x, o) else 0)
        + ∑ x : Roles N, ∑ o, if h ≤ count x then P.law z hist (false, x, o) else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hfalse : 0 ≤ ∑ x : Roles N, ∑ o, if h ≤ count x then P.law z hist (false, x, o) else 0 := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun o _ => ?_
    split_ifs
    · exact P.nonneg _ _ _
    · exact le_rfl
  have htrue : ∑ x : Roles N, ∑ o, (if h ≤ count x then P.law z hist (true, x, o) else 0)
      = ∑ j, w j * tailSum (q' j) h := by
    have e : ∀ x : Roles N, ∑ o, (if h ≤ count x then P.law z hist (true, x, o) else 0)
        = ∑ j, w j * (if h ≤ count x then indep (q' j) x else 0) := by
      intro x
      by_cases hc : h ≤ count x
      · simp only [if_pos hc]; exact hx x
      · simp [if_neg hc]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, tailSum]
  have hge : (∑ j, w j) * binTail N h q ≤ ∑ j, w j * tailSum (q' j) h := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
    rw [← tailSum_const]
    exact tailSum_const_le q hq (q' j) (hq' j) h
  have h1 : s * binTail N h q ≤ (∑ j, w j) * binTail N h q :=
    mul_le_mul_of_nonneg_right (hblind ▸ hs) hπ.1
  rw [hsplit, htrue]
  linarith

/-- Milestone 1's `never_le`, for any per-round chance `s * pr` of crossing. -/
theorem never_le_gen (P : Process N Ω) (T h : ℕ) (s pr : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hp0 : 0 ≤ pr) (hp1 : pr ≤ 1) (z : State N Ω)
    (round : ∀ hist, hist.length < T → P.reach z hist → below h hist →
      s * pr ≤ ∑ r, if h ≤ count r.2.1 then P.law z hist r else 0) :
    ∀ (n : ℕ) (hist : Rounds N Ω), hist.length + n ≤ T → P.reach z hist → below h hist →
      P.never h z n hist ≤ (1 - s * pr) ^ n := by
  have hb : 0 ≤ 1 - s * pr := by nlinarith [mul_le_one₀ hs1 hp0 hp1]
  intro n
  induction n with
  | zero => intro hist _ _ _; simp [Process.never]
  | succ n ih =>
    intro hist hlen hreach hbelow
    have h1 : P.never h z (n + 1) hist
        ≤ ∑ r, P.law z hist r * (if h ≤ count r.2.1 then 0 else (1 - s * pr) ^ n) := by
      show ∑ r, P.law z hist r * (if h ≤ count r.2.1 then 0 else P.never h z n (r :: hist)) ≤ _
      refine Finset.sum_le_sum fun r _ => law_mul_le P z hist r _ _ fun hr => ?_
      by_cases hc : h ≤ count r.2.1
      · simp [hc]
      · simp only [hc, if_false]
        refine ih (r :: hist) (by simp only [List.length_cons]; omega) ⟨hreach, hr⟩ ?_
        intro r' hr'
        rcases List.mem_cons.1 hr' with e | e
        · rw [e]; omega
        · exact hbelow r' e
    have h2 : ∑ r, P.law z hist r * (if h ≤ count r.2.1 then 0 else (1 - s * pr) ^ n)
        = (1 - ∑ r, if h ≤ count r.2.1 then P.law z hist r else 0) * (1 - s * pr) ^ n := by
      rw [← P.total z hist, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hc : h ≤ count r.2.1 <;> simp [hc]
    have h3 := round hist (by omega) hreach hbelow
    calc P.never h z (n + 1) hist
        ≤ (1 - ∑ r, if h ≤ count r.2.1 then P.law z hist r else 0) * (1 - s * pr) ^ n := h2 ▸ h1
      _ ≤ (1 - s * pr) * (1 - s * pr) ^ n :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb n)
      _ = (1 - s * pr) ^ (n + 1) := by ring

/-- Milestone 1's `proposition6`, for any per-round chance `s * pr` of crossing. -/
theorem prop6_gen (P : Process N Ω) (T h : ℕ) (s pr : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hp0 : 0 ≤ pr) (hp1 : pr ≤ 1)
    (round : ∀ z hist, hist.length < T → P.reach z hist → below h hist →
      s * pr ≤ ∑ r, if h ≤ count r.2.1 then P.law z hist r else 0) :
    1 - (1 - s * pr) ^ T ≤ P.crossing h T := by
  unfold Process.crossing
  have h1 : ∑ z, P.init z * P.never h z T [] ≤ ∑ z, P.init z * (1 - s * pr) ^ T := by
    refine Finset.sum_le_sum fun z _ => init_mul_le P z _ _ fun hz => ?_
    exact never_le_gen P T h s pr hs hs1 hp0 hp1 z (fun hist hl hr hb => round z hist hl hr hb) T [] (by simp) hz
      (by intro r hr; simp at hr)
  rw [← Finset.sum_mul, P.init_total, one_mul] at h1
  linarith

/-- Milestone 1's Proposition 6 (its `proposition6`, renamed). -/
theorem proposition6_m1 (P : Process N Ω) (T h : ℕ) (hh : 1 ≤ h) (s q : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (blind_often : ∀ z hist, hist.length < T → P.reach z hist → below h hist → s ≤ P.blind z hist)
    (independent_when_blind : ∀ z hist, hist.length < T → P.reach z hist → below h hist →
      ∃ (m : ℕ) (w : Fin m → ℝ) (q' : Fin m → Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∀ j i, q ≤ q' j i ∧ q' j i ≤ 1) ∧
        ∀ x, ∑ o, P.law z hist (true, x, o) = ∑ j, w j * indep (q' j) x) :
    1 - (1 - s * binTail N h q) ^ T ≤ P.crossing h T := by
  have hπ := binTail_bounds N h q hq hq1
  exact prop6_gen P T h s (binTail N h q) hs hs1 hπ.1 hπ.2 fun z hist hl hr hb =>
    one_round P h s q hq hq1 z hist (blind_often z hist hl hr hb) (independent_when_blind z hist hl hr hb)

theorem never_nonneg (P : Process N Ω) (h : ℕ) (z : State N Ω) :
    ∀ (n : ℕ) (hist : Rounds N Ω), 0 ≤ P.never h z n hist := by
  intro n
  induction n with
  | zero => intro hist; simp [Process.never]
  | succ n ih =>
    intro hist
    show 0 ≤ ∑ r, P.law z hist r * (if h ≤ count r.2.1 then 0 else P.never h z n (r :: hist))
    refine Finset.sum_nonneg fun r _ => mul_nonneg (P.nonneg _ _ _) ?_
    split_ifs
    · exact le_rfl
    · exact ih _

theorem crossing_le_one (P : Process N Ω) (h T : ℕ) : P.crossing h T ≤ 1 := by
  unfold Process.crossing
  have : 0 ≤ ∑ z, P.init z * P.never h z T [] :=
    Finset.sum_nonneg fun z _ => mul_nonneg (P.init_nonneg z) (never_nonneg P h z T [])
  linarith

/-! #### Rates, `coin`, `qOf` and the law of a role in a blind round -/

theorem candBad_false (v : Rates ℝ) : candBad false v = v 0 := by simp [candBad]

theorem candBad_true (v : Rates ℝ) : candBad true v = 1 - v 1 := by simp [candBad]

theorem coin_nonneg (p : ℝ) (b : Bool) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ coin p b := by
  cases b
  · show 0 ≤ (if false = true then p else 1 - p)
    simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · show 0 ≤ (if true = true then p else 1 - p)
    simp only [↓reduceIte]; exact h0

theorem prod_coin (p : Fin N → ℝ) (x : Roles N) : ∏ i, coin (p i) (x i) = indep p x := by rfl

theorem candBad_range (x : Bool) (v : Rates ℝ) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) :
    0 ≤ candBad x v ∧ candBad x v ≤ 1 := by
  cases x
  · rw [candBad_false]; exact hv 0
  · rw [candBad_true]; constructor <;> linarith [(hv 1).1, (hv 1).2]

theorem qOf_range (m f η : ℝ) (hm : 0 ≤ m) (hm1 : m ≤ 1) (hf : 0 ≤ f) (hf1 : f ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ qOf m f η ∧ qOf m f η ≤ 1 := by
  unfold qOf
  have a : f * η ≤ 1 := mul_le_one₀ hf1 hη hη1
  have b : 0 ≤ f * η := mul_nonneg hf hη
  have c1 := mul_nonneg (sub_nonneg.2 a) hm
  have c2 := mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 hm1)
  constructor <;> nlinarith

theorem qOf_mono (m' m f' f η' η : ℝ) (hm' : 0 ≤ m') (hm : m' ≤ m) (hm1 : m ≤ 1)
    (hf' : 0 ≤ f') (hf : f' ≤ f) (hf1 : f ≤ 1) (hη' : 0 ≤ η') (hη : η' ≤ η) (hη1 : η ≤ 1) :
    qOf m' f' η' ≤ qOf m f η := by
  unfold qOf
  have a1 : f' * η' ≤ f * η := mul_le_mul hf hη hη' (hf'.trans hf)
  have a2 : f' * η' ≤ 1 := a1.trans (mul_le_one₀ hf1 (hη'.trans hη) hη1)
  have a3 : 0 ≤ (m - m') * (1 - f' * η') := mul_nonneg (by linarith) (by linarith)
  have a4 : 0 ≤ (f * η - f' * η') * (1 - m) := mul_nonneg (by linarith) (by linarith)
  have e : f * η + (1 - f * η) * m - (f' * η' + (1 - f' * η') * m')
      = (m - m') * (1 - f' * η') + (f * η - f' * η') * (1 - m) := by ring
  linarith

theorem blindEnd_true (x : Bool) (v : Rates ℝ) : blindEnd x v true = qOf (candBad x v) (v 3) (v 4) := by
  cases x <;> simp [blindEnd, eventLaw, endsBad, coin, candBad, qOf, Fintype.sum_prod_type, Function.update] <;> ring

theorem blindEnd_false (x : Bool) (v : Rates ℝ) : blindEnd x v false = 1 - qOf (candBad x v) (v 3) (v 4) := by
  cases x <;> simp [blindEnd, eventLaw, endsBad, coin, candBad, qOf, Fintype.sum_prod_type, Function.update] <;> ring

theorem qOf_lifecycle (x : Bool) (v : Rates ℝ) : qOf (candBad x v) (v 3) (v 4) = lifecycle x v 0 := by
  unfold qOf lifecycle; ring

theorem blindq_range (x : Bool) (v : Rates ℝ) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) :
    0 ≤ qOf (candBad x v) (v 3) (v 4) ∧ qOf (candBad x v) (v 3) (v 4) ≤ 1 := by
  exact qOf_range _ _ _ (candBad_range x v hv).1 (candBad_range x v hv).2 (hv 3).1 (hv 3).2 (hv 4).1 (hv 4).2

theorem lifecycle_range (x : Bool) (v : Rates ℝ) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (d : ℝ) (hd : 0 ≤ d)
    (hd1 : d ≤ 1) : 0 ≤ lifecycle x v d ∧ lifecycle x v d ≤ 1 := by
  obtain ⟨hm, hm1⟩ := candBad_range x v hv
  have h3 := hv 3
  have h4 := hv 4
  unfold lifecycle
  have a1 : 0 ≤ candBad x v * (1 - d) := mul_nonneg hm (by linarith)
  have a2 : 0 ≤ candBad x v * d * v 4 := mul_nonneg (mul_nonneg hm hd) h4.1
  have a3 : 0 ≤ (1 - candBad x v) * v 3 * v 4 := mul_nonneg (mul_nonneg (by linarith) h3.1) h4.1
  have a4 : candBad x v * d * v 4 ≤ candBad x v * d := mul_le_of_le_one_right (mul_nonneg hm hd) h4.2
  have a5 : v 3 * v 4 ≤ 1 := mul_le_one₀ h3.2 h4.1 h4.2
  have a6 : (1 - candBad x v) * (v 3 * v 4) ≤ (1 - candBad x v) * 1 :=
    mul_le_mul_of_nonneg_left a5 (by linarith)
  have e : (1 - candBad x v) * v 3 * v 4 = (1 - candBad x v) * (v 3 * v 4) := by ring
  constructor <;> nlinarith

theorem blindRole_coin (fb x : Bool) (v : Rates ℝ) (b : Bool) :
    blindRole fb x v b = coin (if fb = true then v 4 else qOf (candBad x v) (v 3) (v 4)) b := by
  cases fb <;> cases b <;> simp [blindRole, coin, blindEnd_true, blindEnd_false]

theorem blindRole_nonneg (fb x : Bool) (v : Rates ℝ) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (b : Bool) :
    0 ≤ blindRole fb x v b := by
  rw [blindRole_coin]
  cases fb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact coin_nonneg _ b (blindq_range x v hv).1 (blindq_range x v hv).2
  · simp only [↓reduceIte]
    exact coin_nonneg _ b (hv 4).1 (hv 4).2

theorem blindRole_sum (fb x : Bool) (v : Rates ℝ) : blindRole fb x v true + blindRole fb x v false = 1 := by
  rw [blindRole_coin, blindRole_coin]
  simp [coin]

/-! #### Sums over the roles -/

/-- The chance that role `i` is bad under independent roles. -/
theorem indep_marg (p : Fin N → ℝ) (i : Fin N) :
    ∑ x : Roles N, (if x i = true then indep p x else 0) = p i := by
  have e : ∀ x : Roles N, (if x i = true then indep p x else 0)
      = ∏ j, (if j = i then (if x j = true then p j else 0) else (if x j = true then p j else 1 - p j)) := by
    intro x
    by_cases hx : x i = true
    · rw [if_pos hx]
      unfold indep
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hx]
      · simp [hj]
    · rw [if_neg hx]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])
  simp only [e]
  rw [← Fintype.prod_sum (fun j (b : Bool) =>
    if j = i then (if b = true then p j else 0) else (if b = true then p j else 1 - p j))]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem sum_indep_unit (p : Fin N → ℝ) : ∑ y : State N Unit, indep p y.1 = 1 := by
  rw [Fintype.sum_prod_type]
  simp [sum_indep]

theorem indep_marg_unit (p : Fin N → ℝ) (i : Fin N) (c : ℝ) :
    ∑ y : State N Unit, (if y.1 i = true then c * indep p y.1 else 0) = c * p i := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [← indep_marg p i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- A product law, summed over the roles outside `S`, where every factor outside `S` is a law. -/
theorem prod_marg (S : Finset (Fin N)) (f : Fin N → Bool → ℝ) (hf : ∀ i, i ∉ S → f i true + f i false = 1)
    (c : ℝ) (y : Roles N) :
    ∑ x : Roles N, (if ∀ i ∈ S, x i = y i then c * ∏ i, f i (x i) else 0) = c * ∏ i ∈ S, f i (y i) := by
  have e : ∀ x : Roles N, (if ∀ i ∈ S, x i = y i then c * ∏ i, f i (x i) else 0)
      = c * ∏ i, (if i ∈ S then (if x i = y i then f i (x i) else 0) else f i (x i)) := by
    intro x
    by_cases hx : ∀ i ∈ S, x i = y i
    · rw [if_pos hx]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_pos (hx i hi)]
      · rw [if_neg hi]
    · rw [if_neg hx]
      obtain ⟨i, hi, hne⟩ : ∃ i ∈ S, x i ≠ y i := by
        by_contra hc
        exact hx fun i hi => Classical.byContradiction fun h => hc ⟨i, hi, h⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos hi, if_neg hne]), mul_zero]
  simp only [e]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun i (b : Bool) => if i ∈ S then (if b = y i then f i b else 0) else f i b)]
  have e2 : ∀ i, ∑ b : Bool, (if i ∈ S then (if b = y i then f i b else 0) else f i b)
      = if i ∈ S then f i (y i) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [if_pos hi]
      rw [Fintype.sum_bool]
      cases y i <;> simp
    · simp only [if_neg hi]
      rw [Fintype.sum_bool]
      exact hf i hi
  simp only [e2]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-! #### Binomial tails -/

theorem binTail_eq_sub (N h : ℕ) (q : ℝ) (hh : h ≤ N + 1) :
    binTail N h q = 1 - ∑ k ∈ Finset.range h, (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) := by
  have htot : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) = 1 := by
    have h1 := add_pow q (1 - q) N
    have e : q + (1 - q) = 1 := by ring
    rw [e, one_pow] at h1
    exact Eq.trans (Finset.sum_congr rfl fun k _ => by ring) h1.symm
  have hsplit := Finset.sum_range_add_sum_Ico (fun k => (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k)) hh
  rw [Finset.Ico_add_one_right_eq_Icc] at hsplit
  unfold binTail
  linarith

theorem binTail_zero (n : ℕ) (q : ℝ) : binTail n 0 q = 1 := by
  rw [← tailSum_const]; exact tailSum_zero _

theorem binTail_succ (n h : ℕ) (q : ℝ) :
    binTail (n + 1) h q = q * binTail n (h - 1) q + (1 - q) * binTail n h q := by
  have := tailSum_succ (fun _ : Fin (n + 1) => q) h
  simp only [tailSum_const] at this
  exact this

theorem binTail_anti (n : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) {h h' : ℕ} (hh : h' ≤ h) :
    binTail n h q ≤ binTail n h' q := by
  rw [← tailSum_const, ← tailSum_const]
  exact tailSum_anti _ (fun _ => ⟨hq, hq1⟩) hh

theorem binTail_le_q (q' q : ℝ) (hq' : 0 ≤ q') (hle : q' ≤ q) (hq1 : q ≤ 1) (n h : ℕ) :
    binTail n h q' ≤ binTail n h q := by
  rw [← tailSum_const, ← tailSum_const]
  exact tailSum_const_le q' hq' (fun _ => q) (fun _ => ⟨hle, hq1⟩) h

/-- One more term of the tail: the binomial chance of exactly `k`. -/
theorem binTail_diff (n k : ℕ) (q : ℝ) (hk : k ≤ n) :
    binTail n k q = (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) + binTail n (k + 1) q := by
  unfold binTail
  rw [← Finset.sum_Ioc_add_eq_sum_Icc hk, add_comm]
  congr 1
  congr 1
  ext i
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

theorem binTail_pos (N h : ℕ) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hh : h ≤ N) : 0 < binTail N h q := by
  unfold binTail
  have hmem : N ∈ Finset.Icc h N := Finset.mem_Icc.2 ⟨hh, le_rfl⟩
  have hnn : ∀ k ∈ Finset.Icc h N, 0 ≤ (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) := fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le _)) (pow_nonneg (by linarith) _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn hmem)
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  exact pow_pos hq N

/-- The tail rises strictly with the chance, for `1 ≤ h ≤ n`. -/
theorem binTail_strict (q' q : ℝ) (hq' : 0 ≤ q') (hlt : q' < q) (hq1 : q ≤ 1) :
    ∀ n h : ℕ, 1 ≤ h → h ≤ n → binTail n h q' < binTail n h q := by
  intro n
  induction n with
  | zero => intro h h1 h2; omega
  | succ n ih =>
    intro h h1 h2
    rw [binTail_succ, binTail_succ]
    have m2 := binTail_le_q q' q hq' hlt.le hq1 n h
    have m1 := binTail_le_q q' q hq' hlt.le hq1 n (h - 1)
    have a1 := binTail_anti n q' hq' (by linarith) (Nat.sub_le h 1)
    have p3 : 0 ≤ (1 - q) * (binTail n h q - binTail n h q') := mul_nonneg (by linarith) (by linarith)
    have key : 0 < q * (binTail n (h - 1) q - binTail n (h - 1) q')
        + (q - q') * (binTail n (h - 1) q' - binTail n h q') := by
      rcases Nat.lt_or_ge 1 h with hh | hh
      · have := ih (h - 1) (by omega) (by omega)
        have p1 : 0 < q * (binTail n (h - 1) q - binTail n (h - 1) q') := mul_pos (by linarith) (by linarith)
        have p2 : 0 ≤ (q - q') * (binTail n (h - 1) q' - binTail n h q') := mul_nonneg (by linarith) (by linarith)
        linarith
      · obtain rfl : h = 1 := by omega
        have d := binTail_diff n 0 q' (Nat.zero_le n)
        have hpos : 0 < (1 - q') ^ n := pow_pos (by linarith) n
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, zero_add,
          binTail_zero] at d
        rw [Nat.sub_self, binTail_zero, binTail_zero]
        have p2 : 0 < (q - q') * (1 - binTail n 1 q') := mul_pos (by linarith) (by linarith)
        linarith
    linarith

/-- Fewer trials: one more role does not lower the tail. -/
theorem binTail_succ_ge (n h : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : binTail n h q ≤ binTail (n + 1) h q := by
  rw [binTail_succ]
  have a := binTail_anti n q hq hq1 (Nat.sub_le h 1)
  nlinarith [mul_le_mul_of_nonneg_left a hq]

/-! #### The tail of independent roles, `m` of them at chance at least `q` -/

theorem card_filter_succ {n : ℕ} (sel : Fin (n + 1) → Bool) :
    (Finset.univ.filter (fun i => sel i = true)).card =
      (if sel 0 = true then 1 else 0) + (Finset.univ.filter (fun i : Fin n => sel i.succ = true)).card := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_succ]

theorem tail_fin0_le {n : ℕ} (q : ℝ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (h : ℕ) :
    tailSum (fun _ : Fin 0 => q) h ≤ tailSum p h := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · rw [tailSum_zero, tailSum_zero]
  · have e : tailSum (fun _ : Fin 0 => q) h = 0 := by
      unfold tailSum
      refine Finset.sum_eq_zero fun x _ => ?_
      have : count x = 0 := by simp [count]
      rw [if_neg (by omega)]
    rw [e]
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact indep_nonneg p hp x
    · exact le_rfl

/-- Independent roles of which at least `m` have chance at least `q` have at least the binomial tail `Bin(m, q)`. -/
theorem tail_ge_binom (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : ∀ (n : ℕ) (p : Fin n → ℝ) (sel : Fin n → Bool),
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ i, sel i = true → q ≤ p i) → ∀ (m h : ℕ),
    m ≤ (Finset.univ.filter (fun i => sel i = true)).card →
    tailSum (fun _ : Fin m => q) h ≤ tailSum p h := by
  intro n
  induction n with
  | zero =>
    intro p sel hp _ m h hm
    have hc : (Finset.univ.filter (fun i : Fin 0 => sel i = true)).card = 0 := by simp
    have hm0 : m = 0 := by omega
    subst hm0
    exact tail_fin0_le q p hp h
  | succ n ih =>
    intro p sel hp hsel m h hm
    rw [card_filter_succ] at hm
    have hp' : ∀ i : Fin n, 0 ≤ p i.succ ∧ p i.succ ≤ 1 := fun i => hp i.succ
    have hsel' : ∀ i : Fin n, sel i.succ = true → q ≤ p i.succ := fun i hi => hsel i.succ hi
    have anti := tailSum_anti (fun i : Fin n => p i.succ) hp' (Nat.sub_le h 1)
    have h0 := hp 0
    have hrec := tailSum_succ p h
    by_cases hs0 : sel 0 = true
    · rw [if_pos hs0] at hm
      rcases m with _ | m
      · exact tail_fin0_le q p hp h
      · have hm' : m ≤ (Finset.univ.filter (fun i : Fin n => sel i.succ = true)).card := by omega
        have c1 := ih (fun i => p i.succ) (fun i => sel i.succ) hp' hsel' m (h - 1) hm'
        have c2 := ih (fun i => p i.succ) (fun i => sel i.succ) hp' hsel' m h hm'
        have hq0 := hsel 0 hs0
        rw [hrec, tailSum_succ (fun _ : Fin (m + 1) => q) h]
        nlinarith [mul_le_mul_of_nonneg_left c1 hq, mul_le_mul_of_nonneg_left c2 (sub_nonneg.2 hq1),
          mul_nonneg (sub_nonneg.2 hq0) (sub_nonneg.2 anti)]
    · rw [if_neg hs0] at hm
      have hm' : m ≤ (Finset.univ.filter (fun i : Fin n => sel i.succ = true)).card := by omega
      have c := ih (fun i => p i.succ) (fun i => sel i.succ) hp' hsel' m h hm'
      rw [hrec]
      nlinarith [mul_nonneg h0.1 (sub_nonneg.2 anti)]

/-! #### Roles restricted to a set -/

/-- The roles in `S` as they are, the others good. -/
def restrictTo (S : Finset (Fin N)) (x : Roles N) : Roles N := fun i => if i ∈ S then x i else false

theorem count_restrictTo_le (S : Finset (Fin N)) (x : Roles N) : count (restrictTo S x) ≤ count x := by
  unfold count
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have h2 := hi.2
  unfold restrictTo at h2
  split_ifs at h2 with hS
  exact h2

theorem fiber_sum (S : Finset (Fin N)) (L F : Roles N → ℝ) :
    ∑ x, F (restrictTo S x) * L x = ∑ y, F y * ∑ x, (if restrictTo S x = y then L x else 0) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (restrictTo S x)]
  · simp
  · intro y _ hy
    rw [if_neg (fun h => hy h.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem fiber_eq (S : Finset (Fin N)) (L : Roles N → ℝ) (w : ℝ) (q' : Fin N → ℝ)
    (hmarg : ∀ y : Roles N, ∑ x, (if ∀ i ∈ S, x i = y i then L x else 0) = w * ∏ i ∈ S, coin (q' i) (y i))
    (y : Roles N) :
    ∑ x, (if restrictTo S x = y then L x else 0) = w * indep (fun i => if i ∈ S then q' i else 0) y := by
  by_cases hy : ∀ i, i ∉ S → y i = false
  · have hiff : ∀ x : Roles N, restrictTo S x = y ↔ ∀ i ∈ S, x i = y i := by
      intro x
      constructor
      · intro hx i hi
        have := congrFun hx i
        simpa [restrictTo, hi] using this
      · intro hx
        funext i
        by_cases hi : i ∈ S
        · simp [restrictTo, hi, hx i hi]
        · simp [restrictTo, hi, hy i hi]
    have e1 : ∑ x, (if restrictTo S x = y then L x else 0) = ∑ x, (if ∀ i ∈ S, x i = y i then L x else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ∀ i ∈ S, x i = y i
      · rw [if_pos hx, if_pos ((hiff x).2 hx)]
      · rw [if_neg hx, if_neg (fun h => hx ((hiff x).1 h))]
    rw [e1, hmarg y]
    congr 1
    unfold indep
    have e2 : ∀ i, (if y i = true then (if i ∈ S then q' i else 0) else 1 - (if i ∈ S then q' i else 0))
        = if i ∈ S then coin (q' i) (y i) else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi, coin]
      · simp [hi, hy i hi]
    simp only [e2]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  · obtain ⟨i, hi, hyi⟩ : ∃ i, i ∉ S ∧ y i ≠ false := by
      by_contra hc
      exact hy fun i hi => Classical.byContradiction fun h => hc ⟨i, hi, h⟩
    have hyi' : y i = true := by simpa using hyi
    have e1 : ∀ x, ¬ restrictTo S x = y := by
      intro x hx
      have := congrFun hx i
      simp [restrictTo, hi, hyi'] at this
    rw [Finset.sum_eq_zero fun x _ => if_neg (e1 x)]
    have e2 : indep (fun i => if i ∈ S then q' i else 0) y = 0 := by
      unfold indep
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hyi'])
    rw [e2, mul_zero]

/-- One round of Proposition 6 with `m` roles. -/
theorem one_round_m (P : Process N Ω) (h m : ℕ) (s q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (z : State N Ω) (hist : Rounds N Ω) (hs : s ≤ P.blind z hist)
    (mix : ∃ (n : ℕ) (L : Fin n → Roles N → ℝ) (w : Fin n → ℝ) (S : Fin n → Finset (Fin N))
        (q' : Fin n → Fin N → ℝ),
        (∀ j x, 0 ≤ L j x) ∧ (∀ j, m ≤ (S j).card) ∧ (∀ j i, i ∈ S j → q ≤ q' j i ∧ q' j i ≤ 1) ∧
        (∀ x, ∑ o, P.law z hist (true, x, o) = ∑ j, L j x) ∧
        ∀ j (y : Roles N), ∑ x, (if ∀ i ∈ S j, x i = y i then L j x else 0) =
          w j * ∏ i ∈ S j, coin (q' j i) (y i)) :
    s * binTail m h q ≤ ∑ r, if h ≤ count r.2.1 then P.law z hist r else 0 := by
  obtain ⟨n, L, w, S, q', hL, hm, hq', hx, hmarg⟩ := mix
  have hfib : ∀ j y, ∑ x, (if restrictTo (S j) x = y then L j x else 0)
      = w j * indep (fun i => if i ∈ S j then q' j i else 0) y :=
    fun j y => fiber_eq (S j) (L j) (w j) (q' j) (hmarg j) y
  have hw : ∀ j, ∑ x, L j x = w j := by
    intro j
    have := fiber_sum (S j) (L j) (fun _ => 1)
    simp only [one_mul] at this
    rw [this]
    simp only [hfib]
    rw [← Finset.mul_sum, sum_indep, mul_one]
  have htail : ∀ j, w j * binTail m h q ≤ ∑ x, if h ≤ count x then L j x else 0 := by
    intro j
    have hw0 : 0 ≤ w j := hw j ▸ Finset.sum_nonneg fun x _ => hL j x
    have e1 : ∑ x, (if h ≤ count (restrictTo (S j) x) then (1:ℝ) else 0) * L j x
        = w j * tailSum (fun i => if i ∈ S j then q' j i else 0) h := by
      rw [fiber_sum (S j) (L j) (fun y => if h ≤ count y then (1:ℝ) else 0)]
      simp only [hfib]
      unfold tailSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    have e2 : ∑ x, (if h ≤ count (restrictTo (S j) x) then (1:ℝ) else 0) * L j x
        ≤ ∑ x, if h ≤ count x then L j x else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h1 : h ≤ count (restrictTo (S j) x)
      · rw [if_pos h1, if_pos (h1.trans (count_restrictTo_le _ _)), one_mul]
      · rw [if_neg h1, zero_mul]
        split_ifs
        · exact hL j x
        · exact le_rfl
    have e3 : binTail m h q ≤ tailSum (fun i => if i ∈ S j then q' j i else 0) h := by
      rw [← tailSum_const]
      refine tail_ge_binom q hq hq1 N _ (fun i => decide (i ∈ S j)) (fun i => ?_) (fun i hi => ?_) m h ?_
      · by_cases hi : i ∈ S j
        · simp only [hi, ↓reduceIte]
          exact ⟨hq.trans (hq' j i hi).1, (hq' j i hi).2⟩
        · simp only [hi, ↓reduceIte]
          exact ⟨le_rfl, zero_le_one⟩
      · have hi' : i ∈ S j := by simpa using hi
        simp only [hi', ↓reduceIte]
        exact (hq' j i hi').1
      · refine (hm j).trans (Finset.card_le_card fun i hi => ?_)
        simp [hi]
    calc w j * binTail m h q ≤ w j * tailSum (fun i => if i ∈ S j then q' j i else 0) h :=
          mul_le_mul_of_nonneg_left e3 hw0
      _ = _ := e1.symm
      _ ≤ _ := e2
  have hblind : P.blind z hist = ∑ j, w j := by
    unfold Process.blind
    rw [Fintype.sum_prod_type]
    simp only [hx]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hw j
  have hπ := binTail_bounds m h q hq hq1
  have hsplit : ∑ r : Round N Ω, (if h ≤ count r.2.1 then P.law z hist r else 0)
      = (∑ x : Roles N, ∑ o, if h ≤ count x then P.law z hist (true, x, o) else 0)
        + ∑ x : Roles N, ∑ o, if h ≤ count x then P.law z hist (false, x, o) else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hfalse : 0 ≤ ∑ x : Roles N, ∑ o, if h ≤ count x then P.law z hist (false, x, o) else 0 := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun o _ => ?_
    split_ifs
    · exact P.nonneg _ _ _
    · exact le_rfl
  have htrue : ∑ x : Roles N, ∑ o, (if h ≤ count x then P.law z hist (true, x, o) else 0)
      = ∑ j, ∑ x, if h ≤ count x then L j x else 0 := by
    have e : ∀ x : Roles N, ∑ o, (if h ≤ count x then P.law z hist (true, x, o) else 0)
        = ∑ j, if h ≤ count x then L j x else 0 := by
      intro x
      by_cases hc : h ≤ count x
      · simp only [if_pos hc]; exact hx x
      · simp [if_neg hc]
    simp only [e]
    rw [Finset.sum_comm]
  have hge : (∑ j, w j) * binTail m h q ≤ ∑ j, ∑ x, if h ≤ count x then L j x else 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => htail j
  have h1 : s * binTail m h q ≤ (∑ j, w j) * binTail m h q :=
    mul_le_mul_of_nonneg_right (hblind ▸ hs) hπ.1
  rw [hsplit, htrue]
  linarith

/-! #### The numbers of section 6 -/

theorem ch100_2 : Nat.choose 100 2 = 4950 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem ch100_3 : Nat.choose 100 3 = 161700 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem ch100_4 : Nat.choose 100 4 = 3921225 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

/-- π₅ at q = 0.020196, between two short fractions. -/
theorem pi5_example : (525799 / 10 ^ 7 : ℝ) ≤ binTail 100 5 (5049 / 250000) ∧
    binTail 100 5 (5049 / 250000) ≤ 5258 / 10 ^ 5 := by
  rw [binTail_eq_sub 100 5 _ (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
    ch100_2, ch100_3, ch100_4]
  constructor <;> norm_num

/-- π₅ at q = η = 0.01, between two short fractions. -/
theorem pi5_eta : (34323 / 10 ^ 7 : ℝ) ≤ binTail 100 5 (1 / 100) ∧ binTail 100 5 (1 / 100) ≤ 34324 / 10 ^ 7 := by
  rw [binTail_eq_sub 100 5 _ (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
    ch100_2, ch100_3, ch100_4]
  constructor <;> norm_num

/-- The floor (7) rises with π_h. -/
theorem floor_between (s L U pr : ℝ) (T : ℕ) (hs : 0 ≤ s) (hL : L ≤ pr) (hU : pr ≤ U) (hsU : s * U ≤ 1) :
    1 - (1 - s * L) ^ T ≤ 1 - (1 - s * pr) ^ T ∧ 1 - (1 - s * pr) ^ T ≤ 1 - (1 - s * U) ^ T := by
  have h1 : s * pr ≤ s * U := mul_le_mul_of_nonneg_left hU hs
  have h2 : s * L ≤ s * pr := mul_le_mul_of_nonneg_left hL hs
  constructor
  · have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - s * pr) (by linarith : 1 - s * pr ≤ 1 - s * L) T
    linarith
  · have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - s * U) (by linarith : 1 - s * U ≤ 1 - s * pr) T
    linarith

theorem ex0 : exampleRates 0 = 2 / 100 := by rfl
theorem ex1 : exampleRates 1 = 2 / 10 := by rfl
theorem ex3 : exampleRates 3 = 2 / 100 := by rfl
theorem ex4 : exampleRates 4 = 1 / 100 := by rfl

/-! ### Section 6: the link from μ, f and η to q -/

/-- **The link from μ, f and η to q** (section 6): "In the example a blind round detects nothing, and a good parent's
role ends bad with probability q = fη + (1 − fη)μ." Under the events of `eventLaw` in a round that is blind for certain,
a role ends bad with chance `fη + (1 − fη) m_x`, which is (1) at detection 0, and good with the rest. -/
theorem blind_chance (x : Bool) (v : Rates ℝ) :
    blindEnd x v true = qOf (candBad x v) (v 3) (v 4) ∧
    blindEnd x v true = lifecycle x v 0 ∧
    blindEnd x v false = 1 - blindEnd x v true := by
  refine ⟨blindEnd_true x v, ?_, ?_⟩
  · rw [blindEnd_true, qOf_lifecycle]
  · rw [blindEnd_false, blindEnd_true]

/-- "Since p₁ is larger than p₀ in a blind round, this q is the smaller of the two": a good parent's role has the smaller
chance in a blind round when `μ ≤ 1 − ν` and `fη ≤ 1`. -/
theorem blind_chance_least (v : Rates ℝ) (hfη : v 3 * v 4 ≤ 1) (hμν : v 0 ≤ 1 - v 1) :
    blindEnd false v true ≤ blindEnd true v true := by
  rw [blindEnd_true, blindEnd_true, candBad_false, candBad_true]
  unfold qOf
  have h1 : 0 ≤ 1 - v 3 * v 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hμν h1]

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
  refine proposition6_m1 P T h hh s q hs hs1 hq hq1 blind_often fun z hist hl hr hb => ?_
  obtain ⟨m, w, fb, v, hw, hv, hnew, hfb, hlaw⟩ := blind_rounds z hist hl hr hb
  refine ⟨m, w, fun j i => if fb j i = true then v j i 4
      else qOf (candBad ((now z hist).1 i) (v j i)) (v j i 3) (v j i 4), hw, fun j i => ?_, fun x => ?_⟩
  · show q ≤ (if fb j i = true then v j i 4 else qOf (candBad ((now z hist).1 i) (v j i)) (v j i 3) (v j i 4)) ∧
      (if fb j i = true then v j i 4 else qOf (candBad ((now z hist).1 i) (v j i)) (v j i 3) (v j i 4)) ≤ 1
    by_cases hf : fb j i = true
    · rw [if_pos hf]
      exact ⟨hfb j i hf, (hv j i 4).2⟩
    · rw [if_neg hf]
      have hf' : fb j i = false := by simpa using hf
      obtain ⟨h1, h2, h3⟩ := hnew j i hf'
      have hc := candBad_range ((now z hist).1 i) (v j i) (hv j i)
      have hr := qOf_range _ _ _ hc.1 hc.2 (hv j i 3).1 (hv j i 3).2 (hv j i 4).1 (hv j i 4).2
      exact ⟨hq_new.trans (qOf_mono _ _ _ _ _ _ hμ₀ h1 hc.2 hf₀ h2 (hv j i 3).2 hη₀ h3 (hv j i 4).2), hr.2⟩
  · rw [hlaw x]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold indep
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [blindRole_coin]
    rfl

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
  let pr : Bool → Roles N → Fin N → ℝ := fun b y i =>
    if b = true then qOf (candBad (y i) v) (v 3) (v 4) else lifecycle (y i) v (v 2)
  have hpr : ∀ b y i, 0 ≤ pr b y i ∧ pr b y i ≤ 1 := by
    intro b y i
    cases b
    · simp only [pr, Bool.false_eq_true, ↓reduceIte]
      exact lifecycle_range (y i) v hv (v 2) (hv 2).1 (hv 2).2
    · simp only [pr, ↓reduceIte]
      exact blindq_range (y i) v hv
  have hcoin : ∀ b, 0 ≤ coin (v 5) b := fun b => coin_nonneg (v 5) b (hv 5).1 (hv 5).2
  let P : Process N Unit :=
    { init := fun z => if z = (x₀, ()) then 1 else 0
      init_nonneg := fun z => by split_ifs <;> norm_num
      init_total := by simp
      law := fun z hist r => coin (v 5) r.1 * indep (pr r.1 (now z hist).1) r.2.1
      nonneg := fun z hist r => mul_nonneg (hcoin r.1) (indep_nonneg _ (hpr r.1 _) _)
      total := fun z hist => by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        dsimp only
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_indep_unit, sum_indep_unit]
        simp [coin] }
  refine ⟨P, by simp [P], fun z hist => ?_, fun z hist x => ?_, fun z hist x => ?_, fun z hist i => ?_⟩
  · show ∑ y : State N Unit, coin (v 5) true * indep (pr true (now z hist).1) y.1 = v 5
    rw [← Finset.mul_sum, sum_indep_unit]
    simp [coin]
  · show ∑ o : Unit, coin (v 5) true * indep (pr true (now z hist).1) x = _
    have e : ∏ i, blindRole false ((now z hist).1 i) v (x i) = indep (pr true (now z hist).1) x := by
      unfold indep
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [blindRole_coin]
      simp [pr, coin]
    rw [e]
    simp [coin]
  · show ∑ o : Unit, coin (v 5) false * indep (pr false (now z hist).1) x = _
    simp [coin, pr]
  · show (∑ r : Round N Unit, if r.2.1 i = true then coin (v 5) r.1 * indep (pr r.1 (now z hist).1) r.2.1
      else 0) = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only
    rw [indep_marg_unit, indep_marg_unit]
    simp only [pr, coin, Bool.false_eq_true, ↓reduceIte]
    rw [qOf_lifecycle]
    unfold badNext
    ring

/-- **The example's q** (section 6): "a good parent's role ends bad with probability q = fη + (1 − fη)μ = 0.02020".
Exactly, q = 0.020196, and a bad parent's role has 0.80004, so q is the smaller. (Review M4: split from the floors, so
that a slow proof of the floors cannot take q with it.) -/
theorem example_q :
    blindEnd false exampleRates true = 5049/250000 ∧
    blindEnd true exampleRates true = 20001/25000 := by
  rw [blindEnd_true, blindEnd_true, candBad_false, candBad_true, ex0, ex1, ex3, ex4]
  unfold qOf
  constructor <;> norm_num

/-- **The example's floors** (section 6): "With h = 5, π₅ = 5.26%, and with s = 0.05 and T = 40 the floor is 9.99%", and
with q = η, "a floor of 0.68%". Bounds of rounding to the nearest. Exact values: π₅ = 0.0525799..., the floor
0.0999440..., the floor at q = η 0.0068417.... Evaluated exactly, the two floors are fractions with about 21,600 and
8,000 digits; a proof should bound π_h by short fractions and use that (7) rises with π_h. (Review M4.) -/
theorem example_floor :
    (5255/100000 ≤ binTail 100 5 (5049/250000) ∧ binTail 100 5 (5049/250000) < 5265/100000) ∧
    (9985/100000 ≤ floor7 100 5 40 (5/100) (5049/250000) ∧ floor7 100 5 40 (5/100) (5049/250000) < 9995/100000) ∧
    (675/100000 ≤ floor7 100 5 40 (5/100) (1/100) ∧ floor7 100 5 40 (5/100) (1/100) < 685/100000) := by
  obtain ⟨a1, a2⟩ := pi5_example
  obtain ⟨b1, b2⟩ := pi5_eta
  obtain ⟨f1, f2⟩ := floor_between (5 / 100) (525799 / 10 ^ 7) (5258 / 10 ^ 5) _ 40 (by norm_num) a1 a2
    (by norm_num)
  obtain ⟨g1, g2⟩ := floor_between (5 / 100) (34323 / 10 ^ 7) (34324 / 10 ^ 7) _ 40 (by norm_num) b1 b2
    (by norm_num)
  have n1 : (9985 / 100000 : ℝ) ≤ 1 - (1 - 5 / 100 * (525799 / 10 ^ 7)) ^ 40 := by norm_num
  have n2 : 1 - (1 - (5 / 100 : ℝ) * (5258 / 10 ^ 5)) ^ 40 < 9995 / 100000 := by norm_num
  have n3 : (675 / 100000 : ℝ) ≤ 1 - (1 - 5 / 100 * (34323 / 10 ^ 7)) ^ 40 := by norm_num
  have n4 : 1 - (1 - (5 / 100 : ℝ) * (34324 / 10 ^ 7)) ^ 40 < 685 / 100000 := by norm_num
  have m1 : (5255 / 100000 : ℝ) ≤ 525799 / 10 ^ 7 := by norm_num
  have m2 : (5258 / 10 ^ 5 : ℝ) < 5265 / 100000 := by norm_num
  unfold floor7
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact m1.trans a1
  · calc binTail 100 5 (5049 / 250000) ≤ 5258 / 10 ^ 5 := a2
      _ < 5265 / 100000 := m2
  · exact n1.trans f1
  · calc 1 - (1 - 5 / 100 * binTail 100 5 (5049 / 250000)) ^ 40
        ≤ 1 - (1 - 5 / 100 * (5258 / 10 ^ 5)) ^ 40 := f2
      _ < 9995 / 100000 := n2
  · exact n3.trans g1
  · calc 1 - (1 - 5 / 100 * binTail 100 5 (1 / 100)) ^ 40 ≤ 1 - (1 - 5 / 100 * (34324 / 10 ^ 7)) ^ 40 := g2
      _ < 685 / 100000 := n4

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
  have hπ := binTail_bounds m h q hq hq1
  exact prop6_gen P T h s (binTail m h q) hs hs1 hπ.1 hπ.2 fun z hist hl hr hb =>
    one_round_m P h m s q hq hq1 z hist (blind_often z hist hl hr hb) (some_roles_when_blind z hist hl hr hb)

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
  have hπ := binTail_bounds N h q hq hq1
  have hs0 : 0 < s := by
    rcases lt_or_ge 0 s with h1 | h1
    · exact h1
    · exfalso
      have := mul_nonpos_of_nonpos_of_nonneg h1 hπ.1
      linarith
  have hc1 : s * binTail N h q ≤ 1 := mul_le_one₀ hs1 hπ.1 hπ.2
  have hlim : Filter.Tendsto (fun T : ℕ => 1 - (1 - s * binTail N h q) ^ T) Filter.atTop (nhds 1) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - s * binTail N h q)
      (by linarith : 1 - s * binTail N h q < 1)
    have h2 := h0.const_sub 1
    simpa using h2
  refine ⟨hlim, tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun T => ?_) (fun T => ?_)⟩
  · exact proposition6_m1 P T h hh s q hs0.le hs1 hq hq1 (fun z hist _ hr hb => blind_often z hist hr hb)
      (fun z hist _ hr hb => independent_when_blind z hist hr hb)
  · exact crossing_le_one P h T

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
  constructor <;> rw [blindRole_coin, blindRole_coin] <;> cases x <;> simp [candBad, Function.update]

/-- The upper tail of a binomial law grows with the chance `q`, strictly when `1 ≤ h ≤ N`. -/
theorem binTail_mono (N h : ℕ) (q' q : ℝ) (hq' : 0 ≤ q') (hle : q' ≤ q) (hq1 : q ≤ 1) :
    binTail N h q' ≤ binTail N h q ∧ (1 ≤ h → h ≤ N → q' < q → binTail N h q' < binTail N h q) := by
  exact ⟨binTail_le_q q' q hq' hle hq1 N h, fun h1 h2 hlt => binTail_strict q' q hq' hlt hq1 N h h1 h2⟩

/-- **Corollary 6.1(b), the floor.** "Less blindness lowers s." A smaller `s` or a smaller `q` gives a floor (7) no
higher, and a strictly lower one when `T ≥ 1`, `1 ≤ h ≤ N`, and the other of the two is positive. -/
theorem corollary6_1b_floor (N h T : ℕ) (s' s q' q : ℝ) (hs' : 0 ≤ s') (hs : s' ≤ s) (hs1 : s ≤ 1)
    (hq' : 0 ≤ q') (hq : q' ≤ q) (hq1 : q ≤ 1) :
    floor7 N h T s' q' ≤ floor7 N h T s q ∧
    (1 ≤ T → 1 ≤ h → h ≤ N → 0 < q' → s' < s → floor7 N h T s' q' < floor7 N h T s q) ∧
    (1 ≤ T → 1 ≤ h → h ≤ N → 0 < s' → q' < q → floor7 N h T s' q' < floor7 N h T s q) := by
  have b' := binTail_bounds N h q' hq' (hq.trans hq1)
  have b := binTail_bounds N h q (hq'.trans hq) hq1
  have mono := binTail_mono N h q' q hq' hq hq1
  have hm : s' * binTail N h q' ≤ s * binTail N h q := mul_le_mul hs mono.1 b'.1 (hs'.trans hs)
  have hle1 : s * binTail N h q ≤ 1 := mul_le_one₀ hs1 b.1 b.2
  have strict : 1 ≤ T → s' * binTail N h q' < s * binTail N h q →
      floor7 N h T s' q' < floor7 N h T s q := by
    intro hT hlt
    unfold floor7
    have := pow_lt_pow_left₀ (by linarith : 1 - s * binTail N h q < 1 - s' * binTail N h q') (by linarith)
      (by omega : T ≠ 0)
    linarith
  refine ⟨?_, fun hT _ h2 hq0 hlt => strict hT ?_, fun hT h1 h2 hs0 hlt => strict hT ?_⟩
  · unfold floor7
    have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - s * binTail N h q)
      (by linarith : 1 - s * binTail N h q ≤ 1 - s' * binTail N h q') T
    linarith
  · have hp := binTail_pos N h q' hq0 (hq.trans hq1) h2
    calc s' * binTail N h q' < s * binTail N h q' := mul_lt_mul_of_pos_right hlt hp
      _ ≤ s * binTail N h q := mul_le_mul_of_nonneg_left mono.1 (hs'.trans hs)
  · have hp := mono.2 h1 h2 hlt
    calc s' * binTail N h q' < s' * binTail N h q := mul_lt_mul_of_pos_left hp hs0
      _ ≤ s * binTail N h q := mul_le_mul_of_nonneg_right hs b.1

/-- **Corollary 6.1(b), the rates.** "Care that lowers the rate of defects that a blind gate would pass lowers q, as do
a smaller η and a smaller f." For rates in [0, 1], `q = fη + (1 − fη)m` does not rise when `m`, `f` or `η` falls, and
falls strictly with `m` when `fη < 1`, with `f` when `η > 0` and `m < 1`, and with `η` when `f > 0` and `m < 1`. -/
theorem corollary6_1b_rates (m' m f' f η' η : ℝ) (hm' : 0 ≤ m') (hm : m' ≤ m) (hm1 : m ≤ 1)
    (hf' : 0 ≤ f') (hf : f' ≤ f) (hf1 : f ≤ 1) (hη' : 0 ≤ η') (hη : η' ≤ η) (hη1 : η ≤ 1) :
    qOf m' f' η' ≤ qOf m f η ∧
    (f * η < 1 → m' < m → qOf m' f η < qOf m f η) ∧
    (0 < η → m < 1 → f' < f → qOf m f' η < qOf m f η) ∧
    (0 < f → m < 1 → η' < η → qOf m f η' < qOf m f η) := by
  refine ⟨qOf_mono m' m f' f η' η hm' hm hm1 hf' hf hf1 hη' hη hη1, fun h1 h2 => ?_, fun h1 h2 h3 => ?_,
    fun h1 h2 h3 => ?_⟩
  · unfold qOf
    nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h1)]
  · unfold qOf
    nlinarith [mul_pos (mul_pos (sub_pos.2 h3) h1) (sub_pos.2 h2)]
  · unfold qOf
    nlinarith [mul_pos (mul_pos h1 (sub_pos.2 h3)) (sub_pos.2 h2)]

/-- The upper tail of a binomial law with fewer trials is no larger, and strictly smaller when `1 ≤ h ≤ m` and
`0 < q < 1`. A lemma for `corollary6_1b_fallback`; it has no fallback in it. (Review M4: renamed from
`corollary6_1b_fallback`, strict part added.) -/
theorem binTail_fewer_roles (m' m h : ℕ) (q : ℝ) (hm : m' ≤ m) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    binTail m' h q ≤ binTail m h q ∧
      (m' < m → 1 ≤ h → h ≤ m → 0 < q → q < 1 → binTail m' h q < binTail m h q) := by
  have mono : ∀ a b : ℕ, a ≤ b → binTail a h q ≤ binTail b h q := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (binTail_succ_ge b h q hq hq1)
  refine ⟨mono m' m hm, fun hlt h1 h2 hq0 hq1' => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine lt_of_le_of_lt (mono m' n (by omega)) ?_
  rw [binTail_succ]
  have d := binTail_diff n (h - 1) q (by omega)
  rw [show h - 1 + 1 = h by omega] at d
  have hpos : 0 < (n.choose (h - 1) : ℝ) * q ^ (h - 1) * (1 - q) ^ (n - (h - 1)) :=
    mul_pos (mul_pos (Nat.cast_pos.2 (Nat.choose_pos (by omega))) (pow_pos hq0 _)) (pow_pos (by linarith) _)
  generalize (n.choose (h - 1) : ℝ) * q ^ (h - 1) * (1 - q) ^ (n - (h - 1)) = pm at d hpos
  rw [d]
  nlinarith [mul_pos hq0 hpos]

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
  refine ⟨?_, proposition6_from_rates P T h hh s (min q ηF) μ₀ f₀ η₀ hs hs1 (le_min hq hηF)
    ((min_le_left _ _).trans hq1) hμ₀ hf₀ hη₀ ((min_le_left _ _).trans hq_new) blind_often
    fun z hist hl hr hb => ?_⟩
  · refine proposition6_m_roles P T h (N - k) hh s q hs hs1 hq hq1 blind_often fun z hist hl hr hb => ?_
    obtain ⟨m, w, fb, v, hw, hv, hk, hnew, _, hlaw⟩ := blind_rounds z hist hl hr hb
    refine ⟨m, fun j x => w j * ∏ i, blindRole (fb j i) ((now z hist).1 i) (v j i) (x i), w,
      fun j => Finset.univ.filter (fun i => fb j i = false),
      fun j i => qOf (candBad ((now z hist).1 i) (v j i)) (v j i 3) (v j i 4), ?_, ?_, ?_, hlaw, ?_⟩
    · intro j x
      exact mul_nonneg (hw j) (Finset.prod_nonneg fun i _ => blindRole_nonneg _ _ _ (hv j i) _)
    · intro j
      dsimp only
      have h1 : (Finset.univ.filter (fun i => fb j i = true)).card
          + (Finset.univ.filter (fun i => fb j i = false)).card = N := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have e : ∀ i, ((if fb j i = true then 1 else 0) + (if fb j i = false then 1 else 0) : ℕ) = 1 := by
          intro i
          cases fb j i <;> simp
        simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have := hk j
      omega
    · intro j i hi
      dsimp only at hi ⊢
      have hf : fb j i = false := by simpa using hi
      obtain ⟨h1, h2, h3⟩ := hnew j i hf
      have hc := candBad_range ((now z hist).1 i) (v j i) (hv j i)
      have hr := qOf_range _ _ _ hc.1 hc.2 (hv j i 3).1 (hv j i 3).2 (hv j i 4).1 (hv j i 4).2
      exact ⟨hq_new.trans (qOf_mono _ _ _ _ _ _ hμ₀ h1 hc.2 hf₀ h2 (hv j i 3).2 hη₀ h3 (hv j i 4).2), hr.2⟩
    · intro j y
      dsimp only
      rw [prod_marg _ (fun i b => blindRole (fb j i) ((now z hist).1 i) (v j i) b)
        (fun i _ => blindRole_sum _ _ _) (w j) y]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hf : fb j i = false := by simpa using hi
      rw [blindRole_coin, if_neg (by simp [hf])]
  · obtain ⟨m, w, fb, v, hw, hv, _, hnew, hfb, hlaw⟩ := blind_rounds z hist hl hr hb
    exact ⟨m, w, fb, v, hw, hv, hnew, fun j i hj => (min_le_right _ _).trans (hfb j i hj), hlaw⟩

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
  have h3 : (∑ e, if careEndsBad e = true then careLaw x (Function.update v 5 1) c dRest true e else 0) =
      qOf (candBad x v * (1 - c)) (v 3) (v 4) := by
    cases x <;> simp [Fintype.sum_prod_type, careLaw, careEndsBad, coin, candBad, qOf, Function.update] <;> ring
  refine ⟨?_, ?_, h3, fun hc hm hfη => ?_⟩
  · cases x <;> cases careBlind <;>
      simp [Fintype.sum_prod_type, careLaw, careEndsBad, coin, candBad, badNext, lifecycle] <;> ring
  · rw [blindEnd_true]
    cases x <;> simp [Fintype.sum_prod_type, careLaw, careEndsBad, coin, candBad, qOf, Function.update] <;> ring
  · rw [h3, blindEnd_true]
    unfold qOf
    nlinarith [mul_pos (mul_pos hm hc) (sub_pos.2 hfη)]

end AfS

#print axioms AfS.blind_chance
#print axioms AfS.blind_chance_least
#print axioms AfS.proposition6_from_rates
#print axioms AfS.blind_rounds_realized
#print axioms AfS.example_q
#print axioms AfS.example_floor
#print axioms AfS.proposition6_m_roles
#print axioms AfS.outbreak_certain
#print axioms AfS.corollary6_1a
#print axioms AfS.binTail_mono
#print axioms AfS.corollary6_1b_floor
#print axioms AfS.corollary6_1b_rates
#print axioms AfS.binTail_fewer_roles
#print axioms AfS.corollary6_1b_fallback
#print axioms AfS.corollary6_1c
