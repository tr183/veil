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
PROOFS, part A (Proofs_M4a_v2.lean). The 31 theorems from `zeta_range` to `fixed_set_count_not_enough` are proved
here; those of section 6 and Corollary 6.1 are proved in Proofs_M4b_v2.lean and are left out of this file. The header
above, the imports and every definition are copied word for word from Statements_M4_v2.lean (82b38e161283ef57...); "every
proof is open here" describes that file, not this one. Helper definitions and lemmas, added for the proofs, are
marked "Helper". Version 2 changes comments and docstrings only; the proofs are those of Proofs_M4a.lean
(4418ffbbef9e34ce...).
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

/-! ### Helpers (part A) -/

section HelpersA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Helper: the number of `true` values of a Boolean function on a finite type. -/
def cntT (x : ι → Bool) : ℕ := (Finset.univ.filter (fun i => x i = true)).card

theorem cntT_le (x : ι → Bool) : cntT x ≤ Fintype.card ι := by
  unfold cntT; exact Finset.card_le_univ _

theorem cntT_eq_sum (x : ι → Bool) : cntT x = ∑ i, (if x i = true then 1 else 0) := by
  unfold cntT; rw [Finset.card_filter]

theorem cntT_split (p : ι → Prop) [DecidablePred p] (x : ι → Bool) :
    cntT x = cntT (fun i : {i // p i} => x i) + cntT (fun i : {i // ¬ p i} => x i) := by
  rw [cntT_eq_sum, cntT_eq_sum, cntT_eq_sum]
  exact (Fintype.sum_subtype_add_sum_subtype p (fun i => if x i = true then 1 else 0)).symm

theorem cntT_sub (p : ι → Prop) [DecidablePred p] (y : ι → Bool) :
    cntT (fun i : {i // p i} => y i) = (Finset.univ.filter (fun i => p i ∧ y i = true)).card := by
  rw [cntT_eq_sum, Finset.card_filter, ← Fintype.sum_subtype_add_sum_subtype p]
  have h0 : ∑ i : {i // ¬ p i}, (if p i ∧ y i = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => if_neg (fun h => i.2 h.1)
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hy : y i = true
  · rw [if_pos hy, if_pos (And.intro i.2 hy)]
  · rw [if_neg hy, if_neg (fun h => hy h.2)]

/-- Helper: a Boolean function on `ι` made of one on the elements where `p` holds and one on the others. -/
def glue (p : ι → Prop) [DecidablePred p] (y₁ : {i // p i} → Bool) (y₂ : {i // ¬ p i} → Bool) : ι → Bool :=
  fun i => if h : p i then y₁ ⟨i, h⟩ else y₂ ⟨i, h⟩

theorem glue_left (p : ι → Prop) [DecidablePred p] (y₁ : {i // p i} → Bool) (y₂ : {i // ¬ p i} → Bool) :
    (fun i : {i // p i} => glue p y₁ y₂ i) = y₁ := by
  funext i
  show (if h : p i.1 then y₁ ⟨i.1, h⟩ else y₂ ⟨i.1, h⟩) = y₁ i
  rw [dif_pos i.2]

theorem glue_right (p : ι → Prop) [DecidablePred p] (y₁ : {i // p i} → Bool) (y₂ : {i // ¬ p i} → Bool) :
    (fun i : {i // ¬ p i} => glue p y₁ y₂ i) = y₂ := by
  funext i
  show (if h : p i.1 then y₁ ⟨i.1, h⟩ else y₂ ⟨i.1, h⟩) = y₂ i
  rw [dif_neg i.2]

theorem cntT_glue (p : ι → Prop) [DecidablePred p] (y₁ : {i // p i} → Bool) (y₂ : {i // ¬ p i} → Bool) :
    cntT (glue p y₁ y₂) = cntT y₁ + cntT y₂ := by
  rw [cntT_split p, glue_left, glue_right]

theorem prod_glue {M : Type} [CommMonoid M] (p : ι → Prop) [DecidablePred p] (y₁ : {i // p i} → Bool)
    (y₂ : {i // ¬ p i} → Bool) (f : ι → Bool → M) :
    ∏ i, f i (glue p y₁ y₂ i) = (∏ i : {i // p i}, f i (y₁ i)) * ∏ i : {i // ¬ p i}, f i (y₂ i) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    show f i.1 (if h : p i.1 then y₁ ⟨i.1, h⟩ else y₂ ⟨i.1, h⟩) = f i.1 (y₁ i)
    rw [dif_pos i.2]
  · refine Finset.prod_congr rfl fun i _ => ?_
    show f i.1 (if h : p i.1 then y₁ ⟨i.1, h⟩ else y₂ ⟨i.1, h⟩) = f i.1 (y₂ i)
    rw [dif_neg i.2]

theorem sum_fun_split {M : Type} [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] (F : (ι → Bool) → M) :
    ∑ x, F x = ∑ y₁ : {i // p i} → Bool, ∑ y₂ : {i // ¬ p i} → Bool, F (glue p y₁ y₂) := by
  have h : ∀ x : ι → Bool, F x = F (glue p ((Equiv.piEquivPiSubtypeProd p (fun _ => Bool)) x).1
      ((Equiv.piEquivPiSubtypeProd p (fun _ => Bool)) x).2) := by
    intro x
    congr 1
    funext i
    unfold glue
    split_ifs <;> rfl
  rw [Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)) F
    (fun y => F (glue p y.1 y.2)) h]
  simp only [Fintype.sum_prod_type]

theorem sum_fiber {X : Type} [Fintype X] (c : X → ℕ) (M : ℕ) (hc : ∀ x, c x ≤ M) (A : X → ℝ) (Φ : ℕ → ℝ) :
    ∑ x, A x * Φ (c x) = ∑ b ∈ Finset.range (M + 1), (∑ x, if c x = b then A x else 0) * Φ b := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (c x)]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hc x))) h

theorem sum_conv {X Y : Type} [Fintype X] [Fintype Y] (c₁ : X → ℕ) (c₂ : Y → ℕ) (A : X → ℝ) (B : Y → ℝ)
    (b : ℕ) :
    ∑ x, ∑ y, (if c₁ x + c₂ y = b then A x * B y else 0) =
      ∑ m ∈ Finset.range (b + 1), (∑ x, if c₁ x = m then A x else 0) * (∑ y, if c₂ y = b - m then B y else 0) := by
  simp only [Finset.sum_mul_sum]
  refine Eq.trans ?_ Finset.sum_comm.symm
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Eq.trans ?_ Finset.sum_comm.symm
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : c₁ x ≤ b
  · rw [Finset.sum_eq_single (c₁ x)]
    · by_cases h : c₂ y = b - c₁ x
      · rw [if_pos (by omega), if_pos rfl, if_pos h]
      · rw [if_neg (by omega), if_pos rfl, if_neg h, mul_zero]
    · intro m _ hm
      rw [if_neg (Ne.symm hm), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [if_neg (by omega)]
    symm
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [if_neg (by omega), zero_mul]

/-- Helper: a Boolean function is the set where it is `true`. -/
def boolFinset (ι : Type) [Fintype ι] [DecidableEq ι] : (ι → Bool) ≃ Finset ι where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun s := fun i => decide (i ∈ s)
  left_inv x := by funext i; simp
  right_inv s := by ext i; simp

theorem sum_cnt_const (u v : ℝ) (b : ℕ) :
    ∑ x : ι → Bool, (if cntT x = b then ∏ i, (if x i = true then u else v) else 0)
      = ((Fintype.card ι).choose b : ℝ) * u ^ b * v ^ (Fintype.card ι - b) := by
  have e : ∀ x : ι → Bool, ∏ i, (if x i = true then u else v) = u ^ cntT x * v ^ (Fintype.card ι - cntT x) := by
    intro x
    have h1 : (Finset.univ.filter (fun i => ¬ x i = true)).card = Fintype.card ι - cntT x := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => x i = true)
      rw [Finset.card_univ] at this
      unfold cntT; omega
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h1] <;> rfl
  have e2 : ∑ x : ι → Bool, (if cntT x = b then ∏ i, (if x i = true then u else v) else 0)
      = ∑ s : Finset ι, (if s.card = b then u ^ s.card * v ^ (Fintype.card ι - s.card) else 0) := by
    refine Fintype.sum_equiv (boolFinset ι) _ _ (fun x => ?_)
    rw [e x] <;> rfl
  rw [e2]
  have hpow := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset ι))
    (fun m : ℕ => if m = b then u ^ m * v ^ (Fintype.card ι - m) else 0)
  rw [Finset.powerset_univ] at hpow
  refine Eq.trans hpow ?_
  simp only [Finset.card_univ, nsmul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hb
  · ring
  · rw [Finset.mem_range, not_lt] at hb
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem card_sub_false (x₀ : ι → Bool) : Fintype.card {i // x₀ i = false} = Fintype.card ι - cntT x₀ := by
  rw [Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => x₀ i = true)
  have h2 : Finset.univ.filter (fun i => ¬ x₀ i = true) = Finset.univ.filter (fun i => x₀ i = false) := by
    ext i; simp
  rw [h2, Finset.card_univ] at h
  unfold cntT; omega

theorem card_sub_true (x₀ : ι → Bool) : Fintype.card {i // ¬ x₀ i = false} = cntT x₀ := by
  rw [Fintype.card_subtype]
  unfold cntT
  congr 1
  ext i; simp

theorem sum_cnt_parent (x₀ : ι → Bool) (q : Bool → ℝ) (b : ℕ) :
    ∑ x : ι → Bool, (if cntT x = b then ∏ i, (if x i = true then q (x₀ i) else 1 - q (x₀ i)) else 0)
      = binConv (Fintype.card ι - cntT x₀) (q false) (cntT x₀) (q true) b := by
  rw [sum_fun_split (fun i => x₀ i = false)]
  have e : ∀ (y₁ : {i // x₀ i = false} → Bool) (y₂ : {i // ¬ x₀ i = false} → Bool),
      (if cntT (glue (fun i => x₀ i = false) y₁ y₂) = b then
          ∏ i, (if glue (fun i => x₀ i = false) y₁ y₂ i = true then q (x₀ i) else 1 - q (x₀ i)) else 0)
      = if cntT y₁ + cntT y₂ = b then
          (∏ i, (if y₁ i = true then q false else 1 - q false)) *
            ∏ i, (if y₂ i = true then q true else 1 - q true) else 0 := by
    intro y₁ y₂
    have h1 : ∏ i : {i // x₀ i = false}, (if y₁ i = true then q (x₀ i) else 1 - q (x₀ i))
        = ∏ i, (if y₁ i = true then q false else 1 - q false) :=
      Finset.prod_congr rfl fun i _ => by rw [show x₀ i = false from i.2]
    have h2 : ∏ i : {i // ¬ x₀ i = false}, (if y₂ i = true then q (x₀ i) else 1 - q (x₀ i))
        = ∏ i, (if y₂ i = true then q true else 1 - q true) :=
      Finset.prod_congr rfl fun i _ => by rw [show x₀ i = true by simpa using i.2]
    rw [cntT_glue, prod_glue (fun i => x₀ i = false) y₁ y₂
      (fun i c => if c = true then q (x₀ i) else 1 - q (x₀ i)), h1, h2]
  simp only [e]
  rw [sum_conv cntT cntT]
  unfold binConv
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sum_cnt_const, sum_cnt_const, card_sub_false, card_sub_true]
  unfold binPmf
  ring

end HelpersA
theorem count_le' (x : Roles N) : count x ≤ N := by
  unfold count; exact (Finset.card_le_univ _).trans (by simp)

theorem count_key (x₀ : Roles N) (q : Bool → ℝ) (b : ℕ) :
    ∑ x : Roles N, (if count x = b then indep (fun i => q (x₀ i)) x else 0)
      = binConv (N - count x₀) (q false) (count x₀) (q true) b := by
  have h := sum_cnt_parent x₀ q b
  rw [Fintype.card_fin] at h
  exact h

theorem card_false_fin (x₀ : Roles N) : Fintype.card {i // x₀ i = false} = N - count x₀ := by
  rw [card_sub_false, Fintype.card_fin] <;> rfl

theorem card_true_fin (x₀ : Roles N) : Fintype.card {i // ¬ x₀ i = false} = count x₀ := card_sub_true x₀

theorem filter_false_card (x : Roles N) : (Finset.univ.filter (fun i => x i = false)).card = N - count x := by
  rw [← Fintype.card_subtype, card_false_fin]

/-- Helper (milestone 2, `role_split`). -/
theorem role_split' (x : Roles N) (a b : ℝ) :
    ∑ i, (if x i = true then b else a) = N * a - (a - b) * count x := by
  have e : ∀ i, (if x i = true then b else a) = a + (if x i = true then (b - a) else 0) := by
    intro i; by_cases h : x i = true <;> simp [h]
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, count]
  ring

/-- Helper (milestone 1). -/
theorem sum_two (f : Roles 2 → ℝ) :
    ∑ x, f x = f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, finTwoArrowEquiv_symm_apply]
  ring

theorem count_tt : count (![true, true] : Roles 2) = 2 := by decide
theorem count_tf : count (![true, false] : Roles 2) = 1 := by decide
theorem count_ft : count (![false, true] : Roles 2) = 1 := by decide
theorem count_ff : count (![false, false] : Roles 2) = 0 := by decide

/-- Helper (milestone 1). -/
theorem sum_one (f : Roles 1 → ℝ) : ∑ x, f x = f (fun _ => true) + f (fun _ => false) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm f, Fintype.sum_bool]
  rfl

theorem count_t : count (fun _ => true : Roles 1) = 1 := by decide
theorem count_f : count (fun _ => false : Roles 1) = 0 := by decide

/-- Helper (milestone 1): the start with no bad role, for sure. -/
noncomputable def goodStart2 (z : State 2 Unit) : ℝ := if z.1 = ![false, false] then 1 else 0

theorem goodStart2_total : ∑ z, goodStart2 z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [goodStart2, Finset.univ_unique, Finset.sum_singleton]
  simp

/-- Helper: expected value of `g` after `n` more rounds. -/
def mfrom (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) : ℕ → Rounds N Ω → ℝ
  | 0, hist => g z hist
  | n + 1, hist => ∑ r, P.law z hist r * mfrom P g z n (r :: hist)

theorem expectedFrom_eq (P : Process N Ω) (z : State N Ω) :
    ∀ n hist, P.expectedFrom z n hist = mfrom P (fun z h => (count (now z h).1 : ℝ)) z n hist := by
  intro n
  induction n with
  | zero => intro hist; rfl
  | succ n ih =>
    intro hist
    show ∑ r, P.law z hist r * P.expectedFrom z n (r :: hist) =
      ∑ r, P.law z hist r * mfrom P (fun z h => (count (now z h).1 : ℝ)) z n (r :: hist)
    simp only [ih]

theorem mfrom_succ (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) :
    ∀ (n : ℕ) (hist : Rounds N Ω),
      mfrom P g z (n + 1) hist = mfrom P (fun z h => ∑ r, P.law z h r * g z (r :: h)) z n hist := by
  intro n
  induction n with
  | zero => intro hist; rfl
  | succ n ih =>
    intro hist
    show ∑ r, P.law z hist r * mfrom P g z (n + 1) (r :: hist) = ∑ r, P.law z hist r * _
    exact Finset.sum_congr rfl fun r _ => by rw [ih]

theorem mfrom_congr (P : Process N Ω) (g g' : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) (L : ℕ)
    (hg : ∀ h, h.length = L → P.reach z h → g z h = g' z h) :
    ∀ n hist, hist.length + n = L → P.reach z hist → mfrom P g z n hist = mfrom P g' z n hist := by
  intro n
  induction n with
  | zero => intro hist hl hr; exact hg hist (by simpa using hl) hr
  | succ n ih =>
    intro hist hl hr
    show ∑ r, P.law z hist r * mfrom P g z n (r :: hist) = ∑ r, P.law z hist r * mfrom P g' z n (r :: hist)
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases (P.nonneg z hist r).lt_or_eq with hpos | hzero
    · rw [ih (r :: hist) (by simp only [List.length_cons]; omega) ⟨hr, hpos⟩]
    · rw [← hzero, zero_mul, zero_mul]

theorem mfrom_affine (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) (a b : ℝ) :
    ∀ n hist, mfrom P (fun z h => a + b * g z h) z n hist = a + b * mfrom P g z n hist := by
  intro n
  induction n with
  | zero => intro hist; rfl
  | succ n ih =>
    intro hist
    show ∑ r, P.law z hist r * mfrom P (fun z h => a + b * g z h) z n (r :: hist) =
      a + b * ∑ r, P.law z hist r * mfrom P g z n (r :: hist)
    rw [show (∑ r, P.law z hist r * mfrom P (fun z h => a + b * g z h) z n (r :: hist))
        = ∑ r, (a * P.law z hist r + b * (P.law z hist r * mfrom P g z n (r :: hist))) from
        Finset.sum_congr rfl fun r _ => by rw [ih]; ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.total, mul_one]

/-! Helpers for the first-step recursion. -/

theorem regroup (P : Process N Ω) (pass : State N Ω → Bool) (stat : State N Ω → ℕ) (M : ℕ)
    (hM : ∀ y, stat y ≤ M) (z : State N Ω) (hist : Rounds N Ω) (g : ℕ → ℝ) :
    ∑ r, (if pass r.2 = true then P.law z hist r * g (stat r.2) else 0)
      = ∑ s' ∈ Finset.range (M + 1), P.passLaw pass stat z hist s' * g s' := by
  unfold Process.passLaw
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (stat r.2)]
  · by_cases hp : pass r.2 = true <;> simp [hp]
  · intro b _ hb
    rw [if_neg (fun h' => hb h'.2.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hM r.2))) h

theorem keep_eq (P : Process N Ω) (pass : State N Ω → Bool) (stat : State N Ω → ℕ) (M : ℕ)
    (hM : ∀ y, stat y ≤ M) (K : ℕ → ℕ → ℕ → ℝ) (T : ℕ) (z : State N Ω)
    (kernel : ∀ hist, hist.length < T → P.reach z hist → allPass pass hist →
      ∀ s', P.passLaw pass stat z hist s' = K hist.length (stat (now z hist)) s') :
    ∀ n hist, hist.length + n ≤ T → P.reach z hist → allPass pass hist →
      P.keep pass z n hist = massLeft K M n hist.length (stat (now z hist)) := by
  intro n
  induction n with
  | zero => intro hist _ _ _; rfl
  | succ n ih =>
    intro hist hl hr hp
    have step : ∀ r, P.law z hist r * (if pass r.2 = true then P.keep pass z n (r :: hist) else 0)
        = if pass r.2 = true then P.law z hist r * massLeft K M n (hist.length + 1) (stat r.2) else 0 := by
      intro r
      by_cases hpr : pass r.2 = true
      · rw [if_pos hpr, if_pos hpr]
        rcases (P.nonneg z hist r).lt_or_eq with hpos | hzero
        · have hp' : allPass pass (r :: hist) := by
            intro r' hr'
            rcases List.mem_cons.1 hr' with h' | h'
            · rw [h']; exact hpr
            · exact hp r' h'
          rw [ih (r :: hist) (by simp only [List.length_cons]; omega) ⟨hr, hpos⟩ hp'] <;> rfl
        · rw [← hzero, zero_mul, zero_mul]
      · rw [if_neg hpr, if_neg hpr, mul_zero]
    show ∑ r, P.law z hist r * (if pass r.2 = true then P.keep pass z n (r :: hist) else 0) =
      ∑ s' ∈ Finset.range (M + 1), K hist.length (stat (now z hist)) s' * massLeft K M n (hist.length + 1) s'
    rw [Finset.sum_congr rfl (fun r _ => step r), regroup P pass stat M hM z hist]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [kernel hist (by omega) hr hp s']

theorem never_eq_keep (P : Process N Ω) (h : ℕ) (z : State N Ω) :
    ∀ n hist, P.never h z n hist = P.keep (fun y => decide (count y.1 < h)) z n hist := by
  intro n
  induction n with
  | zero => intro hist; rfl
  | succ n ih =>
    intro hist
    show ∑ r, P.law z hist r * (if h ≤ count r.2.1 then 0 else P.never h z n (r :: hist)) =
      ∑ r, P.law z hist r * (if decide (count r.2.1 < h) = true then
        P.keep (fun y => decide (count y.1 < h)) z n (r :: hist) else 0)
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hc : h ≤ count r.2.1
    · rw [if_pos hc, if_neg (by rw [decide_eq_true_eq]; omega)]
    · rw [if_neg hc, if_pos (by rw [decide_eq_true_eq]; omega), ih]

/-! Helpers for Corollary 5.1. -/

/-- Helper: the number of roles that end good and hold the fallback. -/
def nGF (x φ : Roles N) : ℕ := (Finset.univ.filter (fun i => x i = false ∧ φ i = true)).card

/-- Helper: the rule of `workPass`, on the roles and the fallback flags. -/
noncomputable def wp (h : ℕ) (w W : ℝ) (x φ : Roles N) : Bool :=
  decide (count x < h) && decide ((N : ℝ) * W ≤ ∑ i, roleWork w (x i) (φ i))

theorem work_eq (w : ℝ) (x φ : Roles N) :
    ∑ i, roleWork w (x i) (φ i) = ((N : ℝ) - count x) - (1 - w) * (nGF x φ : ℝ) := by
  have e : ∀ i, roleWork w (x i) (φ i) = 1 - (if x i = true then (1 : ℝ) else 0) -
      (1 - w) * (if x i = false ∧ φ i = true then (1 : ℝ) else 0) := by
    intro i
    by_cases h1 : x i = true <;> by_cases h2 : φ i = true <;> simp [roleWork, h1, h2]
  have hc : (count x : ℝ) = ∑ i, (if x i = true then (1 : ℝ) else 0) := by
    simp only [count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hg : (nGF x φ : ℝ) = ∑ i, (if x i = false ∧ φ i = true then (1 : ℝ) else 0) := by
    simp only [nGF, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hc, hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem wp_iff (h : ℕ) (w W : ℝ) (x φ : Roles N) (c' : ℕ) :
    (wp h w W x φ = true ∧ count x = c') ↔
      (count x = c' ∧ c' < h ∧ (c' : ℝ) + (1 - w) * (nGF x φ : ℝ) ≤ N * (1 - W)) := by
  unfold wp
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, work_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    exact ⟨rfl, h1, by linarith⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨⟨h1, by linarith⟩, rfl⟩

/-- Helper: the number of roles with parent `a` that end the round as `b`. -/
def c4 (x₀ x : Roles N) (a b : Bool) : ℕ := (Finset.univ.filter (fun i => x₀ i = a ∧ x i = b)).card

theorem c4_sum (x₀ x : Roles N) :
    N = c4 x₀ x false true + c4 x₀ x true true + c4 x₀ x false false + c4 x₀ x true false ∧
    count x₀ = c4 x₀ x true true + c4 x₀ x true false ∧
    count x = c4 x₀ x false true + c4 x₀ x true true ∧
    (Finset.univ.filter (fun i => x i = false)).card = c4 x₀ x false false + c4 x₀ x true false := by
  simp only [c4, count, Finset.card_filter]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc N = ∑ _i : Fin N, (1 : ℕ) := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : x₀ i = true <;> by_cases h2 : x i = true <;> simp [h1, h2]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : x₀ i = true <;> by_cases h2 : x i = true <;> simp [h1, h2]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : x₀ i = true <;> by_cases h2 : x i = true <;> simp [h1, h2]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : x₀ i = true <;> by_cases h2 : x i = true <;> simp [h1, h2]

theorem c4_sub (x₀ x : Roles N) :
    cntT (fun i : {i // x i = false} => x₀ i) = c4 x₀ x true false ∧
    Fintype.card {i // x i = false} - cntT (fun i : {i // x i = false} => x₀ i) = c4 x₀ x false false := by
  have h1 : cntT (fun i : {i // x i = false} => x₀ i) = c4 x₀ x true false := by
    rw [cntT_sub (fun i => x i = false) x₀]
    unfold c4
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.comm
  have h2 : Fintype.card {i // x i = false} = c4 x₀ x false false + c4 x₀ x true false := by
    rw [Fintype.card_subtype]
    exact (c4_sum x₀ x).2.2.2
  refine ⟨h1, ?_⟩
  rw [h1, h2]; omega

theorem law_good (σ : Bool × Bool → ℝ) (hσ : IsLaw σ) (b : Bool) :
    σ (false, b) = (1 - pBad σ) * coin (gFell σ) b := by
  obtain ⟨hnn, hsum⟩ := hσ
  have hs := hsum
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
  have h1 : 1 - pBad σ = σ (false, true) + σ (false, false) := by unfold pBad; linarith
  rw [h1]
  by_cases h0 : σ (false, true) + σ (false, false) = 0
  · have e1 : σ (false, true) = 0 := by linarith [hnn (false, true), hnn (false, false)]
    have e2 : σ (false, false) = 0 := by linarith [hnn (false, true), hnn (false, false)]
    rw [h0, zero_mul]
    cases b
    · exact e2
    · exact e1
  · have hd : (σ (false, true) + σ (false, false)) * (σ (false, true) / (σ (false, true) + σ (false, false)))
        = σ (false, true) := by field_simp
    cases b
    · show σ (false, false) = (σ (false, true) + σ (false, false)) *
          (1 - σ (false, true) / (σ (false, true) + σ (false, false)))
      rw [mul_sub, mul_one, hd]; ring
    · show σ (false, true) = (σ (false, true) + σ (false, false)) *
          (σ (false, true) / (σ (false, true) + σ (false, false)))
      rw [hd]

theorem nGF_glue (x : Roles N) (φ₁ : {i // x i = false} → Bool) (φ₂ : {i // ¬ x i = false} → Bool) :
    nGF x (glue (fun i => x i = false) φ₁ φ₂) = cntT φ₁ := by
  have h := cntT_sub (fun i => x i = false) (glue (fun i => x i = false) φ₁ φ₂)
  rw [glue_left] at h
  unfold nGF
  exact h.symm

theorem sum_sum_factor {X Y : Type} [Fintype X] [Fintype Y] (C : ℝ) (D : X → ℝ) (E : Y → ℝ) :
    ∑ x, ∑ y, C * (D x * E y) = C * ((∑ x, D x) * ∑ y, E y) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

/-- Given the roles at the end of the round, the law of the number of good fallbacks. -/
theorem inner_sum (σ : Bool → Bool × Bool → ℝ) (hσ : ∀ a, IsLaw (σ a)) (x₀ x : Roles N) (Ψ : ℕ → ℝ) :
    ∑ φ : Roles N, (∏ i, σ (x₀ i) (x i, φ i)) * Ψ (nGF x φ)
      = indep (fun i => pBad (σ (x₀ i))) x *
        ∑ G ∈ Finset.range (N + 1),
          binConv (c4 x₀ x false false) (gFell (σ false)) (c4 x₀ x true false) (gFell (σ true)) G * Ψ G := by
  rw [sum_fun_split (fun i => x i = false)]
  have e : ∀ (φ₁ : {i // x i = false} → Bool) (φ₂ : {i // ¬ x i = false} → Bool),
      (∏ i, σ (x₀ i) (x i, glue (fun i => x i = false) φ₁ φ₂ i)) * Ψ (nGF x (glue (fun i => x i = false) φ₁ φ₂))
      = (∏ i : {i // x i = false}, (1 - pBad (σ (x₀ i)))) *
          (((∏ i : {i // x i = false}, coin (gFell (σ (x₀ i))) (φ₁ i)) * Ψ (cntT φ₁)) *
            ∏ i : {i // ¬ x i = false}, σ (x₀ i) (true, φ₂ i)) := by
    intro φ₁ φ₂
    have h1 : ∏ i : {i // x i = false}, σ (x₀ i) (x i, φ₁ i) = (∏ i : {i // x i = false}, (1 - pBad (σ (x₀ i)))) *
        ∏ i : {i // x i = false}, coin (gFell (σ (x₀ i))) (φ₁ i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show x i = false from i.2, law_good (σ (x₀ i)) (hσ (x₀ i))]
    have h2 : ∏ i : {i // ¬ x i = false}, σ (x₀ i) (x i, φ₂ i) = ∏ i : {i // ¬ x i = false}, σ (x₀ i) (true, φ₂ i) :=
      Finset.prod_congr rfl fun i _ => by rw [show x i = true by simpa using i.2]
    rw [prod_glue (fun i => x i = false) φ₁ φ₂ (fun i c => σ (x₀ i) (x i, c)), nGF_glue, h1, h2]
    ring
  simp only [e]
  have hE : ∑ φ₂ : {i // ¬ x i = false} → Bool, ∏ i : {i // ¬ x i = false}, σ (x₀ i) (true, φ₂ i)
      = ∏ i : {i // ¬ x i = false}, pBad (σ (x₀ i)) := by
    have h := Fintype.prod_sum (fun (i : {i // ¬ x i = false}) (c : Bool) => σ (x₀ i) (true, c))
    rw [← h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool] <;> rfl
  have hD : ∑ φ₁ : {i // x i = false} → Bool, (∏ i : {i // x i = false}, coin (gFell (σ (x₀ i))) (φ₁ i)) * Ψ (cntT φ₁)
      = ∑ G ∈ Finset.range (N + 1),
          binConv (c4 x₀ x false false) (gFell (σ false)) (c4 x₀ x true false) (gFell (σ true)) G * Ψ G := by
    have hc : ∀ φ₁ : {i // x i = false} → Bool, cntT φ₁ ≤ N := fun φ₁ =>
      (cntT_le φ₁).trans ((Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin N)))
    rw [sum_fiber cntT N hc _ Ψ]
    refine Finset.sum_congr rfl fun G _ => ?_
    congr 1
    have h := sum_cnt_parent (fun i : {i // x i = false} => x₀ i) (fun a => gFell (σ a)) G
    rw [(c4_sub x₀ x).2, (c4_sub x₀ x).1] at h
    exact h
  have hI : indep (fun i => pBad (σ (x₀ i))) x = (∏ i : {i // x i = false}, (1 - pBad (σ (x₀ i)))) *
      ∏ i : {i // ¬ x i = false}, pBad (σ (x₀ i)) := by
    simp only [indep]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => x i = false)]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [if_neg (by simp [show x i = false from i.2])]
    · exact Finset.prod_congr rfl fun i _ => by rw [if_pos (by simpa using i.2)]
  rw [sum_sum_factor, hD, hE, hI]
  ring

theorem sum_two_groups (x₀ : Roles N) (q : Bool → ℝ) (Ψ : ℕ → ℕ → ℝ) :
    ∑ x : Roles N, indep (fun i => q (x₀ i)) x * Ψ (c4 x₀ x false true) (c4 x₀ x true true)
      = ∑ b₀ ∈ Finset.range (N - count x₀ + 1), ∑ b₁ ∈ Finset.range (count x₀ + 1),
          binPmf (N - count x₀) (q false) b₀ * binPmf (count x₀) (q true) b₁ * Ψ b₀ b₁ := by
  rw [sum_fun_split (fun i => x₀ i = false)]
  have e : ∀ (y₁ : {i // x₀ i = false} → Bool) (y₂ : {i // ¬ x₀ i = false} → Bool),
      indep (fun i => q (x₀ i)) (glue (fun i => x₀ i = false) y₁ y₂) *
          Ψ (c4 x₀ (glue (fun i => x₀ i = false) y₁ y₂) false true)
            (c4 x₀ (glue (fun i => x₀ i = false) y₁ y₂) true true)
        = (∏ i, if y₁ i = true then q false else 1 - q false) *
            ((∏ i, if y₂ i = true then q true else 1 - q true) * Ψ (cntT y₁) (cntT y₂)) := by
    intro y₁ y₂
    have hA : c4 x₀ (glue (fun i => x₀ i = false) y₁ y₂) false true = cntT y₁ := by
      have h := cntT_sub (fun i => x₀ i = false) (glue (fun i => x₀ i = false) y₁ y₂)
      rw [glue_left] at h
      rw [h] <;> rfl
    have hB : c4 x₀ (glue (fun i => x₀ i = false) y₁ y₂) true true = cntT y₂ := by
      have h := cntT_sub (fun i => ¬ x₀ i = false) (glue (fun i => x₀ i = false) y₁ y₂)
      rw [glue_right] at h
      rw [h]
      unfold c4
      congr 1; ext i; simp
    have hP : indep (fun i => q (x₀ i)) (glue (fun i => x₀ i = false) y₁ y₂)
        = (∏ i, if y₁ i = true then q false else 1 - q false) * ∏ i, (if y₂ i = true then q true else 1 - q true) := by
      simp only [indep]
      rw [prod_glue (fun i => x₀ i = false) y₁ y₂ (fun i c => if c = true then q (x₀ i) else 1 - q (x₀ i))]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by rw [show x₀ i = false from i.2]
      · exact Finset.prod_congr rfl fun i _ => by rw [show x₀ i = true by simpa using i.2]
    rw [hA, hB, hP, mul_assoc]
  simp only [e]
  simp only [← Finset.mul_sum]
  have hin : ∀ b₀ : ℕ, ∑ y₂ : {i // ¬ x₀ i = false} → Bool,
      (∏ i, if y₂ i = true then q true else 1 - q true) * Ψ b₀ (cntT y₂)
      = ∑ b₁ ∈ Finset.range (count x₀ + 1), binPmf (count x₀) (q true) b₁ * Ψ b₀ b₁ := by
    intro b₀
    have hc : ∀ y₂ : {i // ¬ x₀ i = false} → Bool, cntT y₂ ≤ count x₀ :=
      fun y₂ => (cntT_le y₂).trans (le_of_eq (card_true_fin x₀))
    rw [sum_fiber cntT (count x₀) hc _ (fun b₁ => Ψ b₀ b₁)]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [sum_cnt_const, card_true_fin] <;> rfl
  simp only [hin]
  have hc1 : ∀ y₁ : {i // x₀ i = false} → Bool, cntT y₁ ≤ N - count x₀ :=
    fun y₁ => (cntT_le y₁).trans (le_of_eq (card_false_fin x₀))
  rw [sum_fiber cntT (N - count x₀) hc1 _
    (fun b₀ => ∑ b₁ ∈ Finset.range (count x₀ + 1), binPmf (count x₀) (q true) b₁ * Ψ b₀ b₁)]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  rw [sum_cnt_const, card_false_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  unfold binPmf
  ring

/-- Helper: the part of the kernel of Corollary 5.1 after `b₀` and `b₁` are drawn. -/
noncomputable def psiW (N h : ℕ) (w W : ℝ) (g₀ g₁ : ℝ) (c c' b₀ b₁ : ℕ) : ℝ :=
  if b₀ + b₁ = c' ∧ c' < h then
    ∑ G ∈ Finset.range (N + 1),
      (if (c' : ℝ) + (1 - w) * G ≤ N * (1 - W) then binConv (N - c - b₀) g₀ (c - b₁) g₁ G else 0)
  else 0

theorem wk_one (σ : Bool → Bool × Bool → ℝ) (hσ : ∀ a, IsLaw (σ a)) (h : ℕ) (w W : ℝ) (x₀ : Roles N) (c' : ℕ) :
    ∑ x : Roles N, ∑ φ : Roles N, (if wp h w W x φ = true ∧ count x = c' then ∏ i, σ (x₀ i) (x i, φ i) else 0)
      = workKernelOne N h w W (fun a => pBad (σ a)) (fun a => gFell (σ a)) (count x₀) c' := by
  have step : ∀ x : Roles N,
      (∑ φ : Roles N, if wp h w W x φ = true ∧ count x = c' then ∏ i, σ (x₀ i) (x i, φ i) else 0)
      = indep (fun i => pBad (σ (x₀ i))) x *
          psiW N h w W (gFell (σ false)) (gFell (σ true)) (count x₀) c' (c4 x₀ x false true) (c4 x₀ x true true) := by
    intro x
    have h1 : (∑ φ : Roles N, if wp h w W x φ = true ∧ count x = c' then ∏ i, σ (x₀ i) (x i, φ i) else 0)
        = ∑ φ : Roles N, (∏ i, σ (x₀ i) (x i, φ i)) *
            (if count x = c' ∧ c' < h ∧ (c' : ℝ) + (1 - w) * (nGF x φ : ℝ) ≤ N * (1 - W)
              then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hc : wp h w W x φ = true ∧ count x = c'
      · have hc' := (wp_iff h w W x φ c').1 hc
        rw [if_pos hc, if_pos hc', mul_one]
      · have hc' : ¬ (count x = c' ∧ c' < h ∧ (c' : ℝ) + (1 - w) * (nGF x φ : ℝ) ≤ N * (1 - W)) :=
          fun h' => hc ((wp_iff h w W x φ c').2 h')
        rw [if_neg hc, if_neg hc', mul_zero]
    rw [h1, inner_sum σ hσ x₀ x (fun G : ℕ => if count x = c' ∧ c' < h ∧ (c' : ℝ) + (1 - w) * (G : ℝ) ≤ N * (1 - W)
      then (1 : ℝ) else 0)]
    congr 1
    obtain ⟨hN, hc0, hcx, -⟩ := c4_sum x₀ x
    have eFF : c4 x₀ x false false = N - count x₀ - c4 x₀ x false true := by omega
    have eTF : c4 x₀ x true false = count x₀ - c4 x₀ x true true := by omega
    rw [eFF, eTF]
    unfold psiW
    by_cases hcc : c4 x₀ x false true + c4 x₀ x true true = c' ∧ c' < h
    · rw [if_pos hcc]
      refine Finset.sum_congr rfl fun G _ => ?_
      by_cases hG : (c' : ℝ) + (1 - w) * (G : ℝ) ≤ N * (1 - W)
      · have hh : count x = c' ∧ c' < h ∧ (c' : ℝ) + (1 - w) * (G : ℝ) ≤ N * (1 - W) :=
          ⟨hcx.trans hcc.1, hcc.2, hG⟩
        rw [if_pos hh, if_pos hG, mul_one]
      · have hh : ¬ (count x = c' ∧ c' < h ∧ (c' : ℝ) + (1 - w) * (G : ℝ) ≤ N * (1 - W)) :=
          fun h' => hG h'.2.2
        rw [if_neg hh, if_neg hG, mul_zero]
    · rw [if_neg hcc]
      refine Finset.sum_eq_zero fun G _ => ?_
      have hh : ¬ (count x = c' ∧ c' < h ∧ (c' : ℝ) + (1 - w) * (G : ℝ) ≤ N * (1 - W)) :=
        fun h' => hcc ⟨hcx.symm.trans h'.1, h'.2.1⟩
      rw [if_neg hh, mul_zero]
  simp only [step]
  rw [sum_two_groups x₀ (fun a => pBad (σ a)) (psiW N h w W (gFell (σ false)) (gFell (σ true)) (count x₀) c')]
  unfold workKernelOne
  refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  unfold psiW
  by_cases hc : b₀ + b₁ = c' ∧ c' < h
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, mul_zero]

theorem sum_fell {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) (P : Y → Prop)
    [DecidablePred P] (g : X → ℝ) :
    ∑ o, (if P (f o) then g o else 0) = ∑ y, if P y then ∑ o, (if f o = y then g o else 0) else 0 := by
  have e : ∀ y, (if P y then ∑ o, (if f o = y then g o else 0) else 0)
      = ∑ o, if f o = y then (if P y then g o else 0) else 0 := by
    intro y
    by_cases hP : P y
    · simp [hP]
    · simp [hP]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem passLaw_fell (P : Process N Ω) (fell : Ω → Fin N → Bool) (h : ℕ) (w W : ℝ) (s : Roles N → ℕ)
    (z : State N Ω) (hist : Rounds N Ω) (L : Bool → Roles N → Roles N → ℝ)
    (hL : ∀ k x φ, (∑ o, if fell o = φ then P.law z hist (k, x, o) else 0) = L k x φ) (c' : ℕ) :
    P.passLaw (workPass h w W fell) (fun y => s y.1) z hist c' =
      ∑ k : Bool, ∑ x : Roles N, ∑ φ : Roles N, if wp h w W x φ = true ∧ s x = c' then L k x φ else 0 := by
  unfold Process.passLaw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  show (∑ o : Ω, if wp h w W x (fell o) = true ∧ s x = c' then P.law z hist (k, x, o) else 0) = _
  rw [sum_fell fell (fun φ => wp h w W x φ = true ∧ s x = c') (fun o => P.law z hist (k, x, o))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [hL]

theorem sum_ite_pull {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] (c : X → Y → Prop)
    [∀ x y, Decidable (c x y)] (a : J → ℝ) (b : J → X → Y → ℝ) :
    (∑ x, ∑ y, if c x y then ∑ j, a j * b j x y else 0) = ∑ j, a j * ∑ x, ∑ y, if c x y then b j x y else 0 := by
  have e : ∀ x y, (if c x y then ∑ j, a j * b j x y else 0) = ∑ j, a j * (if c x y then b j x y else 0) := by
    intro x y
    by_cases hc : c x y
    · simp [hc]
    · simp [hc]
  simp only [e, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_comm

/-- Helper: the chance of passing with statistic `c'`, from the parents `x₀`, for a round law `L x₀`. -/
noncomputable def kernelOf (h : ℕ) (w W : ℝ) (s : Roles N → ℕ) (L : Roles N → Bool → Roles N → Roles N → ℝ)
    (x₀ : Roles N) (c' : ℕ) : ℝ :=
  ∑ k : Bool, ∑ x : Roles N, ∑ φ : Roles N, if wp h w W x φ = true ∧ s x = c' then L x₀ k x φ else 0

/-- Helper: relabeling the roles by a permutation. -/
def permRoles (e : Fin N ≃ Fin N) : Roles N ≃ Roles N where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem count_perm (e : Fin N ≃ Fin N) (x : Roles N) : count (x ∘ e) = count x := by
  unfold count
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

theorem wp_perm (h : ℕ) (w W : ℝ) (e : Fin N ≃ Fin N) (x φ : Roles N) :
    wp h w W (x ∘ e) (φ ∘ e) = wp h w W x φ := by
  have h1 : ∑ i, roleWork w ((x ∘ e) i) ((φ ∘ e) i) = ∑ i, roleWork w (x i) (φ i) :=
    Equiv.sum_comp e (fun i => roleWork w (x i) (φ i))
  unfold wp
  rw [count_perm, h1]

theorem kernelOf_perm (h : ℕ) (w W : ℝ) (s : Roles N → ℕ) (L : Roles N → Bool → Roles N → Roles N → ℝ)
    (e : Fin N ≃ Fin N) (hs : ∀ x, s (x ∘ e) = s x)
    (hL : ∀ y k x φ, L (y ∘ e) k (x ∘ e) (φ ∘ e) = L y k x φ) (x₀ : Roles N) (c' : ℕ) :
    kernelOf h w W s L (x₀ ∘ e) c' = kernelOf h w W s L x₀ c' := by
  unfold kernelOf
  refine Finset.sum_congr rfl fun k _ => ?_
  refine (Fintype.sum_equiv (permRoles e) _ _ (fun x => ?_)).symm
  refine Fintype.sum_equiv (permRoles e) _ _ (fun φ => ?_)
  show (if wp h w W x φ = true ∧ s x = c' then L x₀ k x φ else 0) =
    (if wp h w W (x ∘ e) (φ ∘ e) = true ∧ s (x ∘ e) = c' then L (x₀ ∘ e) k (x ∘ e) (φ ∘ e) else 0)
  rw [wp_perm, hs, hL]

/-- Helper: the law of the roles in one component of `corollary5_1_random`. -/
noncomputable def randPi (σ : Bool → Bool × Bool → ℝ) (τ : Bool × Bool → ℝ) (sz : ℕ) (x₀ x φ : Roles N) : ℝ :=
  ∑ S : Finset (Fin N), if S.card = sz then
    (∏ i, if i ∈ S then τ (x i, φ i) else σ (x₀ i) (x i, φ i)) / (N.choose sz : ℝ) else 0

theorem randPi_perm (σ : Bool → Bool × Bool → ℝ) (τ : Bool × Bool → ℝ) (sz : ℕ) (e : Fin N ≃ Fin N)
    (x₀ x φ : Roles N) : randPi σ τ sz (x₀ ∘ e) (x ∘ e) (φ ∘ e) = randPi σ τ sz x₀ x φ := by
  unfold randPi
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ (fun S => ?_)
  have hc : (Equiv.finsetCongr e S).card = S.card := by simp [Equiv.finsetCongr_apply]
  have hm : ∀ i, e i ∈ Equiv.finsetCongr e S ↔ i ∈ S := by intro i; simp [Equiv.finsetCongr_apply]
  have hp : ∏ i, (if i ∈ S then τ ((x ∘ e) i, (φ ∘ e) i) else σ ((x₀ ∘ e) i) ((x ∘ e) i, (φ ∘ e) i)) =
      ∏ i, (if i ∈ Equiv.finsetCongr e S then τ (x i, φ i) else σ (x₀ i) (x i, φ i)) := by
    refine Fintype.prod_equiv e _ _ (fun i => ?_)
    by_cases hi : i ∈ S
    · simp [hi, (hm i).2 hi]
    · simp [hi, fun h' => hi ((hm i).1 h')]
  have key : (if S.card = sz then
        (∏ i, (if i ∈ S then τ ((x ∘ e) i, (φ ∘ e) i) else σ ((x₀ ∘ e) i) ((x ∘ e) i, (φ ∘ e) i))) /
          (N.choose sz : ℝ) else 0) =
      (if (Equiv.finsetCongr e S).card = sz then
        (∏ i, (if i ∈ Equiv.finsetCongr e S then τ (x i, φ i) else σ (x₀ i) (x i, φ i))) /
          (N.choose sz : ℝ) else 0) := by
    rw [hc, hp]
  exact key

/-- Helper: the round law of `corollary5_1_random` in round `t + 1`. -/
noncomputable def randL {m : ℕ} (wt : ℕ → Bool → Fin m → ℝ) (σ : ℕ → Bool → Fin m → Bool → Bool × Bool → ℝ)
    (τ : ℕ → Bool → Fin m → Bool × Bool → ℝ) (size : ℕ → Bool → Fin m → ℕ) (t : ℕ) (x₀ : Roles N) (k : Bool)
    (x φ : Roles N) : ℝ :=
  ∑ j, wt t k j * randPi (σ t k j) (τ t k j) (size t k j) x₀ x φ

/-- Helper: the round law of `corollary5_1_fixed` in round `t + 1`. -/
noncomputable def fixL {m : ℕ} (wt : ℕ → Bool → Fin m → ℝ) (σ : ℕ → Bool → Fin m → Bool → Bool × Bool → ℝ)
    (τ : ℕ → Bool → Fin m → Bool × Bool → ℝ) (F : Finset (Fin N)) (t : ℕ) (x₀ : Roles N) (k : Bool)
    (x φ : Roles N) : ℝ :=
  ∑ j, wt t k j * ∏ i, if i ∈ F then τ t k j (x i, φ i) else σ t k j (x₀ i) (x i, φ i)

theorem fixL_perm {m : ℕ} (wt : ℕ → Bool → Fin m → ℝ) (σ : ℕ → Bool → Fin m → Bool → Bool × Bool → ℝ)
    (τ : ℕ → Bool → Fin m → Bool × Bool → ℝ) (F : Finset (Fin N)) (t : ℕ) (e : Fin N ≃ Fin N)
    (hF : ∀ a, e a ∈ F ↔ a ∈ F) (y : Roles N) (k : Bool) (x φ : Roles N) :
    fixL wt σ τ F t (y ∘ e) k (x ∘ e) (φ ∘ e) = fixL wt σ τ F t y k x φ := by
  unfold fixL
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Fintype.prod_equiv e _ _ (fun i => ?_)
  by_cases hi : i ∈ F
  · simp [hi, hF i]
  · simp [hi, hF i]

theorem fixL_congr {m : ℕ} (wt : ℕ → Bool → Fin m → ℝ) (σ : ℕ → Bool → Fin m → Bool → Bool × Bool → ℝ)
    (τ : ℕ → Bool → Fin m → Bool × Bool → ℝ) (F : Finset (Fin N)) (t : ℕ) (y y' : Roles N)
    (hy : ∀ i, i ∉ F → y i = y' i) (k : Bool) (x φ : Roles N) :
    fixL wt σ τ F t y k x φ = fixL wt σ τ F t y' k x φ := by
  unfold fixL
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ F
  · rw [if_pos hi, if_pos hi]
  · rw [if_neg hi, if_neg hi, hy i hi]

theorem kernelOf_congr (h : ℕ) (w W : ℝ) (s : Roles N → ℕ) (L : Roles N → Bool → Roles N → Roles N → ℝ)
    (y y' : Roles N) (hL : ∀ k x φ, L y k x φ = L y' k x φ) (c' : ℕ) :
    kernelOf h w W s L y c' = kernelOf h w W s L y' c' := by
  unfold kernelOf; simp only [hL]

theorem perm_of_fibers {α β : Type} [Fintype α] [DecidableEq β] (f g : α → β)
    (h : ∀ b, (Finset.univ.filter (fun a => f a = b)).card = (Finset.univ.filter (fun a => g a = b)).card) :
    ∃ e : α ≃ α, ∀ a, f (e a) = g a := by
  have hc : ∀ b, Fintype.card {a // g a = b} = Fintype.card {a // f a = b} := by
    intro b; rw [Fintype.card_subtype, Fintype.card_subtype, h b]
  refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight (fun b => Fintype.equivOfCardEq (hc b))).trans (Equiv.sigmaFiberEquiv f)),
    fun a => ?_⟩
  exact (Fintype.equivOfCardEq (hc (g a)) ⟨a, rfl⟩).2

/-- Helper: `none` on `F`, the parent elsewhere. -/
def offF (F : Finset (Fin N)) (x₀ : Roles N) (i : Fin N) : Option Bool := if i ∈ F then none else some (x₀ i)

theorem off_split (F : Finset (Fin N)) (y : Roles N) :
    (Finset.univ.filter (fun a => a ∉ F ∧ y a = false)).card + countOff F y =
      (Finset.univ.filter (fun a => a ∉ F)).card := by
  unfold countOff
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ F <;> by_cases hy : y a = true <;> simp [ha, hy]

theorem offF_fiber (F : Finset (Fin N)) (x₀ x₀' : Roles N) (hc : countOff F x₀ = countOff F x₀')
    (b : Option Bool) :
    (Finset.univ.filter (fun a => offF F x₀ a = b)).card = (Finset.univ.filter (fun a => offF F x₀' a = b)).card := by
  have key : ∀ (y : Roles N) (c : Bool), Finset.univ.filter (fun a => offF F y a = some c) =
      Finset.univ.filter (fun a => a ∉ F ∧ y a = c) := by
    intro y c; ext a; by_cases ha : a ∈ F <;> simp [offF, ha]
  rcases b with _ | c
  · congr 1; ext a; by_cases ha : a ∈ F <;> simp [offF, ha]
  · rw [key, key]
    cases c
    · have h1 := off_split F x₀
      have h2 := off_split F x₀'
      omega
    · exact hc

theorem offF_mem (F : Finset (Fin N)) (x₀ x₀' : Roles N) (e : Fin N ≃ Fin N)
    (he : ∀ a, offF F x₀ (e a) = offF F x₀' a) (a : Fin N) : e a ∈ F ↔ a ∈ F := by
  have h := he a
  unfold offF at h
  by_cases h1 : e a ∈ F <;> by_cases h2 : a ∈ F <;> simp [h1, h2] at h ⊢

theorem offF_val (F : Finset (Fin N)) (x₀ x₀' : Roles N) (e : Fin N ≃ Fin N)
    (he : ∀ a, offF F x₀ (e a) = offF F x₀' a) (a : Fin N) (ha : a ∉ F) : x₀ (e a) = x₀' a := by
  have h := he a
  have hm := offF_mem F x₀ x₀' e he a
  unfold offF at h
  rw [if_neg ha, if_neg (fun h' => ha (hm.1 h'))] at h
  exact Option.some.inj h

theorem countOff_perm (F : Finset (Fin N)) (e : Fin N ≃ Fin N) (hF : ∀ a, e a ∈ F ↔ a ∈ F) (x : Roles N) :
    countOff F (x ∘ e) = countOff F x := by
  unfold countOff
  rw [Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  simp [hF i]

/-- Helper: a kernel on a statistic, read from any parents with that statistic. -/
noncomputable def kerChoose (h : ℕ) (w W : ℝ) (s : Roles N → ℕ) (L : ℕ → Roles N → Bool → Roles N → Roles N → ℝ)
    (t b c' : ℕ) : ℝ :=
  if hb : ∃ x₀ : Roles N, s x₀ = b then kernelOf h w W s (L t) (Classical.choose hb) c' else 0

theorem kerChoose_spec (h : ℕ) (w W : ℝ) (s : Roles N → ℕ) (L : ℕ → Roles N → Bool → Roles N → Roles N → ℝ)
    (canon : ∀ t (x₀ x₀' : Roles N), s x₀ = s x₀' → ∀ c',
      kernelOf h w W s (L t) x₀ c' = kernelOf h w W s (L t) x₀' c')
    (t : ℕ) (x₀ : Roles N) (c' : ℕ) :
    kerChoose h w W s L t (s x₀) c' = kernelOf h w W s (L t) x₀ c' := by
  have hb : ∃ y : Roles N, s y = s x₀ := ⟨x₀, rfl⟩
  unfold kerChoose
  rw [dif_pos hb]
  exact canon t _ _ (Classical.choose_spec hb) c'

/-! Helpers for section 3. -/

theorem candBad_false (v : Rates ℝ) : candBad false v = v 0 := by simp [candBad]
theorem candBad_true (v : Rates ℝ) : candBad true v = 1 - v 1 := by simp [candBad]

theorem badNext_eq (x : Bool) (v : Rates ℝ) : badNext x v = lifecycle x v (v 2 * (1 - v 5)) := by
  unfold badNext lifecycle; ring

theorem exampleRates_vals : exampleRates 0 = 2/100 ∧ exampleRates 1 = 2/10 ∧ exampleRates 2 = 9/10 ∧
    exampleRates 3 = 2/100 ∧ exampleRates 4 = 1/100 ∧ exampleRates 5 = 5/100 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- **ζ lies between 0 and 1** (section 3, after Proposition 1): "Since d(1 − η) + fη is a mean of d and f with weights
1 − η and η, ζ lies between 0 and 1." Here ζ = 1 − d(1 − η) − fη, with d, f and η in [0, 1]. -/
theorem zeta_range (d f η : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    0 ≤ 1 - d * (1 - η) - f * η ∧ 1 - d * (1 - η) - f * η ≤ 1 := by
  have a1 : d * (1 - η) ≤ 1 * (1 - η) := mul_le_mul_of_nonneg_right hd.2 (by linarith [hη.2])
  have a2 : f * η ≤ 1 * η := mul_le_mul_of_nonneg_right hf.2 hη.1
  have a3 : 0 ≤ d * (1 - η) := mul_nonneg hd.1 (by linarith [hη.2])
  have a4 : 0 ≤ f * η := mul_nonneg hf.1 hη.1
  constructor <;> linarith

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
  cases x <;> simp [Fintype.sum_prod_type, coin, endsBad, candBad] <;> ring

/-- **The gate can do harm** (section 3): "Compared with admitting every candidate, it changes the bad probability by
p_x − m_x = ηf(1 − m_x) − d(1 − η)m_x." -/
theorem gate_change (x : Bool) (v : Rates ℝ) (d : ℝ) :
    lifecycle x v d - candBad x v = v 4 * v 3 * (1 - candBad x v) - d * (1 - v 4) * candBad x v := by
  unfold lifecycle; ring

/-- "Where almost every candidate is good, the false rejections can add more bad fallbacks than the detections
remove": with μ = 0.0001, d = 0.9, f = 0.02 and η = 0.01 a good parent's role ends bad with chance 0.00011088 more
than its candidate is bad. -/
theorem gate_can_do_harm :
    lifecycle false (![1/10000, 2/10, 9/10, 2/100, 1/100, 0] : Rates ℝ) (9/10) -
      candBad false (![1/10000, 2/10, 9/10, 2/100, 1/100, 0] : Rates ℝ) = 693/6250000 := by
  norm_num [lifecycle, candBad]

/-- **What the proof of Proposition 2 sums** ("Sum the conditional expectations of the N indicators"): the expected
count after the next round, given the history, is the sum of the roles' chances of ending it bad. No independence. -/
theorem sum_of_marginals (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) :
    ∑ r, P.law z hist r * (count r.2.1 : ℝ) = ∑ i, P.marginal z hist i := by
  simp only [Process.marginal, count, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases h : r.2.1 i = true <;> simp [h]

/-- **Proposition 2 (mean).** "If, given the history and the control, all good parents have the same p₀ and all bad
parents the same p₁, then E[B_{t+1} | F_t] = (N − B_t) p₀ + B_t p₁, whatever the dependence between roles." The history
holds the control (milestone 1). The law of the next round is any law: roles may depend on one another in any way. -/
theorem proposition2 (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (p₀ p₁ : ℝ)
    (good_roles : ∀ i, (now z hist).1 i = false → P.marginal z hist i = p₀)
    (bad_roles : ∀ i, (now z hist).1 i = true → P.marginal z hist i = p₁) :
    ∑ r, P.law z hist r * (count r.2.1 : ℝ) =
      ((N : ℝ) - count (now z hist).1) * p₀ + (count (now z hist).1 : ℝ) * p₁ := by
  rw [sum_of_marginals]
  have e : ∀ i, P.marginal z hist i = (if (now z hist).1 i = true then p₁ else p₀) := by
    intro i
    cases h : (now z hist).1 i
    · simp [good_roles i h]
    · simp [bad_roles i h]
  simp only [e]
  rw [role_split']
  ring

/-- Helper: the law of the process of `proposition2_shared_fate`. -/
noncomputable def sfLaw (r : Round 2 Unit) : ℝ := if r.1 = true ∧ r.2.1 0 = r.2.1 1 then 1 / 2 else 0

/-- Helper: the process of `proposition2_shared_fate` (milestone 1, `shared_fate_breaks_proposition6`). -/
noncomputable def sharedFate : Process 2 Unit where
  init := goodStart2
  init_nonneg := fun z => by unfold goodStart2; split_ifs <;> norm_num
  init_total := goodStart2_total
  law := fun _ _ r => sfLaw r
  nonneg := fun _ _ r => by unfold sfLaw; split_ifs <;> norm_num
  total := fun _ _ => by
    show ∑ r, sfLaw r = 1
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [sum_two, sfLaw] <;> norm_num
/-- **Proposition 2 under full dependence**, an instance: two roles that share one fate. Every round is blind, and in
it the two roles end bad together or good together, each with chance 1/2. Then (2) gives 1 whatever the count. -/
theorem proposition2_shared_fate :
    ∃ P : Process 2 Unit,
      (∀ z hist x, P.law z hist (true, x, ()) = if x 0 = x 1 then 1 / 2 else 0) ∧
      (∀ z hist i, P.marginal z hist i = 1 / 2) ∧
      (∀ z hist, ∑ r, P.law z hist r * (count r.2.1 : ℝ) =
        ((2 : ℝ) - count (now z hist).1) * (1 / 2) + (count (now z hist).1 : ℝ) * (1 / 2)) := by
  refine ⟨sharedFate, fun z hist x => ?_, fun z hist i => ?_, fun z hist => ?_⟩
  · show sfLaw (true, x, ()) = _
    simp [sfLaw]
  · show (∑ r : Round 2 Unit, if r.2.1 i = true then sfLaw r else 0) = 1 / 2
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    fin_cases i <;> simp [sum_two, sfLaw]
  · show ∑ r : Round 2 Unit, sfLaw r * (count r.2.1 : ℝ) = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [sum_two, sfLaw, count_tt, count_tf, count_ft, count_ff] <;> ring

/-- **Proposition 2, taken over histories.** If on every reachable history of round `t + 1` all good parents have
`p₀ t` and all bad parents `p₁ t`, the expected count follows E[B_{t+1}] = (N − E[B_t]) p₀ + E[B_t] p₁. -/
theorem proposition2_mean_path (P : Process N Ω) (T : ℕ) (p₀ p₁ : ℕ → ℝ)
    (good_roles : ∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = false →
      P.marginal z hist i = p₀ hist.length)
    (bad_roles : ∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = true →
      P.marginal z hist i = p₁ hist.length)
    (t : ℕ) (ht : t < T) :
    P.expected (t + 1) = ((N : ℝ) - P.expected t) * p₀ t + P.expected t * p₁ t := by
  have key : ∀ z, P.init z * P.expectedFrom z (t + 1) [] =
      P.init z * ((N : ℝ) * p₀ t + (p₁ t - p₀ t) * P.expectedFrom z t []) := by
    intro z
    rcases (P.init_nonneg z).lt_or_eq with hpos | hzero
    · congr 1
      rw [expectedFrom_eq, mfrom_succ, expectedFrom_eq]
      rw [mfrom_congr P _ (fun z h => (N : ℝ) * p₀ t + (p₁ t - p₀ t) * (count (now z h).1 : ℝ)) z t ?_ t []
        (by simp) hpos]
      · exact mfrom_affine P _ z _ _ t []
      · intro hh hl hr
        subst hl
        show ∑ r, P.law z hh r * (count (now z (r :: hh)).1 : ℝ) = _
        have h2 := proposition2 P z hh (p₀ hh.length) (p₁ hh.length) (fun i hi => good_roles z hh i ht hr hi)
          (fun i hi => bad_roles z hh i ht hr hi)
        rw [show (∑ r, P.law z hh r * (count (now z (r :: hh)).1 : ℝ)) =
          ∑ r, P.law z hh r * (count r.2.1 : ℝ) from rfl, h2]
        ring
    · rw [← hzero, zero_mul, zero_mul]
  have h2 : ∑ z, P.init z * ((N : ℝ) * p₀ t + (p₁ t - p₀ t) * P.expectedFrom z t []) =
      (N : ℝ) * p₀ t + (p₁ t - p₀ t) * ∑ z, P.init z * P.expectedFrom z t [] := by
    rw [show (∑ z, P.init z * ((N : ℝ) * p₀ t + (p₁ t - p₀ t) * P.expectedFrom z t [])) =
        ∑ z, ((N : ℝ) * p₀ t * P.init z + (p₁ t - p₀ t) * (P.init z * P.expectedFrom z t [])) from
        Finset.sum_congr rfl fun z _ => by ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.init_total, mul_one]
  unfold Process.expected
  rw [Finset.sum_congr rfl fun z _ => key z, h2]
  ring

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
  induction t with
  | zero => exact start
  | succ t ih =>
    rw [proposition2_mean_path P T p₀ p₁ good_P bad_P t (by omega),
      proposition2_mean_path P' T p₀ p₁ good_P' bad_P' t (by omega), ih (by omega)]

/-- **Bad candidates before screening** (section 3, after Proposition 2): "Bad candidates before screening number
μ(N − B_t) + (1 − ν)B_t on average. That number is below B_t exactly when νB_t > μ(N − B_t)." `L` is the law of the N
candidates given the history, with any dependence; `x` are the parents. -/
theorem candidates_mean (x : Roles N) (L : Roles N → ℝ) (μ ν : ℝ)
    (good : ∀ i, x i = false → ∑ c, (if c i = true then L c else 0) = μ)
    (bad : ∀ i, x i = true → ∑ c, (if c i = true then L c else 0) = 1 - ν) :
    ∑ c, L c * (count c : ℝ) = μ * ((N : ℝ) - count x) + (1 - ν) * count x ∧
    (∑ c, L c * (count c : ℝ) < count x ↔ μ * ((N : ℝ) - count x) < ν * count x) := by
  have hsum : ∑ c, L c * (count c : ℝ) = μ * ((N : ℝ) - count x) + (1 - ν) * count x := by
    have e1 : ∑ c, L c * (count c : ℝ) = ∑ i, ∑ c, (if c i = true then L c else 0) := by
      simp only [count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c i = true <;> simp [hc]
    rw [e1]
    have e2 : ∀ i, ∑ c, (if c i = true then L c else 0) = if x i = true then 1 - ν else μ := by
      intro i
      cases hx : x i
      · simp [good i hx]
      · simp [bad i hx]
    simp only [e2]
    rw [role_split']
    ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  constructor <;> intro h <;> linarith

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
  have hform : lifecycle x v d = candBad x v + (1 - candBad x v) * v 3 * v 4 - d * candBad x v * (1 - v 4) := by
    unfold lifecycle; ring
  refine ⟨hform, fun hm hη hd => ?_, fun hm => ?_⟩
  · have hpos : 0 < candBad x v * (1 - v 4) := mul_pos hm (by linarith)
    rw [hform]
    unfold needD
    rw [max_le_iff, div_le_iff₀ hpos]
    constructor
    · intro h; exact ⟨hd, by linarith⟩
    · rintro ⟨_, h⟩; linarith
  · rw [hform, hm]
    constructor <;> intro h <;> linarith

/-- **Corollary 3.1 (detection required), formula (5).** "For fixed μ, ν, f and η and targets t₀ = κk,
t₁ = 1 − κ(1 − k), condition (3) holds if and only if d ≥ max_x (m_x + (1 − m_x)fη − t_x)/(m_x(1 − η)), with negative
values read as zero, for m_x > 0 and η < 1." Here (3) is read for (1) at detection `d`, and `d ≥ 0`. (1) is `lifecycle`,
derived from events in milestone 2 (`role_law`). The `d` of the corollary is detection averaged over the kind of the next
round (blind or not), given the history: `corollary3_1_average` states (3) for the averaged chances `badNext` directly. -/
theorem corollary3_1 (v : Rates ℝ) (d κ k : ℝ) (hμ : 0 < v 0) (hν : v 1 < 1) (hη : v 4 < 1) (hd : 0 ≤ d) :
    (lifecycle false v d ≤ κ * k ∧ lifecycle true v d ≤ 1 - κ * (1 - k)) ↔
      max (needD false v (κ * k)) (needD true v (1 - κ * (1 - k))) ≤ d := by
  have hm0 : 0 < candBad false v := by rw [candBad_false]; exact hμ
  have hm1 : 0 < candBad true v := by rw [candBad_true]; linarith
  rw [max_le_iff, (corollary3_1_one false v d (κ * k)).2.1 hm0 hη hd,
    (corollary3_1_one true v d (1 - κ * (1 - k))).2.1 hm1 hη hd]

/-- **Corollary 3.1 with d averaged over the kind of round** (Review M4). Condition (3) is on chances averaged over the
kind of the next round. Under the events of `eventLaw` a blind round (chance `s = v 5`) detects nothing and differs from
a normal round in nothing else, so the averaged chance `badNext` is (1) at the averaged detection `d (1 - s)`, and (3)
holds exactly when `d (1 - s)` is at least (5). The average is over the kind of one round, given the history, not over
time: (3) must hold in every round. -/
theorem corollary3_1_average (v : Rates ℝ) (κ k : ℝ) (hμ : 0 < v 0) (hν : v 1 < 1) (hη : v 4 < 1)
    (hd : 0 ≤ v 2 * (1 - v 5)) :
    (badNext false v ≤ κ * k ∧ badNext true v ≤ 1 - κ * (1 - k)) ↔
      max (needD false v (κ * k)) (needD true v (1 - κ * (1 - k))) ≤ v 2 * (1 - v 5) := by
  rw [badNext_eq false v, badNext_eq true v]
  exact corollary3_1 v (v 2 * (1 - v 5)) κ k hμ hν hη hd

/-- **Corollary 3.1 with the case m_x = 0.** For μ ≥ 0 and ν ≤ 1, each kind of parent either has `m_x = 0`, and then
its part of (3) is fη ≤ t_x, or `m_x > 0`, and then it is `d ≥ needD`. -/
theorem corollary3_1_cases (v : Rates ℝ) (d κ k : ℝ) (hμ : 0 ≤ v 0) (hν : v 1 ≤ 1) (hη : v 4 < 1) (hd : 0 ≤ d) :
    (lifecycle false v d ≤ κ * k ∧ lifecycle true v d ≤ 1 - κ * (1 - k)) ↔
      ((if candBad false v = 0 then v 3 * v 4 ≤ κ * k else needD false v (κ * k) ≤ d) ∧
        (if candBad true v = 0 then v 3 * v 4 ≤ 1 - κ * (1 - k) else needD true v (1 - κ * (1 - k)) ≤ d)) := by
  have part : ∀ (x : Bool) (t : ℝ), 0 ≤ candBad x v →
      (lifecycle x v d ≤ t ↔ (if candBad x v = 0 then v 3 * v 4 ≤ t else needD x v t ≤ d)) := by
    intro x t hm
    split_ifs with h0
    · exact (corollary3_1_one x v d t).2.2 h0
    · exact (corollary3_1_one x v d t).2.1 (lt_of_le_of_ne hm (Ne.symm h0)) hη hd
  rw [part false _ (by rw [candBad_false]; exact hμ), part true _ (by rw [candBad_true]; linarith)]

/-- "A value above 1 means that no detection rate meets (3)": then the role's chance (1) is above its target at
every detection rate up to 1. -/
theorem corollary3_1_none (x : Bool) (v : Rates ℝ) (t : ℝ) (hm : 0 < candBad x v) (hη : v 4 < 1)
    (h1 : 1 < needD x v t) (d : ℝ) (hd : d ≤ 1) :
    t < lifecycle x v d := by
  have hpos : 0 < candBad x v * (1 - v 4) := mul_pos hm (by linarith)
  have h2 : 1 < (candBad x v + (1 - candBad x v) * v 3 * v 4 - t) / (candBad x v * (1 - v 4)) := by
    unfold needD at h1
    rcases le_total 0 ((candBad x v + (1 - candBad x v) * v 3 * v 4 - t) / (candBad x v * (1 - v 4))) with h | h
    · rwa [max_eq_right h] at h1
    · rw [max_eq_left h] at h1; linarith
  rw [lt_div_iff₀ hpos] at h2
  have h3 : d * (candBad x v * (1 - v 4)) ≤ 1 * (candBad x v * (1 - v 4)) := mul_le_mul_of_nonneg_right hd hpos.le
  unfold lifecycle
  linarith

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
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := exampleRates_vals
  have u : ∀ (d : ℝ) (n : Fin 6), n ≠ 2 → Function.update exampleRates 2 d n = exampleRates n :=
    fun d n hn => by rw [Function.update_apply, if_neg hn]
  have v2 : ∀ d : ℝ, Function.update exampleRates 2 d 2 = d := fun d => by rw [Function.update_apply, if_pos rfl]
  have hb0 : ∀ d : ℝ, badNext false (Function.update exampleRates 2 d) = 5049/250000 - 1881/100000 * d := by
    intro d
    rw [badNext_eq, lifecycle, candBad_false, u d 0 (by decide), u d 3 (by decide), u d 4 (by decide),
      u d 5 (by decide), v2, r0, r3, r4, r5]
    ring
  have hb1 : ∀ d : ℝ, badNext true (Function.update exampleRates 2 d) = 20001/25000 - 1881/2500 * d := by
    intro d
    rw [badNext_eq, lifecycle, candBad_true, u d 1 (by decide), u d 3 (by decide), u d 4 (by decide),
      u d 5 (by decide), v2, r1, r3, r4, r5]
    ring
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩, fun d => ?_, by norm_num, by norm_num⟩
  · rw [needD, candBad_false, r0, r3, r4, max_eq_right (by norm_num)]
    norm_num
  · rw [needD, candBad_true, r1, r3, r4, max_eq_right (by norm_num)]
    norm_num
  · rw [hb0, hb1]
    constructor
    · rintro ⟨_, h2⟩; linarith
    · intro h; constructor <;> linarith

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
  have hr : ∀ i, (L i = (some true : Label) → x i = true) ∧ (L i = (some false : Label) → x i = false) := by
    simpa [labelsRight] using right
  constructor
  · unfold nLabel count
    exact Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hr i).1 hi)
  · have h : ∀ i, (if x i = true then 1 else 0) + (if L i = (some false : Label) then 1 else 0) ≤ (1 : ℕ) := by
      intro i
      by_cases h1 : L i = (some false : Label)
      · rw [if_neg (by rw [(hr i).2 h1]; simp), if_pos h1]
      · rw [if_neg h1]; split_ifs <;> simp
    have h2 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => h i)
    rw [Finset.sum_add_distrib] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    simp only [nLabel, count, Finset.card_filter]
    omega

/-- "If all the labels are right together with probability at least 1 − δ, then, with that probability, the number
certified bad is at most B, and B is at most N minus the number certified good." `L` is any law of the roles and their
labels. -/
theorem labels_bracket (L : Roles N × (Fin N → Label) → ℝ) (hL : ∀ y, 0 ≤ L y) (δ : ℝ)
    (right : 1 - δ ≤ ∑ y, if labelsRight y.1 y.2 = true then L y else 0) :
    1 - δ ≤ ∑ y, if nLabel (some true : Label) y.2 ≤ count y.1 ∧ count y.1 ≤ N - nLabel (some false : Label) y.2
      then L y else 0 := by
  refine right.trans (Finset.sum_le_sum fun y _ => ?_)
  by_cases h : labelsRight y.1 y.2 = true
  · rw [if_pos h, if_pos (labels_bracket_count y.1 y.2 h)]
  · rw [if_neg h]
    split_ifs
    · exact hL y
    · exact le_refl 0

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
  unfold Process.failWithin
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases (P.init_nonneg z).lt_or_eq with hpos | hzero
  · rw [keep_eq P pass stat M hM K T z (fun hist hl hr hp s' => kernel z hist hl hr hp s') T []
      (by simp) hpos (by intro r hr; simp at hr)] <;> rfl
  · rw [← hzero, zero_mul, zero_mul]

/-- The crossing probability of milestone 1 is the failure probability for the rule "fewer than `h` bad roles". -/
theorem crossing_eq_failWithin (P : Process N Ω) (h T : ℕ) :
    P.crossing h T = P.failWithin (fun y => decide (count y.1 < h)) T := by
  unfold Process.crossing Process.failWithin
  simp only [never_eq_keep]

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
  rw [crossing_eq_failWithin]
  refine first_step P _ (fun y => count y.1) N (fun y => count_le' y.1) (restrictBelow h K) T ?_
  intro z hist hl hr hp s'
  have hb : below h hist := fun r hr' => by simpa using hp r hr'
  unfold Process.passLaw restrictBelow
  by_cases hs : s' < h
  · rw [if_pos hs, ← kernel z hist hl hr hb s']
    unfold Process.countLaw
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hc : count r.2.1 = s'
    · simp [hc, hs]
    · simp [hc]
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hc : count r.2.1 = s'
    · simp [hc, hs]
    · simp [hc]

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
  have hk : ∀ k, (∑ y : State N Ω, if count y.1 = b' then P.law z hist (k, y) else 0) =
      ∑ j, w k j * binConv (N - count (now z hist).1) (p k j false) (count (now z hist).1) (p k j true) b' := by
    intro k
    have e : ∀ x : Roles N, (∑ o : Ω, if count x = b' then P.law z hist (k, x, o) else 0)
        = ∑ j, w k j * (if count x = b' then indep (fun i => p k j ((now z hist).1 i)) x else 0) := by
      intro x
      split_ifs with hx
      · exact form k x
      · simp
    calc (∑ y : State N Ω, if count y.1 = b' then P.law z hist (k, y) else 0)
        = ∑ x : Roles N, ∑ o : Ω, (if count x = b' then P.law z hist (k, x, o) else 0) := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ x : Roles N, ∑ j, w k j * (if count x = b' then indep (fun i => p k j ((now z hist).1 i)) x else 0) :=
          Finset.sum_congr rfl fun x _ => e x
      _ = ∑ j, w k j * ∑ x : Roles N,
            (if count x = b' then indep (fun i => p k j ((now z hist).1 i)) x else 0) := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [count_key (now z hist).1 (p k j)]
  refine ⟨hk, ?_⟩
  unfold Process.countLaw
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => hk k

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
  refine proposition5 P h T _ fun z hist hl hr hb b' => ?_
  rw [(count_law P z hist m (wt hist.length) (p hist.length) (form z hist hl hr hb) b').2]
  rfl

/-! Helpers: the process with an alarm (milestone 4, section 5). -/

/-- Helper: the law of the next round after an alarm (`a = true`) or not. -/
noncomputable def alarmLaw (a : Bool) (r : Round 1 Bool) : ℝ :=
  if r.1 = true then 0 else if a = true then (if r.2.1 0 = false ∧ r.2.2 = false then 1 else 0) else 1 / 4

theorem sum_round1 (g : Round 1 Bool → ℝ) : ∑ r, g r =
    g (true, (fun _ => true), true) + g (true, (fun _ => true), false) +
      (g (true, (fun _ => false), true) + g (true, (fun _ => false), false)) +
    (g (false, (fun _ => true), true) + g (false, (fun _ => true), false) +
      (g (false, (fun _ => false), true) + g (false, (fun _ => false), false))) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_one, sum_one]
  simp only [Fintype.sum_bool]

/-- Helper: the process of `records_break_count_state`. -/
noncomputable def alarmProcess : Process 1 Bool where
  init := fun z => if z.1 0 = false then 1 / 2 else 0
  init_nonneg := fun z => by split_ifs <;> norm_num
  init_total := by
    rw [Fintype.sum_prod_type, sum_one]
    simp [Fintype.sum_bool] <;> norm_num
  law := fun z hist r => alarmLaw (now z hist).2 r
  nonneg := fun z hist r => by
    show 0 ≤ alarmLaw (now z hist).2 r
    unfold alarmLaw; split_ifs <;> norm_num
  total := fun z hist => by
    show ∑ r, alarmLaw (now z hist).2 r = 1
    rw [sum_round1]
    cases (now z hist).2 <;> simp [alarmLaw] <;> norm_num

theorem y_eq_iff (y : Roles 1 × Bool) : y = (![false], false) ↔ (y.1 0 = false ∧ y.2 = false) := by
  obtain ⟨x, b⟩ := y
  constructor
  · intro h
    rw [h]; simp
  · rintro ⟨h1, h2⟩
    have h1' : x 0 = false := h1
    have h2' : b = false := h2
    have hx : x = ![false] := by
      funext i; fin_cases i; exact h1'
    rw [hx, h2']

theorem alarm_init1 : alarmProcess.init (![false], true) = 1 / 2 := by
  show (if (![false] : Roles 1) 0 = false then (1 / 2 : ℝ) else 0) = 1 / 2
  simp

theorem alarm_init2 : alarmProcess.init (![false], false) = 1 / 2 := by
  show (if (![false] : Roles 1) 0 = false then (1 / 2 : ℝ) else 0) = 1 / 2
  simp

theorem alarm_law1 : ∀ z hist y, alarmProcess.law z hist (true, y) = 0 := by
  intro z hist y
  show alarmLaw (now z hist).2 (true, y) = 0
  simp [alarmLaw]

theorem alarm_law2 : ∀ z hist y, (now z hist).2 = true →
    alarmProcess.law z hist (false, y) = if y = (![false], false) then 1 else 0 := by
  intro z hist y h
  show alarmLaw (now z hist).2 (false, y) = _
  rw [h]
  by_cases hy : y.1 0 = false ∧ y.2 = false
  · rw [if_pos ((y_eq_iff y).2 hy)]
    simp [alarmLaw, hy.1, hy.2]
  · rw [if_neg (fun h' => hy ((y_eq_iff y).1 h'))]
    simp only [alarmLaw, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte]
    exact if_neg hy

theorem alarm_law3 : ∀ z hist y, (now z hist).2 = false → alarmProcess.law z hist (false, y) = 1 / 4 := by
  intro z hist y h
  show alarmLaw (now z hist).2 (false, y) = _
  rw [h]
  simp [alarmLaw]

theorem alarm_countLaw1 : alarmProcess.countLaw (![false], true) [] 1 = 0 := by
  show (∑ r : Round 1 Bool, if count r.2.1 = 1 then alarmLaw true r else 0) = 0
  rw [sum_round1]
  simp [alarmLaw, count_t, count_f]

theorem alarm_countLaw2 : alarmProcess.countLaw (![false], false) [] 1 = 1 / 2 := by
  show (∑ r : Round 1 Bool, if count r.2.1 = 1 then alarmLaw false r else 0) = 1 / 2
  rw [sum_round1]
  simp [alarmLaw, count_t, count_f] <;> norm_num

theorem count_false1 : count (![false] : Roles 1) = 0 := by decide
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
  refine ⟨alarmProcess, alarm_init1, alarm_init2, alarm_law1, alarm_law2, alarm_law3, ?_⟩
  rintro ⟨K, hK⟩
  have h1 := hK (![false], true) [] (by simp)
    (by show (0 : ℝ) < alarmProcess.init (![false], true); rw [alarm_init1]; norm_num)
    (fun r hr => by simp at hr) 1
  have h2 := hK (![false], false) [] (by simp)
    (by show (0 : ℝ) < alarmProcess.init (![false], false); rw [alarm_init2]; norm_num)
    (fun r hr => by simp at hr) 1
  rw [alarm_countLaw1] at h1
  rw [alarm_countLaw2] at h2
  have c1 : count (now ((![false], true) : State 1 Bool) []).1 = 0 := count_false1
  have c2 : count (now ((![false], false) : State 1 Bool) []).1 = 0 := count_false1
  rw [c1] at h1
  rw [c2] at h2
  linarith

/-- Helper: the chance of a path of counts from an alarm state. -/
noncomputable def alarmPath : Bool → List ℕ → ℝ
  | _, [] => 1
  | a, c :: cs => ∑ r : Round 1 Bool, alarmLaw a r * (if count r.2.1 = c then alarmPath r.2.2 cs else 0)

theorem ap_nil (a : Bool) : alarmPath a [] = 1 := by simp [alarmPath]

theorem ap_cons (a : Bool) (c : ℕ) (cs : List ℕ) : alarmPath a (c :: cs) =
    ∑ r : Round 1 Bool, alarmLaw a r * (if count r.2.1 = c then alarmPath r.2.2 cs else 0) := by
  simp [alarmPath]

theorem alarm_countPath (z : State 1 Bool) (cs : List ℕ) :
    ∀ hist : Rounds 1 Bool, alarmProcess.countPath z cs hist = alarmPath (now z hist).2 cs := by
  induction cs with
  | nil => intro hist; rw [ap_nil]; rfl
  | cons c cs ih =>
    intro hist
    rw [ap_cons]
    show ∑ r, alarmLaw (now z hist).2 r * (if count r.2.1 = c then alarmProcess.countPath z cs (r :: hist) else 0) =
      ∑ r, alarmLaw (now z hist).2 r * (if count r.2.1 = c then alarmPath r.2.2 cs else 0)
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ih (r :: hist)] <;> rfl

theorem alarm_countsProb (cs : List ℕ) :
    alarmProcess.countsProb cs = 1 / 2 * alarmPath true cs + 1 / 2 * alarmPath false cs := by
  unfold Process.countsProb
  simp only [alarm_countPath]
  rw [Fintype.sum_prod_type, sum_one]
  simp [alarmProcess, Fintype.sum_bool, now] <;> ring

theorem ap_vals1 : alarmPath true [0] = 1 ∧ alarmPath false [0] = 1 / 2 ∧ alarmPath true [1] = 0 ∧
    alarmPath false [1] = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ap_cons, sum_round1] <;> simp [alarmLaw, count_t, count_f, ap_nil] <;> norm_num

theorem ap_vals2 : alarmPath true [0, 0] = 1 / 2 ∧ alarmPath false [0, 0] = 3 / 8 ∧ alarmPath true [0, 1] = 1 / 2 ∧
    alarmPath false [0, 1] = 1 / 8 ∧ alarmPath true [1, 0] = 0 ∧ alarmPath false [1, 0] = 3 / 8 := by
  obtain ⟨a1, a2, a3, a4⟩ := ap_vals1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ap_cons, sum_round1] <;>
    simp [alarmLaw, count_t, count_f, a1, a2, a3, a4] <;> norm_num

theorem ap_vals3 : alarmPath true [0, 0, 1] = 1 / 8 ∧ alarmPath false [0, 0, 1] = 5 / 32 ∧
    alarmPath true [1, 0, 1] = 0 ∧ alarmPath false [1, 0, 1] = 5 / 32 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ap_vals2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ap_cons, sum_round1] <;>
    simp [alarmLaw, count_t, count_f, b1, b2, b3, b4, b5, b6] <;> norm_num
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
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ap_vals2
  obtain ⟨c1, c2, c3, c4⟩ := ap_vals3
  refine ⟨alarmProcess, alarm_init1, alarm_init2, alarm_law1, alarm_law2, alarm_law3, ?_, ?_, ?_, ?_⟩
  · rw [alarm_countsProb, b1, b2]; norm_num
  · rw [alarm_countsProb, c1, c2]; norm_num
  · rw [alarm_countsProb, b5, b6]; norm_num
  · rw [alarm_countsProb, c3, c4]; norm_num

/-- Helper (milestone 2, `prod_one`). -/
theorem prod_one (p : Fin N → Bool × Bool → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ y : State N (Fin N → Bool), ∏ i, p i (y.1 i, y.2 i) = 1 := by
  have e1 : ∑ y : State N (Fin N → Bool), ∏ i, p i (y.1 i, y.2 i) = ∑ f : Fin N → Bool × Bool, ∏ i, p i (f i) :=
    Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Bool) (fun _ => Bool)).symm _ _ (fun y => rfl)
  rw [e1, ← Fintype.prod_sum (fun i a => p i a)]
  simp [hp]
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
  have hσnn : ∀ t k j a o, 0 ≤ σ t k j a o := fun t k j a o => (laws t k j a).1 o
  have hτnn : ∀ t k j o, 0 ≤ τ t k j o := fun t k j o => (lawsF t k j).1 o
  have hρnn : ∀ t k j S, 0 ≤ ρ t k j S := fun t k j S => (hρ t k j).1 S
  have hσ1 : ∀ t k j a, ∑ o, σ t k j a o = 1 := fun t k j a => (laws t k j a).2
  have hτ1 : ∀ t k j, ∑ o, τ t k j o = 1 := fun t k j => (lawsF t k j).2
  have hρ1 : ∀ t k j, ∑ S, ρ t k j S = 1 := fun t k j => (hρ t k j).2
  let lawF : State N (Fin N → Bool) → Rounds N (Fin N → Bool) → Round N (Fin N → Bool) → ℝ :=
    fun z hist r => ∑ j, wt hist.length r.1 j * ∑ S, ρ hist.length r.1 j S *
      ∏ i, if i ∈ S then τ hist.length r.1 j (r.2.1 i, r.2.2 i)
        else σ hist.length r.1 j ((now z hist).1 i) (r.2.1 i, r.2.2 i)
  have hnn : ∀ z hist r, 0 ≤ lawF z hist r := by
    intro z hist r
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hwt _ _ _) (Finset.sum_nonneg fun S _ =>
      mul_nonneg (hρnn _ _ _ _) (Finset.prod_nonneg fun i _ => ?_))
    split_ifs
    · exact hτnn _ _ _ _
    · exact hσnn _ _ _ _ _
  have htot : ∀ z hist, ∑ r, lawF z hist r = 1 := by
    intro z hist
    have inner : ∀ k j (S : Finset (Fin N)), ∑ y : State N (Fin N → Bool), ∏ i, (if i ∈ S then τ hist.length k j (y.1 i, y.2 i)
        else σ hist.length k j ((now z hist).1 i) (y.1 i, y.2 i)) = 1 := by
      intro k j S
      exact prod_one (fun i o => if i ∈ S then τ hist.length k j o else σ hist.length k j ((now z hist).1 i) o)
        (fun i => by by_cases hi : i ∈ S <;> simp [hi, hσ1, hτ1])
    rw [Fintype.sum_prod_type]
    calc ∑ k, ∑ y, lawF z hist (k, y) = ∑ k, ∑ j, wt hist.length k j * ∑ S, ρ hist.length k j S * 1 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          show ∑ y : State N (Fin N → Bool), ∑ j, wt hist.length k j * ∑ S, ρ hist.length k j S *
            ∏ i, (if i ∈ S then τ hist.length k j (y.1 i, y.2 i)
              else σ hist.length k j ((now z hist).1 i) (y.1 i, y.2 i)) = _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.mul_sum, inner k j S]
      _ = 1 := by simp only [mul_one, hρ1, hwt1]
  refine ⟨{ init := fun z => if z = (x₀, fun _ => false) then 1 else 0
            init_nonneg := fun z => by split_ifs <;> norm_num
            init_total := by simp
            law := lawF
            nonneg := hnn
            total := htot }, by simp, fun z hist k x φ => rfl⟩

/-- The law of one role's outcome (ends bad, holds the fallback) in a round of kind `k`, from the events of `eventLaw`:
`k = true` is a blind round. A role holds the fallback when the gate turned its candidate down. -/
noncomputable def roleOut (k x : Bool) (v : Rates ℝ) (o : Bool × Bool) : ℝ :=
  ∑ e, if endsBad e = o.1 ∧ e.2.2.1 = o.2 then eventLaw x (Function.update v 5 (if k = true then 1 else 0)) e
    else 0

/-! Helpers for `roleOut_law`. -/

theorem coin_nonneg' (p : ℝ) (b : Bool) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ coin p b := by
  cases b
  · show 0 ≤ 1 - p; linarith
  · show 0 ≤ p; exact h0

theorem eventLaw_nonneg (x : Bool) (v : Rates ℝ) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (e : Events) :
    0 ≤ eventLaw x v e := by
  have hc : 0 ≤ candBad x v ∧ candBad x v ≤ 1 := by
    unfold candBad; split_ifs
    · constructor <;> linarith [hv 1]
    · exact hv 0
  have hd : 0 ≤ (if e.2.1 = true then (if e.1 = true then 0 else v 2) else v 3) ∧
      (if e.2.1 = true then (if e.1 = true then 0 else v 2) else v 3) ≤ 1 := by
    split_ifs
    · exact ⟨le_refl 0, zero_le_one⟩
    · exact hv 2
    · exact hv 3
  exact mul_nonneg (mul_nonneg (mul_nonneg (coin_nonneg' _ _ (hv 5).1 (hv 5).2) (coin_nonneg' _ _ hc.1 hc.2))
    (coin_nonneg' _ _ hd.1 hd.2)) (coin_nonneg' _ _ (hv 4).1 (hv 4).2)

theorem eventLaw_total (x : Bool) (v : Rates ℝ) : ∑ e, eventLaw x v e = 1 := by
  cases x <;> simp [Fintype.sum_prod_type, eventLaw, coin, candBad] <;> ring

theorem upd_ne (v : Rates ℝ) (s : ℝ) (n : Fin 6) (h : n ≠ 5) : Function.update v 5 s n = v n := by
  rw [Function.update_apply, if_neg h]

theorem upd_eq (v : Rates ℝ) (s : ℝ) : Function.update v 5 s 5 = s := by
  rw [Function.update_apply, if_pos rfl]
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
  have hv' : ∀ n, 0 ≤ Function.update v 5 (if k = true then 1 else 0) n ∧
      Function.update v 5 (if k = true then 1 else 0) n ≤ 1 := by
    intro n
    rw [Function.update_apply]
    split_ifs <;> first | exact hv n | norm_num
  have u0 : ∀ s : ℝ, Function.update v 5 s 0 = v 0 := fun s => upd_ne v s 0 (by decide)
  have u1 : ∀ s : ℝ, Function.update v 5 s 1 = v 1 := fun s => upd_ne v s 1 (by decide)
  have u2 : ∀ s : ℝ, Function.update v 5 s 2 = v 2 := fun s => upd_ne v s 2 (by decide)
  have u3 : ∀ s : ℝ, Function.update v 5 s 3 = v 3 := fun s => upd_ne v s 3 (by decide)
  have u4 : ∀ s : ℝ, Function.update v 5 s 4 = v 4 := fun s => upd_ne v s 4 (by decide)
  have u5 : ∀ s : ℝ, Function.update v 5 s 5 = s := fun s => upd_eq v s
  have p0 : pBad (roleOut false x v) = lifecycle x v (v 2) := by
    cases x <;> simp [pBad, roleOut, Fintype.sum_prod_type, eventLaw, endsBad, coin, candBad, lifecycle,
      u0, u1, u2, u3, u4, u5] <;> ring
  have p1 : pBad (roleOut true x v) = lifecycle x v 0 := by
    cases x <;> simp [pBad, roleOut, Fintype.sum_prod_type, eventLaw, endsBad, coin, candBad, lifecycle,
      u0, u1, u2, u3, u4, u5] <;> ring
  refine ⟨⟨fun o => ?_, ?_⟩, p0, p1, by rw [p0, p1, badNext], ?_, ?_⟩
  · unfold roleOut
    refine Finset.sum_nonneg fun e _ => ?_
    by_cases hc : endsBad e = o.1 ∧ e.2.2.1 = o.2
    · rw [if_pos hc]; exact eventLaw_nonneg x _ hv' e
    · exact le_of_eq (if_neg hc).symm
  · unfold roleOut
    rw [Finset.sum_comm]
    have he : ∀ e : Events, (∑ o : Bool × Bool, if endsBad e = o.1 ∧ e.2.2.1 = o.2 then
        eventLaw x (Function.update v 5 (if k = true then 1 else 0)) e else 0) =
        eventLaw x (Function.update v 5 (if k = true then 1 else 0)) e := by
      intro e
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      by_cases h1 : endsBad e = true <;> by_cases h2 : e.2.2.1 = true <;> simp [h1, h2]
    simp only [he]
    exact eventLaw_total x _
  · cases x <;> simp [roleOut, Fintype.sum_prod_type, eventLaw, endsBad, coin, candBad,
      u0, u1, u2, u3, u4, u5] <;> ring
  · cases x <;> simp [roleOut, Fintype.sum_prod_type, eventLaw, endsBad, coin, candBad,
      u0, u1, u2, u3, u4, u5] <;> ring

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
  have pl : ∀ z hist, hist.length < T → P.reach z hist → allPass (workPass h w W fell) hist → ∀ c',
      P.passLaw (workPass h w W fell) (fun y => count y.1) z hist c' =
        workKernel N h w W wt σ hist.length (count (now z hist).1) c' := by
    intro z hist hl hr hp c'
    rw [passLaw_fell P fell h w W count z hist
      (fun k x φ => ∑ j, wt hist.length k j * ∏ i, σ hist.length k j ((now z hist).1 i) (x i, φ i))
      (fun k x φ => form z hist hl hr hp k x φ) c']
    unfold workKernel
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_ite_pull]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wk_one (σ hist.length k j) (laws hist.length k j) h w W (now z hist).1 c']
  exact ⟨pl, first_step P _ (fun y => count y.1) N (fun y => count_le' y.1) _ T pl⟩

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
  have canon : ∀ t (x₀ x₀' : Roles N), count x₀ = count x₀' → ∀ c',
      kernelOf h w W count (randL wt σ τ size t) x₀ c' = kernelOf h w W count (randL wt σ τ size t) x₀' c' := by
    intro t x₀ x₀' hc c'
    have hfib : ∀ b : Bool, (Finset.univ.filter (fun a => x₀ a = b)).card =
        (Finset.univ.filter (fun a => x₀' a = b)).card := by
      intro b; cases b
      · rw [filter_false_card, filter_false_card, hc]
      · exact hc
    obtain ⟨e, he⟩ := perm_of_fibers x₀ x₀' hfib
    have hx : x₀' = x₀ ∘ e := funext fun a => (he a).symm
    rw [hx]
    exact (kernelOf_perm h w W count (randL wt σ τ size t) e (fun x => count_perm e x)
      (fun y k x φ => by simp only [randL, randPi_perm]) x₀ c').symm
  have hK : ∀ z hist, hist.length < T → P.reach z hist → allPass (workPass h w W fell) hist → ∀ c',
      P.passLaw (workPass h w W fell) (fun y => count y.1) z hist c' =
        kerChoose (N := N) h w W count (randL wt σ τ size) hist.length (count (now z hist).1) c' := by
    intro z hist hl hr hp c'
    rw [kerChoose_spec (N := N) h w W count (randL wt σ τ size) canon]
    exact passLaw_fell P fell h w W count z hist (randL wt σ τ size hist.length (now z hist).1)
      (fun k x φ => form z hist hl hr hp k x φ) c'
  exact ⟨kerChoose (N := N) h w W count (randL wt σ τ size), hK,
    first_step P _ (fun y => count y.1) N (fun y => count_le' y.1) _ T hK⟩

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
  have canon : ∀ t (x₀ x₀' : Roles N), countOff F x₀ = countOff F x₀' → ∀ c',
      kernelOf h w W (countOff F) (fixL wt σ τ F t) x₀ c' = kernelOf h w W (countOff F) (fixL wt σ τ F t) x₀' c' := by
    intro t x₀ x₀' hc c'
    obtain ⟨e, he⟩ := perm_of_fibers (offF F x₀) (offF F x₀') (offF_fiber F x₀ x₀' hc)
    have hF : ∀ a, e a ∈ F ↔ a ∈ F := fun a => offF_mem F x₀ x₀' e he a
    rw [← kernelOf_perm h w W (countOff F) (fixL wt σ τ F t) e (fun x => countOff_perm F e hF x)
      (fun y k x φ => fixL_perm wt σ τ F t e hF y k x φ) x₀ c']
    exact kernelOf_congr h w W (countOff F) (fixL wt σ τ F t) _ _
      (fun k x φ => fixL_congr wt σ τ F t _ _ (fun i hi => offF_val F x₀ x₀' e he i hi) k x φ) c'
  have hK : ∀ z hist, hist.length < T → P.reach z hist → allPass (workPass h w W fell) hist → ∀ c',
      P.passLaw (workPass h w W fell) (fun y => countOff F y.1) z hist c' =
        kerChoose h w W (countOff F) (fixL wt σ τ F) hist.length (countOff F (now z hist).1) c' := by
    intro z hist hl hr hp c'
    rw [kerChoose_spec h w W (countOff F) (fixL wt σ τ F) canon]
    exact passLaw_fell P fell h w W (countOff F) z hist (fixL wt σ τ F hist.length (now z hist).1)
      (fun k x φ => form z hist hl hr hp k x φ) c'
  have hM : ∀ y : State N Ω, countOff F y.1 ≤ N := fun y => by
    unfold countOff; exact (Finset.card_le_univ _).trans (by simp)
  exact ⟨kerChoose h w W (countOff F) (fixL wt σ τ F), hK,
    first_step P _ (fun y => countOff F y.1) N hM _ T hK⟩

/-- Helper: the law of the next round in `fixed_set_count_not_enough`, with `a` the kind of role 1 now. -/
noncomputable def fsLaw (a : Bool) (r : Round 2 Unit) : ℝ :=
  if r.1 = true then 0 else coin (1 / 2 : ℝ) (r.2.1 0) * (if r.2.1 1 = a then 1 else 0)

/-- Helper: the process of `fixed_set_count_not_enough`. -/
noncomputable def fsProcess : Process 2 Unit where
  init := fun z => if z.1 0 = z.1 1 then 0 else 1 / 2
  init_nonneg := fun z => by split_ifs <;> norm_num
  init_total := by
    rw [Fintype.sum_prod_type]
    simp [sum_two] <;> norm_num
  law := fun z hist r => fsLaw ((now z hist).1 1) r
  nonneg := fun z hist r => by
    show 0 ≤ fsLaw ((now z hist).1 1) r
    unfold fsLaw coin; split_ifs <;> norm_num
  total := fun z hist => by
    show ∑ r, fsLaw ((now z hist).1 1) r = 1
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    cases (now z hist).1 1 <;> simp [sum_two, fsLaw, coin] <;> norm_num

theorem fs_init1 : fsProcess.init (![true, false], ()) = 1 / 2 := by
  show (if (![true, false] : Roles 2) 0 = (![true, false] : Roles 2) 1 then (0 : ℝ) else 1 / 2) = 1 / 2
  simp

theorem fs_init2 : fsProcess.init (![false, true], ()) = 1 / 2 := by
  show (if (![false, true] : Roles 2) 0 = (![false, true] : Roles 2) 1 then (0 : ℝ) else 1 / 2) = 1 / 2
  simp

theorem fs_cl1 : fsProcess.countLaw (![true, false], ()) [] 2 = 0 := by
  show (∑ r : Round 2 Unit, if count r.2.1 = 2 then fsLaw false r else 0) = 0
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [sum_two, fsLaw, coin, count_tt, count_tf, count_ft, count_ff]

theorem fs_cl2 : fsProcess.countLaw (![false, true], ()) [] 2 = 1 / 2 := by
  show (∑ r : Round 2 Unit, if count r.2.1 = 2 then fsLaw true r else 0) = 1 / 2
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [sum_two, fsLaw, coin, count_tt, count_tf, count_ft, count_ff] <;> norm_num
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
  refine ⟨fsProcess, fs_init1, fs_init2, fun z hist x => ?_, fun z hist x => ?_, count_tf.trans count_ft.symm,
    by decide, fs_cl1, fs_cl2, ?_⟩
  · show fsLaw ((now z hist).1 1) (true, x, ()) = 0
    simp [fsLaw]
  · show fsLaw ((now z hist).1 1) (false, x, ()) = _
    simp [fsLaw]
  · rintro ⟨K, hK⟩
    have h1 := hK (![true, false], ()) [] (by simp)
      (by show (0 : ℝ) < fsProcess.init (![true, false], ()); rw [fs_init1]; norm_num) 2
    have h2 := hK (![false, true], ()) [] (by simp)
      (by show (0 : ℝ) < fsProcess.init (![false, true], ()); rw [fs_init2]; norm_num) 2
    rw [fs_cl1] at h1
    rw [fs_cl2] at h2
    have e1 : count (now ((![true, false], ()) : State 2 Unit) []).1 = 1 := count_tf
    have e2 : count (now ((![false, true], ()) : State 2 Unit) []).1 = 1 := count_ft
    rw [e1] at h1
    rw [e2] at h2
    linarith

/-! ### Section 6: the link from μ, f and η to q -/

/- Proved in Proofs_M4b_v2.lean, not here: `blind_chance`. Its docstring:
 **The link from μ, f and η to q** (section 6): "In the example a blind round detects nothing, and a good parent's
role ends bad with probability q = fη + (1 − fη)μ." Under the events of `eventLaw` in a round that is blind for certain,
a role ends bad with chance `fη + (1 − fη) m_x`, which is (1) at detection 0, and good with the rest. 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `blind_chance_least`. Its docstring:
 "Since p₁ is larger than p₀ in a blind round, this q is the smaller of the two": a good parent's role has the smaller
chance in a blind round when `μ ≤ 1 − ν` and `fη ≤ 1`. 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `proposition6_from_rates`. Its docstring:
 **Proposition 6 with q computed from the rates.** Hypothesis (i) of Proposition 6, and (ii) derived from events: on
every reachable history in which no round so far has ended with `h` or more bad roles, the law of the roles within a
blind round (summed over the record) is a mixture, over whatever the controller settles before the roles are filled, of
laws under which the roles are independent and each role either takes a new candidate, under the events of `eventLaw` in
a blind round with rates that may differ by role, component and history, or the fallback. A role that takes a new
candidate has a candidate bad with chance at least `μ₀` (`μ₀ ≤ 1 − ν` for a bad parent), and `f ≥ f₀`, `η ≥ η₀`. A role
on the fallback has η at least `q`. Then (7) holds for every `q ≤ f₀η₀ + (1 − f₀η₀)μ₀`. With no role on the fallback,
`q = f₀η₀ + (1 − f₀η₀)μ₀`; with the fallback allowed, `q` = the smaller of that and the least η of a role on the fallback
(η₀ bounds only the fallback after a rejection): "then (7) holds with q = η" (Review M4: wording). Nothing is assumed
of rounds that are not blind, so the floor depends on detection there, on the choice of assessor and on adaptive rules
only through `s` and `q`. 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `blind_rounds_realized`. Its docstring:
 **The link can be met:** for any rates in [0, 1] and any starting roles held with certainty, there is a process in
which every round is blind with chance `s = v 5`, every role takes a new candidate, the roles within a round of either
kind are independent, with the laws of `blindRole false` in a blind round and (1) at `d = v 2` in a normal one, and every
role ends each round bad with chance `badNext`, the chance of the certificate of milestone 2. With the example's rates
this is the worked example with the matched assessor. (Review M4: the normal rounds are now stated, so that the process
is the worked example and not only agrees with it in blind rounds.) 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `example_q`. Its docstring:
 **The example's q** (section 6): "a good parent's role ends bad with probability q = fη + (1 − fη)μ = 0.02020".
Exactly, q = 0.020196, and a bad parent's role has 0.80004, so q is the smaller. (Review M4: split from the floors, so
that a slow proof of the floors cannot take q with it.) 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `example_floor`. Its docstring:
 **The example's floors** (section 6): "With h = 5, π₅ = 5.26%, and with s = 0.05 and T = 40 the floor is 9.99%", and
with q = η, "a floor of 0.68%". Bounds of rounding to the nearest. Exact values: π₅ = 0.0525799..., the floor
0.0999440..., the floor at q = η 0.0068417.... Evaluated exactly, the two floors are fractions with about 21,600 and
8,000 digits; a proof should bound π_h by short fractions and use that (7) rises with π_h. (Review M4.) 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `proposition6_m_roles`. Its docstring:
 **Proposition 6 with m roles** (section 6): "If in every blind round at least m roles meet (ii), Bin(m, q) replaces
Bin(N, q)." Within a blind round the law of the roles is a mixture of parts `L j`; in each part, the roles of a set
`S j` of at least `m` roles are independent of one another, each bad with chance at least `q`, while the other roles
may be anything and may depend on them. 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `outbreak_certain`. Its docstring:
 **In the long run an outbreak is certain** (section 6, "Two limits"): "If sπ_h stays above some positive number,
the bound (7) tends to one as T grows, so a small steady risk in each round does not stay small: in the long run an
outbreak is certain." Here the hypotheses of Proposition 6 hold on every reachable history, with no last round, and
`s π_h > 0`. Then the bound and the crossing probability both tend to 1. `s` and `q` are lower bounds; the actual chance
of a blind round and the roles' chances may vary with the round and the history above them. This loses nothing (Review
M4): if bounds `s_t` and `q_t` by round have `s_t π_h(q_t) ≥ c > 0` with `s_t ≤ 1`, then `s_t ≥ c` and `π_h(q_t) ≥ c`,
so the fixed bounds `s = c` and the `q` with `π_h(q) = c` hold on every history, and `s π_h(q) = c² > 0`. 
-/

/-! ### Corollary 6.1 -/

/- Proved in Proofs_M4b_v2.lean, not here: `corollary6_1a`. Its docstring:
 **Corollary 6.1(a)** (what cannot lower the floor). "The bound depends on s, q, h, N and T alone. Better detection
outside blind rounds leaves it unchanged. So do a choice of assessor and an adaptive rule that change neither s nor q."
Under the events, a role's law in a blind round does not involve the detection rate `d` or the chance `s` of a blind
round (they are `v 2` and `v 5`). So changing them changes neither hypothesis (ii) of `proposition6_from_rates` nor its
`q`; that theorem asks nothing of other rounds, and its bound is `floor7 N h T s q`. What carries the first half is the
definition of `eventLaw`: a blind round turns down no bad candidate, which is the paper's assumption. The second half
holds by the definition of `blindEnd`, which sets `s` to 1. The statement is about the bound, not the risk. (Review M4.) 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `binTail_mono`. Its docstring:
 The upper tail of a binomial law grows with the chance `q`, strictly when `1 ≤ h ≤ N`. 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `corollary6_1b_floor`. Its docstring:
 **Corollary 6.1(b), the floor.** "Less blindness lowers s." A smaller `s` or a smaller `q` gives a floor (7) no
higher, and a strictly lower one when `T ≥ 1`, `1 ≤ h ≤ N`, and the other of the two is positive. 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `corollary6_1b_rates`. Its docstring:
 **Corollary 6.1(b), the rates.** "Care that lowers the rate of defects that a blind gate would pass lowers q, as do
a smaller η and a smaller f." For rates in [0, 1], `q = fη + (1 − fη)m` does not rise when `m`, `f` or `η` falls, and
falls strictly with `m` when `fη < 1`, with `f` when `η > 0` and `m < 1`, and with `η` when `f > 0` and `m < 1`. 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `binTail_fewer_roles`. Its docstring:
 The upper tail of a binomial law with fewer trials is no larger, and strictly smaller when `1 ≤ h ≤ m` and
`0 < q < 1`. A lemma for `corollary6_1b_fallback`; it has no fallback in it. (Review M4: renamed from
`corollary6_1b_fallback`, strict part added.) 
-/

/- Proved in Proofs_M4b_v2.lean, not here: `corollary6_1b_fallback`. Its docstring:
 **Corollary 6.1(b), the fallback** (Review M4): "A fallback with η below q, used for more roles, lowers the floor as
well", where the floor is the bound that Proposition 6 certifies. In every blind round each role takes a new candidate,
under the events of `eventLaw` in a blind round with rates bounded as in `proposition6_from_rates`, or the fallback, bad
with chance at least `ηF`; in each component at most `k` roles take the fallback. Then (7) holds with `Bin(N − k, q)`
(the roles that take a new candidate, as in `proposition6_m_roles`) and with `Bin(N, min(q, ηF))` (every role, as in
`proposition6_from_rates`). The floor certified is the larger of the two. As `k` grows the first does not rise
(`binTail_fewer_roles`) and the second does not change, so the certified floor does not rise; it falls while the first is
the larger. In the example (q = 0.020196, ηF = 0.01, h = 5) it falls from 9.99% at k = 0 to the floor at q = η, 0.68%, at
k = 50, and stays there. That the risk falls is not stated. 
-/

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

/- Proved in Proofs_M4b_v2.lean, not here: `corollary6_1c`. Its docstring:
 **Corollary 6.1(c).** "Care that fails in the same rounds as the gate leaves q, and so the floor, unchanged. Care
that finds only what a working gate would find, but also finds it when the gate is blind, lowers q." Without care
(`c = 0`, `dRest = d`) the events give `badNext`, as in milestone 2. In a round that is blind for certain, care that fails
with the gate leaves the chance `blindEnd` of `blind_chance`, whatever `c` and `dRest`; care that works in blind rounds
gives `fη + (1 − fη) m (1 − c)`, whatever `dRest`, so also when care finds only what a working gate would find
(`dRest = 0`). That is strictly lower when `c > 0`, `m > 0` and `fη < 1`. 
-/

end AfS

#print axioms AfS.zeta_range
#print axioms AfS.lifecycle_split
#print axioms AfS.gate_change
#print axioms AfS.gate_can_do_harm
#print axioms AfS.sum_of_marginals
#print axioms AfS.proposition2
#print axioms AfS.proposition2_shared_fate
#print axioms AfS.proposition2_mean_path
#print axioms AfS.mean_ignores_dependence
#print axioms AfS.candidates_mean
#print axioms AfS.corollary3_1_one
#print axioms AfS.corollary3_1
#print axioms AfS.corollary3_1_average
#print axioms AfS.corollary3_1_cases
#print axioms AfS.corollary3_1_none
#print axioms AfS.corollary3_1_example
#print axioms AfS.labels_bracket_count
#print axioms AfS.labels_bracket
#print axioms AfS.first_step
#print axioms AfS.crossing_eq_failWithin
#print axioms AfS.proposition5
#print axioms AfS.count_law
#print axioms AfS.proposition5_products
#print axioms AfS.records_break_count_state
#print axioms AfS.records_break_count_markov
#print axioms AfS.outcomes_realized
#print axioms AfS.roleOut_law
#print axioms AfS.corollary5_1
#print axioms AfS.corollary5_1_random
#print axioms AfS.corollary5_1_fixed
#print axioms AfS.fixed_set_count_not_enough
