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
/- Proofs_M5b.lean, 2 December 2026: part B of the proofs of milestone 5, §9 of Paper II, the 22 theorems from
`proposition9` to `larger_stake_lowers_care`. The header above, the imports, every definition and structure, and
the statements of these 22 theorems are copied word for word from Statements_M5_final.lean (sha256
0af5278bd6d8dddb…). The theorems of §§7 and 8 are proved in Proofs_M5a.lean and are left out here. Helper lemmas
are added; their names begin with `m5b_`. No open proof, no `native_decide`, no new axiom. -/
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

/-! #### Helper lemmas for §9 (added in Proofs_M5b.lean; not part of the reviewed statements) -/

/-- Farkas–Bartl over the reals: a linear functional that is nonnegative wherever finitely many linear functionals
are nonnegative is a nonnegative combination of them. Induction on the finite set of functionals. -/
theorem m5b_farkas_bartl {W ι : Type*} [AddCommGroup W] [Module ℝ W] (s : Finset ι) :
    ∀ (ℓ : ι → W →ₗ[ℝ] ℝ) (b : W →ₗ[ℝ] ℝ), (∀ x, (∀ i ∈ s, 0 ≤ ℓ i x) → 0 ≤ b x) →
      ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ x, b x = ∑ i ∈ s, y i * ℓ i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ℓ b hb
    refine ⟨fun _ => 0, fun _ => le_refl _, fun x => ?_⟩
    have h1 := hb x (by simp)
    have h2 := hb (-x) (by simp)
    rw [map_neg] at h2
    simp only [Finset.sum_empty]
    linarith
  | insert j s hj ih =>
    intro ℓ b hb
    by_cases hcase : ∀ x, (∀ i ∈ s, 0 ≤ ℓ i x) → 0 ≤ b x
    · obtain ⟨y, hy0, hy⟩ := ih ℓ b hcase
      refine ⟨fun i => if i = j then 0 else y i, fun i => ?_, fun x => ?_⟩
      · by_cases hij : i = j
        · simp [hij]
        · simp [hij, hy0 i]
      · rw [Finset.sum_insert hj, hy x]
        dsimp only
        rw [ite_eq_left rfl, zero_mul, zero_add]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [ite_eq_right hij]
    · push Not at hcase
      obtain ⟨x0, hx0, hbx0⟩ := hcase
      have hax0 : ℓ j x0 < 0 := by
        by_contra hcon
        push Not at hcon
        have := hb x0 (by
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hcon
          · exact hx0 i hi)
        linarith
      have hane : ℓ j x0 ≠ 0 := ne_of_lt hax0
      have hx' : ∀ (f : W →ₗ[ℝ] ℝ) (x : W),
          f (x - (ℓ j x / ℓ j x0) • x0) = f x - f x0 / ℓ j x0 * ℓ j x := by
        intro f x
        rw [map_sub, map_smul, smul_eq_mul]
        ring
      have key : ∀ x, (∀ i ∈ s, 0 ≤ (ℓ i - (ℓ i x0 / ℓ j x0) • ℓ j) x) →
          0 ≤ (b - (b x0 / ℓ j x0) • ℓ j) x := by
        intro x hx
        have h := hb (x - (ℓ j x / ℓ j x0) • x0) (by
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [hx', div_self hane, one_mul, sub_self]
          · have := hx i hi
            rw [hx']
            simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using this)
        rw [hx'] at h
        simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using h
      obtain ⟨y, hy0, hy⟩ :=
        ih (fun i => ℓ i - (ℓ i x0 / ℓ j x0) • ℓ j) (b - (b x0 / ℓ j x0) • ℓ j) key
      refine ⟨fun i => if i = j then (b x0 - ∑ k ∈ s, y k * ℓ k x0) / ℓ j x0 else y i,
        fun i => ?_, fun x => ?_⟩
      · by_cases hij : i = j
        · simp only [hij]
          apply div_nonneg_of_nonpos
          · have : 0 ≤ ∑ k ∈ s, y k * ℓ k x0 :=
              Finset.sum_nonneg (fun k hk => mul_nonneg (hy0 k) (hx0 k hk))
            linarith
          · exact le_of_lt hax0
        · simp only [hij, ite_false]
          exact hy0 i
      · have e1 := hy x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at e1
        rw [Finset.sum_insert hj]
        dsimp only
        rw [ite_eq_left rfl]
        have e3 : ∑ i ∈ s, (if i = j then (b x0 - ∑ k ∈ s, y k * ℓ k x0) / ℓ j x0 else y i) * ℓ i x
            = ∑ i ∈ s, y i * ℓ i x := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          rw [ite_eq_right hij]
        rw [e3]
        have e2 : ∑ i ∈ s, y i * (ℓ i x - ℓ i x0 / ℓ j x0 * ℓ j x)
            = ∑ i ∈ s, y i * ℓ i x - (∑ i ∈ s, y i * ℓ i x0) / ℓ j x0 * ℓ j x := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
        rw [e2] at e1
        rw [sub_div, sub_mul]
        linarith

/-- Farkas' lemma for a system of linear inequalities `d i ≤ ∑ z, c i z * w z`: if it has no solution, a nonnegative
combination of the rows is zero and has a positive right side. -/
theorem m5b_farkas_ineq {ι Y : Type*} [Fintype ι] [Fintype Y] (c : ι → Y → ℝ) (d : ι → ℝ)
    (h : ¬ ∃ w : Y → ℝ, ∀ i, d i ≤ ∑ z, c i z * w z) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ z, ∑ i, y i * c i z = 0) ∧ 0 < ∑ i, y i * d i := by
  classical
  let F : ι → ((Y → ℝ) × ℝ) →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun x => ∑ z, c i z * x.1 z - x.2 * d i
      map_add' := fun x x' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun z _ => by ring)
        · ring }
  let G : Option ι → ((Y → ℝ) × ℝ) →ₗ[ℝ] ℝ := fun o => Option.elim o (LinearMap.snd ℝ (Y → ℝ) ℝ) F
  have hGn : ∀ x, G none x = x.2 := fun x => rfl
  have hGs : ∀ i x, G (some i) x = ∑ z, c i z * x.1 z - x.2 * d i := fun i x => rfl
  obtain ⟨y, hy0, hy⟩ := m5b_farkas_bartl (Finset.univ : Finset (Option ι)) G
    (-(LinearMap.snd ℝ (Y → ℝ) ℝ)) (by
      intro x hx
      have ht : 0 ≤ x.2 := by
        have := hx none (Finset.mem_univ _)
        rwa [hGn] at this
      simp only [LinearMap.neg_apply, LinearMap.snd_apply, neg_nonneg]
      by_contra hpos
      push Not at hpos
      apply h
      refine ⟨fun z => x.1 z / x.2, fun i => ?_⟩
      have := hx (some i) (Finset.mem_univ _)
      rw [hGs] at this
      have e : ∑ z, c i z * (x.1 z / x.2) = (∑ z, c i z * x.1 z) / x.2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun z _ => by ring)
      rw [e, le_div_iff₀ hpos]
      linarith)
  refine ⟨fun i => y (some i), fun i => hy0 _, fun z0 => ?_, ?_⟩
  · have := hy (fun z => if z = z0 then 1 else 0, 0)
    rw [Fintype.sum_option] at this
    simp only [hGn, hGs, LinearMap.neg_apply, LinearMap.snd_apply, neg_zero, mul_zero, zero_mul,
      sub_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    linarith
  · have := hy (0, 1)
    rw [Fintype.sum_option] at this
    simp only [hGn, hGs, LinearMap.neg_apply, LinearMap.snd_apply, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, one_mul, zero_sub, mul_neg, mul_one, Finset.sum_neg_distrib] at this
    have := hy0 none
    linarith

theorem m5b_expect_sub (P Q w : Z → ℝ) : expect P w - expect Q w = ∑ z, (P z - Q z) * w z := by
  simp only [expect, ← Finset.sum_sub_distrib, sub_mul]

theorem m5b_expect_smul (P w : Z → ℝ) (t : ℝ) : expect P (t • w) = t * expect P w := by
  simp only [expect, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z _ => by ring)

theorem m5b_expect_sub_const (P w : Z → ℝ) (c : ℝ) :
    expect P (fun z => w z - c) = expect P w - c * ∑ z, P z := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun z _ => by ring)

theorem m5b_sum_mixture (α : A → ℝ) (P : A → Z → ℝ) :
    ∑ z, mixture α P z = ∑ a, α a * ∑ z, P a z := by
  simp only [mixture, Finset.mul_sum]
  exact Finset.sum_comm

theorem m5b_expect_mixture (α : A → ℝ) (P : A → Z → ℝ) (w : Z → ℝ) :
    expect (mixture α P) w = ∑ a, α a * expect (P a) w := by
  simp only [expect, mixture, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem m5b_weighted (α : A → ℝ) (hα : ∑ a, α a = 1) (Pg : Z → ℝ) (Pa : A → Z → ℝ) (w : Z → ℝ) :
    ∑ a, α a * (expect Pg w - expect (Pa a) w) = expect Pg w - expect (mixture α Pa) w := by
  rw [m5b_expect_mixture]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα, one_mul]

theorem m5b_adv_shift (P Q w : Z → ℝ) (m : ℝ) (hPQ : ∑ z, P z = ∑ z, Q z) :
    expect P w - expect Q w = ∑ z, (P z - Q z) * (w z - m) := by
  rw [m5b_expect_sub]
  have : ∑ z, (P z - Q z) * (w z - m)
      = ∑ z, (P z - Q z) * w z - (m * ∑ z, P z - m * ∑ z, Q z) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  rw [this, hPQ, sub_self, sub_zero]

theorem m5b_tv_mul (P Q : Z → ℝ) (B L : ℝ) :
    (B + L) * tv P Q = ∑ z, |P z - Q z| * ((B + L) / 2) := by
  rw [tv, ← Finset.sum_mul]
  ring

/-- The advantage of a rule with payments in [−L, B] is at most (B + L)·TV, when the two laws have the same total. -/
theorem m5b_adv_le (P Q w : Z → ℝ) (B L : ℝ) (hPQ : ∑ z, P z = ∑ z, Q z)
    (hw : ∀ z, -L ≤ w z ∧ w z ≤ B) : expect P w - expect Q w ≤ (B + L) * tv P Q := by
  rw [m5b_adv_shift P Q w ((B - L) / 2) hPQ, m5b_tv_mul]
  apply Finset.sum_le_sum
  intro z _
  have h1 : |w z - (B - L) / 2| ≤ (B + L) / 2 :=
    abs_le.2 ⟨by linarith [(hw z).1], by linarith [(hw z).2]⟩
  calc (P z - Q z) * (w z - (B - L) / 2) ≤ |(P z - Q z) * (w z - (B - L) / 2)| := le_abs_self _
    _ = |P z - Q z| * |w z - (B - L) / 2| := abs_mul _ _
    _ ≤ |P z - Q z| * ((B + L) / 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- The rule paying B where the first law is at least the second and −L elsewhere attains (B + L)·TV. -/
theorem m5b_adv_attain (P Q : Z → ℝ) (B L : ℝ) (hBL : -L ≤ B) (hPQ : ∑ z, P z = ∑ z, Q z) :
    ∃ w : Z → ℝ, (∀ z, -L ≤ w z ∧ w z ≤ B) ∧ expect P w - expect Q w = (B + L) * tv P Q := by
  classical
  refine ⟨fun z => if Q z ≤ P z then B else -L, fun z => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨hBL, le_refl _⟩
    · exact ⟨le_refl _, hBL⟩
  · rw [m5b_adv_shift P Q _ ((B - L) / 2) hPQ, m5b_tv_mul]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    split_ifs with h
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_neg (by linarith)]
      ring

theorem m5b_p9_forward (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B L : ℝ) (hg : ∑ z, Pg z = 1)
    (ha : ∀ a, ∑ z, Pa a z = 1) (w : Z → ℝ) (hw : ∀ z, -L ≤ w z ∧ w z ≤ B) (hc : CareBest Pg Pa Δ w)
    (α : A → ℝ) (hα : IsLaw α) : ∑ a, α a * Δ a ≤ (B + L) * tv Pg (mixture α Pa) := by
  have hmix : ∑ z, mixture α Pa z = 1 := by
    rw [m5b_sum_mixture]
    simp only [ha, mul_one, hα.2]
  calc ∑ a, α a * Δ a ≤ ∑ a, α a * (expect Pg w - expect (Pa a) w) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hc a) (hα.1 a))
    _ = expect Pg w - expect (mixture α Pa) w := m5b_weighted α hα.2 Pg Pa w
    _ ≤ (B + L) * tv Pg (mixture α Pa) := m5b_adv_le Pg _ w B L (hg.trans hmix.symm) hw

/-- The converse direction of Proposition 9 for payments in [−L, B], by Farkas' lemma. -/
theorem m5b_p9_backward (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B L : ℝ) (hBL : -L ≤ B)
    (hg : ∑ z, Pg z = 1) (ha : ∀ a, ∑ z, Pa a z = 1)
    (H : ∀ α : A → ℝ, IsLaw α → ∑ a, α a * Δ a ≤ (B + L) * tv Pg (mixture α Pa)) :
    ∃ w : Z → ℝ, (∀ z, -L ≤ w z ∧ w z ≤ B) ∧ CareBest Pg Pa Δ w := by
  classical
  by_contra hno
  obtain ⟨y, hy0, hcol, hobj⟩ := m5b_farkas_ineq
    (Sum.elim (fun a z => Pg z - Pa a z)
      (Sum.elim (fun z0 z => if z = z0 then (1 : ℝ) else 0) (fun z0 z => -(if z = z0 then (1 : ℝ) else 0))))
    (Sum.elim Δ (Sum.elim (fun _ => -L) (fun _ => -B))) (by
      rintro ⟨w, hw⟩
      apply hno
      refine ⟨w, fun z => ⟨?_, ?_⟩, fun a => ?_⟩
      · have := hw (Sum.inr (Sum.inl z))
        simpa using this
      · have := hw (Sum.inr (Sum.inr z))
        simp at this
        linarith
      · have := hw (Sum.inl a)
        simpa [m5b_expect_sub] using this)
  obtain ⟨e, he⟩ : ∃ e : Z → ℝ, ∀ z, e z = ∑ a, y (Sum.inl a) * (Pg z - Pa a z) := ⟨_, fun z => rfl⟩
  have hcol' : ∀ z, y (Sum.inr (Sum.inr z)) - y (Sum.inr (Sum.inl z)) = e z := by
    intro z
    have := hcol z
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, mul_ite, mul_one, mul_zero,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    rw [he]
    linarith
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hobj
  simp only [Sum.elim_inl, Sum.elim_inr] at hobj
  have hesum : ∑ z, e z = 0 := by
    simp only [he]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hg, ha, sub_self, mul_zero, Finset.sum_const_zero]
  have hBL' : 0 ≤ B + L := by linarith
  have hsum : ∑ z, y (Sum.inr (Sum.inl z)) * -L + ∑ z, y (Sum.inr (Sum.inr z)) * -B
      ≤ ∑ z, (-((B + L) / 2 * |e z|) - (B - L) / 2 * e z) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    have hm := hy0 (Sum.inr (Sum.inl z))
    have hn := hy0 (Sum.inr (Sum.inr z))
    have hc := hcol' z
    rcases le_or_gt 0 (e z) with hez | hez
    · rw [abs_of_nonneg hez, ← hc]
      nlinarith [mul_nonneg hBL' hm]
    · rw [abs_of_neg hez, ← hc]
      nlinarith [mul_nonneg hBL' hn]
  have hsum2 : ∑ z, (-((B + L) / 2 * |e z|) - (B - L) / 2 * e z) = -((B + L) / 2 * ∑ z, |e z|) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hesum]
    ring
  have habs : 0 ≤ ∑ z, |e z| := Finset.sum_nonneg (fun z _ => abs_nonneg _)
  have hmain : (B + L) / 2 * ∑ z, |e z| < ∑ a, y (Sum.inl a) * Δ a := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ a, y (Sum.inl a) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; exact Finset.sum_nonneg (fun a _ => hy0 _)
  rcases hY0.lt_or_eq with hYp | hYz
  · let α : A → ℝ := fun a => y (Sum.inl a) / Y
    have hα : IsLaw α := by
      refine ⟨fun a => div_nonneg (hy0 _) hYp.le, ?_⟩
      simp only [α]
      rw [← Finset.sum_div, ← hY, div_self (ne_of_gt hYp)]
    have h1 : ∑ a, α a * Δ a = (∑ a, y (Sum.inl a) * Δ a) / Y := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun a _ => by simp only [α]; ring)
    have hYtv : Y * tv Pg (mixture α Pa) = (∑ z, |e z|) / 2 := by
      unfold tv
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun z _ => ?_)
      have : Y * (Pg z - mixture α Pa z) = e z := by
        rw [he]
        simp only [mixture, α]
        rw [mul_sub, Finset.mul_sum, hY, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← hY]
        field_simp
      rw [← this, abs_mul, abs_of_pos hYp]
    have h2 := H α hα
    rw [h1, div_le_iff₀ hYp] at h2
    have h3 : (B + L) * tv Pg (mixture α Pa) * Y = (B + L) * ((∑ z, |e z|) / 2) := by
      rw [← hYtv]
      ring
    nlinarith
  · have hz : ∀ a, y (Sum.inl a) = 0 := by
      intro a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hy0 (Sum.inl a))).1 (by rw [← hY, hYz])
      exact this a (Finset.mem_univ _)
    simp only [hz, zero_mul, Finset.sum_const_zero] at hmain
    nlinarith [mul_nonneg hBL' habs]

/-- **Proposition 9 (a common rule of bounded range; known).** "For finitely many alternatives and records, a rule
w with range at most V that makes care at least as good as every alternative exists if and only if, for every
mixture α of the alternatives, V·TV(P_g, ∑_a α_a P_a) ≥ ∑_a α_a Δ_a." (9)
`0 ≤ V` is needed: with no alternative and `V < 0` the right side holds and no rule exists. The proof needs only
that the laws add to 1, not that they are nonnegative; the weights `α` must be a law. Δ may be negative. -/
theorem proposition9 (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hg : IsLaw Pg) (ha : ∀ a, IsLaw (Pa a)) :
    (∃ w, RangeAtMost V w ∧ CareBest Pg Pa Δ w) ↔
      ∀ α : A → ℝ, IsLaw α → ∑ a, α a * Δ a ≤ V * tv Pg (mixture α Pa) := by
  constructor
  · rintro ⟨w, ⟨c, hc⟩, hcare⟩ α hα
    have hcare' : CareBest Pg Pa Δ (fun z => w z - c) := by
      intro a
      rw [m5b_expect_sub_const, m5b_expect_sub_const, hg.2, (ha a).2]
      have := hcare a
      linarith
    have h := m5b_p9_forward Pg Pa Δ V 0 hg.2 (fun a => (ha a).2) (fun z => w z - c)
      (fun z => ⟨by linarith [(hc z).1], by linarith [(hc z).2]⟩) hcare' α hα
    simpa using h
  · intro H
    obtain ⟨w, hw, hcare⟩ := m5b_p9_backward Pg Pa Δ V 0 (by linarith) hg.2 (fun a => (ha a).2)
      (fun α hα => by rw [add_zero]; exact H α hα)
    exact ⟨w, ⟨0, fun z => ⟨by linarith [(hw z).1], by linarith [(hw z).2]⟩⟩, hcare⟩

/-- **The largest expected advantage for care.** Proof of Proposition 9: "Against a fixed mixture the best rule pays
V on the records more likely under care and 0 on the others, which gains V·TV." For payments in [−L, B], the
largest advantage of one law over another is (B + L)·TV, and a rule attains it. Nonnegativity of the laws is not
used. -/
theorem largest_advantage (P Q : Z → ℝ) (hP : IsLaw P) (hQ : IsLaw Q) (B L : ℝ) (hBL : -L ≤ B) :
    (∀ w : Z → ℝ, (∀ z, -L ≤ w z ∧ w z ≤ B) → expect P w - expect Q w ≤ (B + L) * tv P Q) ∧
    ∃ w : Z → ℝ, (∀ z, -L ≤ w z ∧ w z ≤ B) ∧ expect P w - expect Q w = (B + L) * tv P Q := by
  have hPQ : ∑ z, P z = ∑ z, Q z := hP.2.trans hQ.2.symm
  exact ⟨fun w hw => m5b_adv_le P Q w B L hPQ hw, m5b_adv_attain P Q B L hBL hPQ⟩

/-- **The pairwise condition is necessary.** With payments in [−L, B], a rule that makes care at least as good as
every alternative gives (B + L)·TV(P_g, P_a) ≥ Δ_a for each alternative by itself. (Item 2 below shows that it is
not sufficient for several together.) -/
theorem pairwise_necessary (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B L : ℝ)
    (hg : IsLaw Pg) (ha : ∀ a, IsLaw (Pa a)) (w : Z → ℝ) (hw : ∀ z, -L ≤ w z ∧ w z ≤ B)
    (hcare : CareBest Pg Pa Δ w) : ∀ a, Δ a ≤ (B + L) * tv Pg (Pa a) := by
  intro a
  exact (hcare a).trans (m5b_adv_le Pg (Pa a) w B L (hg.2.trans (ha a).2.symm) hw)

/-- **Proposition 9 for payments in [−L, B]** (an interval of length V = B + L): one rule must meet all the
incentive constraints together, and it exists exactly when (9) holds with V = B + L for every mixture. -/
theorem proposition9_interval (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B L : ℝ) (hBL : -L ≤ B)
    (hg : IsLaw Pg) (ha : ∀ a, IsLaw (Pa a)) :
    (∃ w : Z → ℝ, (∀ z, -L ≤ w z ∧ w z ≤ B) ∧ CareBest Pg Pa Δ w) ↔
      ∀ α : A → ℝ, IsLaw α → ∑ a, α a * Δ a ≤ (B + L) * tv Pg (mixture α Pa) := by
  constructor
  · rintro ⟨w, hw, hcare⟩ α hα
    exact m5b_p9_forward Pg Pa Δ B L hg.2 (fun a => (ha a).2) w hw hcare α hα
  · intro H
    exact m5b_p9_backward Pg Pa Δ B L hBL hg.2 (fun a => (ha a).2) H

/-- **§9, "What follows for a stake", item 1.** "If concealment is cheaper than care and leaves the records as care
does, no stake works. TV is then zero against that alternative, and (9) fails whatever V." -/
theorem same_records_no_stake (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (a : A)
    (same : Pa a = Pg) (cheaper : 0 < Δ a) :
    tv Pg (Pa a) = 0 ∧ ∀ V w, ¬ (RangeAtMost V w ∧ CareBest Pg Pa Δ w) := by
  refine ⟨?_, ?_⟩
  · simp [tv, same]
  · rintro V w ⟨_, hcare⟩
    have := hcare a
    rw [same, sub_self] at this
    linarith

/-- **§9, item 3.** "… at the end of a parent's work, where later allocation is worth nothing to it, V is zero."
With V = 0 a rule makes care at least as good as every alternative exactly when care costs no more than any of
them. -/
theorem no_range_no_force (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (hg : IsLaw Pg) (ha : ∀ a, IsLaw (Pa a)) :
    (∃ w, RangeAtMost 0 w ∧ CareBest Pg Pa Δ w) ↔ ∀ a, Δ a ≤ 0 := by
  constructor
  · rintro ⟨w, ⟨c, hc⟩, hcare⟩ a
    have hw : w = fun _ => c := funext (fun z => le_antisymm (by linarith [(hc z).2]) (hc z).1)
    have := hcare a
    rw [hw] at this
    simp only [expect] at this
    rw [← Finset.sum_mul, ← Finset.sum_mul, hg.2, (ha a).2, sub_self] at this
    exact this
  · intro h
    refine ⟨fun _ => 0, ⟨0, fun z => ⟨le_refl _, by simp⟩⟩, fun a => ?_⟩
    simp only [expect, mul_zero, Finset.sum_const_zero, sub_self]
    exact h a

/-- **§9, item 4.** "There the rule is chosen afresh for each V, so a wider range never hurts." -/
theorem wider_range_never_hurts (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (V V' : ℝ) (hVV' : V ≤ V')
    (h : ∃ w, RangeAtMost V w ∧ CareBest Pg Pa Δ w) : ∃ w, RangeAtMost V' w ∧ CareBest Pg Pa Δ w := by
  obtain ⟨w, ⟨c, hc⟩, hcare⟩ := h
  exact ⟨w, ⟨c, fun z => ⟨(hc z).1, by linarith [(hc z).2]⟩⟩, hcare⟩

/-- **Unbounded payments (§9, the known result cited).** "Hermalin and Katz … give it for unbounded payments: there
care must differ in distribution from every cheaper mixture." A rule with no bound exists exactly when no mixture
of alternatives that saves on average (∑ α_a Δ_a > 0) gives the records the law of care. No property of the laws
is used. -/
theorem unbounded_payments (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) :
    (∃ w, CareBest Pg Pa Δ w) ↔ ∀ α : A → ℝ, IsLaw α → 0 < ∑ a, α a * Δ a → Pg ≠ mixture α Pa := by
  classical
  constructor
  · rintro ⟨w, hw⟩ α hα hpos heq
    have h1 : ∑ a, α a * Δ a ≤ ∑ a, α a * (expect Pg w - expect (Pa a) w) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hw a) (hα.1 a))
    rw [m5b_weighted α hα.2 Pg Pa w, ← heq, sub_self] at h1
    linarith
  · intro H
    by_contra hno
    obtain ⟨y, hy0, hcol, hobj⟩ := m5b_farkas_ineq (fun a z => Pg z - Pa a z) Δ (by
      rintro ⟨w, hw⟩
      apply hno
      exact ⟨w, fun a => by rw [m5b_expect_sub]; exact hw a⟩)
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ a, y a := ⟨_, rfl⟩
    have hY0 : 0 ≤ Y := by rw [hY]; exact Finset.sum_nonneg (fun a _ => hy0 a)
    rcases hY0.lt_or_eq with hYp | hYz
    · let α : A → ℝ := fun a => y a / Y
      have hα : IsLaw α := by
        refine ⟨fun a => div_nonneg (hy0 _) hYp.le, ?_⟩
        simp only [α]
        rw [← Finset.sum_div, ← hY, div_self (ne_of_gt hYp)]
      have hpos : 0 < ∑ a, α a * Δ a := by
        have : ∑ a, α a * Δ a = (∑ a, y a * Δ a) / Y := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun a _ => by simp only [α]; ring)
        rw [this]
        exact div_pos hobj hYp
      apply H α hα hpos
      funext z
      have hz := hcol z
      simp only [mixture, α]
      have e1 : ∑ a, y a * (Pg z - Pa a z) = Y * Pg z - ∑ a, y a * Pa a z := by
        rw [hY, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      have e2 : ∑ a, y a / Y * Pa a z = (∑ a, y a * Pa a z) / Y := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      rw [e2, eq_div_iff (ne_of_gt hYp)]
      linarith
    · have hz : ∀ a, y a = 0 := by
        intro a
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hy0 a)).1 (by rw [← hY, hYz])
        exact this a (Finset.mem_univ _)
      simp only [hz, zero_mul, Finset.sum_const_zero] at hobj
      exact lt_irrefl _ hobj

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
  have hs : (0 : ℝ) < 1 - s := by linarith
  have hs' : (1 - s) ≠ 0 := ne_of_gt hs
  have hA : ∀ (P Q w : Z → ℝ), expect (withBlind s b P) w - expect (withBlind s b Q) w =
      (1 - s) * (expect P w - expect Q w) := by
    intro P Q w
    simp only [expect, withBlind, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  have hB : ∀ w, CareBest (withBlind s b Pg) (fun a => withBlind s b (Pa a)) Δ ((1 - s)⁻¹ • w) ↔
      CareBest Pg Pa Δ w := by
    intro w
    unfold CareBest
    refine forall_congr' (fun a => ?_)
    rw [hA, m5b_expect_smul, m5b_expect_smul, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hs', one_mul]
  have hC : ∀ B, FundSuffices rules Pg Pa Δ B ↔
      FundSuffices rules (withBlind s b Pg) (fun a => withBlind s b (Pa a)) Δ (B / (1 - s)) := by
    intro B
    constructor
    · rintro ⟨w, hw, hfund, hcare⟩
      refine ⟨(1 - s)⁻¹ • w, cone w hw _ (inv_pos.2 hs), fun z => ⟨?_, ?_⟩, (hB w).2 hcare⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 hs.le) (hfund z).1
      · simp only [Pi.smul_apply, smul_eq_mul]
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hfund z).2 (inv_nonneg.2 hs.le)
    · rintro ⟨w, hw, hfund, hcare⟩
      have hw' : (1 - s)⁻¹ • ((1 - s) • w) = w := by
        rw [smul_smul, inv_mul_cancel₀ hs', one_smul]
      refine ⟨(1 - s) • w, cone w hw _ hs, fun z => ⟨?_, ?_⟩, (hB _).1 (by rw [hw']; exact hcare)⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg hs.le (hfund z).1
      · simp only [Pi.smul_apply, smul_eq_mul]
        have := (hfund z).2
        rw [le_div_iff₀ hs] at this
        linarith
  have hD : leastFund rules (withBlind s b Pg) (fun a => withBlind s b (Pa a)) Δ =
      leastFund rules Pg Pa Δ / (1 - s) := by
    unfold leastFund
    open scoped Pointwise in
    have hset : {B | FundSuffices rules (withBlind s b Pg) (fun a => withBlind s b (Pa a)) Δ B} =
        (1 - s)⁻¹ • {B | FundSuffices rules Pg Pa Δ B} := by
      ext B'
      rw [Set.mem_smul_set]
      constructor
      · intro hB'
        refine ⟨(1 - s) * B', ?_, ?_⟩
        · show FundSuffices rules Pg Pa Δ ((1 - s) * B')
          rw [hC, mul_div_cancel_left₀ _ hs']
          exact hB'
        · rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
      · rintro ⟨B, hB, rfl⟩
        show FundSuffices _ _ _ _ ((1 - s)⁻¹ • B)
        rw [smul_eq_mul, ← div_eq_inv_mul]
        exact (hC B).1 hB
    open scoped Pointwise in
    rw [hset, Real.sInf_smul_of_nonneg (inv_nonneg.2 hs.le), smul_eq_mul, div_eq_inv_mul]
  have hE : ∀ w, expect (withBlind s b Pg) ((1 - s)⁻¹ • w) = expect Pg w + s / (1 - s) * expect b w := by
    intro w
    simp only [expect, withBlind, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    field_simp
  exact ⟨fun w a => hA _ _ w, hB, hC, hD, hE⟩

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

theorem m5b_count_le {n : ℕ} (x : Fin n → Bool) : count x ≤ n := by
  unfold count
  calc (Finset.univ.filter (fun i => x i = true)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := by simp

theorem m5b_poolLaw_expect (n : ℕ) (S : Finset (Fin n)) (g : Fin (n + 1) → ℝ) :
    expect (poolLaw n S) g =
      ∑ x : Fin n → Bool, poolPattern n S x * g ⟨count x, Nat.lt_succ_of_le (m5b_count_le x)⟩ := by
  classical
  unfold expect poolLaw
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single ⟨count x, Nat.lt_succ_of_le (m5b_count_le x)⟩]
  · simp
  · intro f _ hf
    rw [ite_eq_right, zero_mul]
    intro h
    exact hf (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem m5b_indep_sum {n : ℕ} (p : Fin n → ℝ) : ∑ x : Fin n → Bool, indep p x = 1 := by
  classical
  have h : ∏ i, ∑ b : Bool, (if b = true then p i else 1 - p i) =
      ∑ x : Fin n → Bool, ∏ i, (if x i = true then p i else 1 - p i) :=
    Fintype.prod_sum (fun i b => if b = true then p i else 1 - p i)
  unfold indep
  rw [← h]
  simp

theorem m5b_indep_marginal {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    ∑ x : Fin n → Bool, indep p x * (if x i = true then 1 else 0) = p i := by
  classical
  have h : ∏ j, ∑ b : Bool, ((if b = true then p j else 1 - p j) *
        (if j = i then (if b = true then 1 else 0) else 1)) =
      ∑ x : Fin n → Bool, ∏ j, ((if x j = true then p j else 1 - p j) *
        (if j = i then (if x j = true then 1 else 0) else 1)) :=
    Fintype.prod_sum (fun j b => (if b = true then p j else 1 - p j) *
        (if j = i then (if b = true then 1 else 0) else 1))
  have h2 : ∀ x : Fin n → Bool, indep p x * (if x i = true then 1 else 0) =
      ∏ j, ((if x j = true then p j else 1 - p j) * (if j = i then (if x j = true then 1 else 0) else 1)) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [indep]
  simp_rw [h2]
  rw [← h]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem m5b_indep_count {n : ℕ} (p : Fin n → ℝ) :
    ∑ x : Fin n → Bool, indep p x * (count x : ℝ) = ∑ i, p i := by
  classical
  have hc : ∀ x : Fin n → Bool, (count x : ℝ) = ∑ i, (if x i = true then (1 : ℝ) else 0) := by
    intro x
    unfold count
    rw [Finset.card_filter]
    push_cast
    rfl
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => m5b_indep_marginal p i)

theorem m5b_pattern_sum (n : ℕ) (S : Finset (Fin n)) : ∑ x, poolPattern n S x = 1 := by
  exact m5b_indep_sum _

theorem m5b_poolLaw_zero (n : ℕ) (S : Finset (Fin n)) :
    poolLaw n S 0 = (49 / 50) ^ S.card * (9 / 10) ^ (n - S.card) := by
  classical
  unfold poolLaw
  rw [Finset.sum_eq_single (fun _ => false)]
  · have h0 : count (fun _ : Fin n => false) = 0 := by simp [count]
    rw [ite_eq_left (by simpa using h0)]
    unfold poolPattern indep
    simp only [Bool.false_eq_true, ite_false]
    have : ∀ i : Fin n, (1 - (if i ∈ S then (1 : ℝ) / 50 else 1 / 10)) = if i ∈ S then 49 / 50 else 9 / 10 := by
      intro i; split_ifs <;> norm_num
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · simp
    · simp [Finset.filter_not, Finset.card_univ_sdiff]
  · intro x _ hx
    rw [ite_eq_right]
    intro hc
    apply hx
    funext i
    by_contra hi
    have : 0 < count x := by
      unfold count
      exact Finset.card_pos.2 ⟨i, by simpa using hi⟩
    simp at hc
    omega
  · intro h; exact absurd (Finset.mem_univ _) h

theorem m5b_poolLaw_sum (n : ℕ) (S : Finset (Fin n)) : ∑ f, poolLaw n S f = 1 := by
  have := m5b_poolLaw_expect n S (fun _ => 1)
  simp only [expect, mul_one] at this
  rw [this, m5b_pattern_sum]

theorem m5b_expect_sep (n : ℕ) (S : Finset (Fin n)) (r : ℝ) :
    expect (poolLaw n S) (fun f => r * ((n : ℝ) - (f : ℕ))) = r * (n - (n / 10 - 2 / 25 * S.card)) := by
  classical
  rw [m5b_poolLaw_expect]
  have hp : ∀ x, poolPattern n S x * (r * ((n : ℝ) - ((⟨count x, Nat.lt_succ_of_le (m5b_count_le x)⟩ :
      Fin (n + 1)) : ℕ))) = r * n * poolPattern n S x - r * (poolPattern n S x * (count x : ℝ)) := by
    intro x
    ring
  simp_rw [hp]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, m5b_pattern_sum]
  unfold poolPattern
  rw [m5b_indep_count]
  have hs : ∑ i : Fin n, (if i ∈ S then (1 : ℝ) / 50 else 1 / 10) =
      ∑ i : Fin n, (1 / 10 - 2 / 25 * (if i ∈ S then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> norm_num
  rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp
  ring

theorem m5b_expect_noneFails (n : ℕ) (S : Finset (Fin n)) (β : ℝ) :
    expect (poolLaw n S) (fun f => if (f : ℕ) = 0 then β else 0) = β * poolLaw n S 0 := by
  unfold expect
  rw [Fin.sum_univ_succ]
  simp
  ring

/-- **The model of Table 6 is a law, and its smallest case.** With one candidate the assessment fails with chance
1/50 under care and 1/10 without. -/
theorem poolLaw_checks :
    (∀ n S, IsLaw (poolLaw n S)) ∧
    poolLaw 1 Finset.univ = ![49 / 50, 1 / 50] ∧ poolLaw 1 ∅ = ![9 / 10, 1 / 10] := by
  have hlaw : ∀ n S, IsLaw (poolLaw n S) := by
    intro n S
    refine ⟨fun f => ?_, m5b_poolLaw_sum n S⟩
    unfold poolLaw
    refine Finset.sum_nonneg (fun x _ => ?_)
    split_ifs
    · unfold poolPattern indep
      refine Finset.prod_nonneg (fun i _ => ?_)
      dsimp only
      split_ifs <;> norm_num
    · exact le_refl _
  have two : ∀ (S : Finset (Fin 1)), poolLaw 1 S 1 = 1 - poolLaw 1 S 0 := by
    intro S
    have := m5b_poolLaw_sum 1 S
    rw [Fin.sum_univ_two] at this
    linarith
  refine ⟨hlaw, ?_, ?_⟩
  · funext f
    fin_cases f
    · simp [m5b_poolLaw_zero]
    · simp [two, m5b_poolLaw_zero]
      norm_num
  · funext f
    fin_cases f
    · simp [m5b_poolLaw_zero]
    · simp [two, m5b_poolLaw_zero]
      norm_num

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
  refine ⟨?_, ?_, ?_⟩
  · exact (blind_round_scales (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) (separateRules n)
      (by
        rintro w ⟨r, hr⟩ t _
        exact ⟨t * r, fun f => by simp only [Pi.smul_apply, smul_eq_mul, hr f]; ring⟩) s b hs1).2.2.2.1
  · exact (blind_round_scales (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) (noneFailsRules n)
      (by
        rintro w ⟨β, hβ⟩ t _
        exact ⟨t * β, fun f => by simp only [Pi.smul_apply, smul_eq_mul, hβ f]; split_ifs <;> ring⟩)
      s b hs1).2.2.2.1
  · exact (blind_round_scales (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) (countRules n)
      (fun _ _ _ _ => Set.mem_univ _) s b hs1).2.2.2.1

theorem m5b_sep_gap (n : ℕ) (S : Finset (Fin n)) (r : ℝ) :
    expect (poolLaw n Finset.univ) (fun f => r * ((n : ℝ) - (f : ℕ))) -
      expect (poolLaw n S) (fun f => r * ((n : ℝ) - (f : ℕ))) = r * (2 / 25) * poolSaving n S := by
  rw [m5b_expect_sep, m5b_expect_sep]
  simp only [Finset.card_univ, Fintype.card_fin, poolSaving]
  ring

theorem m5b_bern (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k : ℕ) : 1 - ρ ^ k ≤ k * (1 - ρ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ρ ^ k ≤ 1 := pow_le_one₀ h0 h1
    rw [pow_succ]
    push_cast
    nlinarith

theorem m5b_step (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (m : ℕ) : (m : ℝ) * ρ ^ m * (1 - ρ) ≤ 1 - ρ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0 ≤ ρ ^ m := pow_nonneg h0 m
    rw [pow_succ]
    push_cast
    have hmm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg hmm zero_le_one) hm)
      (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1))]

/-- (1 − ρ^m)/m does not rise with m: m (1 − ρ^n) ≤ n (1 − ρ^m) for m ≤ n. -/
theorem m5b_conc (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (m k : ℕ) :
    (m : ℝ) * (1 - ρ ^ (m + k)) ≤ ((m + k : ℕ) : ℝ) * (1 - ρ ^ m) := by
  have hb := m5b_bern ρ h0 h1 k
  have hs := m5b_step ρ h0 h1 m
  have hm : 0 ≤ (m : ℝ) * ρ ^ m := mul_nonneg (Nat.cast_nonneg m) (pow_nonneg h0 m)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [pow_add]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hb hm, mul_le_mul_of_nonneg_left hs hk]

theorem m5b_ab_pos (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < (49 / 50) ^ n - (9 / 10) ^ n := by
  have := pow_lt_pow_left₀ (by norm_num : (9 / 10 : ℝ) < 49 / 50) (by norm_num) (by omega : n ≠ 0)
  linarith

/-- The key inequality of column 2: care on `k` candidates only. -/
theorem m5b_key_ratio (n k : ℕ) (hk : k ≤ n) :
    ((n : ℝ) - k) * ((49 / 50) ^ n - (9 / 10) ^ n) ≤ n * ((49 / 50) ^ n - (49 / 50) ^ k * (9 / 10) ^ (n - k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have hv : ∀ j : ℕ, (9 / 10 : ℝ) ^ j = (45 / 49) ^ j * (49 / 50) ^ j := by
    intro j
    rw [← mul_pow]
    norm_num
  have hc := m5b_conc (45 / 49) (by norm_num) (by norm_num) m k
  rw [Nat.add_sub_cancel_left, hv, hv, pow_add (49 / 50 : ℝ) k m]
  have hu : (0 : ℝ) ≤ (49 / 50) ^ k * (49 / 50) ^ m := by positivity
  rw [add_comm m k] at hc
  push_cast at hc ⊢
  rw [pow_add (45 / 49 : ℝ) k m] at hc ⊢
  nlinarith [mul_le_mul_of_nonneg_right hc hu]

theorem m5b_noneFails_care (n : ℕ) (hn : 1 ≤ n) :
    CareBest (poolLaw n Finset.univ) (poolLaw n) (poolSaving n)
      (fun f => if (f : ℕ) = 0 then (n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n) else 0) := by
  intro S
  rw [m5b_expect_noneFails, m5b_expect_noneFails, m5b_poolLaw_zero, m5b_poolLaw_zero]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one, poolSaving]
  have hab := m5b_ab_pos n hn
  have hk : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := by simp
  have key := m5b_key_ratio n S.card hk
  rw [← mul_sub, div_mul_eq_mul_div, le_div_iff₀ hab]
  linarith

theorem m5b_noneFails_fund (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {B | FundSuffices (noneFailsRules n) (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) B}
      ((n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n)) := by
  have hab := m5b_ab_pos n hn
  have hβ : 0 ≤ (n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n) := div_nonneg (Nat.cast_nonneg n) hab.le
  constructor
  · refine ⟨_, ⟨_, fun f => rfl⟩, fun f => ?_, m5b_noneFails_care n hn⟩
    dsimp only
    split_ifs
    · exact ⟨hβ, le_refl _⟩
    · exact ⟨le_refl _, hβ⟩
  · rintro B ⟨w, ⟨β, hβw⟩, hfund, hcare⟩
    have hw : w = fun f : Fin (n + 1) => if (f : ℕ) = 0 then β else 0 := funext hβw
    have h0 := (hfund 0).2
    rw [hβw] at h0
    simp only [Fin.val_zero, ite_true] at h0
    have hc := hcare ∅
    rw [hw, m5b_expect_noneFails, m5b_expect_noneFails, m5b_poolLaw_zero, m5b_poolLaw_zero] at hc
    simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one, poolSaving,
      Finset.card_empty, Nat.cast_zero, sub_zero, Nat.sub_zero, one_mul] at hc
    have : (n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n) ≤ β := by
      rw [div_le_iff₀ hab]
      linarith
    linarith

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    constructor
    · refine ⟨fun f => 25 / 2 * ((n : ℝ) - (f : ℕ)), ⟨25 / 2, fun f => rfl⟩, fun f => ⟨?_, ?_⟩, ?_⟩
      · have := f.isLt
        have : ((f : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 this
        linarith
      · have : (0 : ℝ) ≤ (f : ℕ) := Nat.cast_nonneg _
        linarith
      · intro S
        rw [m5b_sep_gap]
        linarith
    · rintro B ⟨w, ⟨r, hr⟩, hfund, hcare⟩
      have hB0 : w 0 ≤ B := (hfund 0).2
      have hw0 : w 0 = r * n := by rw [hr]; simp
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have hB := (hfund 0).1.trans (hfund 0).2
        simpa using hB
      · have hc := hcare ∅
        have hw : w = fun f : Fin (n + 1) => r * ((n : ℝ) - (f : ℕ)) := funext hr
        rw [hw, m5b_sep_gap] at hc
        simp only [poolSaving, Finset.card_empty, Nat.cast_zero, sub_zero] at hc
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith
  · convert m5b_noneFails_fund 1 le_rfl using 1
    norm_num
  · constructor
    · refine ⟨fun f => 25 / 2 * ((1 : ℝ) - (f : ℕ)), Set.mem_univ _, fun f => ⟨?_, ?_⟩, ?_⟩
      · have := f.isLt
        have : ((f : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 this
        linarith
      · have : (0 : ℝ) ≤ (f : ℕ) := Nat.cast_nonneg _
        linarith
      · intro S
        have := m5b_sep_gap 1 S (25 / 2)
        simp only [Nat.cast_one] at this
        rw [this]
        linarith
    · rintro B ⟨w, _, hfund, hcare⟩
      have hc := hcare ∅
      have hu := (poolLaw_checks).2.1
      have he := (poolLaw_checks).2.2
      simp only [expect, hu, he, poolSaving, Finset.card_empty, Nat.cast_zero,
        Nat.cast_one, sub_zero] at hc
      simp at hc
      have h1 := (hfund 0).2
      have h2 := (hfund 1).1
      linarith
  · have h := m5b_expect_sep 80 Finset.univ (25 / 2)
    simp only [Nat.cast_ofNat, Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    norm_num

/-- **Column "Paid only if none fails", exactly.** For every number n ≥ 1 of candidates the least fund is
n / (a − b), with a = (49/50)^n and b = (9/10)^n the chances that none fails with care on all and on none. The
binding alternative is care on none. (The paper's text: "The second reward column is the bonus for success on every
task in Laux's model".) -/
theorem noneFails_fund (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {B | FundSuffices (noneFailsRules n) (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) B}
      ((n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n)) := by
  exact m5b_noneFails_fund n hn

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
  classical
  have hab := m5b_ab_pos n hn
  constructor
  · refine ⟨fun f => if (f : ℕ) = 0 then (n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n) else 0, fun f => ?_,
      m5b_noneFails_care n hn, ?_⟩
    · dsimp only
      split_ifs
      · exact div_nonneg (Nat.cast_nonneg n) hab.le
      · exact le_refl _
    · rw [m5b_expect_noneFails, m5b_poolLaw_zero]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
      ring
  · rintro x ⟨w, hw0, hcare, rfl⟩
    have hc := hcare ∅
    simp only [poolSaving, Finset.card_empty, Nat.cast_zero, sub_zero] at hc
    -- a record of no failure is the most telling of care
    have hcmp : (9 / 10 : ℝ) ^ n * expect (poolLaw n Finset.univ) w ≤
        (49 / 50) ^ n * expect (poolLaw n ∅) w := by
      rw [m5b_poolLaw_expect, m5b_poolLaw_expect, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hw0 _)
      unfold poolPattern indep
      have e1 : (9 / 10 : ℝ) ^ n = ∏ _i : Fin n, (9 / 10 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have e2 : (49 / 50 : ℝ) ^ n = ∏ _i : Fin n, (49 / 50 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [e1, e2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · simp only [Finset.mem_univ, ite_true]
        split_ifs <;> norm_num
      · simp only [Finset.mem_univ, ite_true, Finset.notMem_empty, ite_false]
        split_ifs <;> norm_num
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_iff₀ hab]
    have ha : (0 : ℝ) < (49 / 50) ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc ha.le]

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
  intro c
  simp only [c]
  norm_num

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [tv, Fin.sum_univ_three, careRecords, shortcutX]
    norm_num [abs_of_nonneg, abs_of_nonpos]
  · simp only [tv, Fin.sum_univ_three, careRecords, shortcutY]
    norm_num [abs_of_nonneg, abs_of_nonpos]
  · funext z
    fin_cases z <;> simp [mixture, careRecords, shortcutX, shortcutY, Fin.sum_univ_two] <;> norm_num
  · refine ⟨![0, 0, 20], ⟨0, fun z => ?_⟩, fun _ => ?_⟩
    · fin_cases z <;> simp
    · simp [expect, careRecords, shortcutX, Fin.sum_univ_three]
  · refine ⟨![0, 20, 0], ⟨0, fun z => ?_⟩, fun _ => ?_⟩
    · fin_cases z <;> simp
    · simp [expect, careRecords, shortcutY, Fin.sum_univ_three]
  · rintro V w ⟨_, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp [expect, careRecords, shortcutX, shortcutY, Fin.sum_univ_three] at h0 h1
    linarith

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
  have hD : 0 < 9 / 10 - A ^ 2 := by nlinarith
  have hA2 : A ^ 2 ≤ 9 / 25 := by nlinarith
  obtain ⟨e0, he0⟩ : ∃ e0 : ℝ, e0 = A * (3 / 5 - A) / (9 / 10 - A ^ 2) := ⟨_, rfl⟩
  obtain ⟨h0, hh0⟩ : ∃ h0 : ℝ, h0 = A * (3 / 2 - A) / (9 / 10 - A ^ 2) := ⟨_, rfl⟩
  rw [← he0, ← hh0]
  have he0' : e0 * (9 / 10 - A ^ 2) = A * (3 / 5 - A) := by rw [he0]; exact div_mul_cancel₀ _ hD.ne'
  have hh0' : h0 * (9 / 10 - A ^ 2) = A * (3 / 2 - A) := by rw [hh0]; exact div_mul_cancel₀ _ hD.ne'
  have st1 : 3 / 2 * e0 = A * (1 - h0) := by
    apply mul_right_cancel₀ hD.ne'
    linear_combination (3 / 2) * he0' + A * hh0'
  have st2 : 3 / 5 * h0 = A * (1 - e0) := by
    apply mul_right_cancel₀ hD.ne'
    linear_combination (3 / 5) * hh0' + A * he0'
  have e0_mem : e0 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [he0]
    constructor
    · apply div_nonneg _ hD.le
      nlinarith
    · rw [div_le_one hD]
      nlinarith
  have h0_mem : h0 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hh0]
    constructor
    · apply div_nonneg _ hD.le
      nlinarith
    · rw [div_le_one hD]
      nlinarith
  have key : ∀ e' h', hideCost A e' h' - hideCost A e0 h0 =
      3 / 4 * (e' - e0) ^ 2 + A * (e' - e0) * (h' - h0) + 3 / 10 * (h' - h0) ^ 2 := by
    intro e' h'
    unfold hideCost
    linear_combination (e' - e0) * st1 + (h' - h0) * st2
  have Qnn : ∀ x y : ℝ, 0 ≤ 3 / 4 * x ^ 2 + A * x * y + 3 / 10 * y ^ 2 := by
    intro x y
    nlinarith [sq_nonneg (x + 2 * A / 3 * y), mul_nonneg (sub_nonneg.2 hA2) (sq_nonneg y), sq_nonneg y]
  have Qzero : ∀ x y : ℝ, 3 / 4 * x ^ 2 + A * x * y + 3 / 10 * y ^ 2 ≤ 0 → x = 0 ∧ y = 0 := by
    intro x y hq
    have hy2 : y ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (x + 2 * A / 3 * y), mul_nonneg (sub_nonneg.2 hA2) (sq_nonneg y), sq_nonneg y]
    have hy : y = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hy2 (sq_nonneg y))
    subst hy
    have hx2 : x ^ 2 ≤ 0 := by nlinarith
    exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hx2 (sq_nonneg x)), rfl⟩
  constructor
  · rintro ⟨he, hh, hbest⟩
    have h1 := hbest e0 h0 e0_mem h0_mem
    have h2 := key e h
    obtain ⟨h3, h4⟩ := Qzero (e - e0) (h - h0) (by linarith)
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨e0_mem, h0_mem, fun e' h' _ _ => ?_⟩
    have h1 := key e' h'
    have h2 := Qnn (e' - e) (h' - h)
    linarith

/-- **Above 0.6.** "Above 0.6 care is 0 and hiding is complete." For every A > 0.6 the best choice exists, is
unique, and is e = 0, h = 1. (The cost is not convex for A above about 0.949; the claim holds there too.) -/
theorem best_choice_above_0_6 (A : ℝ) (hA : 3 / 5 < A) (e h : ℝ) : IsBestChoice A e h ↔ e = 0 ∧ h = 1 := by
  have key : ∀ e h, hideCost A e h - 3 / 10 =
      (A - 3 / 5) * (1 - e) * (1 - h) + 3 / 4 * (e - 2 / 5 * (1 - h)) ^ 2 + 9 / 50 * (1 - h) ^ 2 := by
    intro e h
    unfold hideCost
    ring
  have c01 : hideCost A 0 1 = 3 / 10 := by
    unfold hideCost
    ring
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
  constructor
  · rintro ⟨he, hh, hbest⟩
    have h1 := hbest 0 1 m0 m1
    rw [c01] at h1
    have h2 := key e h
    have t1 : 0 ≤ (A - 3 / 5) * (1 - e) * (1 - h) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith [he.2])) (by linarith [hh.2])
    have t2 := sq_nonneg (e - 2 / 5 * (1 - h))
    have t3 := sq_nonneg (1 - h)
    have hq : (1 - h) ^ 2 ≤ 0 := by nlinarith
    have hh1 : 1 - h = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hq t3)
    have hq2 : (e - 2 / 5 * (1 - h)) ^ 2 ≤ 0 := by nlinarith
    have he1 : e - 2 / 5 * (1 - h) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hq2 t2)
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨m0, m1, fun e' h' he' hh' => ?_⟩
    rw [c01]
    have h2 := key e' h'
    have t1 : 0 ≤ (A - 3 / 5) * (1 - e') * (1 - h') :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith [he'.2])) (by linarith [hh'.2])
    nlinarith [sq_nonneg (e' - 2 / 5 * (1 - h')), sq_nonneg (1 - h')]

theorem m5b_best_le (A e h : ℝ) (hA : 0 ≤ A) (hA1 : A ≤ 3 / 5) (b : IsBestChoice A e h) :
    e = A * (3 / 5 - A) / (9 / 10 - A ^ 2) ∧ h = A * (3 / 2 - A) / (9 / 10 - A ^ 2) := by
  exact (best_choice_up_to_0_6 A hA hA1 e h).1 b

/-- Cross-multiplied comparison of the best care at two losses up to 0.6. -/
theorem m5b_care_cmp (A₁ A₂ : ℝ) (hA : 0 ≤ A₁) (h12 : A₁ < A₂) (hA2 : A₂ ≤ 3 / 5) :
    A₁ * (3 / 5 - A₁) / (9 / 10 - A₁ ^ 2) < A₂ * (3 / 5 - A₂) / (9 / 10 - A₂ ^ 2) ↔
      0 < 27 / 50 - 9 / 10 * (A₁ + A₂) + 3 / 5 * A₁ * A₂ := by
  have hD1 : 0 < 9 / 10 - A₁ ^ 2 := by nlinarith
  have hD2 : 0 < 9 / 10 - A₂ ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ hD1 hD2]
  have hd : 0 < A₂ - A₁ := by linarith
  constructor
  · intro h
    by_contra hb
    push Not at hb
    nlinarith [mul_nonneg hd.le (neg_nonneg.2 hb)]
  · intro hb
    nlinarith [mul_pos hd hb]

theorem m5b_care_cmp' (A₁ A₂ : ℝ) (hA : 0 ≤ A₁) (h12 : A₁ < A₂) (hA2 : A₂ ≤ 3 / 5) :
    A₂ * (3 / 5 - A₂) / (9 / 10 - A₂ ^ 2) < A₁ * (3 / 5 - A₁) / (9 / 10 - A₁ ^ 2) ↔
      27 / 50 - 9 / 10 * (A₁ + A₂) + 3 / 5 * A₁ * A₂ < 0 := by
  have hD1 : 0 < 9 / 10 - A₁ ^ 2 := by nlinarith
  have hD2 : 0 < 9 / 10 - A₂ ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ hD2 hD1]
  have hd : 0 < A₂ - A₁ := by linarith
  constructor
  · intro h
    by_contra hb
    push Not at hb
    nlinarith [mul_nonneg hd.le hb]
  · intro hb
    nlinarith [mul_pos hd (neg_pos.2 hb)]

/-- **"Hiding rises throughout."** The best hiding never falls as the loss grows, and rises strictly up to 0.6. -/
theorem hiding_rises (A₁ A₂ e₁ h₁ e₂ h₂ : ℝ) (hA : 0 ≤ A₁) (h12 : A₁ < A₂)
    (b₁ : IsBestChoice A₁ e₁ h₁) (b₂ : IsBestChoice A₂ e₂ h₂) : h₁ ≤ h₂ ∧ (A₂ ≤ 3 / 5 → h₁ < h₂) := by
  by_cases hA2 : A₂ ≤ 3 / 5
  · have c1 := m5b_best_le A₁ e₁ h₁ hA (by linarith) b₁
    have c2 := m5b_best_le A₂ e₂ h₂ (by linarith) hA2 b₂
    have hlt : h₁ < h₂ := by
      rw [c1.2, c2.2]
      have hD1 : 0 < 9 / 10 - A₁ ^ 2 := by nlinarith
      have hD2 : 0 < 9 / 10 - A₂ ^ 2 := by nlinarith
      rw [div_lt_div_iff₀ hD1 hD2]
      have hb : 0 < 27 / 20 - 9 / 10 * (A₁ + A₂) + 3 / 2 * A₁ * A₂ := by
        nlinarith [mul_nonneg hA (show (0 : ℝ) ≤ A₂ by linarith)]
      nlinarith [mul_pos (sub_pos.2 h12) hb]
    exact ⟨hlt.le, fun _ => hlt⟩
  · push Not at hA2
    have c2 := (best_choice_above_0_6 A₂ hA2 e₂ h₂).1 b₂
    refine ⟨?_, fun h => absurd h (not_le.2 hA2)⟩
    rw [c2.2]
    exact b₁.2.1.2

/-- The smaller root of A² − 3A + 0.9 = 0. -/
def carePeak : ℝ := (3 - Real.sqrt (27 / 5)) / 2

theorem m5b_peak_facts :
    carePeak ^ 2 - 3 * carePeak + 9 / 10 = 0 ∧ 3375 / 10000 ≤ carePeak ∧ carePeak < 3385 / 10000 ∧
      (∀ A : ℝ, A ^ 2 - 3 * A + 9 / 10 = 0 → carePeak ≤ A) ∧
      (∀ A : ℝ, A ^ 2 - 3 * A + 9 / 10 = 0 → A ≤ 3 / 5 → A = carePeak) := by
  have hs0 : 0 ≤ Real.sqrt (27 / 5) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (27 / 5) ^ 2 = 27 / 5 := Real.sq_sqrt (by norm_num)
  have hsl : 2323 / 1000 < Real.sqrt (27 / 5) := by nlinarith
  have hsu : Real.sqrt (27 / 5) ≤ 2325 / 1000 := by nlinarith
  have hroot : carePeak ^ 2 - 3 * carePeak + 9 / 10 = 0 := by
    unfold carePeak
    linear_combination (1 / 4) * hs2
  have hfac : ∀ A : ℝ, A ^ 2 - 3 * A + 9 / 10 = 0 →
      (A - carePeak) * (A - (3 + Real.sqrt (27 / 5)) / 2) = 0 := by
    intro A hA
    unfold carePeak
    linear_combination hA - (1 / 4) * hs2
  refine ⟨hroot, ?_, ?_, ?_, ?_⟩
  · unfold carePeak; linarith
  · unfold carePeak; linarith
  · intro A hA
    rcases mul_eq_zero.1 (hfac A hA) with h | h
    · linarith
    · unfold carePeak; linarith
  · intro A hA hA1
    rcases mul_eq_zero.1 (hfac A hA) with h | h
    · linarith
    · nlinarith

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
  obtain ⟨hroot, hcl, hcu, hsmall, _⟩ := m5b_peak_facts
  have hc0 : 0 ≤ carePeak := by linarith
  have hc35 : carePeak ≤ 3 / 5 := by linarith
  refine ⟨hroot, hsmall, hcl, hcu, ?_, ?_, ?_⟩
  · intro e h b
    obtain ⟨he, hh⟩ := m5b_best_le carePeak e h hc0 hc35 b
    have hD : 0 < 9 / 10 - carePeak ^ 2 := by nlinarith
    have hh' : h = 1 / 2 := by
      rw [hh, div_eq_iff hD.ne']
      linear_combination (-1 / 2) * hroot
    have he' : e = carePeak / 3 := by
      rw [he, div_eq_iff hD.ne']
      linear_combination (carePeak / 3) * hroot
    refine ⟨hh', ?_, ?_⟩ <;> rw [he'] <;> linarith
  · intro A₁ A₂ e₁ h₁ e₂ h₂ hA h12 h2c b₁ b₂
    have c1 := m5b_best_le A₁ e₁ h₁ hA (by linarith) b₁
    have c2 := m5b_best_le A₂ e₂ h₂ (by linarith) (by linarith) b₂
    rw [c1.1, c2.1, m5b_care_cmp A₁ A₂ hA h12 (by linarith)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 / 2 - A₁ by linarith) (show (0 : ℝ) ≤ carePeak - A₂ by linarith),
      mul_pos (show (0 : ℝ) < 3 / 2 - carePeak by linarith) (show (0 : ℝ) < carePeak - A₁ by linarith)]
  · intro A₁ A₂ e₁ h₁ e₂ h₂ hA h12 b₁ b₂
    by_cases hA2 : A₂ ≤ 3 / 5
    · have c1 := m5b_best_le A₁ e₁ h₁ (by linarith) (by linarith) b₁
      have c2 := m5b_best_le A₂ e₂ h₂ (by linarith) hA2 b₂
      have hlt : e₂ < e₁ := by
        rw [c1.1, c2.1, m5b_care_cmp' A₁ A₂ (by linarith) h12 hA2]
        nlinarith [mul_pos (show (0 : ℝ) < 3 / 2 - carePeak by linarith)
            (show (0 : ℝ) < A₂ - carePeak by linarith),
          mul_nonneg (show (0 : ℝ) ≤ 3 / 2 - A₂ by linarith) (show (0 : ℝ) ≤ A₁ - carePeak by linarith)]
      exact ⟨hlt.le, fun _ => hlt⟩
    · push Not at hA2
      have c2 := (best_choice_above_0_6 A₂ hA2 e₂ h₂).1 b₂
      refine ⟨?_, fun h => absurd h (not_le.2 hA2)⟩
      rw [c2.1]
      exact b₁.1.1

/-- **The condition of Plambeck and Taylor for this quadratic cost.** "It turns where h = ½, as the condition of
Plambeck and Taylor says for a quadratic cost": the slope of the cost of hiding divided by its curvature is h, and
the chance that hiding fails is 1 − h. Up to 0.6: best care rises from A₁ to A₂ while hiding at A₂ is at most ½,
and falls once hiding at A₁ is at least ½; and the best hiding is ½ exactly at `carePeak`. -/
theorem care_turns_where_half (A₁ A₂ e₁ h₁ e₂ h₂ : ℝ) (hA : 0 ≤ A₁) (h12 : A₁ < A₂) (hA2 : A₂ ≤ 3 / 5)
    (b₁ : IsBestChoice A₁ e₁ h₁) (b₂ : IsBestChoice A₂ e₂ h₂) :
    (h₂ ≤ 1 / 2 → e₁ < e₂) ∧ (1 / 2 ≤ h₁ → e₂ < e₁) ∧ (h₁ = 1 / 2 ↔ A₁ = carePeak) := by
  obtain ⟨hroot, hcl, hcu, hsmall, honly⟩ := m5b_peak_facts
  have c1 := m5b_best_le A₁ e₁ h₁ hA (by linarith) b₁
  have c2 := m5b_best_le A₂ e₂ h₂ (by linarith) hA2 b₂
  have hD1 : 0 < 9 / 10 - A₁ ^ 2 := by nlinarith
  have hD2 : 0 < 9 / 10 - A₂ ^ 2 := by nlinarith
  refine ⟨fun hh2 => ?_, fun hh1 => ?_, ⟨fun hh1 => ?_, fun hA1c => ?_⟩⟩
  · rw [c2.2, div_le_iff₀ hD2] at hh2
    rw [c1.1, c2.1, m5b_care_cmp A₁ A₂ hA h12 hA2]
    nlinarith [mul_pos (show (0 : ℝ) < A₂ - A₁ by linarith) (show (0 : ℝ) < 3 / 2 - A₂ by linarith)]
  · rw [c1.2, le_div_iff₀ hD1] at hh1
    rw [c1.1, c2.1, m5b_care_cmp' A₁ A₂ hA h12 hA2]
    nlinarith [mul_pos (show (0 : ℝ) < A₂ - A₁ by linarith) (show (0 : ℝ) < 3 / 2 - A₁ by linarith)]
  · rw [c1.2, div_eq_iff hD1.ne'] at hh1
    exact honly A₁ (by linear_combination (-2) * hh1) (by linarith)
  · rw [c1.2, hA1c, div_eq_iff (by rw [← hA1c]; exact hD1.ne')]
    linear_combination (-1 / 2) * hroot

/-- **A larger stake lowers care: an instance in exact numbers.** "So one size of stake does not show what another
would do." At a loss of 1/3 the best choice is care 8/71 (0.113) and hiding 35/71; at 1/2 it is care 1/13 (0.077)
and hiding 10/13; at 0.6 it is no care and full hiding. -/
theorem larger_stake_lowers_care :
    IsBestChoice (1 / 3) (8 / 71) (35 / 71) ∧ IsBestChoice (1 / 2) (1 / 13) (10 / 13) ∧
    IsBestChoice (3 / 5) 0 1 ∧ (1 / 13 : ℝ) < 8 / 71 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · exact (best_choice_up_to_0_6 (1 / 3) (by norm_num) (by norm_num) _ _).2 ⟨by norm_num, by norm_num⟩
  · exact (best_choice_up_to_0_6 (1 / 2) (by norm_num) (by norm_num) _ _).2 ⟨by norm_num, by norm_num⟩
  · exact (best_choice_up_to_0_6 (3 / 5) (by norm_num) (le_refl _) _ _).2 ⟨by norm_num, by norm_num⟩

end

#print axioms proposition9
#print axioms largest_advantage
#print axioms pairwise_necessary
#print axioms proposition9_interval
#print axioms same_records_no_stake
#print axioms no_range_no_force
#print axioms wider_range_never_hurts
#print axioms unbounded_payments
#print axioms blind_round_scales
#print axioms poolLaw_checks
#print axioms table6_blind
#print axioms table6_exact
#print axioms noneFails_fund
#print axioms least_expected_payment
#print axioms table6_column2_numbers
#print axioms pairs_not_enough
#print axioms best_choice_up_to_0_6
#print axioms best_choice_above_0_6
#print axioms hiding_rises
#print axioms care_peak
#print axioms care_turns_where_half
#print axioms larger_stake_lowers_care

end AfS
