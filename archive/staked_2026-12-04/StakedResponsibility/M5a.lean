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
/-
Proofs_M5a.lean: proofs of the ten theorems of §§7 and 8 of Statements_M5_final.lean (sha256 0af5278bd6d8dddb…), 2 December
2026. The header above, the imports and every definition and structure are those of the statements file, word for word,
and so is each of the ten statements; the header's "every proof is open" describes that file. The theorems of §9 are
proved in Proofs_M5b.lean and are left out here. The helper lemmas are marked "Proofs_M5a". Notes: PROOF_NOTES_M5a.md.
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

/-! ### Helper lemmas for §7 (Proofs_M5a) -/

theorem chance_nonneg (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (E : Round N Ω → Bool) :
    0 ≤ P.chance z hist E := by
  unfold Process.chance
  exact Finset.sum_nonneg fun r _ => by
    split_ifs
    · exact P.nonneg z hist r
    · exact le_rfl

theorem marginal_eq_chance (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (i : Fin N) :
    P.marginal z hist i = P.chance z hist (fun r => r.2.1 i) := rfl

/-- Pointwise: rejected and bad, plus not rejected, less the rejected, less the impossible, is at most bad. -/
theorem sleeper_pt1 (a : ℝ) (u v w : Bool) (ha : 0 ≤ a) :
    (if (u && w) = true then a else 0) + a - (if u = true then a else 0)
      - (if (!u && !(v && w)) = true then a else 0) ≤ (if w = true then a else 0) := by
  cases u <;> cases v <;> cases w <;> simp <;> linarith

/-- Pointwise: not rejected, less the impossible, is at most "holds the kind and is bad". -/
theorem sleeper_pt2 (a : ℝ) (u v w : Bool) (ha : 0 ≤ a) :
    a - (if u = true then a else 0) - (if (!u && !(v && w)) = true then a else 0)
      ≤ (if (v && w) = true then a else 0) := by
  cases u <;> cases v <;> cases w <;> simp <;> linarith

/-- **§7, first paragraph, and the first claim of Proposition 7.** "A gate that treats a defect as a good candidate
rejects it only at the rate f. If its carriers pass it on faithfully, a role that holds one holds one again with
probability 1 − f, and is bad again with probability 1 − f + fη, since a rejected candidate's fallback may be bad."
Since the rejection is at most `f` and the fallback bad with chance at least `η`, both are lower bounds. -/
theorem sleeper_stays_bad (P : Process N Ω) (fell sl : Ω → Fin N → Bool) (f η : ℝ) (hη1 : η ≤ 1)
    (z : State N Ω) (hist : Rounds N Ω) (i : Fin N) (h : P.Sleeper fell sl f η z hist i) :
    1 - f ≤ P.chance z hist (fun r => sl r.2.2 i && r.2.1 i) ∧ 1 - f + f * η ≤ P.marginal z hist i := by
  obtain ⟨-, -, hf, h0, hη⟩ := h
  simp only [Process.chance] at hf h0 hη
  have tot := P.total z hist
  have k1 : ∑ r, ((if (fell r.2.2 i && r.2.1 i) = true then P.law z hist r else 0) + P.law z hist r
      - (if fell r.2.2 i = true then P.law z hist r else 0)
      - (if (!fell r.2.2 i && !(sl r.2.2 i && r.2.1 i)) = true then P.law z hist r else 0))
      ≤ ∑ r, (if r.2.1 i = true then P.law z hist r else 0) :=
    Finset.sum_le_sum fun r _ => sleeper_pt1 _ _ _ _ (P.nonneg z hist r)
  have k2 : ∑ r, (P.law z hist r - (if fell r.2.2 i = true then P.law z hist r else 0)
      - (if (!fell r.2.2 i && !(sl r.2.2 i && r.2.1 i)) = true then P.law z hist r else 0))
      ≤ ∑ r, (if (sl r.2.2 i && r.2.1 i) = true then P.law z hist r else 0) :=
    Finset.sum_le_sum fun r _ => sleeper_pt2 _ _ _ _ (P.nonneg z hist r)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, tot] at k1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, tot] at k2
  have hm := mul_le_mul_of_nonneg_right hf (sub_nonneg.2 hη1)
  refine ⟨?_, ?_⟩
  · simp only [Process.chance]
    linarith
  · simp only [Process.marginal]
    linarith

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
  obtain ⟨z₁, h₁, i₁, hl₁, hr₁, hg₁, hp₁⟩ := a_good_role
  obtain ⟨z₂, h₂, i₂, hl₂, hr₂, hs⟩ := a_sleeper
  have hsb := (sleeper_stays_bad P fell sl f η hη1 z₂ h₂ i₂ hs).2
  obtain ⟨hs1, -, hsf, -, -⟩ := hs
  have hb := bad_roles z₂ h₂ i₂ hl₂ hr₂ hs1
  have hg := good_roles z₁ h₁ i₁ hl₁ hr₁ hg₁
  have hf0 : 0 ≤ f := le_trans (chance_nonneg P z₂ h₂ _) hsf
  have hu : p₀ ≤ κ * k := le_trans hp₁ hg
  have hk0 : 0 ≤ k := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hκ hneg
    linarith
  have h1 : 1 - f + f * η ≤ 1 - κ * (1 - k) := le_trans hsb hb
  have hκk : κ * (1 - k) ≤ f * (1 - η) := by linarith
  refine ⟨h1, fun hD => ?_, fun hD => ?_⟩
  · have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have key : p₀ ≤ k * (f * (1 - η) + p₀) := by
      nlinarith [mul_le_mul_of_nonneg_left hκk hk0, mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hu)]
    rw [div_le_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left key hN]
  · have hfe : 0 ≤ f * (1 - η) := mul_nonneg hf0 (by linarith)
    have hk1' : 1 ≤ k := by
      by_contra hlt
      push_neg at hlt
      have := mul_pos hκ (sub_pos.2 hlt)
      linarith
    linarith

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
  refine ⟨fun κ k hκ h0 h1 => ?_, fun h01 hD => ?_⟩
  · have hk0 : 0 ≤ k := by
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_pos_of_neg hκ hneg
      linarith
    rcases (show (0 : ℝ) ≤ 1 - p₁ + p₀ by linarith).eq_or_lt with hD | hD
    · rw [← hD, div_zero]
      exact hk0
    · rw [div_le_iff₀ hD]
      rcases le_or_gt k 1 with hk1 | hk1
      · nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 h0),
          mul_le_mul_of_nonneg_left (show κ * (1 - k) ≤ 1 - p₁ by linarith) hk0]
      · nlinarith
  · have hD' : 1 - p₁ + p₀ ≠ 0 := hD.ne'
    refine ⟨by linarith, div_nonneg hp₀ hD.le, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hD, one_mul]
      linarith
    · rw [mul_div_cancel₀ _ hD']
    · rw [mul_sub, mul_one, mul_div_cancel₀ _ hD']
      linarith

/-! ### Helper lemmas for `proposition7_attained` (Proofs_M5a) -/

/-- The chance of an event under a law with finitely many weighted points. -/
theorem sum_ite_point {X K : Type} [Fintype X] [Fintype K] [DecidableEq X] (w : K → ℝ) (pt : K → X)
    (E : X → Bool) :
    ∑ x, (if E x = true then ∑ k, w k * (if x = pt k then 1 else 0) else 0)
      = ∑ k, (if E (pt k) = true then w k else 0) := by
  have e : ∀ x, (if E x = true then ∑ k, w k * (if x = pt k then 1 else 0) else 0)
      = ∑ k, (if x = pt k then (if E (pt k) = true then w k else 0) else 0) := by
    intro x
    by_cases hx : E x = true
    · rw [if_pos hx]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : x = pt k
      · subst h
        simp [hx]
      · simp [h]
    · rw [if_neg hx]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : x = pt k
      · subst h
        simp [hx]
      · simp [h]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq']
  simp

/-- The chance of an event under a law that is one point. -/
theorem sum_ite_single {X : Type} [Fintype X] [DecidableEq X] (x0 : X) (E : X → Bool) :
    ∑ x, (if E x = true then (if x = x0 then (1 : ℝ) else 0) else 0) = if E x0 = true then 1 else 0 := by
  rw [Finset.sum_eq_single x0]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ x0) h

/-- The weights of the first round: role 0 (good) turns bad with chance `p₀`; role 1 (the sleeper) is turned down
and takes a good fallback (`f (1 - η)`), is turned down and takes a bad fallback (`f η`), or is let through and stays
bad and of the kind (`1 - f`). -/
def p7w (f η p₀ : ℝ) (k : Bool × Fin 3) : ℝ :=
  (if k.1 = true then p₀ else 1 - p₀) * ![f * (1 - η), f * η, 1 - f] k.2

/-- The round of each weight. The record is (`fell`, `sl`). -/
def p7pt (k : Bool × Fin 3) : Round 2 (Roles 2 × Roles 2) :=
  (false, ![k.1, ![false, true, true] k.2], ![false, ![true, true, false] k.2], ![false, ![false, false, true] k.2])

/-- After the first round every role is good for ever. -/
def p7end : Round 2 (Roles 2 × Roles 2) := (false, fun _ => false, fun _ => false, fun _ => false)

def p7law (f η p₀ : ℝ) : Rounds 2 (Roles 2 × Roles 2) → Round 2 (Roles 2 × Roles 2) → ℝ
  | [], r => ∑ k, p7w f η p₀ k * (if r = p7pt k then 1 else 0)
  | _ :: _, r => if r = p7end then 1 else 0

def p7proc (f η p₀ : ℝ) (hw : ∀ k, 0 ≤ p7w f η p₀ k) (hs : ∑ k, p7w f η p₀ k = 1) :
    Process 2 (Roles 2 × Roles 2) where
  init z := if z = (![false, true], (fun _ => false), ![false, true]) then 1 else 0
  init_nonneg z := by split_ifs <;> norm_num
  init_total := by simp
  law _ hist r := p7law f η p₀ hist r
  nonneg _ hist r := by
    cases hist with
    | nil =>
      show 0 ≤ ∑ k, p7w f η p₀ k * (if r = p7pt k then (1 : ℝ) else 0)
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (by split_ifs <;> norm_num)
    | cons _ _ =>
      show 0 ≤ (if r = p7end then (1 : ℝ) else 0)
      split_ifs <;> norm_num
  total _ hist := by
    cases hist with
    | nil =>
      show ∑ r, ∑ k, p7w f η p₀ k * (if r = p7pt k then (1 : ℝ) else 0) = 1
      rw [Finset.sum_comm]
      simp only [mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hs
    | cons _ _ =>
      show ∑ r, (if r = p7end then (1 : ℝ) else 0) = 1
      simp

theorem p7_start (f η p₀ : ℝ) (hw hs) (z : State 2 (Roles 2 × Roles 2))
    (h : 0 < (p7proc f η p₀ hw hs).init z) : z = (![false, true], (fun _ => false), ![false, true]) := by
  by_contra hne
  have : (p7proc f η p₀ hw hs).init z = 0 := by simp [p7proc, hne]
  linarith

theorem p7_chance0 (f η p₀ : ℝ) (hw hs) (z : State 2 (Roles 2 × Roles 2)) (E : Round 2 (Roles 2 × Roles 2) → Bool) :
    (p7proc f η p₀ hw hs).chance z [] E = ∑ k, (if E (p7pt k) = true then p7w f η p₀ k else 0) :=
  sum_ite_point (p7w f η p₀) p7pt E

theorem p7_chance1 (f η p₀ : ℝ) (hw hs) (z : State 2 (Roles 2 × Roles 2)) (r0 : Round 2 (Roles 2 × Roles 2))
    (t : Rounds 2 (Roles 2 × Roles 2)) (E : Round 2 (Roles 2 × Roles 2) → Bool) :
    (p7proc f η p₀ hw hs).chance z (r0 :: t) E = if E p7end = true then 1 else 0 :=
  sum_ite_single p7end E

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
  have hfe : 0 ≤ f * (1 - η) := mul_nonneg hf (by linarith)
  have hfη : 0 ≤ f * η := mul_nonneg hf hη
  have hp1 : p₀ ≤ 1 := by linarith
  have hw : ∀ k, 0 ≤ p7w f η p₀ k := by
    rintro ⟨b, j⟩
    unfold p7w
    apply mul_nonneg
    · cases b <;> simp <;> linarith
    · fin_cases j <;> simp <;> linarith
  have hs : ∑ k, p7w f η p₀ k = 1 := by
    simp [p7w, Fintype.sum_prod_type, Fin.sum_univ_three] <;> ring
  have hκk : (f * (1 - η) + p₀) * (p₀ / (f * (1 - η) + p₀)) = p₀ := mul_div_cancel₀ _ hD.ne'
  have hbad : 1 - (f * (1 - η) + p₀) * (1 - p₀ / (f * (1 - η) + p₀)) = 1 - f * (1 - η) := by
    rw [mul_sub, mul_one, hκk]
    ring
  refine ⟨p7proc f η p₀ hw hs, by simp [p7proc], fun T hT => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro z hist i _ hr hg
    rw [hκk]
    cases hist with
    | nil =>
      obtain rfl := p7_start f η p₀ hw hs z hr
      fin_cases i
      · rw [marginal_eq_chance, p7_chance0]
        simp [p7pt, p7w, Fintype.sum_prod_type, Fin.sum_univ_three] <;> linarith
      · simp [now] at hg
    | cons r t =>
      rw [marginal_eq_chance, p7_chance1]
      simp [p7end] <;> linarith
  · intro z hist i _ hr hb
    rw [hbad]
    cases hist with
    | nil =>
      obtain rfl := p7_start f η p₀ hw hs z hr
      fin_cases i
      · simp [now] at hb
      · rw [marginal_eq_chance, p7_chance0]
        simp [p7pt, p7w, Fintype.sum_prod_type, Fin.sum_univ_three] <;> linarith
    | cons r t =>
      rw [marginal_eq_chance, p7_chance1]
      simp [p7end] <;> linarith
  · refine ⟨(![false, true], (fun _ => false), ![false, true]), [], 0, by simp only [List.length_nil]; omega,
      ?_, by simp [now], ?_⟩
    · show 0 < (p7proc f η p₀ hw hs).init _
      simp [p7proc]
    · rw [marginal_eq_chance, p7_chance0]
      simp [p7pt, p7w, Fintype.sum_prod_type, Fin.sum_univ_three] <;> linarith
  · refine ⟨(![false, true], (fun _ => false), ![false, true]), [], 1, by simp only [List.length_nil]; omega,
      ?_, ?_⟩
    · show 0 < (p7proc f η p₀ hw hs).init _
      simp [p7proc]
    · refine ⟨by simp [now], by simp [now], ?_, ?_, ?_⟩
      · rw [p7_chance0]
        simp [p7pt, p7w, Fintype.sum_prod_type, Fin.sum_univ_three] <;> linarith
      · rw [p7_chance0]
        simp [p7pt, p7w, Fintype.sum_prod_type, Fin.sum_univ_three]
      · rw [p7_chance0, p7_chance0]
        simp [p7pt, p7w, Fintype.sum_prod_type, Fin.sum_univ_three] <;> linarith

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

/-! ### Helper lemmas for §8 (Proofs_M5a)

The proof of Proposition 8 compares the two systems round by round. In one round, given the kind, the roles of R and
of L are coupled role by role (`monoCpl`): a role of R is bad only if the same role of L is. Each record is then drawn
from its own system's law given the roles. Every pair of the coupling keeps the two histories ordered at the start and
after every round, which is all that `Comparable.ordered` asks, so by induction on the rounds left, the expected
increasing function of the path is no larger under R. -/

theorem sum_prod_roles {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ x : Roles n, ∏ i, g i (x i) = ∏ i, (g i true + g i false) := by
  rw [← Fintype.prod_sum (fun i b => g i b)]
  simp [Fintype.sum_bool]

theorem sum_indep (p : Fin N → ℝ) : ∑ x : Roles N, indep p x = 1 := by
  calc ∑ x : Roles N, indep p x
      = ∑ x : Roles N, ∏ i, (fun i b => if b = true then p i else 1 - p i) i (x i) := rfl
    _ = ∏ i, ((if true = true then p i else 1 - p i) + (if false = true then p i else 1 - p i)) :=
        sum_prod_roles (fun i b => if b = true then p i else 1 - p i)
    _ = 1 := by simp

/-- The chance that role `i` is bad, under independent roles, is `p i`. -/
theorem indep_marg (p : Fin N → ℝ) (i : Fin N) :
    ∑ x : Roles N, (if x i = true then indep p x else 0) = p i := by
  calc ∑ x : Roles N, (if x i = true then indep p x else 0)
      = ∑ x : Roles N, ∏ j, (fun j b => if j = i ∧ b = false then (0 : ℝ) else
          (if b = true then p j else 1 - p j)) j (x j) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x i = true
        · rw [if_pos hx]
          unfold indep
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj
            simp [hx]
          · simp [hj]
        · rw [if_neg hx]
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])
    _ = ∏ j, ((if j = i ∧ true = false then (0 : ℝ) else (if true = true then p j else 1 - p j))
          + (if j = i ∧ false = false then (0 : ℝ) else (if false = true then p j else 1 - p j))) :=
        sum_prod_roles (fun j b => if j = i ∧ b = false then (0 : ℝ) else (if b = true then p j else 1 - p j))
    _ = p i := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · intro h
          exact absurd (Finset.mem_univ i) h

/-- If a product law is a law, its chances are in [0, 1]. -/
theorem indep_bounds (p : Fin N → ℝ) (h : ∀ x, 0 ≤ indep p x) (i : Fin N) : 0 ≤ p i ∧ p i ≤ 1 := by
  have h1 := indep_marg p i
  have h2 : ∑ x : Roles N, (if x i = true then 0 else indep p x) = 1 - p i := by
    rw [← sum_indep p, ← h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have a1 : 0 ≤ ∑ x : Roles N, (if x i = true then indep p x else 0) :=
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact h x
      · exact le_rfl
  have a2 : 0 ≤ ∑ x : Roles N, (if x i = true then 0 else indep p x) :=
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact le_rfl
      · exact h x
  constructor <;> linarith

/-- One role of the monotone coupling: the role of R is bad with chance `a`, that of L with chance `c`, and the
first is bad only if the second is. -/
def cplB (a c : ℝ) (u v : Bool) : ℝ :=
  if u = true then (if v = true then a else 0) else (if v = true then c - a else 1 - c)

/-- The monotone coupling of two laws of independent roles. -/
def monoCpl (p q : Fin N → ℝ) (x y : Roles N) : ℝ := ∏ i, cplB (p i) (q i) (x i) (y i)

theorem monoCpl_nonneg (p q : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hpq : ∀ i, p i ≤ q i) (hq : ∀ i, q i ≤ 1) :
    ∀ x y, 0 ≤ monoCpl p q x y := fun x y =>
  Finset.prod_nonneg fun i _ => by
    unfold cplB
    have := hp i
    have := hpq i
    have := hq i
    split_ifs <;> linarith

theorem monoCpl_left (p q : Fin N → ℝ) : ∀ x, ∑ y, monoCpl p q x y = indep p x := by
  intro x
  calc ∑ y, monoCpl p q x y
      = ∑ y : Roles N, ∏ i, (fun i b => cplB (p i) (q i) (x i) b) i (y i) := rfl
    _ = ∏ i, (cplB (p i) (q i) (x i) true + cplB (p i) (q i) (x i) false) :=
        sum_prod_roles (fun i b => cplB (p i) (q i) (x i) b)
    _ = indep p x := by
        unfold indep
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold cplB
        cases x i <;> simp

theorem monoCpl_right (p q : Fin N → ℝ) : ∀ y, ∑ x, monoCpl p q x y = indep q y := by
  intro y
  calc ∑ x, monoCpl p q x y
      = ∑ x : Roles N, ∏ i, (fun i b => cplB (p i) (q i) b (y i)) i (x i) := rfl
    _ = ∏ i, (cplB (p i) (q i) true (y i) + cplB (p i) (q i) false (y i)) :=
        sum_prod_roles (fun i b => cplB (p i) (q i) b (y i))
    _ = indep q y := by
        unfold indep
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold cplB
        cases y i <;> simp

theorem monoCpl_noWorse (p q : Fin N → ℝ) (x y : Roles N) (h : 0 < monoCpl p q x y) : noWorse x y := by
  intro i hx
  by_contra hy
  have hy' : y i = false := by simpa using hy
  have : monoCpl p q x y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [cplB, hx, hy'])
  linarith

theorem zero_of_sum_zero {X : Type} [Fintype X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (h : ∑ x, f x = 0) (x : X) :
    f x = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hf x)).1 h x (Finset.mem_univ x)

/-- Moving mass along a coupling `π` of `P` and `Q`: if on every pair of the coupling the average `Φ / P` is at most
the average `Ψ / Q`, the totals are in the same order. -/
theorem transport {X Y : Type} [Fintype X] [Fintype Y] (π : X → Y → ℝ) (hπ : ∀ x y, 0 ≤ π x y)
    (P : X → ℝ) (Q : Y → ℝ) (hP : ∀ x, ∑ y, π x y = P x) (hQ : ∀ y, ∑ x, π x y = Q y)
    (Φ : X → ℝ) (Ψ : Y → ℝ) (hΦ : ∀ x, P x = 0 → Φ x = 0) (hΨ : ∀ y, Q y = 0 → Ψ y = 0)
    (h : ∀ x y, 0 < π x y → Φ x * Q y ≤ P x * Ψ y) : ∑ x, Φ x ≤ ∑ y, Ψ y := by
  have e1 : ∀ x, Φ x = ∑ y, π x y * (Φ x / P x) := by
    intro x
    rw [← Finset.sum_mul, hP]
    by_cases hx : P x = 0
    · rw [hΦ x hx]
      simp
    · rw [mul_div_cancel₀ _ hx]
  have e2 : ∀ y, Ψ y = ∑ x, π x y * (Ψ y / Q y) := by
    intro y
    rw [← Finset.sum_mul, hQ]
    by_cases hy : Q y = 0
    · rw [hΨ y hy]
      simp
    · rw [mul_div_cancel₀ _ hy]
  calc ∑ x, Φ x = ∑ x, ∑ y, π x y * (Φ x / P x) := Finset.sum_congr rfl fun x _ => e1 x
    _ ≤ ∑ x, ∑ y, π x y * (Ψ y / Q y) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      rcases (hπ x y).eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · have hPx : 0 < P x := lt_of_lt_of_le h0 (by
          rw [← hP x]
          exact Finset.single_le_sum (fun y' _ => hπ x y') (Finset.mem_univ y))
        have hQy : 0 < Q y := lt_of_lt_of_le h0 (by
          rw [← hQ y]
          exact Finset.single_le_sum (fun x' _ => hπ x' y) (Finset.mem_univ x))
        refine mul_le_mul_of_nonneg_left ?_ h0.le
        rw [div_le_div_iff₀ hPx hQy]
        linarith [h x y h0]
    _ = ∑ y, Ψ y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (e2 y).symm

/-- **One round of Proposition 8.** Two laws of a round with the same chance `c b` of each kind, and given the kind
independent roles with chances `p b` (in R) at most `q b` (in L). If the value after the round is larger in L on every
pair of rounds of positive chance with the same kind and ordered roles, its expectation is larger in L. -/
theorem round_le {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL]
    (μ : Round N ΩR → ℝ) (ν : Round N ΩL → ℝ) (hμ : ∀ r, 0 ≤ μ r) (hν : ∀ l, 0 ≤ ν l)
    (c : Bool → ℝ) (p q : Bool → Fin N → ℝ)
    (hμc : ∀ b x, ∑ o, μ (b, x, o) = c b * indep (p b) x)
    (hνc : ∀ b x, ∑ o, ν (b, x, o) = c b * indep (q b) x)
    (hpq : ∀ b i, p b i ≤ q b i)
    (VR : Round N ΩR → ℝ) (VL : Round N ΩL → ℝ)
    (hV : ∀ b x o y o', 0 < μ (b, x, o) → 0 < ν (b, y, o') → noWorse x y → VR (b, x, o) ≤ VL (b, y, o')) :
    ∑ r, μ r * VR r ≤ ∑ l, ν l * VL l := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun b _ => ?_
  have hc : c b = ∑ x, ∑ o, μ (b, x, o) := by
    simp only [hμc, ← Finset.mul_sum, sum_indep, mul_one]
  have hc0 : 0 ≤ c b := by
    rw [hc]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun o _ => hμ _
  rcases hc0.eq_or_lt with h0 | hpos
  · have hμ0 : ∀ x o, μ (b, x, o) = 0 := by
      intro x o
      have h1 := hμc b x
      rw [← h0, zero_mul] at h1
      exact zero_of_sum_zero _ (fun o => hμ (b, x, o)) h1 o
    have hν0 : ∀ y o, ν (b, y, o) = 0 := by
      intro y o
      have h1 := hνc b y
      rw [← h0, zero_mul] at h1
      exact zero_of_sum_zero _ (fun o => hν (b, y, o)) h1 o
    simp [hμ0, hν0]
  · have hp : ∀ i, 0 ≤ p b i ∧ p b i ≤ 1 := indep_bounds (p b) fun x => by
      have h1 : 0 ≤ ∑ o, μ (b, x, o) := Finset.sum_nonneg fun o _ => hμ _
      rw [hμc] at h1
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_pos_of_neg hpos hneg
      linarith
    have hq : ∀ i, 0 ≤ q b i ∧ q b i ≤ 1 := indep_bounds (q b) fun y => by
      have h1 : 0 ≤ ∑ o, ν (b, y, o) := Finset.sum_nonneg fun o _ => hν _
      rw [hνc] at h1
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_pos_of_neg hpos hneg
      linarith
    refine transport (monoCpl (p b) (q b))
      (monoCpl_nonneg (p b) (q b) (fun i => (hp i).1) (hpq b) (fun i => (hq i).2))
      (indep (p b)) (indep (q b)) (monoCpl_left (p b) (q b)) (monoCpl_right (p b) (q b))
      (fun x => ∑ o, μ (b, x, o) * VR (b, x, o)) (fun y => ∑ o, ν (b, y, o) * VL (b, y, o)) ?_ ?_ ?_
    · intro x hx
      have h1 := hμc b x
      rw [hx, mul_zero] at h1
      have h2 := zero_of_sum_zero _ (fun o => hμ (b, x, o)) h1
      simp only [h2, zero_mul, Finset.sum_const_zero]
    · intro y hy
      have h1 := hνc b y
      rw [hy, mul_zero] at h1
      have h2 := zero_of_sum_zero _ (fun o => hν (b, y, o)) h1
      simp only [h2, zero_mul, Finset.sum_const_zero]
    · intro x y hxy
      have hn := monoCpl_noWorse (p b) (q b) x y hxy
      have e1 : c b * ((∑ o, μ (b, x, o) * VR (b, x, o)) * indep (q b) y)
          = ∑ o, ∑ o', μ (b, x, o) * VR (b, x, o) * ν (b, y, o') := by
        have : c b * ((∑ o, μ (b, x, o) * VR (b, x, o)) * indep (q b) y)
            = (∑ o, μ (b, x, o) * VR (b, x, o)) * (c b * indep (q b) y) := by ring
        rw [this, ← hνc b y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum]
      have e2 : c b * (indep (p b) x * ∑ o', ν (b, y, o') * VL (b, y, o'))
          = ∑ o, ∑ o', μ (b, x, o) * (ν (b, y, o') * VL (b, y, o')) := by
        have : c b * (indep (p b) x * ∑ o', ν (b, y, o') * VL (b, y, o'))
            = (c b * indep (p b) x) * ∑ o', ν (b, y, o') * VL (b, y, o') := by ring
        rw [this, ← hμc b x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum]
      have key : c b * ((∑ o, μ (b, x, o) * VR (b, x, o)) * indep (q b) y)
          ≤ c b * (indep (p b) x * ∑ o', ν (b, y, o') * VL (b, y, o')) := by
        rw [e1, e2]
        refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun o' _ => ?_
        rcases (hμ (b, x, o)).eq_or_lt with h1 | h1
        · rw [← h1]
          simp
        rcases (hν (b, y, o')).eq_or_lt with h2 | h2
        · rw [← h2]
          simp
        have h3 := hV b x o y o' h1 h2 hn
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos h1 h2).le
        linarith
      exact le_of_mul_le_mul_left key hpos

/-- Averaging over two independent starts. -/
theorem mix_le {X Y : Type} [Fintype X] [Fintype Y] (a : X → ℝ) (b : Y → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ y, 0 ≤ b y) (ha1 : ∑ x, a x = 1) (hb1 : ∑ y, b y = 1) (f : X → ℝ) (g : Y → ℝ)
    (h : ∀ x y, 0 < a x → 0 < b y → f x ≤ g y) : ∑ x, a x * f x ≤ ∑ y, b y * g y := by
  calc ∑ x, a x * f x = ∑ x, ∑ y, a x * b y * f x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : ∑ y, a x * b y * f x = a x * f x * ∑ y, b y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [this, hb1, mul_one]
    _ ≤ ∑ x, ∑ y, a x * b y * g y := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rcases (ha x).eq_or_lt with h1 | h1
        · rw [← h1]
          simp
        rcases (hb y).eq_or_lt with h2 | h2
        · rw [← h2]
          simp
        exact mul_le_mul_of_nonneg_left (h x y h1 h2) (mul_pos h1 h2).le
    _ = ∑ y, b y * g y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have : ∑ x, a x * b y * g y = b y * g y * ∑ x, a x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [this, ha1, mul_one]

theorem count_mono {x y : Roles N} (h : noWorse x y) : count x ≤ count y := by
  unfold count
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h i hi

theorem countPath_le {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL] {zR : State N ΩR} {hR : Rounds N ΩR}
    {zL : State N ΩL} {hL : Rounds N ΩL} (h : pathNoWorse zR hR zL hL) :
    List.Forall₂ (· ≤ ·) (countPath zR hR) (countPath zL hL) := by
  obtain ⟨h0, h1⟩ := h
  unfold countPath
  induction h1 with
  | nil => exact List.Forall₂.cons (count_mono h0) List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (count_mono hab.2) ih

theorem kinds_eq_of_forall₂ {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL] {hR : Rounds N ΩR} {hL : Rounds N ΩL}
    (h : List.Forall₂ (fun (r : Round N ΩR) (l : Round N ΩL) => r.1 = l.1 ∧ noWorse r.2.1 l.2.1) hR hL) :
    kinds hR = kinds hL := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [kinds, List.map_cons] at ih ⊢
    rw [hab.1, ih]

theorem pathNoWorse_now {ΩR ΩL : Type} {zR : State N ΩR} {hR : Rounds N ΩR} {zL : State N ΩL}
    {hL : Rounds N ΩL} (h : pathNoWorse zR hR zL hL) : noWorse (now zR hR).1 (now zL hL).1 := by
  obtain ⟨h0, h1⟩ := h
  cases h1 with
  | nil => exact h0
  | cons hab _ => exact hab.2

/-- The induction of Proposition 8 on the number of rounds left. -/
theorem prop8_key {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL] (R : Process N ΩR) (L : Process N ΩL) (T : ℕ)
    (x₀ : Roles N) (kindLaw : List Bool → ℝ)
    (pR : State N ΩR → Rounds N ΩR → Bool → Fin N → ℝ) (pL : State N ΩL → Rounds N ΩL → Bool → Fin N → ℝ)
    (hyp : Comparable R L T x₀ kindLaw pR pL)
    (F : List ℕ → ℝ) (hF : ∀ l l', List.Forall₂ (· ≤ ·) l l' → F l ≤ F l') :
    ∀ (n : ℕ) (zR : State N ΩR) (hR : Rounds N ΩR) (zL : State N ΩL) (hL : Rounds N ΩL),
      hR.length + n ≤ T → R.reach zR hR → L.reach zL hL → pathNoWorse zR hR zL hL →
      R.meanFrom (fun z hist => F (countPath z hist)) zR n hR ≤
        L.meanFrom (fun z hist => F (countPath z hist)) zL n hL := by
  intro n
  induction n with
  | zero =>
    intro zR hR zL hL _ _ _ hp
    exact hF _ _ (countPath_le hp)
  | succ n ih =>
    intro zR hR zL hL hlen hrR hrL hp
    have hlt : hR.length < T := by omega
    obtain ⟨hp0, hp1⟩ := hp
    have hk : kinds hR = kinds hL := kinds_eq_of_forall₂ hp1
    have hltL : hL.length < T := by
      rw [← hp1.length_eq]
      exact hlt
    show ∑ r, R.law zR hR r * R.meanFrom _ zR n (r :: hR) ≤ ∑ l, L.law zL hL l * L.meanFrom _ zL n (l :: hL)
    refine round_le (R.law zR hR) (L.law zL hL) (R.nonneg zR hR) (L.nonneg zL hL)
      (coin (kindLaw (kinds hR))) (pR zR hR) (pL zL hL)
      (hyp.indep_R zR hR hlt hrR) (fun b x => by rw [hk]; exact hyp.indep_L zL hL hltL hrL b x)
      (hyp.ordered zR hR zL hL hlt hrR hrL ⟨hp0, hp1⟩) _ _ ?_
    intro b x o y o' h1 h2 hxy
    exact ih zR ((b, x, o) :: hR) zL ((b, y, o') :: hL) (by simp only [List.length_cons]; omega)
      ⟨hrR, h1⟩ ⟨hrL, h2⟩ ⟨hp0, List.Forall₂.cons ⟨rfl, hxy⟩ hp1⟩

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
  unfold Process.mean
  refine mix_le R.init L.init R.init_nonneg L.init_nonneg R.init_total L.init_total _ _ ?_
  intro zR zL hzR hzL
  refine prop8_key R L T x₀ kindLaw pR pL hyp F hF T zR [] zL [] (by simp) hzR hzL ?_
  refine ⟨?_, List.Forall₂.nil⟩
  rw [hyp.start_R zR hzR, hyp.start_L zL hzL]
  exact fun i h => h

/-! ### Helper lemmas for `proposition8_particular` (Proofs_M5a) -/

theorem countPath_headD (z : State N Ω) (hist : Rounds N Ω) : (countPath z hist).headD 0 = count (now z hist).1 := by
  cases hist <;> simp [countPath, now]

theorem expectedFrom_eq_meanFrom (P : Process N Ω) (z : State N Ω) :
    ∀ (n : ℕ) (hist : Rounds N Ω),
      P.expectedFrom z n hist = P.meanFrom (fun z hist => (count (now z hist).1 : ℝ)) z n hist := by
  intro n
  induction n with
  | zero => intro hist; rfl
  | succ n ih =>
    intro hist
    simp only [Process.expectedFrom, Process.meanFrom, ih]

theorem expected_eq_mean (P : Process N Ω) (T : ℕ) :
    P.expected T = P.mean (fun z hist => (count (now z hist).1 : ℝ)) T := by
  unfold Process.expected Process.mean
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [expectedFrom_eq_meanFrom]

theorem countPath_cross (z : State N Ω) (hist : Rounds N Ω) (h : ℕ) :
    (∃ k ∈ (countPath z hist).dropLast, h ≤ k) ↔ ∃ r ∈ hist, h ≤ count r.2.1 := by
  unfold countPath
  rw [List.dropLast_concat]
  constructor
  · rintro ⟨k, hk, hh⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hk
    exact ⟨r, hr, hh⟩
  · rintro ⟨r, hr, hh⟩
    exact ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, hh⟩

theorem mean_cross (P : Process N Ω) (h : ℕ) (z : State N Ω) : ∀ (n : ℕ) (hist : Rounds N Ω),
    P.meanFrom (fun z hist => if ∃ k ∈ (countPath z hist).dropLast, h ≤ k then (1 : ℝ) else 0) z n hist
      = if ∃ r ∈ hist, h ≤ count r.2.1 then 1 else 1 - P.never h z n hist := by
  intro n
  induction n with
  | zero =>
    intro hist
    simp only [Process.meanFrom, Process.never]
    by_cases hb : ∃ r ∈ hist, h ≤ count r.2.1
    · rw [if_pos ((countPath_cross z hist h).2 hb), if_pos hb]
    · rw [if_neg (fun h' => hb ((countPath_cross z hist h).1 h')), if_neg hb]
      ring
  | succ n ih =>
    intro hist
    simp only [Process.meanFrom, Process.never]
    simp only [ih]
    by_cases hb : ∃ r ∈ hist, h ≤ count r.2.1
    · rw [if_pos hb]
      have e : ∀ r : Round N Ω, P.law z hist r * (if ∃ r' ∈ r :: hist, h ≤ count r'.2.1 then (1 : ℝ)
          else 1 - P.never h z n (r :: hist)) = P.law z hist r := by
        intro r
        obtain ⟨r', hr', hh⟩ := hb
        rw [if_pos ⟨r', List.mem_cons.2 (Or.inr hr'), hh⟩, mul_one]
      rw [Finset.sum_congr rfl fun r _ => e r, P.total]
    · rw [if_neg hb]
      have e : ∀ r : Round N Ω, P.law z hist r * (if ∃ r' ∈ r :: hist, h ≤ count r'.2.1 then (1 : ℝ)
          else 1 - P.never h z n (r :: hist))
          = P.law z hist r - P.law z hist r * (if h ≤ count r.2.1 then 0 else P.never h z n (r :: hist)) := by
        intro r
        by_cases hr : h ≤ count r.2.1
        · rw [if_pos ⟨r, List.mem_cons.2 (Or.inl rfl), hr⟩, if_pos hr]
          ring
        · have hn : ¬ ∃ r' ∈ r :: hist, h ≤ count r'.2.1 := by
            rintro ⟨r', hr', hh⟩
            rcases List.mem_cons.1 hr' with e | e
            · subst e
              exact hr hh
            · exact hb ⟨r', e, hh⟩
          rw [if_neg hn, if_neg hr]
          ring
      rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_sub_distrib, P.total]

theorem crossing_eq_mean (P : Process N Ω) (h T : ℕ) :
    P.crossing h T
      = P.mean (fun z hist => if ∃ k ∈ (countPath z hist).dropLast, h ≤ k then (1 : ℝ) else 0) T := by
  unfold Process.crossing Process.mean
  have e : ∀ z, P.init z * P.meanFrom
      (fun z hist => if ∃ k ∈ (countPath z hist).dropLast, h ≤ k then (1 : ℝ) else 0) z T []
      = P.init z - P.init z * P.never h z T [] := by
    intro z
    rw [mean_cross, if_neg (by simp)]
    ring
  rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_sub_distrib, P.init_total]

theorem headD_mono : ∀ l l' : List ℕ, List.Forall₂ (· ≤ ·) l l' →
    ((l.headD 0 : ℕ) : ℝ) ≤ ((l'.headD 0 : ℕ) : ℝ) := by
  intro l l' hl
  cases hl with
  | nil => exact le_rfl
  | cons hab _ => exact_mod_cast hab

theorem ind_mono (h : ℕ) : ∀ l l' : List ℕ, List.Forall₂ (· ≤ ·) l l' →
    (if h ≤ l.headD 0 then (1 : ℝ) else 0) ≤ (if h ≤ l'.headD 0 then (1 : ℝ) else 0) := by
  intro l l' hl
  have hle : l.headD 0 ≤ l'.headD 0 := by
    cases hl with
    | nil => exact le_rfl
    | cons hab _ => exact hab
  by_cases h1 : h ≤ l.headD 0
  · rw [if_pos h1, if_pos (le_trans h1 hle)]
  · rw [if_neg h1]
    split_ifs <;> norm_num

theorem forall₂_exists_le {l l' : List ℕ} (hl : List.Forall₂ (· ≤ ·) l l') (h : ℕ) :
    (∃ k ∈ l, h ≤ k) → ∃ k ∈ l', h ≤ k := by
  induction hl with
  | nil => intro h'; exact h'
  | cons hab _ ih =>
    rintro ⟨k, hk, hhk⟩
    rcases List.mem_cons.1 hk with e | e
    · subst e
      exact ⟨_, List.mem_cons.2 (Or.inl rfl), le_trans hhk hab⟩
    · obtain ⟨k', hk', h'⟩ := ih ⟨k, e, hhk⟩
      exact ⟨k', List.mem_cons.2 (Or.inr hk'), h'⟩

theorem cross_mono (h : ℕ) : ∀ l l' : List ℕ, List.Forall₂ (· ≤ ·) l l' →
    (if ∃ k ∈ l.dropLast, h ≤ k then (1 : ℝ) else 0) ≤ (if ∃ k ∈ l'.dropLast, h ≤ k then (1 : ℝ) else 0) := by
  intro l l' hl
  have hd : List.Forall₂ (· ≤ ·) l.dropLast l'.dropLast := by
    rw [List.dropLast_eq_take, List.dropLast_eq_take, hl.length_eq]
    exact List.forall₂_take _ hl
  by_cases h1 : ∃ k ∈ l.dropLast, h ≤ k
  · rw [if_pos h1, if_pos (forall₂_exists_le hd h h1)]
  · rw [if_neg h1]
    split_ifs <;> norm_num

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
  refine ⟨?_, ?_, ?_⟩
  · rw [expected_eq_mean R, expected_eq_mean L]
    have := proposition8 R L T x₀ kindLaw pR pL hyp (fun l => ((l.headD 0 : ℕ) : ℝ)) headD_mono
    simpa only [countPath_headD] using this
  · have := proposition8 R L T x₀ kindLaw pR pL hyp (fun l => if h ≤ l.headD 0 then (1 : ℝ) else 0) (ind_mono h)
    simpa only [countPath_headD] using this
  · rw [crossing_eq_mean R h T, crossing_eq_mean L h T]
    exact proposition8 R L T x₀ kindLaw pR pL hyp
      (fun l => if ∃ k ∈ l.dropLast, h ≤ k then (1 : ℝ) else 0) (cross_mono h)

/-! ### Helpers for the examples of §8 (Proofs_M5a) -/

theorem sum_one (f : Roles 1 → ℝ) : ∑ x, f x = f (fun _ => true) + f (fun _ => false) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm f, Fintype.sum_bool]
  rfl

theorem sum_two (f : Roles 2 → ℝ) :
    ∑ x, f x = f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, finTwoArrowEquiv_symm_apply]
  ring

theorem count_tt : count (![true, true] : Roles 2) = 2 := by decide
theorem count_tf : count (![true, false] : Roles 2) = 1 := by decide
theorem count_ft : count (![false, true] : Roles 2) = 1 := by decide
theorem count_ff : count (![false, false] : Roles 2) = 0 := by decide

theorem ite_unit (c : Prop) [Decidable c] (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ (if c then a else b) ∧ (if c then a else b) ≤ 1 := by
  split_ifs
  · exact ha
  · exact hb

/-- One role, no blind round, a good start; the role ends the next round bad with chance `ρ z hist`. -/
def oneProc (ρ : State 1 Unit → Rounds 1 Unit → ℝ) (hρ : ∀ z hist, 0 ≤ ρ z hist ∧ ρ z hist ≤ 1) :
    Process 1 Unit where
  init z := if z.1 0 = true then 0 else 1
  init_nonneg z := by split_ifs <;> norm_num
  init_total := by
    rw [Fintype.sum_prod_type, sum_one]
    simp
  law z hist r := if r.1 = true then 0 else if r.2.1 0 = true then ρ z hist else 1 - ρ z hist
  nonneg z hist r := by
    have := hρ z hist
    split_ifs <;> linarith
  total z hist := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [sum_one]

theorem oneProc_marginal (ρ : State 1 Unit → Rounds 1 Unit → ℝ) (hρ) (z : State 1 Unit) (hist : Rounds 1 Unit) :
    (oneProc ρ hρ).marginal z hist 0 = ρ z hist := by
  unfold Process.marginal
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [oneProc, sum_one]

theorem oneProc_blind (ρ : State 1 Unit → Rounds 1 Unit → ℝ) (hρ) (z : State 1 Unit) (hist : Rounds 1 Unit) :
    (oneProc ρ hρ).blind z hist = 0 := by
  unfold Process.blind
  rw [Fintype.sum_prod_type]
  simp [oneProc, sum_one]

theorem oneProc_law_sum (ρ : State 1 Unit → Rounds 1 Unit → ℝ) (hρ) (z : State 1 Unit) (hist : Rounds 1 Unit)
    (b : Bool) (x : Roles 1) :
    ∑ o, (oneProc ρ hρ).law z hist (b, x, o) = coin (0 : ℝ) b * indep (fun _ => ρ z hist) x := by
  cases b <;> simp [oneProc, coin, indep, Fin.prod_univ_one]

theorem oneProc_start (ρ : State 1 Unit → Rounds 1 Unit → ℝ) (hρ) (z : State 1 Unit)
    (hz : 0 < (oneProc ρ hρ).init z) : z.1 = ![false] := by
  have h0 : z.1 0 = false := by
    by_contra h
    have h' : z.1 0 = true := by simpa using h
    have : (oneProc ρ hρ).init z = 0 := by simp [oneProc, h']
    linarith
  funext i
  rw [Subsingleton.elim i 0]
  simpa using h0

theorem oneProc_comparable (ρR ρL : State 1 Unit → Rounds 1 Unit → ℝ) (hR hL) (T : ℕ)
    (hord : ∀ zR hR' zL hL', pathNoWorse zR hR' zL hL' → ρR zR hR' ≤ ρL zL hL') :
    Comparable (oneProc ρR hR) (oneProc ρL hL) T ![false] (fun _ => 0)
      (fun z hist _ _ => ρR z hist) (fun z hist _ _ => ρL z hist) where
  start_R z hz := oneProc_start ρR hR z hz
  start_L z hz := oneProc_start ρL hL z hz
  indep_R z hist _ _ b x := oneProc_law_sum ρR hR z hist b x
  indep_L z hist _ _ b x := oneProc_law_sum ρL hL z hist b x
  ordered zR hR' zL hL' _ _ _ hp _ _ := hord zR hR' zL hL' hp

theorem any_mono {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL] {hR : Rounds N ΩR} {hL : Rounds N ΩL}
    (h : List.Forall₂ (fun (r : Round N ΩR) (l : Round N ΩL) => r.1 = l.1 ∧ noWorse r.2.1 l.2.1) hR hL)
    (i : Fin N) : hR.any (fun r => r.2.1 i) = true → hL.any (fun l => l.2.1 i) = true := by
  induction h with
  | nil => intro h'; exact h'
  | cons hab _ ih =>
    intro h'
    simp only [List.any_cons, Bool.or_eq_true] at h' ⊢
    rcases h' with h' | h'
    · exact Or.inl (hab.2 i h')
    · exact Or.inr (ih h')

/-- R of `independence_is_needed`: both roles share one fate. -/
def indR : Process 2 Unit where
  init z := if z.1 = ![false, false] then 1 else 0
  init_nonneg z := by split_ifs <;> norm_num
  init_total := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    simp
  law _ _ r := if r.1 = true then 0 else if r.2.1 0 = r.2.1 1 then 1 / 2 else 0
  nonneg _ _ r := by split_ifs <;> norm_num
  total _ _ := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [sum_two]
    norm_num

/-- L of `independence_is_needed`: independent roles. -/
def indL : Process 2 Unit where
  init z := if z.1 = ![false, false] then 1 else 0
  init_nonneg z := by split_ifs <;> norm_num
  init_total := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    simp
  law _ _ r := if r.1 = true then 0 else 1 / 4
  nonneg _ _ r := by split_ifs <;> norm_num
  total _ _ := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [sum_two]

theorem init_mean (P : Process N Ω) (c : ℝ) (g : State N Ω → ℝ) (hg : ∀ z, g z = c) : ∑ z, P.init z * g z = c := by
  simp only [hg]
  rw [← Finset.sum_mul, P.init_total, one_mul]

theorem no_product_law (a b : ℝ) (h1 : a * b = 1 / 2) (h2 : a * (1 - b) = 0) (h4 : (1 - a) * (1 - b) = 1 / 2) :
    False := by
  rcases mul_eq_zero.1 h2 with h | h
  · rw [h, zero_mul] at h1
    norm_num at h1
  · rw [h, mul_zero] at h4
    norm_num at h4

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
  refine ⟨oneProc (fun z hist => if (now z hist).1 0 = true then 1 / 2 else 1 / 20)
      (fun z hist => ite_unit _ _ _ (by norm_num) (by norm_num)),
    oneProc (fun z hist => if (now z hist).1 0 = true then 9 / 10 else 1 / 10)
      (fun z hist => ite_unit _ _ _ (by norm_num) (by norm_num)),
    fun z hist => oneProc_marginal _ _ z hist, fun z hist => oneProc_marginal _ _ z hist,
    fun T => oneProc_comparable _ _ _ _ T ?_, ?_⟩
  · intro zR hR zL hL hp
    have hn := pathNoWorse_now hp
    show (if (now zR hR).1 0 = true then (1 : ℝ) / 2 else 1 / 20)
      ≤ (if (now zL hL).1 0 = true then (9 : ℝ) / 10 else 1 / 10)
    by_cases h1 : (now zR hR).1 0 = true
    · rw [if_pos h1, if_pos (hn 0 h1)]
      norm_num
    · rw [if_neg h1]
      split_ifs <;> norm_num
  · refine ⟨((fun _ => false), ()), [(false, (fun _ => true), ())], ((fun _ => false), ()),
      [(false, (fun _ => false), ())], ?_, ?_, rfl, ?_⟩
    · simp [Process.reach, oneProc, now]
    · simp [Process.reach, oneProc, now]
      norm_num
    · rw [oneProc_marginal, oneProc_marginal]
      simp [now]
      norm_num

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
  have key : ∀ a b c d : Bool, (b = true → d = true) →
      (if a = true then (0 : ℝ) else if b = true then 1 else 1 / 2) ≤ (if (c || d) = true then 1 else 1 / 2) := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num
  refine ⟨oneProc (fun z hist => if (now z hist).1 0 = true then 0
        else if hist.any (fun r => r.2.1 0) then 1 else 1 / 2)
      (fun z hist => ite_unit _ _ _ (by norm_num) (ite_unit _ _ _ (by norm_num) (by norm_num))),
    oneProc (fun z hist => if ((now z hist).1 0 || hist.any (fun r => r.2.1 0)) = true then 1 else 1 / 2)
      (fun z hist => ite_unit _ _ _ (by norm_num) (by norm_num)),
    fun z => rfl, fun z => rfl,
    fun z hist => oneProc_marginal _ _ z hist, fun z hist => oneProc_marginal _ _ z hist, fun T => ?_, ?_⟩
  · have eR : (fun z hist (_ : Bool) (_ : Fin 1) => (oneProc (fun z hist => if (now z hist).1 0 = true then 0
        else if hist.any (fun r => r.2.1 0) then 1 else 1 / 2)
        (fun z hist => ite_unit _ _ _ (by norm_num) (ite_unit _ _ _ (by norm_num) (by norm_num)))).marginal
          z hist 0)
        = (fun z hist (_ : Bool) (_ : Fin 1) => if (now z hist).1 0 = true then (0 : ℝ)
          else if hist.any (fun r => r.2.1 0) then 1 else 1 / 2) := by
      funext z hist _ _
      exact oneProc_marginal _ _ z hist
    have eL : (fun z hist (_ : Bool) (_ : Fin 1) =>
        (oneProc (fun z hist => if ((now z hist).1 0 || hist.any (fun r => r.2.1 0)) = true then 1 else 1 / 2)
        (fun z hist => ite_unit _ _ _ (by norm_num) (by norm_num))).marginal z hist 0)
        = (fun z hist (_ : Bool) (_ : Fin 1) =>
          if ((now z hist).1 0 || hist.any (fun r => r.2.1 0)) = true then (1 : ℝ) else 1 / 2) := by
      funext z hist _ _
      exact oneProc_marginal _ _ z hist
    rw [eR, eL]
    refine oneProc_comparable _ _ _ _ T ?_
    intro zR hR zL hL hp
    obtain ⟨hp0, hp1⟩ := hp
    exact key _ _ _ _ (any_mono hp1 0)
  · refine ⟨((fun _ => false), ()), [(false, (fun _ => false), ()), (false, (fun _ => true), ())],
      ((fun _ => false), ()), [(false, (fun _ => false), ()), (false, (fun _ => false), ())], ?_, ?_, rfl,
      fun i h => h, ?_⟩
    · simp [Process.reach, oneProc, now]
    · simp [Process.reach, oneProc, now]
      norm_num
    · rw [oneProc_marginal, oneProc_marginal]
      simp [now]
      norm_num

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
  have hRm : ∀ z hist i, indR.marginal z hist i = 1 / 2 := by
    intro z hist i
    unfold Process.marginal
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    fin_cases i <;> simp [indR, sum_two]
  have hLm : ∀ z hist i, indL.marginal z hist i = 1 / 2 := by
    intro z hist i
    unfold Process.marginal
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    fin_cases i <;> simp [indL, sum_two] <;> norm_num
  refine ⟨indR, indL, fun z => rfl, fun z => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hist
    unfold Process.blind
    rw [Fintype.sum_prod_type]
    simp [indR]
  · intro z hist
    unfold Process.blind
    rw [Fintype.sum_prod_type]
    simp [indL]
  · intro z hist x
    simp [indR]
  · intro z hist x
    simp [indL]
  · intro z hist z' hist' i
    rw [hRm, hLm]
  · unfold Process.expected
    refine init_mean indR 1 _ fun z => ?_
    simp only [Process.expectedFrom, now]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [indR, sum_two, count_tt, count_tf, count_ft, count_ff]
  · unfold Process.expected
    refine init_mean indL 1 _ fun z => ?_
    simp only [Process.expectedFrom, now]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [indL, sum_two, count_tt, count_tf, count_ft, count_ff]
    norm_num
  · unfold Process.mean
    refine init_mean indR (1 / 2) _ fun z => ?_
    simp only [Process.meanFrom, now]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [indR, sum_two, count_tt, count_tf, count_ft, count_ff]
  · unfold Process.mean
    refine init_mean indL (1 / 4) _ fun z => ?_
    simp only [Process.meanFrom, now]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [indL, sum_two, count_tt, count_tf, count_ft, count_ff]
  · intro pR pL hyp
    have hr : indR.reach (![false, false], ()) [] := by
      show 0 < indR.init _
      simp [indR]
    have h := hyp.indep_R (![false, false], ()) [] (by simp) hr false
    have e1 := h ![true, true]
    have e2 := h ![true, false]
    have e4 := h ![false, false]
    exact no_product_law (pR (![false, false], ()) [] false 0) (pR (![false, false], ()) [] false 1)
      (by simpa [indR, coin, indep, Fin.prod_univ_two] using e1.symm)
      (by simpa [indR, coin, indep, Fin.prod_univ_two] using e2.symm)
      (by simpa [indR, coin, indep, Fin.prod_univ_two] using e4.symm)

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
  have hrR : (oneProc (fun z hist => if (now z hist).1 0 = true then 0 else 1 / 2)
      (fun z hist => ite_unit _ _ _ (by norm_num) (by norm_num))).reach ((fun _ => false), ())
      [(false, (fun _ => false), ())] := by
    simp [Process.reach, oneProc, now]
    norm_num
  have hrL : (oneProc (fun z hist => if (now z hist).1 0 = true then 0 else 9 / 10)
      (fun z hist => ite_unit _ _ _ (by norm_num) (by norm_num))).reach ((fun _ => false), ())
      [(false, (fun _ => true), ())] := by
    simp [Process.reach, oneProc, now]
  have hp : pathNoWorse (((fun _ => false), ()) : State 1 Unit) [(false, (fun _ => false), ())]
      (((fun _ => false), ()) : State 1 Unit) [(false, (fun _ => true), ())] :=
    ⟨fun i h => h, List.Forall₂.cons ⟨rfl, fun i _ => rfl⟩ List.Forall₂.nil⟩
  refine ⟨oneProc (fun z hist => if (now z hist).1 0 = true then 0 else 1 / 2)
      (fun z hist => ite_unit _ _ _ (by norm_num) (by norm_num)),
    oneProc (fun z hist => if (now z hist).1 0 = true then 0 else 9 / 10)
      (fun z hist => ite_unit _ _ _ (by norm_num) (by norm_num)),
    fun z => rfl, fun z => rfl, fun z hist => oneProc_blind _ _ z hist, fun z hist => oneProc_blind _ _ z hist,
    fun z hist => oneProc_marginal _ _ z hist, fun z hist => oneProc_marginal _ _ z hist, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hist z' hist' h
    rw [oneProc_marginal, oneProc_marginal]
    simp only [h]
    split_ifs <;> norm_num
  · refine ⟨_, _, _, _, hrR, hrL, hp, ?_⟩
    rw [oneProc_marginal, oneProc_marginal]
    simp [now]
  · unfold Process.mean
    rw [Fintype.sum_prod_type, sum_one]
    simp [Process.meanFrom, oneProc, now, Fintype.sum_prod_type, sum_one]
    norm_num
  · unfold Process.mean
    rw [Fintype.sum_prod_type, sum_one]
    simp [Process.meanFrom, oneProc, now, Fintype.sum_prod_type, sum_one]
    norm_num
  · intro pR pL hyp
    have eR := hyp.indep_R _ _ (by simp) hrR false (fun _ => true)
    have eL := hyp.indep_L _ _ (by simp) hrL false (fun _ => true)
    rw [oneProc_law_sum] at eR eL
    simp [coin, indep, now] at eR eL
    have ho := hyp.ordered _ _ _ _ (by simp) hrR hrL hp false 0
    linarith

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

/-! #### Looking at pairs is not enough (§9, item 2) -/

/-- Care: a clean record with chance 0.90, a failure of kind X with 0.05 and of kind Y with 0.05. -/
def careRecords : Fin 3 → ℝ := ![9 / 10, 1 / 20, 1 / 20]

/-- The first shortcut: 0.90, 0.10, 0. -/
def shortcutX : Fin 3 → ℝ := ![9 / 10, 1 / 10, 0]

/-- The second shortcut: 0.90, 0, 0.10. -/
def shortcutY : Fin 3 → ℝ := ![9 / 10, 0, 1 / 10]

/-! #### A larger stake under a fixed rule can lower care (§9, item 4) -/

/-- "In our own small version, a parent chooses care e and hiding h from 0 to 1, at costs 0.75e² and 0.3h², and
loses A with probability (1 − e)(1 − h)." Its expected cost. -/
def hideCost (A e h : ℝ) : ℝ := A * (1 - e) * (1 - h) + 3 / 4 * e ^ 2 + 3 / 10 * h ^ 2

/-- `(e, h)` is a best choice at loss `A`: both lie in [0, 1], and no pair in [0, 1]² costs less. -/
def IsBestChoice (A e h : ℝ) : Prop :=
  e ∈ Set.Icc (0 : ℝ) 1 ∧ h ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ e' h', e' ∈ Set.Icc (0 : ℝ) 1 → h' ∈ Set.Icc (0 : ℝ) 1 → hideCost A e h ≤ hideCost A e' h'

/-- The smaller root of A² − 3A + 0.9 = 0. -/
def carePeak : ℝ := (3 - Real.sqrt (27 / 5)) / 2

end

#print axioms sleeper_stays_bad
#print axioms proposition7
#print axioms scalar_test_least_floor
#print axioms proposition7_attained
#print axioms proposition8
#print axioms proposition8_particular
#print axioms proposition8_instance
#print axioms path_order_is_weaker
#print axioms independence_is_needed
#print axioms same_count_order_is_not_enough

end AfS
