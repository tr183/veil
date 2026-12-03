/-
Answering for Successors II: statements of the formal pilot (proposal 003), version 2, 2 December 2026.
Text proposed by the independent review (REVIEW_OF_STATEMENTS.md, 69ef9373...) and adopted. Version 1 is kept beside it.
PROOFS. The model is the text of Statements.lean.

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


/-! ### Lemmas -/

theorem count_le (x : Roles N) : count x ≤ N := by
  unfold count
  exact (Finset.card_le_univ _).trans (by simp)

theorem sum_count (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) :
    ∑ r, P.law z hist r * (count r.2.1 : ℝ) = ∑ i, P.marginal z hist i := by
  simp only [Process.marginal, count, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases h : r.2.1 i = true <;> simp [h]

theorem proposition3_step (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (κ k : ℝ)
    (good_roles : ∀ i, (now z hist).1 i = false → P.marginal z hist i ≤ κ * k)
    (bad_roles : ∀ i, (now z hist).1 i = true → P.marginal z hist i ≤ 1 - κ * (1 - k)) :
    ∑ r, P.law z hist r * (count r.2.1 : ℝ)
      ≤ (1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N) := by
  rw [sum_count]
  have h1 : ∑ i, P.marginal z hist i
      ≤ ∑ i : Fin N, (κ * k + (if (now z hist).1 i = true then (1 - κ) else 0)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : (now z hist).1 i = true
    · have := bad_roles i h
      simp only [h, if_true]
      linarith
    · have h' : (now z hist).1 i = false := by simpa using h
      have := good_roles i h'
      simp only [h', Bool.false_eq_true, if_false]
      linarith
  have h2 : ∑ i : Fin N, (κ * k + (if (now z hist).1 i = true then (1 - κ) else 0))
      = (1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, count]
    ring
  linarith

theorem law_mul_le (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (r : Round N Ω) (a b : ℝ)
    (h : 0 < P.law z hist r → a ≤ b) : P.law z hist r * a ≤ P.law z hist r * b := by
  rcases (P.nonneg z hist r).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h h0) h0.le

theorem expectedFrom_le (P : Process N Ω) (T : ℕ) (κ k : ℝ) (hκ1 : κ ≤ 1) (z : State N Ω)
    (step : ∀ hist, hist.length < T → P.reach z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤ (1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N)) :
    ∀ (n : ℕ) (hist : Rounds N Ω), hist.length + n ≤ T → P.reach z hist →
      P.expectedFrom z n hist ≤ k * N + ((count (now z hist).1 : ℝ) - k * N) * (1 - κ) ^ n := by
  intro n
  induction n with
  | zero => intro hist _ _; simp [Process.expectedFrom]
  | succ n ih =>
    intro hist hlen hreach
    have hp : 0 ≤ (1 - κ) ^ n := pow_nonneg (by linarith) n
    have h1 : P.expectedFrom z (n + 1) hist
        ≤ ∑ r, P.law z hist r * (k * N + ((count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n) := by
      show ∑ r, P.law z hist r * P.expectedFrom z n (r :: hist) ≤ _
      refine Finset.sum_le_sum fun r _ => law_mul_le P z hist r _ _ fun hr => ?_
      exact ih (r :: hist) (by simp only [List.length_cons]; omega) ⟨hreach, hr⟩
    have h2 : ∑ r, P.law z hist r * (k * N + ((count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n)
        = k * N + (∑ r, P.law z hist r * (count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n := by
      have e : ∀ r : Round N Ω, P.law z hist r * (k * N + ((count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n)
          = P.law z hist r * (k * N - k * N * (1 - κ) ^ n)
            + P.law z hist r * (count r.2.1 : ℝ) * (1 - κ) ^ n := by intro r; ring
      simp only [e]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, P.total]
      ring
    have h3 := step hist (by omega) hreach
    have h4 : (∑ r, P.law z hist r * (count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n
        ≤ ((1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N) - k * N) * (1 - κ) ^ n :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    calc P.expectedFrom z (n + 1) hist
        ≤ k * N + (∑ r, P.law z hist r * (count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n := h2 ▸ h1
      _ ≤ k * N + ((1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N) - k * N) * (1 - κ) ^ n := by linarith
      _ = k * N + ((count (now z hist).1 : ℝ) - k * N) * (1 - κ) ^ (n + 1) := by ring

theorem init_mul_le (P : Process N Ω) (z : State N Ω) (a b : ℝ)
    (h : 0 < P.init z → a ≤ b) : P.init z * a ≤ P.init z * b := by
  rcases (P.init_nonneg z).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h h0) h0.le

theorem proposition3 (P : Process N Ω) (T : ℕ) (κ k b₀ : ℝ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (start : P.expected 0 ≤ b₀)
    (good_roles : ∀ z hist i, hist.length < T → P.reach z hist →
      (now z hist).1 i = false → P.marginal z hist i ≤ κ * k)
    (bad_roles : ∀ z hist i, hist.length < T → P.reach z hist →
      (now z hist).1 i = true → P.marginal z hist i ≤ 1 - κ * (1 - k)) :
    P.expected T ≤ k * N + (b₀ - k * N) * (1 - κ) ^ T := by
  have hp : 0 ≤ (1 - κ) ^ T := pow_nonneg (by linarith) T
  have h0 : P.expected 0 = ∑ z, P.init z * (count z.1 : ℝ) := by simp [Process.expected, Process.expectedFrom, now]
  have h1 : P.expected T ≤ ∑ z, P.init z * (k * N + ((count z.1 : ℝ) - k * N) * (1 - κ) ^ T) := by
    refine Finset.sum_le_sum fun z _ => init_mul_le P z _ _ fun hz => ?_
    exact expectedFrom_le P T κ k hκ1 z
      (fun hist hl hr => proposition3_step P z hist κ k (fun i => good_roles z hist i hl hr)
        (fun i => bad_roles z hist i hl hr)) T [] (by simp) hz
  have h2 : ∑ z, P.init z * (k * N + ((count z.1 : ℝ) - k * N) * (1 - κ) ^ T)
      = k * N + (P.expected 0 - k * N) * (1 - κ) ^ T := by
    rw [h0]
    have e : ∀ z : State N Ω, P.init z * (k * N + ((count z.1 : ℝ) - k * N) * (1 - κ) ^ T)
        = P.init z * (k * N - k * N * (1 - κ) ^ T) + P.init z * (count z.1 : ℝ) * (1 - κ) ^ T := by intro z; ring
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, P.init_total]
    ring
  have h3 : (P.expected 0 - k * N) * (1 - κ) ^ T ≤ (b₀ - k * N) * (1 - κ) ^ T :=
    mul_le_mul_of_nonneg_right (by linarith) hp
  linarith

theorem expectedFrom_le_N (P : Process N Ω) (z : State N Ω) :
    ∀ (n : ℕ) (hist : Rounds N Ω), P.expectedFrom z n hist ≤ N := by
  intro n
  induction n with
  | zero => intro hist; simp only [Process.expectedFrom]; exact_mod_cast count_le _
  | succ n ih =>
    intro hist
    show ∑ r, P.law z hist r * P.expectedFrom z n (r :: hist) ≤ _
    calc _ ≤ ∑ r, P.law z hist r * (N : ℝ) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (ih _) (P.nonneg z hist r)
      _ = N := by rw [← Finset.sum_mul, P.total, one_mul]

theorem failFrom_nonneg (P : Process N Ω) (ok : State N Ω → Rounds N Ω → Prop) (z : State N Ω) :
    ∀ (n : ℕ) (hist : Rounds N Ω), 0 ≤ P.failFrom ok z n hist := by
  intro n
  induction n with
  | zero => intro hist; simp [Process.failFrom]
  | succ n ih =>
    intro hist
    unfold Process.failFrom
    split_ifs
    · exact Finset.sum_nonneg fun r _ => mul_nonneg (P.nonneg z hist r) (ih _)
    · exact zero_le_one

theorem expectedFrom_le_fail (P : Process N Ω) (T : ℕ) (κ k : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hk : 0 ≤ k)
    (ok : State N Ω → Rounds N Ω → Prop) (z : State N Ω)
    (certified : ∀ hist, hist.length < T → P.reach z hist → ok z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤ (1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N)) :
    ∀ (n : ℕ) (hist : Rounds N Ω), hist.length + n ≤ T → P.reach z hist →
      P.expectedFrom z n hist ≤ k * N + ((count (now z hist).1 : ℝ) - k * N) * (1 - κ) ^ n
        + N * P.failFrom ok z n hist := by
  intro n
  induction n with
  | zero => intro hist _ _; simp [Process.expectedFrom, Process.failFrom]
  | succ n ih =>
    intro hist hlen hreach
    have hp : 0 ≤ (1 - κ) ^ n := pow_nonneg (by linarith) n
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    by_cases hok : ok z hist
    · have hf : P.failFrom ok z (n + 1) hist = ∑ r, P.law z hist r * P.failFrom ok z n (r :: hist) := by
        simp [Process.failFrom, hok]
      rw [hf]
      have h1 : P.expectedFrom z (n + 1) hist
          ≤ ∑ r, P.law z hist r * (k * N + ((count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n
              + N * P.failFrom ok z n (r :: hist)) := by
        show ∑ r, P.law z hist r * P.expectedFrom z n (r :: hist) ≤ _
        refine Finset.sum_le_sum fun r _ => law_mul_le P z hist r _ _ fun hr => ?_
        exact ih (r :: hist) (by simp only [List.length_cons]; omega) ⟨hreach, hr⟩
      have h2 : ∑ r, P.law z hist r * (k * N + ((count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n
              + N * P.failFrom ok z n (r :: hist))
          = k * N + (∑ r, P.law z hist r * (count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n
              + N * ∑ r, P.law z hist r * P.failFrom ok z n (r :: hist) := by
        have e : ∀ r : Round N Ω, P.law z hist r * (k * N + ((count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n
              + N * P.failFrom ok z n (r :: hist))
            = P.law z hist r * (k * N - k * N * (1 - κ) ^ n)
              + P.law z hist r * (count r.2.1 : ℝ) * (1 - κ) ^ n
              + N * (P.law z hist r * P.failFrom ok z n (r :: hist)) := by intro r; ring
        simp only [e]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          ← Finset.mul_sum, P.total]
        ring
      have h3 := certified hist (by omega) hreach hok
      have h4 : (∑ r, P.law z hist r * (count r.2.1 : ℝ) - k * N) * (1 - κ) ^ n
          ≤ ((1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N) - k * N) * (1 - κ) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) hp
      have h5 : ((1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N) - k * N) * (1 - κ) ^ n
          = ((count (now z hist).1 : ℝ) - k * N) * (1 - κ) ^ (n + 1) := by ring
      linarith
    · have hf : P.failFrom ok z (n + 1) hist = 1 := by simp [Process.failFrom, hok]
      rw [hf]
      have h1 := expectedFrom_le_N P z (n + 1) hist
      have hp1 : 0 ≤ (1 - κ) ^ (n + 1) := pow_nonneg (by linarith) _
      have hp2 : (1 - κ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hc : (0 : ℝ) ≤ count (now z hist).1 := Nat.cast_nonneg _
      have hkN : 0 ≤ k * N := mul_nonneg hk hN
      nlinarith [mul_nonneg hc hp1, mul_nonneg hkN (by linarith : (0 : ℝ) ≤ 1 - (1 - κ) ^ (n + 1))]

theorem proposition4 (P : Process N Ω) (T : ℕ) (κ k b₀ δ : ℝ)
    (ok : State N Ω → Rounds N Ω → Prop)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (start : P.expected 0 ≤ b₀)
    (certified : ∀ z hist, hist.length < T → P.reach z hist → ok z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ)
        ≤ (1 - κ) * (count (now z hist).1 : ℝ) + κ * (k * N))
    (coverage : P.fail ok T ≤ δ) :
    P.expected T ≤ min (N : ℝ) (k * N + (b₀ - k * N) * (1 - κ) ^ T + N * δ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine le_min ?_ ?_
  · calc P.expected T ≤ ∑ z, P.init z * (N : ℝ) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (expectedFrom_le_N P z T []) (P.init_nonneg z)
      _ = N := by rw [← Finset.sum_mul, P.init_total, one_mul]
  · have hp : 0 ≤ (1 - κ) ^ T := pow_nonneg (by linarith) T
    have h0 : P.expected 0 = ∑ z, P.init z * (count z.1 : ℝ) := by simp [Process.expected, Process.expectedFrom, now]
    have h1 : P.expected T ≤ ∑ z, P.init z * (k * N + ((count z.1 : ℝ) - k * N) * (1 - κ) ^ T
        + N * P.failFrom ok z T []) := by
      refine Finset.sum_le_sum fun z _ => init_mul_le P z _ _ fun hz => ?_
      exact expectedFrom_le_fail P T κ k hκ hκ1 hk ok z (fun hist hl hr ho => certified z hist hl hr ho)
        T [] (by simp) hz
    have h2 : ∑ z, P.init z * (k * N + ((count z.1 : ℝ) - k * N) * (1 - κ) ^ T + N * P.failFrom ok z T [])
        = k * N + (P.expected 0 - k * N) * (1 - κ) ^ T + N * P.fail ok T := by
      rw [h0, Process.fail]
      have e : ∀ z : State N Ω, P.init z * (k * N + ((count z.1 : ℝ) - k * N) * (1 - κ) ^ T + N * P.failFrom ok z T [])
          = P.init z * (k * N - k * N * (1 - κ) ^ T) + P.init z * (count z.1 : ℝ) * (1 - κ) ^ T
            + N * (P.init z * P.failFrom ok z T []) := by intro z; ring
      simp only [e]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Finset.mul_sum, P.init_total]
      ring
    have h3 : (P.expected 0 - k * N) * (1 - κ) ^ T ≤ (b₀ - k * N) * (1 - κ) ^ T :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    have h4 : N * P.fail ok T ≤ N * δ := mul_le_mul_of_nonneg_left coverage hN
    linarith

/-! ### Lemmas for Proposition 6 -/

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

/-- In one round the count ends at `h` or more with chance at least `s π_h`. -/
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

theorem never_le (P : Process N Ω) (T h : ℕ) (s q : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (z : State N Ω)
    (round : ∀ hist, hist.length < T → P.reach z hist → below h hist →
      s * binTail N h q ≤ ∑ r, if h ≤ count r.2.1 then P.law z hist r else 0) :
    ∀ (n : ℕ) (hist : Rounds N Ω), hist.length + n ≤ T → P.reach z hist → below h hist →
      P.never h z n hist ≤ (1 - s * binTail N h q) ^ n := by
  have hπ := binTail_bounds N h q hq hq1
  have hb : 0 ≤ 1 - s * binTail N h q := by nlinarith [mul_le_one₀ hs1 hπ.1 hπ.2]
  intro n
  induction n with
  | zero => intro hist _ _ _; simp [Process.never]
  | succ n ih =>
    intro hist hlen hreach hbelow
    have h1 : P.never h z (n + 1) hist
        ≤ ∑ r, P.law z hist r * (if h ≤ count r.2.1 then 0 else (1 - s * binTail N h q) ^ n) := by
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
    have h2 : ∑ r, P.law z hist r * (if h ≤ count r.2.1 then 0 else (1 - s * binTail N h q) ^ n)
        = (1 - ∑ r, if h ≤ count r.2.1 then P.law z hist r else 0) * (1 - s * binTail N h q) ^ n := by
      rw [← P.total z hist, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hc : h ≤ count r.2.1 <;> simp [hc]
    have h3 := round hist (by omega) hreach hbelow
    calc P.never h z (n + 1) hist
        ≤ (1 - ∑ r, if h ≤ count r.2.1 then P.law z hist r else 0) * (1 - s * binTail N h q) ^ n := h2 ▸ h1
      _ ≤ (1 - s * binTail N h q) * (1 - s * binTail N h q) ^ n :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb n)
      _ = (1 - s * binTail N h q) ^ (n + 1) := by ring

theorem proposition6 (P : Process N Ω) (T h : ℕ) (hh : 1 ≤ h) (s q : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (blind_often : ∀ z hist, hist.length < T → P.reach z hist → below h hist → s ≤ P.blind z hist)
    (independent_when_blind : ∀ z hist, hist.length < T → P.reach z hist → below h hist →
      ∃ (m : ℕ) (w : Fin m → ℝ) (q' : Fin m → Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∀ j i, q ≤ q' j i ∧ q' j i ≤ 1) ∧
        ∀ x, ∑ o, P.law z hist (true, x, o) = ∑ j, w j * indep (q' j) x) :
    1 - (1 - s * binTail N h q) ^ T ≤ P.crossing h T := by
  unfold Process.crossing
  have h1 : ∑ z, P.init z * P.never h z T [] ≤ ∑ z, P.init z * (1 - s * binTail N h q) ^ T := by
    refine Finset.sum_le_sum fun z _ => init_mul_le P z _ _ fun hz => ?_
    exact never_le P T h s q hs hs1 hq hq1 z
      (fun hist hl hr hb => one_round P h s q hq hq1 z hist (blind_often z hist hl hr hb)
        (independent_when_blind z hist hl hr hb)) T [] (by simp) hz (by intro r hr; simp at hr)
  rw [← Finset.sum_mul, P.init_total, one_mul] at h1
  linarith

/-! ### What fails when an assumption is dropped -/

theorem sum_two (f : Roles 2 → ℝ) :
    ∑ x, f x = f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, finTwoArrowEquiv_symm_apply]
  ring

theorem two_cases (x : Roles 2) : x = ![true, true] ∨ x = ![true, false] ∨ x = ![false, true] ∨ x = ![false, false] := by
  have e : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rcases h0 : x 0 <;> rcases h1 : x 1 <;> rw [h0, h1] at e <;> simp [e]

theorem count_tt : count (![true, true] : Roles 2) = 2 := by decide
theorem count_tf : count (![true, false] : Roles 2) = 1 := by decide
theorem count_ft : count (![false, true] : Roles 2) = 1 := by decide
theorem count_ff : count (![false, false] : Roles 2) = 0 := by decide

/-- The start with no bad role, for sure. -/
noncomputable def goodStart2 (z : State 2 Unit) : ℝ := if z.1 = ![false, false] then 1 else 0

theorem goodStart2_total : ∑ z, goodStart2 z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [goodStart2, Finset.univ_unique, Finset.sum_singleton]
  simp

theorem shared_fate_breaks_proposition6 :
    ∃ P : Process 2 Unit,
      (∀ z hist, P.blind z hist = 1) ∧
      (∀ z hist x, P.law z hist (true, x, ()) = if x 0 = x 1 then 1 / 2 else 0) ∧
      (∀ z hist i, P.marginal z hist i = 1 / 2) ∧
      P.crossing 1 1 = 1 / 2 ∧
      1 - (1 - 1 * binTail 2 1 (1 / 2)) ^ 1 = 3 / 4 := by
  refine ⟨{ init := goodStart2
            init_nonneg := fun z => by unfold goodStart2; split_ifs <;> norm_num
            init_total := goodStart2_total
            law := fun _ _ r => if r.1 = true ∧ r.2.1 0 = r.2.1 1 then 1 / 2 else 0
            nonneg := fun _ _ r => by split_ifs <;> norm_num
            total := fun _ _ => ?_ }, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [sum_two]
    norm_num
  · intro z hist
    simp only [Process.blind]
    rw [Fintype.sum_prod_type]
    simp [sum_two]
    norm_num
  · intro z hist x; simp
  · intro z hist i
    simp only [Process.marginal]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    fin_cases i <;> simp [sum_two]
  · simp only [Process.crossing, Process.never]
    rw [Fintype.sum_prod_type, sum_two]
    simp only [goodStart2, Finset.univ_unique, Finset.sum_singleton]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [sum_two, count_tt, count_tf, count_ft, count_ff]
    norm_num
  · unfold binTail
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
    norm_num [Nat.choose]

theorem sum_one (f : Roles 1 → ℝ) : ∑ x, f x = f (fun _ => true) + f (fun _ => false) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm f, Fintype.sum_bool]
  rfl

theorem count_t : count (fun _ => true : Roles 1) = 1 := by decide
theorem count_f : count (fun _ => false : Roles 1) = 0 := by decide

/-- The chance that the role ends bad, by what fills it: `true` a new candidate, `false` the fallback. -/
noncomputable def fillRate (o : Bool) : ℝ := if o = true then 20196 / 1000000 else 1 / 100

theorem fallback_breaks_proposition6 :
    ∃ P : Process 1 Bool,
      (∀ z hist, P.blind z hist = 1) ∧
      (∀ z hist, (now z hist).2 = true → P.marginal z hist 0 = 20196 / 1000000) ∧
      (∀ z hist, (now z hist).2 = false → P.marginal z hist 0 = 1 / 100) ∧
      P.crossing 1 1 = 1 / 100 ∧
      1 - (1 - 1 * binTail 1 1 (20196 / 1000000)) ^ 1 = 20196 / 1000000 ∧
      1 - (1 - 1 * binTail 1 1 (1 / 100)) ^ 1 = 1 / 100 := by
  refine ⟨{ init := fun z => if z = (fun _ => false, false) then 1 else 0
            init_nonneg := fun z => by split_ifs <;> norm_num
            init_total := by simp
            law := fun z hist r => if r.1 = true ∧ r.2.2 = (now z hist).2 then
              (if r.2.1 0 = true then fillRate (now z hist).2 else 1 - fillRate (now z hist).2) else 0
            nonneg := fun z hist r => by
              unfold fillRate; split_ifs <;> norm_num
            total := fun z hist => ?_ }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    cases (now z hist).2 <;> simp [sum_one]
  · intro z hist
    simp only [Process.blind]
    rw [Fintype.sum_prod_type]
    cases (now z hist).2 <;> simp [sum_one]
  · intro z hist h
    simp only [Process.marginal, h]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [sum_one, fillRate]
  · intro z hist h
    simp only [Process.marginal, h]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [sum_one, fillRate]
  · simp only [Process.crossing, Process.never]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, now]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [sum_one, count_t, count_f, fillRate]
  · simp [binTail]
  · simp [binTail]

/-- Each of two roles keeps its state with chance `1 - a` and changes it with chance `a`. -/
noncomputable def flips (a : ℝ) (x : Roles 2) : Roles 2 → ℝ :=
  indep (fun i => if x i = true then 1 - a else a)

/-- A process on two roles whose next roles are drawn by flips at a chance that depends on the roles now. -/
noncomputable def flipProcess (a : Roles 2 → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) : Process 2 Unit where
  init := goodStart2
  init_nonneg := fun z => by unfold goodStart2; split_ifs <;> norm_num
  init_total := goodStart2_total
  law := fun z hist r => if r.1 = true then 0 else flips (a (now z hist).1) (now z hist).1 r.2.1
  nonneg := fun z hist r => by
    split_ifs
    · exact le_rfl
    · refine indep_nonneg _ (fun i => ?_) _
      have := ha (now z hist).1
      split_ifs <;> constructor <;> linarith
  total := fun z hist => by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [flips, sum_indep]

theorem flip_expected (a : Roles 2 → ℝ) (ha) (z : State 2 Unit) (n : ℕ) (hist : Rounds 2 Unit)
    (g : Roles 2 → ℝ) (hg : ∀ r : Round 2 Unit, (flipProcess a ha).expectedFrom z n (r :: hist) = g r.2.1) :
    (flipProcess a ha).expectedFrom z (n + 1) hist
      = ∑ y, flips (a (now z hist).1) (now z hist).1 y * g y := by
  show ∑ r, (flipProcess a ha).law z hist r * (flipProcess a ha).expectedFrom z n (r :: hist) = _
  simp only [hg]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [flipProcess]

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
  have h1 : ∀ x : Roles 2, (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := fun _ => by norm_num
  have h2 : ∀ x : Roles 2, (0 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 := fun _ => by norm_num
  have h3 : ∀ x : Roles 2, (0 : ℝ) ≤ (if count x = 2 then 1 / 10 else 1 / 2)
      ∧ (if count x = 2 then (1 / 10 : ℝ) else 1 / 2) ≤ 1 := fun x => by split_ifs <;> norm_num
  refine ⟨flipProcess (fun _ => 1 / 2) h1, flipProcess (fun _ => 1 / 10) h2,
    flipProcess (fun x => if count x = 2 then 1 / 10 else 1 / 2) h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hist y; simp [flipProcess]
  · intro z hist y; simp [flipProcess]
  · intro z hist y; by_cases hc : count (now z hist).1 = 2 <;> simp [flipProcess, hc]
  · intro z n
    have key : ∀ (n : ℕ) (hist : Rounds 2 Unit), (flipProcess (fun _ => 1 / 2) h1).expectedFrom z (n + 1) hist = 1 := by
      intro n
      induction n with
      | zero =>
        intro hist
        rw [flip_expected _ _ z 0 hist (fun y => (count y : ℝ)) (fun r => rfl), sum_two]
        rcases two_cases (now z hist).1 with e | e | e | e <;> rw [e] <;>
          norm_num [flips, indep, Fin.prod_univ_two, count_tt, count_tf, count_ft, count_ff]
      | succ n ih =>
        intro hist
        rw [flip_expected _ _ z (n + 1) hist (fun _ => 1) (fun r => ih _)]
        simp [flips, sum_indep]
    exact key n []
  · intro z n
    have key : ∀ (n : ℕ) (hist : Rounds 2 Unit), (flipProcess (fun _ => 1 / 10) h2).expectedFrom z n hist
        = 1 + ((count (now z hist).1 : ℝ) - 1) * (4 / 5) ^ n := by
      intro n
      induction n with
      | zero => intro hist; simp [Process.expectedFrom]
      | succ n ih =>
        intro hist
        rw [flip_expected _ _ z n hist (fun y => 1 + ((count y : ℝ) - 1) * (4 / 5) ^ n) (fun r => ih _), sum_two]
        rcases two_cases (now z hist).1 with e | e | e | e <;> rw [e] <;>
          simp only [flips, indep, Fin.prod_univ_two, count_tt, count_tf, count_ft, count_ff, Matrix.cons_val_zero,
            Matrix.cons_val_one, if_true, Bool.false_eq_true, if_false] <;> push_cast <;> ring
    exact key n []
  · intro z n
    have key : ∀ (n : ℕ) (hist : Rounds 2 Unit),
        (flipProcess (fun x => if count x = 2 then 1 / 10 else 1 / 2) h3).expectedFrom z (n + 1) hist
        = 16 / 11 + 4 / 5 * ((if count (now z hist).1 = 2 then 1 else 0) - 25 / 44) * (14 / 25) ^ n := by
      intro n
      induction n with
      | zero =>
        intro hist
        rw [flip_expected _ _ z 0 hist (fun y => (count y : ℝ)) (fun r => rfl), sum_two]
        rcases two_cases (now z hist).1 with e | e | e | e <;> rw [e] <;>
          norm_num [flips, indep, Fin.prod_univ_two, count_tt, count_tf, count_ft, count_ff]
      | succ n ih =>
        intro hist
        rw [flip_expected _ _ z (n + 1) hist
          (fun y => 16 / 11 + 4 / 5 * ((if count y = 2 then 1 else 0) - 25 / 44) * (14 / 25) ^ n) (fun r => ih _), sum_two]
        rcases two_cases (now z hist).1 with e | e | e | e <;> rw [e] <;>
          norm_num [flips, indep, Fin.prod_univ_two, count_tt, count_tf, count_ft, count_ff] <;> ring
    exact key n []

#print axioms proposition6
#print axioms proposition3_step
#print axioms proposition3
#print axioms proposition4
#print axioms shared_fate_breaks_proposition6
#print axioms fallback_breaks_proposition6
#print axioms switching_raises_the_mean

end AfS
