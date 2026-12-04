/-
Answering for Successors II: proofs of milestone 2 (a certificate checker), 2 December 2026.
The model is the text of milestone 1 (Statements.lean, reviewed in REVIEW_OF_STATEMENTS.md, 69ef9373...). The statements
are those of Statements_M2_final.lean, word for word (build_m2_final.py).
PROOFS.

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

/-- A function affine in one variable is at most the larger of its values at the ends. -/
theorem affine_le {a b l u t M : ℝ} (hl : l ≤ t) (hu : t ≤ u) (h1 : a + b * l ≤ M) (h2 : a + b * u ≤ M) :
    a + b * t ≤ M := by
  rcases le_total 0 b with hb | hb
  · nlinarith
  · nlinarith

/-- Affine in each coordinate: changing coordinate `i` gives an affine function. -/
def AffineEach (f : Rates ℝ → ℝ) : Prop := ∀ (v : Rates ℝ) (i : Fin 6), ∃ a b : ℝ, ∀ t, f (Function.update v i t) = a + b * t

theorem corner_bound (f : Rates ℝ → ℝ) (hf : AffineEach f) (lo hi : Rates ℝ) (M : ℝ)
    (hc : ∀ c : Fin 6 → Bool, f (fun i => if c i = true then hi i else lo i) ≤ M)
    (v : Rates ℝ) (hv : ∀ i, lo i ≤ v i ∧ v i ≤ hi i) : f v ≤ M := by
  -- points whose coordinates below `n` are free in the box and whose other coordinates are ends
  have key : ∀ (S : Finset (Fin 6)) (w : Rates ℝ), (∀ i, lo i ≤ w i ∧ w i ≤ hi i) →
      (∀ i, i ∉ S → w i = lo i ∨ w i = hi i) → f w ≤ M := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro w _ hw
      classical
      have e : w = fun i => if (decide (w i = hi i)) = true then hi i else lo i := by
        funext i
        by_cases h : w i = hi i
        · simp [h]
        · rcases hw i (by simp) with h' | h'
          · simp only [h, decide_false, Bool.false_eq_true, if_false]; exact h'
          · exact absurd h' h
      rw [e]; exact hc _
    | insert j S hj ih =>
      intro w hb hw
      obtain ⟨a, b, hab⟩ := hf w j
      have hend : ∀ t, (t = lo j ∨ t = hi j) → f (Function.update w j t) ≤ M := by
        intro t ht
        have hlh : lo j ≤ hi j := (hb j).1.trans (hb j).2
        refine ih _ (fun i => ?_) (fun i hi' => ?_)
        · by_cases h : i = j
          · subst h; rcases ht with ht | ht <;> simp [ht, hlh]
          · simp [h, hb i]
        · by_cases h : i = j
          · subst h; simpa using ht
          · simp only [Function.update_of_ne h]
            exact hw i (by simp [h, hi'])
      have h1 := hend _ (Or.inl rfl)
      have h2 := hend _ (Or.inr rfl)
      rw [hab] at h1 h2
      have h3 := affine_le (hb j).1 (hb j).2 h1 h2
      rw [← hab, Function.update_eq_self] at h3
      exact h3
  exact key Finset.univ v hv (fun i h => absurd (Finset.mem_univ i) h)

theorem badNext_affine (x : Bool) : AffineEach (badNext x) := by
  intro v i
  refine ⟨badNext x (Function.update v i 0), badNext x (Function.update v i 1) - badNext x (Function.update v i 0), fun t => ?_⟩
  cases x <;> fin_cases i <;> simp [badNext, lifecycle, candBad, Function.update] <;> ring

theorem workNext_affine (w : ℝ) (x : Bool) : AffineEach (fun v => - workNext w x v) := by
  intro v i
  refine ⟨- workNext w x (Function.update v i 0), - workNext w x (Function.update v i 1) + workNext w x (Function.update v i 0), fun t => ?_⟩
  cases x <;> fin_cases i <;> simp [workNext, candBad, Function.update] <;> ring

theorem badNext_cast (x : Bool) (v : Rates ℚ) : ((badNext x v : ℚ) : ℝ) = badNext x (fun i => (v i : ℝ)) := by
  cases x <;> simp [badNext, lifecycle, candBad]

theorem workNext_cast (w : ℚ) (x : Bool) (v : Rates ℚ) :
    ((workNext w x v : ℚ) : ℝ) = workNext (w : ℝ) x (fun i => (v i : ℝ)) := by
  cases x <;> simp [workNext, candBad]

theorem corner_cast (C : Cert) (c : Fin 6 → Bool) :
    (fun i => ((C.corner c i : ℚ) : ℝ)) = fun i => if c i = true then (C.hi i : ℝ) else (C.lo i : ℝ) := by
  funext i; by_cases h : c i = true <;> simp [Cert.corner, h]

/-- **Acceptance is sound for every rate in the box,** and not only at the corners. -/
theorem check_sound (C : Cert) (h : C.check = true) (v : Rates ℝ) (hv : C.inBox v) :
    badNext false v ≤ C.κ * C.k ∧ badNext true v ≤ 1 - C.κ * (1 - C.k) ∧
    (C.W0 : ℝ) ≤ workNext (C.w : ℝ) false v ∧ (C.W1 : ℝ) ≤ workNext (C.w : ℝ) true v := by
  have hV : C.Valid := by simpa [Cert.check] using h
  obtain ⟨_, _, hc⟩ := hV
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine corner_bound _ (badNext_affine false) (fun i => (C.lo i : ℝ)) (fun i => (C.hi i : ℝ)) _ (fun c => ?_) v hv
    rw [← corner_cast, ← badNext_cast]; exact_mod_cast (hc c).1
  · refine corner_bound _ (badNext_affine true) (fun i => (C.lo i : ℝ)) (fun i => (C.hi i : ℝ)) _ (fun c => ?_) v hv
    rw [← corner_cast, ← badNext_cast]; exact_mod_cast (hc c).2.1
  · have := corner_bound _ (workNext_affine (C.w : ℝ) false) (fun i => (C.lo i : ℝ)) (fun i => (C.hi i : ℝ)) (-(C.W0 : ℝ)) (fun c => ?_) v hv
    · linarith
    · rw [← corner_cast, ← workNext_cast]; have := (hc c).2.2.1
      exact neg_le_neg (by exact_mod_cast this)
  · have := corner_bound _ (workNext_affine (C.w : ℝ) true) (fun i => (C.lo i : ℝ)) (fun i => (C.hi i : ℝ)) (-(C.W1 : ℝ)) (fun c => ?_) v hv
    · linarith
    · rw [← corner_cast, ← workNext_cast]; have := (hc c).2.2.2
      exact neg_le_neg (by exact_mod_cast this)

/-- **What an accepted certificate buys for the count.** Suppose that on every reachable history every role
ends the next round bad with a chance at most `badNext` at SOME rates in the box, which may differ between
roles and histories and may depend on everything that has happened. Then the bound of Proposition 3 holds. -/
theorem accepted_count (C : Cert) (h : C.check = true) (P : Process N Ω) (T : ℕ) (b₀ : ℝ)
    (start : P.expected 0 ≤ b₀)
    (rates : ∀ z hist i, hist.length < T → P.reach z hist →
      ∃ v : Rates ℝ, C.inBox v ∧ P.marginal z hist i ≤ badNext ((now z hist).1 i) v) :
    P.expected T ≤ C.k * N + (b₀ - C.k * N) * (1 - C.κ) ^ T := by
  have hV : C.Valid := by simpa [Cert.check] using h
  obtain ⟨_, ⟨hκ, hκ1, hk, hk1, _⟩, _⟩ := hV
  refine proposition3 P T (C.κ : ℝ) (C.k : ℝ) b₀ (by exact_mod_cast hκ) (by exact_mod_cast hκ1)
    (by exact_mod_cast hk) (by exact_mod_cast hk1) start ?_ ?_
  · intro z hist i hl hr hx
    obtain ⟨v, hv, hm⟩ := rates z hist i hl hr
    rw [hx] at hm
    exact hm.trans (check_sound C h v hv).1
  · intro z hist i hl hr hx
    obtain ⟨v, hv, hm⟩ := rates z hist i hl hr
    rw [hx] at hm
    exact hm.trans (check_sound C h v hv).2.1

/-- Expected value, `n` rounds from now, of a quantity `g` that may depend on the whole history. -/
def Process.meanFrom (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) :
    ℕ → Rounds N Ω → ℝ
  | 0, hist => g z hist
  | n + 1, hist => ∑ r, P.law z hist r * P.meanFrom g z n (r :: hist)

/-- Expected value of `g` after `T` rounds. -/
def Process.mean (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (T : ℕ) : ℝ :=
  ∑ z, P.init z * P.meanFrom g z T []

theorem role_split (x : Roles N) (a b : ℝ) :
    ∑ i, (if x i = true then b else a) = N * a - (a - b) * count x := by
  have e : ∀ i, (if x i = true then b else a) = a + (if x i = true then (b - a) else 0) := by
    intro i; by_cases h : x i = true <;> simp [h]
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, count]
  ring

theorem meanFrom_ge (P : Process N Ω) (T : ℕ) (a b : ℝ) (g : State N Ω → Rounds N Ω → ℝ) (z : State N Ω)
    (hg : ∀ hist, hist.length = T → P.reach z hist → N * a - (a - b) * count (now z hist).1 ≤ g z hist) :
    ∀ (n : ℕ) (hist : Rounds N Ω), hist.length + n = T → P.reach z hist →
      N * a - (a - b) * P.expectedFrom z n hist ≤ P.meanFrom g z n hist := by
  intro n
  induction n with
  | zero => intro hist hl hr; simpa [Process.expectedFrom, Process.meanFrom] using hg hist (by simpa using hl) hr
  | succ n ih =>
    intro hist hl hr
    show N * a - (a - b) * ∑ r, P.law z hist r * P.expectedFrom z n (r :: hist)
      ≤ ∑ r, P.law z hist r * P.meanFrom g z n (r :: hist)
    have h1 : ∑ r, P.law z hist r * (N * a - (a - b) * P.expectedFrom z n (r :: hist))
        ≤ ∑ r, P.law z hist r * P.meanFrom g z n (r :: hist) := by
      refine Finset.sum_le_sum fun r _ => law_mul_le P z hist r _ _ fun h => ?_
      exact ih (r :: hist) (by simp only [List.length_cons]; omega) ⟨hr, h⟩
    have h2 : ∑ r, P.law z hist r * (N * a - (a - b) * P.expectedFrom z n (r :: hist))
        = N * a - (a - b) * ∑ r, P.law z hist r * P.expectedFrom z n (r :: hist) := by
      have e : ∀ r : Round N Ω, P.law z hist r * (N * a - (a - b) * P.expectedFrom z n (r :: hist))
        = P.law z hist r * (N * a) - (a - b) * (P.law z hist r * P.expectedFrom z n (r :: hist)) := by intro r; ring
      simp only [e]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, P.total, one_mul]
    linarith

theorem mean_ge (P : Process N Ω) (T : ℕ) (a b : ℝ) (g : State N Ω → Rounds N Ω → ℝ)
    (hg : ∀ z hist, hist.length = T → P.reach z hist → N * a - (a - b) * count (now z hist).1 ≤ g z hist) :
    N * a - (a - b) * P.expected T ≤ P.mean g T := by
  have h1 : ∑ z, P.init z * (N * a - (a - b) * P.expectedFrom z T []) ≤ P.mean g T := by
    refine Finset.sum_le_sum fun z _ => init_mul_le P z _ _ fun hz => ?_
    exact meanFrom_ge P T a b g z (hg z) T [] (by simp) hz
  have h2 : ∑ z, P.init z * (N * a - (a - b) * P.expectedFrom z T []) = N * a - (a - b) * P.expected T := by
    have e : ∀ z : State N Ω, P.init z * (N * a - (a - b) * P.expectedFrom z T [])
      = P.init z * (N * a) - (a - b) * (P.init z * P.expectedFrom z T []) := by intro z; ring
    simp only [e, Process.expected]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, P.init_total, one_mul]
  linarith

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
  have hV : C.Valid := by simpa [Cert.check] using h
  have hW : (0 : ℝ) ≤ (C.W0 : ℝ) - C.W1 := sub_nonneg.2 (by exact_mod_cast hV.2.1.2.2.2.2.2.2)
  have h1 := accepted_count C h P T b₀ start rates
  have h2 := mean_ge P T (C.W0 : ℝ) (C.W1 : ℝ) work (fun z hist hl hr => by
    obtain ⟨v, hv, hw⟩ := works z hist hl hr
    rw [← role_split]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hw
    have hs := check_sound C h (v i) (hv i)
    by_cases hx : (now z hist).1 i = true
    · simp only [hx, if_true]; exact hs.2.2.2
    · have hx' : (now z hist).1 i = false := by simpa using hx
      simp only [hx', Bool.false_eq_true, if_false]; exact hs.2.2.1)
  have h3 := mul_le_mul_of_nonneg_left h1 hW
  linarith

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
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> norm_num [paperCert]

/-- The checker can say no: the same box with a floor of a tenth of that size is refused. -/
theorem paper_certificate_refused : ({ paperCert with k := 208501/336144670 } : Cert).check = false := by
  decide +kernel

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
  refine ⟨?_, ?_, ?_⟩ <;> cases x <;>
    simp [Fintype.sum_prod_type, eventLaw, endsBad, roleWork, coin, badNext, workNext, lifecycle, candBad] <;> ring

/-- The second form of (1), and the average over the kind of round: only the product of `d` and `1 - s` enters. -/
theorem lifecycle_forms {K : Type} [Field K] (x : Bool) (v : Rates K) (d : K) :
    lifecycle x v d = v 3 * v 4 + (1 - d * (1 - v 4) - v 3 * v 4) * candBad x v ∧
    badNext x v = lifecycle x v (v 2 * (1 - v 5)) := by
  constructor <;> cases x <;> simp only [badNext, lifecycle, candBad] <;> simp <;> ring

/-! ### Block B. The checker -/

/-- The corner that is worst for all four claims at once: μ, f, η and s at their upper ends, ν and d at their
lower ends. -/
def Cert.worst (C : Cert) : Rates ℚ := ![C.hi 0, C.lo 1, C.lo 2, C.hi 3, C.hi 4, C.hi 5]

theorem corner_inBox (C : Cert) (ho : ∀ i, 0 ≤ C.lo i ∧ C.lo i ≤ C.hi i ∧ C.hi i ≤ 1) (c : Fin 6 → Bool) :
    C.inBox (fun i => ((C.corner c i : ℚ) : ℝ)) := by
  intro i
  have h : (C.lo i : ℝ) ≤ C.hi i := by exact_mod_cast (ho i).2.1
  by_cases hc : c i = true <;> simp [Cert.corner, hc, h]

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
  constructor
  · intro h
    have hV : C.Valid := by simpa [Cert.check] using h
    exact ⟨hV.1, hV.2.1, fun v hv => check_sound C h v hv⟩
  · rintro ⟨h1, h2, h3⟩
    have hV : C.Valid := by
      refine ⟨h1, h2, fun c => ?_⟩
      have := h3 _ (corner_inBox C h1 c)
      rw [← badNext_cast, ← badNext_cast, ← workNext_cast, ← workNext_cast] at this
      exact_mod_cast this
    simpa [Cert.check] using hV

theorem life_mono {m m' d d' f f' e e' : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ m') (hm1 : m' ≤ 1)
    (hd0 : 0 ≤ d') (hd : d' ≤ d) (hd1 : d ≤ 1) (hf0 : 0 ≤ f) (hf : f ≤ f') (hf1 : f' ≤ 1)
    (he0 : 0 ≤ e) (he : e ≤ e') (he1 : e' ≤ 1) :
    m * (1 - d) + m * d * e + (1 - m) * f * e ≤ m' * (1 - d') + m' * d' * e' + (1 - m') * f' * e' := by
  have a1 : 0 ≤ m * (d - d') * (1 - e) := mul_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
  have a2 : 0 ≤ (1 - m) * (f' - f) * e := mul_nonneg (mul_nonneg (by linarith) (by linarith)) he0
  have a3 : 0 ≤ (m * d' + (1 - m) * f') * (e' - e) :=
    mul_nonneg (add_nonneg (mul_nonneg hm0 hd0) (mul_nonneg (by linarith) (by linarith))) (by linarith)
  have a4 : 0 ≤ (m' - m) * ((1 - d') * (1 - e') + e' * (1 - f')) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith)))
  nlinarith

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
  have hV : C.Valid := by simpa [Cert.check] using h
  have ho : ∀ j, (0 : ℝ) ≤ C.lo j ∧ (C.lo j : ℝ) ≤ C.hi j ∧ (C.hi j : ℝ) ≤ 1 := fun j =>
    ⟨by exact_mod_cast (hV.1 j).1, by exact_mod_cast (hV.1 j).2.1, by exact_mod_cast (hV.1 j).2.2⟩
  set s := P.blind z hist with hsdef
  let u : Rates ℝ := ![(C.hi 0 : ℝ), (C.lo 1 : ℝ), (C.lo 2 : ℝ), (C.hi 3 : ℝ), (C.hi 4 : ℝ), s]
  have hsum : P.marginal z hist i
      = (∑ y : State N Ω, if y.1 i = true then P.law z hist (true, y) else 0)
        + ∑ y : State N Ω, if y.1 i = true then P.law z hist (false, y) else 0 := by
    unfold Process.marginal
    rw [Fintype.sum_prod_type]
    simp
  have key : ∀ (x : Bool) (v : Rates ℝ), C.inBox v →
      lifecycle x v (v 2) ≤ lifecycle x u (u 2) ∧ lifecycle x v 0 ≤ lifecycle x u 0 := by
    intro x v hv
    have b0 := hv 0; have b1 := hv 1; have b2 := hv 2; have b3 := hv 3; have b4 := hv 4
    have o0 := ho 0; have o1 := ho 1; have o2 := ho 2; have o3 := ho 3; have o4 := ho 4
    have e0 : u 0 = C.hi 0 := rfl
    have e1 : u 1 = C.lo 1 := rfl
    have e2 : u 2 = C.lo 2 := rfl
    have e3 : u 3 = C.hi 3 := rfl
    have e4 : u 4 = C.hi 4 := rfl
    have hm : 0 ≤ candBad x v ∧ candBad x v ≤ candBad x u ∧ candBad x u ≤ 1 := by
      cases x <;> simp only [candBad] <;> simp only [e0, e1] <;> simp <;> refine ⟨?_, ?_, ?_⟩ <;> first | linarith | exact (hV.1 _).1
    unfold lifecycle
    rw [e2, e3, e4]
    constructor <;> apply life_mono <;> linarith [hm.1, hm.2.1, hm.2.2]
  have hb1 : s ≤ 1 := hs.2.trans (ho 5).2.2
  have hb0 : 0 ≤ s := (ho 5).1.trans hs.1
  refine ⟨u, fun j => ?_, rfl, ?_⟩
  · have oj := ho j
    fin_cases j <;> simp [u] <;> first | exact hs | exact_mod_cast (hV.1 _).2.1
  · have k1 := mul_le_mul_of_nonneg_left (key ((now z hist).1 i) vN hN).1 (by linarith : (0:ℝ) ≤ 1 - s)
    have k2 := mul_le_mul_of_nonneg_left (key ((now z hist).1 i) vB hB).2 hb0
    rw [hsum]
    have e5 : u 5 = s := rfl
    unfold badNext
    rw [e5]
    linarith

/-! ### Block C. Useful work of the process itself -/

/-- Useful work of the configurations that now fill the roles. `fell o i = true` means that, by the record `o`,
role `i` holds the fallback. -/
noncomputable def usefulWork (w : ℝ) (fell : Ω → Fin N → Bool) (y : State N Ω) : ℝ :=
  ∑ i, roleWork w (y.1 i) (fell y.2 i)

/-- Expected useful work of role `i` in the next round. -/
noncomputable def Process.roleMean (P : Process N Ω) (w : ℝ) (fell : Ω → Fin N → Bool) (z : State N Ω) (hist : Rounds N Ω)
    (i : Fin N) : ℝ := ∑ r, P.law z hist r * roleWork w (r.2.1 i) (fell r.2.2 i)

theorem meanFrom_succ (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) :
    ∀ (n : ℕ) (hist : Rounds N Ω),
      P.meanFrom g z (n + 1) hist = P.meanFrom (fun z h => ∑ r, P.law z h r * g z (r :: h)) z n hist := by
  intro n
  induction n with
  | zero => intro hist; rfl
  | succ n ih =>
    intro hist
    show ∑ r, P.law z hist r * P.meanFrom g z (n + 1) (r :: hist) = ∑ r, P.law z hist r * _
    exact Finset.sum_congr rfl fun r _ => by rw [ih]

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
  refine ⟨accepted_count C h P (T + 1) b₀ start fun z hist i hl hr => ?_, ?_⟩
  · obtain ⟨v, hv, hm, _⟩ := rates z hist i (by omega) hr
    exact ⟨v, hv, hm⟩
  · have e : P.mean (fun z hist => usefulWork (C.w : ℝ) fell (now z hist)) (T + 1)
        = P.mean (fun z hist => ∑ i, P.roleMean C.w fell z hist i) T := by
      unfold Process.mean
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [meanFrom_succ]
      congr 2
      funext z' hist
      simp only [usefulWork, Process.roleMean, Finset.mul_sum, now]
      rw [Finset.sum_comm]
    rw [e]
    refine accepted_work C h P T b₀ _ start (fun z hist i hl hr => ?_) fun z hist hl hr => ?_
    · obtain ⟨v, hv, hm, _⟩ := rates z hist i hl.le hr
      exact ⟨v, hv, hm⟩
    · choose v hv using fun i => rates z hist i hl.le hr
      exact ⟨v, fun i => (hv i).1, Finset.sum_le_sum fun i _ => (hv i).2.2⟩

omit [Fintype Ω] in
/-- **Useful work and the count in one run, with no probability.** A bad role does 0, a good role marked by
`fell` (on the fallback) does `w`, and any other good role 1. So the work is at least `w` times the number of
good roles, and at least the number of good roles less `1 - w` times the number of roles marked by `fell`. -/
theorem work_in_every_run (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (fell : Ω → Fin N → Bool) (y : State N Ω) :
    w * (N - count y.1) ≤ usefulWork w fell y ∧
    (N : ℝ) - count y.1 - (1 - w) * (Finset.univ.filter (fun i => fell y.2 i = true)).card
      ≤ usefulWork w fell y := by
  have hc : (count y.1 : ℝ) = ∑ i, (if y.1 i = true then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]; rfl
  have hf : ((Finset.univ.filter (fun i => fell y.2 i = true)).card : ℝ) = ∑ i, (if fell y.2 i = true then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
  have hN : (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
  constructor
  · rw [hc, hN, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold roleWork
    by_cases h1 : y.1 i = true <;> by_cases h2 : fell y.2 i = true <;> simp [h1, h2, hw1]
  · rw [hc, hf, hN, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold roleWork
    by_cases h1 : y.1 i = true <;> by_cases h2 : fell y.2 i = true <;> simp [h1, h2, hw1]

/-- Independent roles, each with a law `p i` of (bad, fell): what a function of one role averages to. -/
theorem prod_avg (p : Fin N → Bool × Bool → ℝ) (hp : ∀ i, ∑ a, p i a = 1) (j : Fin N) (g : Bool × Bool → ℝ) :
    ∑ y : State N (Fin N → Bool), (∏ i, p i (y.1 i, y.2 i)) * g (y.1 j, y.2 j) = ∑ a, p j a * g a := by
  have e1 : ∑ y : State N (Fin N → Bool), (∏ i, p i (y.1 i, y.2 i)) * g (y.1 j, y.2 j)
      = ∑ f : Fin N → Bool × Bool, (∏ i, p i (f i)) * g (f j) :=
    Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Bool) (fun _ => Bool)).symm _ _ (fun y => rfl)
  have e2 : ∀ f : Fin N → Bool × Bool, (∏ i, p i (f i)) * g (f j)
      = ∏ i, (p i (f i) * if i = j then g (f i) else 1) := by
    intro f; rw [Finset.prod_mul_distrib]; simp
  rw [e1]; simp only [e2]
  rw [← Fintype.prod_sum (fun i a => p i a * if i = j then g a else 1)]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi, hp]
  · simp

theorem prod_one (p : Fin N → Bool × Bool → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ y : State N (Fin N → Bool), ∏ i, p i (y.1 i, y.2 i) = 1 := by
  have e1 : ∑ y : State N (Fin N → Bool), ∏ i, p i (y.1 i, y.2 i) = ∑ f : Fin N → Bool × Bool, ∏ i, p i (f i) :=
    Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Bool) (fun _ => Bool)).symm _ _ (fun y => rfl)
  rw [e1, ← Fintype.prod_sum (fun i a => p i a)]
  simp [hp]

/-- The law of (bad, fell) for one role, given the kind of round. -/
noncomputable def endLaw (v : Rates ℝ) (b x : Bool) (a : Bool × Bool) : ℝ :=
  ∑ c : Bool, ∑ e : Bool, if (if a.2 = true then e else c) = a.1 then
    coin (candBad x v) c * coin (if c = true then (if b = true then 0 else v 2) else v 3) a.2 * coin (v 4) e else 0

/-- The hypotheses of `accepted_round` can be met at any rates, for any number of roles and any starting roles, held with certainty: there is a
process whose blind rounds have chance `v 5` and whose roles have exactly the chances and the work of the formulas. -/
theorem rates_realized (w : ℝ) (v : Rates ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (x₀ : Roles N) :
    ∃ (P : Process N (Fin N → Bool)), P.init (x₀, fun _ => false) = 1 ∧
      (∀ z hist, P.blind z hist = v 5) ∧
      (∀ z hist i, P.marginal z hist i = badNext ((now z hist).1 i) v) ∧
      (∀ z hist i, P.roleMean w (fun o => o) z hist i = workNext w ((now z hist).1 i) v) := by
  have hc : ∀ (p : ℝ) (b : Bool), 0 ≤ p → p ≤ 1 → 0 ≤ coin p b := by
    intro p b h0 h1; cases b <;> simp [coin] <;> linarith
  have hcand : ∀ x, 0 ≤ candBad x v ∧ candBad x v ≤ 1 := by
    intro x; cases x <;> simp [candBad] <;> constructor <;> linarith [(hv 0).1, (hv 0).2, (hv 1).1, (hv 1).2]
  have hsum : ∀ b x, ∑ a, endLaw v b x a = 1 := by
    intro b x; cases b <;> cases x <;> simp [Fintype.sum_prod_type, endLaw, coin, candBad] <;> ring
  have hnn : ∀ b x a, 0 ≤ endLaw v b x a := by
    intro b x a
    refine Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun e _ => ?_
    split_ifs <;> first
      | exact le_refl _
      | (refine mul_nonneg (mul_nonneg (hc _ _ (hcand x).1 (hcand x).2) (hc _ _ ?_ ?_)) (hc _ _ (hv 4).1 (hv 4).2) <;>
          first | exact le_refl _ | exact zero_le_one | exact (hv _).1 | exact (hv _).2)
  let P : Process N (Fin N → Bool) :=
    { init := fun z => if z = (x₀, fun _ => false) then 1 else 0
      init_nonneg := fun z => by split_ifs <;> norm_num
      init_total := by simp
      law := fun z hist r => coin (v 5) r.1 * ∏ i, endLaw v r.1 ((now z hist).1 i) (r.2.1 i, r.2.2 i)
      nonneg := fun z hist r => mul_nonneg (hc _ _ (hv 5).1 (hv 5).2) (Finset.prod_nonneg fun i _ => hnn _ _ _)
      total := fun z hist => by
        have h1 : ∀ b, ∑ y : State N (Fin N → Bool), ∏ i, endLaw v b ((now z hist).1 i) (y.1 i, y.2 i) = 1 := by
          intro b
          exact prod_one (fun i => endLaw v b ((now z hist).1 i)) (fun i => hsum _ _)
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, h1]
        simp [coin] }
  have avg : ∀ z hist j (g : Bool × Bool → ℝ), ∑ r, P.law z hist r * g (r.2.1 j, r.2.2 j)
      = ∑ b, coin (v 5) b * ∑ a, endLaw v b ((now z hist).1 j) a * g a := by
    intro z hist j g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← prod_avg (fun i => endLaw v b ((now z hist).1 i)) (fun i => hsum _ _) j g, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp only [P]; ring
  refine ⟨P, by simp [P], fun z hist => ?_, fun z hist i => ?_, fun z hist i => ?_⟩
  · have h1 : ∑ y : State N (Fin N → Bool), ∏ i, endLaw v true ((now z hist).1 i) (y.1 i, y.2 i) = 1 :=
      prod_one (fun i => endLaw v true ((now z hist).1 i)) (fun i => hsum _ _)
    show ∑ y, coin (v 5) true * _ = v 5
    rw [← Finset.mul_sum, h1]; simp [coin]
  · have h1 : P.marginal z hist i = ∑ r, P.law z hist r * (fun a : Bool × Bool => if a.1 = true then (1:ℝ) else 0) (r.2.1 i, r.2.2 i) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : r.2.1 i = true <;> simp [h]
    refine (h1.trans (avg z hist i (fun a : Bool × Bool => if a.1 = true then (1:ℝ) else 0))).trans ?_
    cases (now z hist).1 i <;> simp [Fintype.sum_prod_type, endLaw, coin, candBad, badNext, lifecycle] <;> ring
  · have h1 : P.roleMean w (fun o => o) z hist i = ∑ r, P.law z hist r * (fun a : Bool × Bool => roleWork w a.1 a.2) (r.2.1 i, r.2.2 i) := rfl
    refine (h1.trans (avg z hist i (fun a : Bool × Bool => roleWork w a.1 a.2))).trans ?_
    cases (now z hist).1 i <;> simp [Fintype.sum_prod_type, endLaw, coin, candBad, workNext, roleWork] <;> ring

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
  decide +kernel

theorem floor_of (p0 p1 κ k : ℚ) (hk : 0 ≤ k) (hk1 : k ≤ 1) (h0 : p0 ≤ κ * k) (h1 : p1 ≤ 1 - κ * (1 - k)) :
    p0 ≤ k * (1 - p1 + p0) := by
  nlinarith [mul_le_mul_of_nonneg_left h1 hk, mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℚ) ≤ 1 - k)]

/-- No certificate on the paper's box has a smaller floor, whatever its κ: 0.6203 of 100 roles is the best that the
test (3) can certify there. (This replaces `paper_certificate_refused`, which is one case of it.) -/
theorem paper_floor_is_least (C : Cert) (hlo : C.lo = paperCert.lo) (hhi : C.hi = paperCert.hi)
    (h : C.check = true) : 208501/33614467 ≤ C.k := by
  have hV : C.Valid := by simpa [Cert.check] using h
  have hc := hV.2.2 ![true, false, false, true, true, true]
  have e : C.corner ![true, false, false, true, true, true] = paperCert.worst := by
    funext i; fin_cases i <;> simp [Cert.corner, Cert.worst, hlo, hhi]
  rw [e] at hc
  have a0 : badNext false paperCert.worst = 5212525/1000000000 := by decide +kernel
  have a1 : badNext true paperCert.worst = 16485085/100000000 := by decide +kernel
  have := floor_of _ _ _ _ hV.2.1.2.2.1 hV.2.1.2.2.2.1 hc.1 hc.2.1
  rw [a0, a1] at this
  linarith

/-- If the history can show that the next round will be blind, the chance `s` on that history is 1, and the box has
to reach it. For the box of section 3 with `s` reaching 1, no accepted certificate has a floor below 0.1446, that is
14.46 of 100 roles, and not 0.62. (The least such floor is 8117/56099, about 14.47; that is not proved here.) -/
theorem paper_box_with_warning (C : Cert) (hlo : C.lo = paperCert.lo)
    (hhi : C.hi = ![25/1000, 25/100, 92/100, 25/1000, 15/1000, 1]) (h : C.check = true) :
    1446/10000 ≤ C.k := by
  have hV : C.Valid := by simpa [Cert.check] using h
  have hc := hV.2.2 ![true, false, false, true, true, true]
  have e : C.corner ![true, false, false, true, true, true]
      = (![25/1000, 15/100, 88/100, 25/1000, 15/1000, 1] : Rates ℚ) := by
    funext i; fin_cases i <;> simp [Cert.corner, hlo, hhi, paperCert]
  rw [e] at hc
  have a0 : badNext false (![25/1000, 15/100, 88/100, 25/1000, 15/1000, 1] : Rates ℚ) = 25365625/1000000000 := by decide +kernel
  have a1 : badNext true (![25/1000, 15/100, 88/100, 25/1000, 15/1000, 1] : Rates ℚ) = 85005625/100000000 := by decide +kernel
  have := floor_of _ _ _ _ hV.2.1.2.2.1 hV.2.1.2.2.2.1 hc.1 hc.2.1
  rw [a0, a1] at this
  linarith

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
  obtain ⟨C₀, hC₀⟩ := List.exists_mem_of_ne_nil Cs hne
  have hV : C₀.Valid := by simpa [Cert.check] using (h C₀ hC₀).1
  obtain ⟨_, ⟨hκ, hκ1, hk, hk1, _⟩, _⟩ := hV
  rw [(h C₀ hC₀).2.1] at hκ hκ1
  rw [(h C₀ hC₀).2.2] at hk hk1
  refine proposition3 P T (κ : ℝ) (k : ℝ) b₀ (by exact_mod_cast hκ) (by exact_mod_cast hκ1)
    (by exact_mod_cast hk) (by exact_mod_cast hk1) start ?_ ?_
  · intro z hist i hl hr hx
    obtain ⟨C, hC, v, hv, hm⟩ := rates z hist i hl hr
    rw [hx] at hm
    have := (check_sound C (h C hC).1 v hv).1
    rw [(h C hC).2.1, (h C hC).2.2] at this
    exact hm.trans this
  · intro z hist i hl hr hx
    obtain ⟨C, hC, v, hv, hm⟩ := rates z hist i hl hr
    rw [hx] at hm
    have := (check_sound C (h C hC).1 v hv).2.1
    rw [(h C hC).2.1, (h C hC).2.2] at this
    exact hm.trans this

/-- **A box that may be wrong,** by Proposition 4: the rates are in the box only where `ok` holds, and `ok` fails at
the start of some round with a chance of at most `δ`. -/
theorem accepted_count_delta (C : Cert) (h : C.check = true) (P : Process N Ω) (T : ℕ) (b₀ δ : ℝ)
    (ok : State N Ω → Rounds N Ω → Prop)
    (start : P.expected 0 ≤ b₀)
    (rates : ∀ z hist i, hist.length < T → P.reach z hist → ok z hist →
      ∃ v : Rates ℝ, C.inBox v ∧ P.marginal z hist i ≤ badNext ((now z hist).1 i) v)
    (coverage : P.fail ok T ≤ δ) :
    P.expected T ≤ min (N : ℝ) (C.k * N + (b₀ - C.k * N) * (1 - C.κ) ^ T + N * δ) := by
  have hV : C.Valid := by simpa [Cert.check] using h
  obtain ⟨_, ⟨hκ, hκ1, hk, hk1, _⟩, _⟩ := hV
  refine proposition4 P T (C.κ : ℝ) (C.k : ℝ) b₀ δ ok (by exact_mod_cast hκ) (by exact_mod_cast hκ1)
    (by exact_mod_cast hk) (by exact_mod_cast hk1) start (fun z hist hl hr ho => ?_) coverage
  refine proposition3_step P z hist _ _ (fun i hx => ?_) (fun i hx => ?_)
  · obtain ⟨v, hv, hm⟩ := rates z hist i hl hr ho
    rw [hx] at hm
    exact hm.trans (check_sound C h v hv).1
  · obtain ⟨v, hv, hm⟩ := rates z hist i hl hr ho
    rw [hx] at hm
    exact hm.trans (check_sound C h v hv).2.1


#print axioms check_sound
#print axioms accepted_count
#print axioms accepted_work
#print axioms paper_certificate
#print axioms paper_certificate_refused
#print axioms role_law
#print axioms lifecycle_forms
#print axioms check_iff
#print axioms rates_of_kinds
#print axioms accepted_round
#print axioms work_in_every_run
#print axioms rates_realized
#print axioms paper_certificate'
#print axioms paper_floor_is_least
#print axioms paper_box_with_warning
#print axioms accepted_count_list
#print axioms accepted_count_delta

end AfS
