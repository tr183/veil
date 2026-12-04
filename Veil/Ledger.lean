/-
veil: the risk ledger (V1). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Ledger_Statements.lean, word for word.
Model: a process on a finite alphabet of round outcomes; a history lists outcomes newest first. Whatever the
controller chose is part of the outcome, so a quantity defined on histories may adapt to everything seen.
-/
import Mathlib

open scoped BigOperators

namespace Veil

noncomputable section

/-- A process on a finite alphabet of round outcomes: at each history (newest outcome first) a probability law on
the next outcome. -/
structure Process (α : Type) [Fintype α] where
  law : List α → α → ℝ
  nonneg : ∀ h x, 0 ≤ law h x
  total : ∀ h, ∑ x, law h x = 1

variable {α : Type} [Fintype α]

/-- A history is reachable when each of its outcomes had positive chance given what came before it. -/
def Reach (P : Process α) : List α → Prop
  | [] => True
  | x :: h => Reach P h ∧ 0 < P.law h x

/-- The chance, from history `h`, that a harm occurs in one of the next `n` rounds. `harm h x` says that the round
which extends `h` by the outcome `x` contains a harm. The first harm ends the count. -/
def harmWithin (P : Process α) (harm : List α → α → Bool) : ℕ → List α → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h))

/-- The chance, from history `h`, that the certificate event `G` fails in one of the next `n` rounds. The first
failure ends the count. -/
def failWithin (P : Process α) (G : List α → Bool) : ℕ → List α → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ x, P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1)

/-- The chance of a harm in the round that follows history `h`. -/
def harmNext (P : Process α) (harm : List α → α → Bool) (h : List α) : ℝ :=
  ∑ x, P.law h x * (if harm h x then 1 else 0)

/-- The chance that the certificate event `G` fails in the round that follows history `h`. -/
def failNext (P : Process α) (G : List α → Bool) (h : List α) : ℝ :=
  ∑ x, P.law h x * (if G (x :: h) then 0 else 1)

/-- What remains of the allowance `L₀` after the allotments `a` made along history `h`. The allotment `a h` for the
round after `h` is debited when that round is entered and is never returned. -/
def remaining (L₀ : ℝ) (a : List α → ℝ) : List α → ℝ
  | [] => L₀
  | _ :: h => remaining L₀ a h - a h


/-! ### Helper lemmas (proofs only) -/

/-- (helper) A chance of failure is nonnegative. -/
theorem failWithin_nonneg (P : Process α) (G : List α → Bool) : ∀ n h, 0 ≤ failWithin P G n h := by
  intro n
  induction n with
  | zero => intro h; simp [failWithin]
  | succ n ih =>
    intro h
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (P.nonneg h x) (by split_ifs; exacts [ih _, zero_le_one])

/-- (helper) A chance of harm is at most one. -/
theorem harmWithin_le_one (P : Process α) (harm : List α → α → Bool) : ∀ n h, harmWithin P harm n h ≤ 1 := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin]
  | succ n ih =>
    intro h
    calc harmWithin P harm (n + 1) h
        = ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) := rfl
      _ ≤ ∑ x, P.law h x * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, ih _])
            (P.nonneg h x)
      _ = 1 := by simp [P.total]

/-- **V1 (the risk ledger).** Let the allotment `a h` for the round after history `h` be any function of the
history, so that it may adapt to everything seen. Suppose that, at every reachable history where the certificate
event `G` holds, the allotment covers the chance of a harm in the next round and does not exceed what remains of the
allowance `L₀`. Then from every such history, the chance of a harm within `n` rounds is at most the chance that `G`
fails within them plus what remains of the allowance. -/
theorem ledger (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h) :
    ∀ n h, Reach P h → G h = true → harmWithin P harm n h ≤ failWithin P G n h + remaining L₀ a h := by
  intro n
  induction n with
  | zero =>
    intro h hr hG
    have h1 := hcover h hr hG
    have h2 := hspend h hr hG
    have h0 : 0 ≤ harmNext P harm h :=
      Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)
    simp only [harmWithin, failWithin]
    linarith
  | succ n ih =>
    intro h hr hG
    have hc := hcover h hr hG
    have hs := hspend h hr hG
    have key : ∀ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) ≤
        P.law h x * (if harm h x then 1 else 0)
          + P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1)
          + P.law h x * (remaining L₀ a h - a h) := by
      intro x
      have hp := P.nonneg h x
      have hrem : 0 ≤ remaining L₀ a h - a h := by linarith
      have hf0 : 0 ≤ (if G (x :: h) then failWithin P G n (x :: h) else 1) := by
        split_ifs
        · exact failWithin_nonneg P G n (x :: h)
        · norm_num
      rcases hp.lt_or_eq with hpos | hzero
      · by_cases hx : harm h x = true
        · simp only [hx, ite_true]
          nlinarith [mul_nonneg hp hf0, mul_nonneg hp hrem]
        · simp only [hx, Bool.false_eq_true, ite_false, mul_zero, zero_add]
          by_cases hg : G (x :: h) = true
          · have hr' : Reach P (x :: h) := ⟨hr, hpos⟩
            have := ih (x :: h) hr' hg
            simp only [hg, ite_true]
            have hrem' : remaining L₀ a (x :: h) = remaining L₀ a h - a h := rfl
            rw [hrem'] at this
            nlinarith
          · have hle := harmWithin_le_one P harm n (x :: h)
            simp only [hg, Bool.false_eq_true, ite_false]
            nlinarith [mul_nonneg hp hrem]
      · rw [← hzero]; simp
    calc harmWithin P harm (n + 1) h
        = ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) := rfl
      _ ≤ ∑ x, (P.law h x * (if harm h x then 1 else 0)
            + P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1)
            + P.law h x * (remaining L₀ a h - a h)) := Finset.sum_le_sum fun x _ => key x
      _ = harmNext P harm h + failWithin P G (n + 1) h + (remaining L₀ a h - a h) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, P.total, one_mul]
          rfl
      _ ≤ failWithin P G (n + 1) h + remaining L₀ a h := by linarith

/-- **V1 from the start.** Under the premises of `ledger`, if `G` holds at the start, the chance of a harm within `T`
rounds is at most the chance that `G` fails within them plus the allowance `L₀`. -/
theorem ledger_root (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hG : G [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  have := ledger P harm G L₀ a hcover hspend T [] trivial hG
  simpa [remaining] using this

/-- **Failures charged round by round add up.** Let `ε t ≥ 0` for every `t`, and suppose that at every reachable
history in `G` with `t` rounds behind it the chance that `G` fails in the next round is at most `ε t`. Then from
every such history `h`, the chance that `G` fails within `n` rounds is at most the sum of `ε` over the next `n`
rounds, `ε |h| + … + ε (|h| + n − 1)`. -/
theorem fail_le_sum (P : Process α) (G : List α → Bool) (ε : ℕ → ℝ) (hε0 : ∀ t, 0 ≤ ε t)
    (hε : ∀ h, Reach P h → G h = true → failNext P G h ≤ ε h.length) :
    ∀ n h, Reach P h → G h = true →
      failWithin P G n h ≤ ∑ t ∈ Finset.range n, ε (h.length + t) := by
  intro n
  induction n with
  | zero =>
    intro h _ _
    simp [failWithin]
  | succ n ih =>
    intro h hr hG
    set S := ∑ t ∈ Finset.range n, ε (h.length + 1 + t) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun t _ => hε0 _
    have hnext := hε h hr hG
    have key : ∀ x, P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1) ≤
        P.law h x * S + P.law h x * (if G (x :: h) then 0 else 1) := by
      intro x
      have hp := P.nonneg h x
      rcases hp.lt_or_eq with hpos | hzero
      · by_cases hg : G (x :: h) = true
        · have hr' : Reach P (x :: h) := ⟨hr, hpos⟩
          have := ih (x :: h) hr' hg
          simp only [List.length_cons] at this
          simp only [hg, ite_true, mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_left this hp
        · simp only [hg, Bool.false_eq_true, ite_false, mul_one]
          nlinarith
      · rw [← hzero]; simp
    calc failWithin P G (n + 1) h
        = ∑ x, P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1) := rfl
      _ ≤ ∑ x, (P.law h x * S + P.law h x * (if G (x :: h) then 0 else 1)) :=
          Finset.sum_le_sum fun x _ => key x
      _ = S + failNext P G h := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.total, one_mul]; rfl
      _ ≤ S + ε h.length := by linarith
      _ = ∑ t ∈ Finset.range (n + 1), ε (h.length + t) := by
          rw [Finset.sum_range_succ', add_zero, hS]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          omega

/-- **V1 with failures charged round by round.** Under the premises of `ledger` and of `fail_le_sum`, if `G` holds
at the start, the chance of a harm within `T` rounds is at most `ε 0 + … + ε (T − 1) + L₀`. -/
theorem ledger_total (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ)
    (ε : ℕ → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hε0 : ∀ t, 0 ≤ ε t)
    (hε : ∀ h, Reach P h → G h = true → failNext P G h ≤ ε h.length)
    (hG : G [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ (∑ t ∈ Finset.range T, ε t) + L₀ := by
  have h1 := ledger_root P harm G L₀ a hcover hspend hG T
  have h2 := fail_le_sum P G ε hε0 hε T [] trivial hG
  simp only [List.length_nil, zero_add] at h2
  linarith

end

end Veil
