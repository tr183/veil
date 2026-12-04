/-
veil: the risk ledger (V1). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Ledger.lean` repeats every definition and statement word for word.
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

/-- **V1 (the risk ledger).** Let the allotment `a h` for the round after history `h` be any function of the
history, so that it may adapt to everything seen. Suppose that, at every reachable history where the certificate
event `G` holds, the allotment covers the chance of a harm in the next round and does not exceed what remains of the
allowance `L₀`. Then from every such history, the chance of a harm within `n` rounds is at most the chance that `G`
fails within them plus what remains of the allowance. -/
theorem ledger (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h) :
    ∀ n h, Reach P h → G h = true → harmWithin P harm n h ≤ failWithin P G n h + remaining L₀ a h := by
  sorry

/-- **V1 from the start.** Under the premises of `ledger`, if `G` holds at the start, the chance of a harm within `T`
rounds is at most the chance that `G` fails within them plus the allowance `L₀`. -/
theorem ledger_root (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hG : G [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  sorry

/-- **Failures charged round by round add up.** Let `ε t ≥ 0` for every `t`, and suppose that at every reachable
history in `G` with `t` rounds behind it the chance that `G` fails in the next round is at most `ε t`. Then from
every such history `h`, the chance that `G` fails within `n` rounds is at most the sum of `ε` over the next `n`
rounds, `ε |h| + … + ε (|h| + n − 1)`. -/
theorem fail_le_sum (P : Process α) (G : List α → Bool) (ε : ℕ → ℝ) (hε0 : ∀ t, 0 ≤ ε t)
    (hε : ∀ h, Reach P h → G h = true → failNext P G h ≤ ε h.length) :
    ∀ n h, Reach P h → G h = true →
      failWithin P G n h ≤ ∑ t ∈ Finset.range n, ε (h.length + t) := by
  sorry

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
  sorry

end

end Veil
