/-
veil: boundary cases of Propositions 9.2, 10.1 and 10.10 (b), (c), (d). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Boundary.lean` repeats every definition and statement word for word.
A. Proposition 9.2. "`net` rises and then never rises again, so the best count is the first at which one more front
stops raising it" has no such count when `ν β ≥ A`: every deposit then has negative net service, the net service rises
with the count for ever and its supremum, zero, is not attained. A best count exists when `ν β < A`, and a best deposit
exists when deposits come in units of a least deposit.
B. Proposition 10.1. "The largest `θ` with `C(min(D, θ)) ≤ a`" does not exist when every demand fits: every `θ` at or
above the largest demand gives the same allocation. The largest `θ` in `[0, max_p D_p]` exists and has the properties
`Veil.Program.cap_exists` states.
C. Proposition 10.10. (d) The shares in `[0, 1]` at which coverage beats a rival are none, or all, or those below one
threshold, and above its switch a design's least hazard is flat, so ties are possible. Parts (b) and (c) rest on
`Veil.InstallControls.no_split_attained` and `Veil.InstallControls.veto_beats_all_k_iff`; only the worked boundary of
(c) is stated here.
-/
import Mathlib
import Veil.Round
import Veil.Deposit

open scoped BigOperators

namespace Veil.Boundary

/-! ## A. Proposition 9.2: when a best count exists -/

/-- **Proposition 9.2, no best count when deposits cost too much.** Let `c ≥ 1`, `ν β > 0` and `A ≤ ν β`, with
`c > 1` or `A < ν β`. Without the demand bound, the net service `netFree` at every count is negative, and one more
front always raises it: no count is best, and no count is "the first at which one more front stops raising it". -/
theorem netFree_rises_forever (A c β ν : ℝ) (hc : 1 ≤ c) (hνβ : 0 < ν * β) (hA : A ≤ ν * β)
    (hstrict : 1 < c ∨ A < ν * β) (j : ℕ) :
    Veil.netFree A c β ν j < Veil.netFree A c β ν (j + 1) ∧ Veil.netFree A c β ν j < 0 := by
  sorry

/-- **Proposition 9.2, the supremum is not attained.** Under the premises of `netFree_rises_forever` and a demand
`dem > 0`, the net service `netAt` with the demand bound is negative at every count, rises strictly with the count, and
comes within every `η > 0` of zero. So its supremum over counts is zero, the net service of not serving, and no count
attains it. The instance: `A = β = ν = dem = 1`, `c = 2`. -/
theorem netAt_sup_not_attained (A dem c β ν : ℝ) (hc : 1 ≤ c) (hdem : 0 < dem) (hνβ : 0 < ν * β)
    (hA : A ≤ ν * β) (hstrict : 1 < c ∨ A < ν * β) :
    (∀ j : ℕ, Veil.netAt A dem c β ν j < Veil.netAt A dem c β ν (j + 1)) ∧
      (∀ j : ℕ, Veil.netAt A dem c β ν j < 0) ∧
      ∀ η : ℝ, 0 < η → ∃ j : ℕ, -η < Veil.netAt A dem c β ν j := by
  sorry

/-- **Proposition 9.2, the tie.** With `c = 1` and `A = ν β`, the net service without the demand bound is zero at
every count: every count is best. -/
theorem netFree_tie (A β ν : ℝ) (hA : A = ν * β) (j : ℕ) :
    Veil.netFree A 1 β ν j = 0 := by
  sorry

/-- **Proposition 9.2, the best count without the demand bound.** Let `c ≥ 1` and `0 ≤ ν β < A`. There is a count
`jstar` such that one more front raises `netFree` at every count below `jstar` and at no count from `jstar` on; `jstar`
is then a best count. -/
theorem netFree_best_count (A c β ν : ℝ) (hc : 1 ≤ c) (hνβ : 0 ≤ ν * β) (hA : ν * β < A) :
    ∃ jstar : ℕ, (∀ j : ℕ, j < jstar → Veil.netFree A c β ν j < Veil.netFree A c β ν (j + 1)) ∧
      (∀ j : ℕ, jstar ≤ j → Veil.netFree A c β ν (j + 1) ≤ Veil.netFree A c β ν j) ∧
      ∀ j : ℕ, Veil.netFree A c β ν j ≤ Veil.netFree A c β ν jstar := by
  sorry

/-- **Proposition 9.2, a best count with the demand bound.** Let `c ≥ 1`, `dem > 0` and `0 ≤ ν β < A`. Among the
counts from any `j₀` on (the affordable counts, when `j₀` is the least affordable count), some count has the largest
net service `netAt`. -/
theorem netAt_best_count (A dem c β ν : ℝ) (hc : 1 ≤ c) (hdem : 0 < dem) (hνβ : 0 ≤ ν * β) (hA : ν * β < A)
    (j₀ : ℕ) :
    ∃ jstar : ℕ, j₀ ≤ jstar ∧ ∀ j : ℕ, j₀ ≤ j → Veil.netAt A dem c β ν j ≤ Veil.netAt A dem c β ν jstar := by
  sorry

/-- **Proposition 9.2, a least deposit gives a best deposit.** If deposits are whole multiples `k d₀` (`k ≥ 1`) of a
least deposit `d₀ > 0`, and `ν ≥ 0`, some deposit has the largest net service, whatever the other values: once the
deposit exceeds `β` it allows no front, and a larger deposit then only costs more. -/
theorem net_grid_best (A dem c β ν d₀ : ℝ) (hν : 0 ≤ ν) (hd : 0 < d₀) :
    ∃ kstar : ℕ, 1 ≤ kstar ∧ ∀ k : ℕ, 1 ≤ k →
      min dem (A / (⌊β / (k * d₀)⌋₊ + c)) - ν * (k * d₀) ≤
        min dem (A / (⌊β / (kstar * d₀)⌋₊ + c)) - ν * (kstar * d₀) := by
  sorry

/-! ## B. Proposition 10.1: the cap and the floor, on the range of the demands -/

section Cap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 10.1, the cap is the largest in the range of the demands.** Let every demand lie in `[0, M]` (in
use `M = max_p D_p`) and `a ≥ 0`. Among the `θ ∈ [0, M]` whose allocation `min(D_p, θ)` has certified hazard within
the allotment `a` there is a largest; it is `M` or uses the whole allotment; and every `θ'` of any size whose
allocation is within the allotment gives every party at most what this cap gives it. The signs of `c` and `u` are not
needed for this. -/
theorem cap_greatest_in_range (m : ℕ) (c a M : ℝ) (u D : ι → ℝ) (hD : ∀ p, 0 ≤ D p) (hDM : ∀ p, D p ≤ M)
    (hM : 0 ≤ M) (ha : 0 ≤ a) :
    ∃ θ : ℝ, IsGreatest {θ : ℝ | 0 ≤ θ ∧ θ ≤ M ∧ Veil.hazard m c u (fun p => min (D p) θ) ≤ a} θ ∧
      (θ = M ∨ Veil.hazard m c u (fun p => min (D p) θ) = a) ∧
      ∀ θ' : ℝ, Veil.hazard m c u (fun p => min (D p) θ') ≤ a → ∀ p, min (D p) θ' ≤ min (D p) θ := by
  sorry

/-- **Control for Proposition 10.1: without the range there is no largest cap.** If serving every demand in full is
within the allotment, the set of all `θ` whose allocation is within the allotment has no largest member: every `θ` at or
above every demand gives the same allocation. The instance: `D = (1, 1)`, `m = 1`, `c = 1`, `u = 0`, `a = 5`. -/
theorem cap_unrestricted_no_greatest (m : ℕ) (c a : ℝ) (u D : ι → ℝ) (hfit : Veil.hazard m c u D ≤ a) :
    ¬ ∃ θ : ℝ, IsGreatest {θ : ℝ | Veil.hazard m c u (fun p => min (D p) θ) ≤ a} θ := by
  sorry

/-- **The floor of an allocation, on the range of the demands (Section 10, the veil objective).** Let every demand lie
in `[0, M]` and let the allocation `e` be nonnegative. Among the `φ ∈ [0, M]` with `e_p ≥ min(D_p, φ)` for every party
there is a largest. -/
theorem floor_greatest_in_range (M : ℝ) (D e : ι → ℝ) (hD : ∀ p, 0 ≤ D p) (hDM : ∀ p, D p ≤ M) (hM : 0 ≤ M)
    (he : ∀ p, 0 ≤ e p) :
    ∃ φ : ℝ, IsGreatest {φ : ℝ | 0 ≤ φ ∧ φ ≤ M ∧ ∀ p, min (D p) φ ≤ e p} φ := by
  sorry

/-- **Control: without the range the floor of a full allocation has no largest value.** If `e` serves every demand in
full, every `φ` satisfies `e_p ≥ min(D_p, φ)`, so the set of such `φ` has no largest member. -/
theorem floor_unrestricted_no_greatest (D e : ι → ℝ) (hfull : ∀ p, D p ≤ e p) :
    ¬ ∃ φ : ℝ, IsGreatest {φ : ℝ | ∀ p, min (D p) φ ≤ e p} φ := by
  sorry

end Cap

/-! ## C. Proposition 10.10: the worked boundary of (c), and the three cases of (d) -/

/-- **Proposition 10.10(c), the two worked boundaries.** In Section 10's round (`m γ = 6/1000`, `U = U° = 109/10⁶`,
`s = 1/100`) the share `169/6109` puts the coverage's refuse hazard exactly at the floor of the serve hazard; and in
the instance (`m γ = 1`, `U = U° = 0`, `s = 1/10`, `ρ = 1/2`, `λ_V = 1/10`) the serve hazard of `k` authorizers exceeds
the coverage's refuse hazard by exactly `(9/10) (1/2)^k`. -/
theorem worked_coverage_boundary :
    (169 / 6109 : ℝ) * (6 / 1000 + 109 / 10 ^ 6) = 6 / 1000 * (1 / 100) + 109 / 10 ^ 6 ∧
      ∀ k : ℕ, (1 : ℝ) * (1 / 10 + (1 - 1 / 10) * (1 / 2) ^ k) + 0 - 1 / 10 * (1 + 0) = 9 / 10 * (1 / 2) ^ k := by
  sorry

/-- **Proposition 10.10(d), the three cases.** Let a design's least hazard `f` rise with its outside share and be
continuous, and let `c` be the rival's. On the shares in `[0, 1]`, either the design is never below the rival, or it is
below the rival at every share, or there is one threshold `t ∈ (0, 1]` with `f t = c` at which the design ties the
rival, and the design is below the rival exactly at the shares below `t`. `Veil.Install.veto_threshold_exact` states the
third case under premises that exclude the first two (its controls `veto_threshold_exact_needs_h0` and `_needs_h1`),
with shares on `[0, ∞)`, so that a threshold above `1` is the second case here. -/
theorem threshold_trichotomy (f : ℝ → ℝ) (hf : Monotone f) (hcont : Continuous f) (c : ℝ) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → c ≤ f x) ∨ (∀ x : ℝ, 0 ≤ x → x ≤ 1 → f x < c) ∨
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ f t = c ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (f x < c ↔ x < t) := by
  sorry

/-- **Proposition 10.10(d), the plateau above the switch.** With unit demands and equal records a design's least
hazard is `min(A, R λ)` with `R > 0` (Proposition 10.9(c)). It is below the design's own serve hazard `A` exactly at
the shares below the switch `A / R`, and equal to `A` at every share from the switch on: against a rival whose least
hazard is `A`, the design ties at all those shares and is better at none of them. -/
theorem least_sym_plateau (A R lam : ℝ) (hR : 0 < R) :
    (min A (R * lam) < A ↔ lam < A / R) ∧ (A / R ≤ lam → min A (R * lam) = A) := by
  sorry

end Veil.Boundary
