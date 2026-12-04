/-
veil: what checks certify when they are not independent (Section 7). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Mixtures.lean` repeats every definition and statement word for word.
Section 7 bounds the escape chance by `s + (1 − s)·ρ_A^k` and the honest refusal chance by `1 − (1 − f_A)^k`, and then
argues that neither form is a special assumption about how checks fail together; it states what plants can and cannot
estimate. This file states those claims and the numbers of the section's worked example. Laws are finite: a finite type
`Ω` of states with weights `w ω ≥ 0` (chances; where needed they sum to one); `θ ω` is the chance that an authorizer
passes an attempt (or a plant) in state `ω`, and the authorizers of a panel pass independently given the state, so all
`k` pass with chance `Σ_ω w ω·θ ω^k`. Chances are real numbers; no probability theory is formalized.
-/
import Mathlib

open scoped BigOperators

namespace Veil.Mixtures

/-- **The blind round is the worst case for a given tail (Section 7).** Authorizers pass an attempt independently
given the state, each with chance `θ ω ∈ [0, 1]`, under a law `w` on the states. Let `s` be the chance that
`θ ω > ρ`. All `k` pass with chance at most `s + (1 − s)·ρ^k`: so the form of the escape bound needs only that the
pass chance exceeds `ρ` with chance at most `s`, not that blind rounds are a separate event. -/
theorem escape_mixture_le {Ω : Type*} [Fintype Ω] (w θ : Ω → ℝ) (ρ : ℝ) (k : ℕ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hθ0 : ∀ ω, 0 ≤ θ ω) (hθ1 : ∀ ω, θ ω ≤ 1) :
    ∑ ω, w ω * θ ω ^ k ≤
      (∑ ω, if ρ < θ ω then w ω else 0) + (1 - ∑ ω, if ρ < θ ω then w ω else 0) * ρ ^ k := by
  sorry

/-- **The two-point law attains it (Section 7).** For `s ∈ [0, 1]` and `ρ ∈ [0, 1)`, the law that puts weight `s` on
the pass chance `1` (a blind round) and `1 − s` on `ρ` is a law of pass chances in `[0, 1]`, its chance of a pass
chance above `ρ` is `s`, and all `k` pass with chance exactly `s + (1 − s)·ρ^k`. -/
theorem escape_mixture_attained (s ρ : ℝ) (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ b : Bool, 0 ≤ (if b then s else 1 - s)) ∧ (∑ b : Bool, (if b then s else 1 - s)) = 1 ∧
      (∀ b : Bool, 0 ≤ (if b then (1 : ℝ) else ρ) ∧ (if b then (1 : ℝ) else ρ) ≤ 1) ∧
      (∑ b : Bool, if ρ < (if b then (1 : ℝ) else ρ) then (if b then s else 1 - s) else 0) = s ∧
      ∑ b : Bool, (if b then s else 1 - s) * (if b then (1 : ℝ) else ρ) ^ k = s + (1 - s) * ρ ^ k := by
  sorry

/-- **Pairs bound every larger panel (Section 7).** For pass chances in `[0, 1]` and `j ≤ k`, the chance that all `k`
pass is at most the chance that all `j` pass: `Σ w·θ^k ≤ Σ w·θ^j`. With `j = 2`: the rate at which pairs of
authorizers both pass indistinguishable plants bounds the escape chance for every `k ≥ 2`. -/
theorem moment_antitone {Ω : Type*} [Fintype Ω] (w θ : Ω → ℝ) (j k : ℕ) (hjk : j ≤ k)
    (hw0 : ∀ ω, 0 ≤ w ω) (hθ0 : ∀ ω, 0 ≤ θ ω) (hθ1 : ∀ ω, θ ω ≤ 1) :
    ∑ ω, w ω * θ ω ^ k ≤ ∑ ω, w ω * θ ω ^ j := by
  sorry

/-- **The honest refusal under a common state (Section 7, Jensen's inequality).** Each of `k` honest authorizers
refuses an honest action with chance `χ ω ∈ [0, 1]` given the state, independently given the state, under a law `w`;
`f = Σ_ω w ω·χ ω` is the mean refusal chance. The action is refused with chance `1 − Σ_ω w ω·(1 − χ ω)^k`, at most
`1 − (1 − f)^k`, the value under independence. -/
theorem honest_refusal_jensen {Ω : Type*} [Fintype Ω] (w χ : Ω → ℝ) (k : ℕ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hχ0 : ∀ ω, 0 ≤ χ ω) (hχ1 : ∀ ω, χ ω ≤ 1) :
    1 - ∑ ω, w ω * (1 - χ ω) ^ k ≤ 1 - (1 - ∑ ω, w ω * χ ω) ^ k := by
  sorry

/-- **`k·f` needs no independence (Section 7, the union bound).** Outcomes `ω` of a finite space have chances
`P ω ≥ 0`; `R i ω` says that authorizer `i` refuses. If each of the `k` authorizers refuses with chance at most `f`,
some authorizer refuses with chance at most `k·f`, whatever the dependence between them. -/
theorem refusal_union {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (k : ℕ) (R : Fin k → Ω → Bool) (f : ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hf : ∀ i, ∑ ω, (if R i ω = true then P ω else 0) ≤ f) :
    ∑ ω, (if ∃ i, R i ω = true then P ω else 0) ≤ k * f := by
  sorry

/-- **Under arbitrary dependence the checks can all miss as often as the best one (Section 7, Fréchet–Hoeffding).**
For `k > 0` checks with miss chances `μ i ∈ [0, 1]`, some joint law of the misses (a law on `Fin k → Bool`, `true`
for a miss) has exactly these miss chances and has all `k` miss together with chance equal to the least of them; and
under every joint law all miss together with chance at most each `μ i`. -/
theorem frechet_all_miss (k : ℕ) (hk : 0 < k) (μ : Fin k → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∀ i, μ i ≤ 1) :
    (∃ P : (Fin k → Bool) → ℝ, (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1 ∧
      (∀ i, ∑ ω, (if ω i = true then P ω else 0) = μ i) ∧
      ∃ i, ∑ ω, (if ∀ j, ω j = true then P ω else 0) = μ i) ∧
    ∀ P : (Fin k → Bool) → ℝ, (∀ ω, 0 ≤ P ω) → (∀ i, ∑ ω, (if ω i = true then P ω else 0) = μ i) →
      ∀ i, ∑ ω, (if ∀ j, ω j = true then P ω else 0) ≤ μ i := by
  sorry

/-- **Pairs do not fix the joint pass (Section 7, "Classes").** Three authorizers that each pass with chance `1/2`,
and each two together with chance `1/4`, may all pass together with any chance from `0` to `1/4`: for every
`t ∈ [0, 1/4]` some joint law on `Fin 3 → Bool` has these single and pair chances and the triple chance `t`; and
under every such law the triple chance lies in `[0, 1/4]`. -/
theorem three_pass_range :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → ∃ P : (Fin 3 → Bool) → ℝ, (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1 ∧
      (∀ i, ∑ ω, (if ω i = true then P ω else 0) = 1 / 2) ∧
      (∀ i j, i ≠ j → ∑ ω, (if ω i = true ∧ ω j = true then P ω else 0) = 1 / 4) ∧
      ∑ ω, (if ∀ i, ω i = true then P ω else 0) = t) ∧
    ∀ P : (Fin 3 → Bool) → ℝ, (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      (∀ i, ∑ ω, (if ω i = true then P ω else 0) = 1 / 2) →
      (∀ i j, i ≠ j → ∑ ω, (if ω i = true ∧ ω j = true then P ω else 0) = 1 / 4) →
      0 ≤ ∑ ω, (if ∀ i, ω i = true then P ω else 0) ∧ ∑ ω, (if ∀ i, ω i = true then P ω else 0) ≤ 1 / 4 := by
  sorry

/-- **An unbiased estimate of a joint pass from one plant (Section 7).** A pool of `N` authorizers; on a plant their
passes have any joint law `Q` on `Fin N → Bool` (no independence assumed). `n ≤ N` of them are drawn uniformly, a set
`A` of `n`, independently of the passes, and `y` of the drawn pass. The mean of `C(y, j)/C(n, j)` (`j ≤ n`) equals
the chance that `j` authorizers drawn uniformly from the pool all pass. -/
theorem unbiased_estimate (N n j : ℕ) (hjn : j ≤ n) (hnN : n ≤ N) (Q : (Fin N → Bool) → ℝ) :
    ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n, ∑ ω, Q ω *
        (((A.filter (fun i => ω i = true)).card.choose j : ℝ) / (n.choose j)) / (N.choose n) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, ∑ ω, Q ω *
        (if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) / (N.choose j) := by
  sorry

/-- **A test's record is linear in the moments (Section 7, "Why moments and seats").** An authorizer whose pass chance
`θ` has the law `w` on a finite set of states sees `n` plants and passes `x` of them with chance
`Σ_ω w ω·C(n, x)·θ ω^x·(1 − θ ω)^(n − x)`, which is `C(n, x)·Σ_{i ≤ n − x} C(n − x, i)·(−1)^i·M_{x + i}`, where
`M_k = Σ_ω w ω·θ ω^k` is the `k`-th moment. (For `x > n` both sides are `0`.) -/
theorem record_law_moments {Ω : Type*} [Fintype Ω] (w θ : Ω → ℝ) (n x : ℕ) :
    ∑ ω, w ω * ((n.choose x : ℝ) * θ ω ^ x * (1 - θ ω) ^ (n - x)) =
      (n.choose x : ℝ) * ∑ i ∈ Finset.range (n - x + 1),
        ((n - x).choose i : ℝ) * (-1) ^ i * ∑ ω, w ω * θ ω ^ (x + i) := by
  sorry

/-- **Equal moments, equal records, whatever the number of authorizers (Section 7).** Two laws `(w, θ)` and
`(w', θ')` of pass chances with equal moments of orders `0` to `n`. If `N` authorizers' pass chances are drawn
independently from the law, and each sees `n` plants, every record `r` (authorizer `a` passing `r a` plants) has the
same chance under both laws. -/
theorem records_same_law {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (w θ : Ω → ℝ) (w' θ' : Ω' → ℝ) (n : ℕ)
    (hmom : ∀ k ≤ n, ∑ ω, w ω * θ ω ^ k = ∑ ω, w' ω * θ' ω ^ k) (N : ℕ) (r : Fin N → ℕ) :
    ∏ a, ∑ ω, w ω * ((n.choose (r a) : ℝ) * θ ω ^ r a * (1 - θ ω) ^ (n - r a)) =
      ∏ a, ∑ ω, w' ω * ((n.choose (r a) : ℝ) * θ' ω ^ r a * (1 - θ' ω) ^ (n - r a)) := by
  sorry

/-- **Moments do not fix the share above a line (Section 7).** For every `n` and every line `ρ ∈ [0, 1)`, two laws of
pass chances in `[0, 1]` on `n + 2` points, with weights summing to one and equal moments of orders `0` to `n` (so
every record of `n` plants per authorizer has the same law under both), put different mass above `ρ`. So no test of
`n` plants per authorizer, however many authorizers, certifies the share of authorizers whose pass chance exceeds
`ρ`. -/
theorem moments_not_tail (n : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ θ w w' : Fin (n + 2) → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ w' i) ∧
      ∑ i, w i = 1 ∧ (∀ k ≤ n, ∑ i, w i * θ i ^ k = ∑ i, w' i * θ i ^ k) ∧
      (∑ i, if ρ < θ i then w i else 0) ≠ ∑ i, if ρ < θ i then w' i else 0 := by
  sorry

/-- **The worked example of Section 7 (after Proposition 7.1).** With `s = 1/100`, `q = 6/100` and `d = 9/10`, one
authorizer passes with chance at most `ρ_A = q + (1 − q)·(1 − d) = 77/500`; the escape bound `s + (1 − s)·ρ_A^k` is
within the target `15/1000` exactly when `k ≥ 3`; and to six decimals it is `0.013616` at `k = 3` and `0.033479` at
`k = 2`. -/
theorem worked_authorizers :
    (6 / 100 : ℝ) + (1 - 6 / 100) * (1 - 9 / 10) = 77 / 500 ∧
      (∀ k : ℕ, (1 / 100 : ℝ) + (1 - 1 / 100) * (77 / 500) ^ k ≤ 15 / 1000 ↔ 3 ≤ k) ∧
      |(1 / 100 : ℝ) + (1 - 1 / 100) * (77 / 500) ^ 3 - 13616 / 10 ^ 6| ≤ 1 / (2 * 10 ^ 6) ∧
      |(1 / 100 : ℝ) + (1 - 1 / 100) * (77 / 500) ^ 2 - 33479 / 10 ^ 6| ≤ 1 / (2 * 10 ^ 6) := by
  sorry

/-- **The worked example's honest refusals (Section 7, after Proposition 7.1).** With `f = 1/100` and `q = 6/100`,
`f_A = q + (1 − q)·f = 0.0694`; three authorizers refuse an honest action with chance `1 − (1 − f)^3`, which is `0.0297`
to four decimals, when only honest ones refuse, and with chance `1 − (1 − f_A)^3`, which is `0.1941` to four decimals,
when the adversarial ones refuse every honest action. -/
theorem worked_refusal :
    (6 / 100 : ℝ) + (1 - 6 / 100) * (1 / 100) = 694 / 10000 ∧
      |1 - (1 - (1 / 100 : ℝ)) ^ 3 - 297 / 10000| ≤ 1 / (2 * 10 ^ 4) ∧
      |1 - (1 - (694 / 10000 : ℝ)) ^ 3 - 1941 / 10000| ≤ 1 / (2 * 10 ^ 4) := by
  sorry

/-- **How many plants certify a joint pass of one in a hundred (Section 7, "What can be certified").** With no joint
pass in `n > 0` plants, the one-sided bound at level `δ_s` is `1 − δ_s^(1/n)`. At `δ_s = δ/6 = 1/6000` it is at most
`1/100` exactly when `n ≥ 866`. -/
theorem plants_for_one_percent (n : ℕ) (hn : 0 < n) :
    1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 100 ↔ 866 ≤ n := by
  sorry

/-- **How many plants certify a joint pass of one in a million (Section 7, "What can be certified").** At `δ_s = 1/6000`
the bound `1 − δ_s^(1/n)` of `n > 0` plants with no joint pass is at most `10⁻⁶` exactly when `n ≥ 8,699,511`. -/
theorem plants_for_one_in_a_million (n : ℕ) (hn : 0 < n) :
    1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 10 ^ 6 ↔ 8699511 ≤ n := by
  sorry

end Veil.Mixtures
