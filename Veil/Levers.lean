/-
veil: the levers: propositions of Sections 5 to 14 that each turn one design choice into a bound. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Levers_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The parts state, in this order: Propositions 7.14, 13.7, 14.7 and 14.8 (the race premise, the delay before closure,
offers and screening); Propositions 6.5, 7.4, 7.5 and 9.6 and claims of Section 10 (passes and freezes, unit factors,
held draws, silent blocks, lineage shares); Propositions 7.10 and 8.4 (holds, mixtures of states, the top moment, the
cost of spreading, chosen seats, waits by priority); Propositions 13.1, 5.4, 13.3 and 8.7 (a duty on the clock,
recoverable states on the ledger game of `Veil.Viability`, grants made at once, the amplification bound); and the claims
of Propositions 6.5, 7.4, 7.10 and 8.7 that those statements leave unstated. Each part keeps its own `open` lines in a
section of its own. The race itself is `Veil.race_le`; these statements give the steps the propositions add. `prob`,
defined once in the fourth part, is the chance of an event under finite weights. `Veil.topSum` and `Veil.hazard` are
those of `Veil.TopSum` and `Veil.Round`.
-/
import Mathlib
import Veil.Viability
import Veil.TopSum
import Veil.Round

/-! ## Propositions 7.14, 13.7, 14.7 and 14.8: the race premise and the delay before closure, offers, screening -/

section

namespace Veil.Levers
/-- Proposition 7.14, the premise step. If a round of use harms with chance `H ≤ η ≤ 1` and, without a
harm, ends in a finding with chance `C ≥ (1 - H) ω`, then with `κ = (1 - η) ω` the premise `κ H ≤ η C` of
Proposition 7.12 (the race) holds. -/
theorem bypass_race_premise (H C η ω : ℝ) (hH0 : 0 ≤ H) (hHη : H ≤ η) (hη1 : η ≤ 1)
    (hω : 0 ≤ ω) (hC : (1 - H) * ω ≤ C) :
    (1 - η) * ω * H ≤ η * C := by
  clear hη1
  have hη0 : 0 ≤ η := le_trans hH0 hHη
  have e : (1 - η) * ω * H = η * ((1 - H) * ω) - ω * (η - H) := by ring
  have h1 : 0 ≤ ω * (η - H) := mul_nonneg hω (by linarith)
  have h2 : η * ((1 - H) * ω) ≤ η * C := mul_le_mul_of_nonneg_left hC hη0
  rw [e]
  linarith

/-- (helper) For chances `h t ∈ [0, 1]`, the chance `∏ (1 - h t)` of no harm in `ℓ` rounds lies in `[0, 1]`, and one
minus it is at most `∑ h t` (the Weierstrass product inequality, a union bound). -/
theorem prod_bounds (h : ℕ → ℝ) (hh0 : ∀ t, 0 ≤ h t) (hh1 : ∀ t, h t ≤ 1) (ℓ : ℕ) :
    0 ≤ ∏ t ∈ Finset.range ℓ, (1 - h t) ∧ ∏ t ∈ Finset.range ℓ, (1 - h t) ≤ 1 ∧
      1 - ∏ t ∈ Finset.range ℓ, (1 - h t) ≤ ∑ t ∈ Finset.range ℓ, h t := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    obtain ⟨p0, p1, ps⟩ := ih
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have a0 : 0 ≤ 1 - h n := by linarith [hh1 n]
    have k0 : 0 ≤ (∏ t ∈ Finset.range n, (1 - h t)) * h n := mul_nonneg p0 (hh0 n)
    have k1 : (∏ t ∈ Finset.range n, (1 - h t)) * h n ≤ h n := by
      nlinarith [mul_nonneg (sub_nonneg.mpr p1) (hh0 n)]
    refine ⟨mul_nonneg p0 a0, ?_, ?_⟩
    · nlinarith
    · nlinarith

/-- Proposition 7.14, the delay before closure. A harm before the first finding has chance `x ≤ ρ`;
failing that, round `t` of the `ℓ` rounds of use between the finding and the closure harms with chance
`h t ≤ η` given no harm before it. A harm then has chance at most `x + (1 - x)(1 - ∏ (1 - h t))`, by the
chain rule over the rounds, and this is at most `ρ + ℓ η`. With constant chances, `x = ρ` and `h t = η`,
the left side is `ρ + (1 - ρ)(1 - (1 - η) ^ ℓ)`. -/
theorem bypass_delay_le (x ρ η : ℝ) (h : ℕ → ℝ) (ℓ : ℕ) (hx0 : 0 ≤ x) (hxρ : x ≤ ρ)
    (hh0 : ∀ t, 0 ≤ h t) (hhη : ∀ t, h t ≤ η) (hη1 : η ≤ 1) :
    x + (1 - x) * (1 - ∏ t ∈ Finset.range ℓ, (1 - h t)) ≤ ρ + ℓ * η := by
  have hh1 : ∀ t, h t ≤ 1 := fun t => le_trans (hhη t) hη1
  obtain ⟨p0, p1, ps⟩ := prod_bounds h hh0 hh1 ℓ
  have hs : ∑ t ∈ Finset.range ℓ, h t ≤ ℓ * η := by
    have k := Finset.sum_le_sum (s := Finset.range ℓ) (fun t _ => hhη t)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using k
  have hx : 0 ≤ x * (1 - ∏ t ∈ Finset.range ℓ, (1 - h t)) := mul_nonneg hx0 (by linarith)
  nlinarith

/-- Proposition 7.14, the closed form for constant chances. A round of use harms with chance `η`,
and otherwise ends in a finding with chance `ω`; the chance `x` of a harm before the first finding
solves `x = η + (1 - η)(1 - ω) x` (first-step analysis), and the only solution is
`η / (η + (1 - η) ω)`, the race bound `η / (η + κ)` with `κ = (1 - η) ω`, which is therefore attained. -/
theorem bypass_fixed_point (η ω x : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    x = η + (1 - η) * (1 - ω) * x ↔ x = η / (η + (1 - η) * ω) := by
  have hD : 0 < η + (1 - η) * ω := by
    have : 0 ≤ (1 - η) * ω := mul_nonneg (by linarith) hω0
    linarith
  have hDne : η + (1 - η) * ω ≠ 0 := hD.ne'
  constructor
  · intro hx
    have hxD : x * (η + (1 - η) * ω) = η := by linear_combination hx
    calc x = x * (η + (1 - η) * ω) / (η + (1 - η) * ω) := by rw [mul_div_assoc, div_self hDne, mul_one]
      _ = η / (η + (1 - η) * ω) := by rw [hxD]
  · intro hx
    rw [hx]
    linear_combination div_mul_cancel₀ η hDne

/-- Proposition 13.7. A drawn seat is the adversary's with chance `a ≤ q`, and an honest seat takes the
adversary's offer with chance `b' ≤ b ≤ 1`; then it acts as the adversary's with chance at most
`q + (1 - q) b`. -/
theorem offers_turn_le (a q b b' : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (haq : a ≤ q)
    (hb'0 : 0 ≤ b') (hb'b : b' ≤ b) (hb1 : b ≤ 1) :
    a + (1 - a) * b' ≤ q + (1 - q) * b := by
  clear ha0 hb'0
  have e : q + (1 - q) * b - (a + (1 - a) * b') = (q - a) * (1 - b) + (1 - a) * (b - b') := by ring
  have h1 : 0 ≤ (q - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - a) * (b - b') := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Proposition 13.7, the capital bound. If each turned seat costs the adversary at least `P > 0` and
it can pay at most `β`, it turns at most `β / P` seats. -/
theorem offers_capital (n : ℕ) (P β : ℝ) (hP : 0 < P) (h : (n : ℝ) * P ≤ β) :
    (n : ℝ) ≤ β / P := by
  rw [le_div_iff₀ hP]
  exact h

/-- Proposition 14.8, the product step. A candidate compromised with chance `x ≤ ε`, and passed by all
assessors, given that it is compromised, with chance `y ≤ B` (Proposition 7.3), is compromised and
admitted with chance `x y ≤ ε B`. -/
theorem screening_le (x y ε B : ℝ) (hx0 : 0 ≤ x) (hxε : x ≤ ε) (hy0 : 0 ≤ y) (hyB : y ≤ B) :
    x * y ≤ ε * B := by
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hyB), mul_nonneg (sub_nonneg.mpr hxε) (le_trans hy0 hyB)]

/-- Proposition 14.8 with Proposition 14.7: screening that passes a compromised candidate with chance at most `B`,
`0 < B ≤ 1`, lets the input budget `ε₂` of Proposition 14.7 grow to `ε₂ / B`: the screened product `(ε + ε₂ / B) B` is
at most the unscreened `ε + ε₂`, so a share that `ε + ε₂` meets is met with screening. -/
theorem screening_share (ε ε₂ B : ℝ) (hε : 0 ≤ ε) (hB0 : 0 < B) (hB1 : B ≤ 1) :
    (ε + ε₂ / B) * B ≤ ε + ε₂ := by
  have hB : B ≠ 0 := hB0.ne'
  have e : (ε + ε₂ / B) * B = ε * B + ε₂ := by
    rw [add_mul, div_mul_cancel₀ ε₂ hB]
  rw [e]
  nlinarith [mul_nonneg hε (sub_nonneg.mpr hB1)]

end Veil.Levers

end

/-! ## Propositions 6.5, 7.4, 7.5 and 9.6, and Section 10: passes and freezes, unit factors, held draws, silent blocks, lineage shares -/

section

namespace Veil.Levers
open Finset BigOperators

/-! ## Proposition 7.5 (approval freeze) -/

/-- A seat compares passing, worth `(1 - P) - x P + φ`, with refusing, worth `-y + φ`; the payment `φ` for every
decision cancels, and passing is preferred exactly when `P < (1 + y) / (1 + x)`. -/
theorem pass_iff (P x y φ : ℝ) (hx : 0 < 1 + x) :
    (-y + φ < (1 - P) - x * P + φ) ↔ P < (1 + y) / (1 + x) := by
  rw [lt_div_iff₀ hx]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Some doubt `θ ∈ [0, 1]` is passed exactly when `p0 < (1 + y) / (1 + x)`: the freeze is `p0 ≥ (1 + y) / (1 + x)`. -/
theorem freeze_iff (p0 p1 x y : ℝ) (hx : 0 < 1 + x) (h01 : p0 ≤ p1) :
    (∃ θ ∈ Set.Icc (0 : ℝ) 1, p0 + θ * (p1 - p0) < (1 + y) / (1 + x)) ↔ p0 < (1 + y) / (1 + x) := by
  clear hx
  constructor
  · rintro ⟨θ, ⟨hθ0, _⟩, hlt⟩
    have : 0 ≤ θ * (p1 - p0) := mul_nonneg hθ0 (by linarith)
    linarith
  · intro h
    exact ⟨0, Set.mem_Icc.mpr ⟨le_refl 0, zero_le_one⟩, by simpa using h⟩

/-! ## Proposition 7.4 (one seat for a unit): the per-draw factor -/

/-- With `c ≥ 1` seats per unit, the chance factor `(m - i)/(U - i)` of drawing distinct units never exceeds the factor
`(m c - i)/(U c - i)` of drawing seats. -/
theorem unit_factor_le (m U c i : ℝ) (hc : 1 ≤ c) (hi : 0 ≤ i) (him : i < m) (hmU : m ≤ U) :
    (m - i) / (U - i) ≤ (m * c - i) / (U * c - i) := by
  have hU : 0 < U - i := by linarith
  have hU0 : 0 < U := by linarith
  have hUc : 0 < U * c - i := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) hU0.le]
  rw [div_le_div_iff₀ hU hUc]
  nlinarith [mul_nonneg (mul_nonneg hi (sub_nonneg.mpr hc)) (sub_nonneg.mpr hmU)]

/-! ## Proposition 9.6 (holds and the eligible pool) -/

/-- (1) After `i ≤ k - 1` draws from a pool of `N` seats with `h` honest seats removed, the per-draw bound
`A / (N - h - i)` is at most `A / (N - h - k + 1)`. -/
theorem held_draw_le (A N h i k : ℕ) (hik : i + 1 ≤ k) (hN : h + k ≤ N) :
    (A : ℝ) / ((N - h - i : ℕ) : ℝ) ≤ (A : ℝ) / ((N - h - k + 1 : ℕ) : ℝ) := by
  clear hN
  rcases Nat.eq_zero_or_pos (N - h - i) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · have hle : N - h - k + 1 ≤ N - h - i := by omega
    have hpos2 : (0 : ℝ) < ((N - h - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg A) hpos2 (by exact_mod_cast hle)

/-- (2a) With `h` honest seats silent, a withholding coalition of `C` seats leaves fewer than `Q` approvals exactly when
`C ≥ N - Q + 1 - h`. -/
theorem silent_block_iff (N Q h C : ℤ) : N - h - C < Q ↔ N - Q + 1 - h ≤ C := by
  omega

/-- (2b) Two conflicting entries, approved by disjoint sets `a`, `b` of the `N - h - C` voting honest seats together
with the coalition, need `C ≥ 2Q - N + h`. -/
theorem silent_conflict_le (N Q h C a b : ℤ) (hab : a + b ≤ N - h - C) (ha : Q ≤ C + a) (hb : Q ≤ C + b) :
    2 * Q - N + h ≤ C := by
  omega

/-! ## Proposition 6.5 (a class charged at every party) -/

/-- The exposure of any `m'` parties is at most the class's total, for non-negative exposures. -/
theorem subset_sum_le_total {ι : Type*} [Fintype ι] (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (s : Finset ι) :
    ∑ p ∈ s, e p ≤ ∑ p, e p := by
  exact Finset.sum_le_univ_sum_of_nonneg he

/-! ## Section 10, successors (the share of each successor, counted by lineage): the sum stays below `δ_S` -/

/-- (helper) The telescoping sum `∑_{l < L} 1/((l + 1)(l + 2)) = 1 - 1/(L + 1)`. -/
theorem telescope (L : ℕ) :
    ∑ l ∈ range L, (1 : ℝ) / (((l : ℝ) + 1) * ((l : ℝ) + 2)) = 1 - 1 / ((L : ℝ) + 1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The share `δ / ((ℓ+1)(ℓ+2)(i+1)(i+2))` of the `(i+1)`-th successor of the `(ℓ+1)`-th lineage sums to at most `δ`. -/
theorem lineage_shares_le (δ : ℝ) (hδ : 0 ≤ δ) (L I : ℕ) :
    ∑ l ∈ range L, ∑ i ∈ range I,
      δ / (((l : ℝ) + 1) * ((l : ℝ) + 2) * (((i : ℝ) + 1) * ((i : ℝ) + 2))) ≤ δ := by
  have e : ∀ l i : ℕ, δ / (((l : ℝ) + 1) * ((l : ℝ) + 2) * (((i : ℝ) + 1) * ((i : ℝ) + 2))) =
      (δ * (1 / (((l : ℝ) + 1) * ((l : ℝ) + 2)))) * (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) := by
    intro l i
    rw [mul_one_div, mul_one_div, div_div]
  simp_rw [e]
  rw [← Finset.sum_mul_sum, ← Finset.mul_sum, telescope, telescope]
  have hL0 : 0 ≤ 1 / ((L : ℝ) + 1) := by positivity
  have hL1 : 1 / ((L : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hI0 : 0 ≤ 1 / ((I : ℝ) + 1) := by positivity
  nlinarith [mul_nonneg hδ hL0, mul_nonneg (mul_nonneg hδ (sub_nonneg.mpr hL1)) hI0]

end Veil.Levers

end

/-! ## Propositions 7.10 and 8.4: holds, mixtures of states, the top moment, the cost of spreading, chosen seats, waits by priority -/

section

namespace Veil.Levers
open Finset BigOperators

/-! ## Proposition 7.10 (a batch held for its plants) -/

/-- Part (b), one state: with adversarial share `q' ≤ qb` and honest pass chance `θ ∈ [0, 1]`, the chance that the
attempt passes its `k` seats while none of `P` plants passes its `kP` honest seats is at most the same expression
at `qb`. Both factors rise with the adversarial share. -/
theorem hold_state_le (q' qb θ : ℝ) (k kP P : ℕ) (hq0 : 0 ≤ q') (hqq : q' ≤ qb) (hqb : qb ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (q' + (1 - q') * θ) ^ k * (1 - ((1 - q') * θ) ^ kP) ^ P
      ≤ (qb + (1 - qb) * θ) ^ k * (1 - ((1 - qb) * θ) ^ kP) ^ P := by
  have h1 : 0 ≤ 1 - θ := by linarith
  have hq1 : 0 ≤ 1 - q' := by linarith
  have ha0 : 0 ≤ q' + (1 - q') * θ := by nlinarith [mul_nonneg hq0 h1]
  have hab : q' + (1 - q') * θ ≤ qb + (1 - qb) * θ := by nlinarith [mul_nonneg (sub_nonneg.2 hqq) h1]
  have hc0 : 0 ≤ (1 - qb) * θ := mul_nonneg (by linarith) hθ0
  have hcc : (1 - qb) * θ ≤ (1 - q') * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0
  have hc1 : (1 - q') * θ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hθ1 hq1]
  have hpow : ((1 - qb) * θ) ^ kP ≤ ((1 - q') * θ) ^ kP := pow_le_pow_left₀ hc0 hcc kP
  have hpow1 : ((1 - q') * θ) ^ kP ≤ 1 := pow_le_one₀ (le_trans hc0 hcc) hc1
  have hb0 : 0 ≤ 1 - ((1 - q') * θ) ^ kP := by linarith
  have hbb : 1 - ((1 - q') * θ) ^ kP ≤ 1 - ((1 - qb) * θ) ^ kP := by linarith
  exact mul_le_mul (pow_le_pow_left₀ ha0 hab k) (pow_le_pow_left₀ hb0 hbb P) (pow_nonneg hb0 P)
    (pow_nonneg (le_trans ha0 hab) k)

/-- Part (b), the mixture over states: states at or below `θ0` give at most `r = ρ0^k`, the others at most `G`, and
the others have chance `s' ≤ s`. Then the escape chance is at most `r + s * max (G - r) 0`. -/
theorem hold_mixture_le (s' s r G : ℝ) (hs0 : 0 ≤ s') (hss : s' ≤ s) (hs1 : s' ≤ 1) :
    s' * G + (1 - s') * r ≤ r + s * max (G - r) 0 := by
  rcases le_total 0 (G - r) with h | h
  · rw [max_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_right hss h]
  · rw [max_eq_right h]
    nlinarith [mul_nonneg hs0 (neg_nonneg.2 h)]

/-- Part (a), one state: the binomial expansion of `(qb + p)^k` times the chance `N` that no other plant passes,
term by term. -/
theorem hold_expand (qb p N : ℝ) (k : ℕ) :
    (qb + p) ^ k * N = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * qb ^ (k - j) * (p ^ j * N) := by
  rw [add_comm qb p, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Part (c): a batch's `P + 1` plants of a class, on a finite space `Ω` of outcomes with weights `w`; `pass i o`
says that plant `i` passes its panel in the outcome `o`. If the event "plant `i` passes and no other passes" has the
same weight for every `i` (the plants are drawn alike), then its weight for plant `0`, which is `π^(P)_k` when
`k_P = k`, is the weight of the outcomes in which exactly one plant passes, divided by `P + 1`: the `P + 1` events are
disjoint and their union is that exactly one passes. -/
theorem hold_top_moment {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool)
    (hsame : ∀ i : Fin (P + 1),
      ∑ o ∈ univ.filter (fun o => pass i o = true ∧ ∀ j, j ≠ i → pass j o = false), w o =
        ∑ o ∈ univ.filter (fun o => pass 0 o = true ∧ ∀ j, j ≠ 0 → pass j o = false), w o) :
    ∑ o ∈ univ.filter (fun o => pass 0 o = true ∧ ∀ j, j ≠ 0 → pass j o = false), w o =
      (∑ o ∈ univ.filter (fun o => (univ.filter (fun i => pass i o = true)).card = 1), w o) / (P + 1) := by
  classical
  have hunion : (univ.filter (fun o => (univ.filter (fun i => pass i o = true)).card = 1)) =
      (univ : Finset (Fin (P + 1))).biUnion
        (fun i => univ.filter (fun o => pass i o = true ∧ ∀ j, j ≠ i → pass j o = false)) := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.card_eq_one]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_, fun j hj => ?_⟩
      · have hmem : i ∈ univ.filter (fun i => pass i o = true) := by
          rw [hi]
          exact Finset.mem_singleton_self i
        simpa using hmem
      · have hmem : j ∉ univ.filter (fun i => pass i o = true) := by
          rw [hi]
          simpa using hj
        simpa using hmem
    · rintro ⟨i, hi, hj⟩
      refine ⟨i, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        by_contra hne
        rw [hj j hne] at h
        exact Bool.false_ne_true h
      · rintro rfl
        exact hi
  have hdisj : ((univ : Finset (Fin (P + 1))) : Set (Fin (P + 1))).PairwiseDisjoint
      (fun i => univ.filter (fun o => pass i o = true ∧ ∀ j, j ≠ i → pass j o = false)) := by
    intro i _ i' _ hii'
    apply Finset.disjoint_left.2
    intro o ho ho'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ho'
    have hf := ho.2 i' (Ne.symm hii')
    rw [ho'.1] at hf
    simp at hf
  rw [hunion, Finset.sum_biUnion hdisj, Finset.sum_congr rfl (fun i _ => hsame i), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hP : (0 : ℝ) < (P : ℝ) + 1 := by positivity
  rw [eq_div_iff hP.ne']
  push_cast
  ring

/-! ## Proposition 8.4 (spreading the fall) -/

/-- The least cost of a product target: positive spendings `x i = κ i * y i` over `F` factors whose product is at
least `T` cost at least `F * T ^ (1 / F)` in total (arithmetic and geometric means). -/
theorem spread_cost_ge {F : ℕ} (hF : 0 < F) (x : Fin F → ℝ) (hx : ∀ i, 0 < x i) (T : ℝ) (hT : 0 < T)
    (hprod : T ≤ ∏ i, x i) :
    (F : ℝ) * T ^ ((1 : ℝ) / F) ≤ ∑ i, x i := by
  have hFpos : (0 : ℝ) < F := by exact_mod_cast hF
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) x (fun _ _ => zero_le_one)
    (by simp [hF]) (fun i _ => le_of_lt (hx i))
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at h
  have h2 : T ^ ((1 : ℝ) / F) ≤ (∏ i, x i) ^ ((1 : ℝ) / F) :=
    Real.rpow_le_rpow (le_of_lt hT) hprod (by positivity)
  rw [one_div] at h2
  calc (F : ℝ) * T ^ ((1 : ℝ) / F) = (F : ℝ) * T ^ ((F : ℝ)⁻¹) := by rw [one_div]
    _ ≤ (F : ℝ) * ((∑ i, x i) / F) := mul_le_mul_of_nonneg_left (le_trans h2 h) hFpos.le
    _ = ∑ i, x i := by field_simp

/-- Equal spending attains the bound. -/
theorem spread_cost_eq {F : ℕ} (hF : 0 < F) (T : ℝ) (hT : 0 < T) :
    ∑ _i : Fin F, T ^ ((1 : ℝ) / F) = (F : ℝ) * T ^ ((1 : ℝ) / F) ∧
      ∏ _i : Fin F, T ^ ((1 : ℝ) / F) = T := by
  refine ⟨?_, ?_⟩
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div]
    exact Real.rpow_inv_natCast_pow hT.le (Nat.pos_iff_ne_zero.1 hF)

/-! ## Comparators (Sections 13 and 14) -/

/-- Lever 159: a seat chosen by the requester passes every attempt, so the escape chance with one chosen seat among
`k` is `s + (1 - s) ρ^(k-1)`, never below the drawn `s + (1 - s) ρ^k`. -/
theorem chosen_seat_ge (s ρ : ℝ) (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    s + (1 - s) * ρ ^ (k + 1) ≤ s + (1 - s) * ρ ^ k := by
  have h1 : ρ ^ (k + 1) ≤ ρ ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hρ0 k) hρ1
  have h2 : 0 ≤ 1 - s := by linarith
  linarith [mul_le_mul_of_nonneg_left h1 h2]

/-- Lever 145: a class taken first waits at most `T + Y0u / Ω`; a reserve of rate `Ωr ≤ Ω` gives it
`T + Y0u / Ωr`, never less. -/
theorem priority_wait_le (T Y0u Ω Ωr : ℝ) (hY : 0 ≤ Y0u) (hr : 0 < Ωr) (hrΩ : Ωr ≤ Ω) :
    T + Y0u / Ω ≤ T + Y0u / Ωr := by
  have h := div_le_div_of_nonneg_left hY hr hrΩ
  linarith

end Veil.Levers

end

/-! ## Propositions 13.1, 5.4, 13.3 and 8.7: a duty on the clock, recoverable states, grants made at once, the amplification bound -/

section

open scoped BigOperators NNReal

namespace Veil.Levers
noncomputable section

open Classical

open Veil.Viability (LedgerGame Sustains Viable)

/-! ## A. A duty on the clock -/

/-- A trigger for an obligation's fallback. At each round it reads the round itself, from the clock outside the
holders, and one bit: whether a request to act arrived in that round from the party or from the controller. It
returns whether the fallback is called in that round. -/
abbrev Trigger := ℕ → Bool → Bool

/-- `Discharges tr R D T`: in every outage the certificate admits, the trigger discharges an obligation due by round
`T`. An outage is the round `r ≤ R` from which the fallback is ready (and stays ready), the number `d ≤ D` of rounds
a call takes to complete, and the record of requests, any sequence of bits, silence included; every combination may
occur. The trigger never calls before the fallback is ready, and some call made at a round `t ≥ r` completes by the
deadline, `t + d ≤ T`. Repeated calls are one commitment (Section 7), so only the existence of one is asked. -/
def Discharges (tr : Trigger) (R D T : ℕ) : Prop :=
  ∀ r ≤ R, ∀ d ≤ D, ∀ req : ℕ → Bool,
    (∀ t, tr t (req t) = true → r ≤ t) ∧ (∃ t, tr t (req t) = true ∧ r ≤ t ∧ t + d ≤ T)

/-- **A duty on the clock (Proposition 13.1, part 1).** Some trigger discharges the obligation in every admitted outage
exactly when the readiness bound plus the completion bound fits before the deadline, `R + D ≤ T`; calling at round `R`,
whatever the requests, attains it. -/
theorem clock_trigger_iff (R D T : ℕ) : (∃ tr, Discharges tr R D T) ↔ R + D ≤ T := by
  constructor
  · rintro ⟨tr, h⟩
    obtain ⟨-, t, -, ht1, ht2⟩ := h R le_rfl D le_rfl (fun _ => false)
    omega
  · intro h
    refine ⟨fun t _ => decide (t = R), ?_⟩
    intro r hr d hd req
    refine ⟨fun t ht => ?_, R, by simp, hr, by omega⟩
    have htR : t = R := of_decide_eq_true ht
    omega

/-- **Silence defeats a trigger that waits for a request (Proposition 13.1, part 2).** A trigger that never calls in a
round without a request discharges nothing, whatever `R`, `D` and `T`: the silent record is admitted. -/
theorem request_only_fails (tr : Trigger) (hreq : ∀ t, tr t false = false) (R D T : ℕ) :
    ¬ Discharges tr R D T := by
  intro h
  obtain ⟨-, t, ht, -⟩ := h 0 (Nat.zero_le _) 0 (Nat.zero_le _) (fun _ => false)
  rw [hreq] at ht
  exact Bool.false_ne_true ht

/-! ## B. Recoverable states (Proposition 5.4), on the ledger game of Proposition 5.2 -/

variable {W A : Type}

/-- `RunOf G pol w ℓ ws`: the list `ws` of (state, allowance left) pairs is a run of `n = ws.length` rounds from
`(w, ℓ)` under the policy `pol`, which picks an action from the public state and what remains; each round's hazard is
debited and the next state is one the certificate admits. -/
inductive RunOf (G : LedgerGame W A) (pol : W → ℝ≥0 → A) : W → ℝ≥0 → List (W × ℝ≥0) → Prop
  | nil (w : W) (ℓ : ℝ≥0) : RunOf G pol w ℓ []
  | cons {w : W} {ℓ : ℝ≥0} {w' : W} {rest : List (W × ℝ≥0)} :
      w' ∈ G.next w (pol w ℓ) →
      RunOf G pol w' (ℓ - G.hazard w (pol w ℓ)) rest →
      RunOf G pol w ℓ ((w', ℓ - G.hazard w (pol w ℓ)) :: rest)

/-- **A recoverable set keeps every finite run (Proposition 5.4, part 1, its last sentence).** Let the policy, at every
ledger state of `S`, pick an action on the menu whose hazard is within what remains and whose admitted next states, with
the hazard debited, all lie in `S`. Then along every finite run from a state of `S`, every state visited, the first
included, lies in `S`, and the hazard of the action the policy picks there is within what then remains (spend). This is
the runtime-assurance argument (a recoverable set and an action certified for it) in the ledger game; Proposition 5.4,
part 2, adds that the recoverable states are the largest such set. -/
theorem run_stays (G : LedgerGame W A) (S : W → ℝ≥0 → Prop) (pol : W → ℝ≥0 → A)
    (hpol : ∀ w ℓ, S w ℓ → pol w ℓ ∈ G.acts w ∧ G.hazard w (pol w ℓ) ≤ ℓ ∧
      ∀ w' ∈ G.next w (pol w ℓ), S w' (ℓ - G.hazard w (pol w ℓ)))
    {w : W} {ℓ : ℝ≥0} {ws : List (W × ℝ≥0)} (hrun : RunOf G pol w ℓ ws) (hS : S w ℓ) :
    ∀ p ∈ (w, ℓ) :: ws, S p.1 p.2 ∧ G.hazard p.1 (pol p.1 p.2) ≤ p.2 := by
  revert hS
  induction hrun with
  | nil w ℓ =>
    intro hS p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨hS, (hpol _ _ hS).2.1⟩
  | @cons w ℓ w' rest hw' _ ih =>
    intro hS p hp
    rcases List.mem_cons.1 hp with hp | hp
    · subst hp
      exact ⟨hS, (hpol _ _ hS).2.1⟩
    · exact ih ((hpol _ _ hS).2.2 w' hw') p hp

/-- The game `G` held to a condition `C` on the public state (every obligation's fallback reserved, a quorum live,
a hold not yet lapsed): an action stays on the menu at `w` only if every admitted next state, and every state `mid`
says the round passes through on its way there (a switch to a fallback, a delay before an effect), meets `C`. -/
def restrict (G : LedgerGame W A) (C : W → Prop) (mid : W → A → W → Finset W) : LedgerGame W A where
  acts w := (G.acts w).filter (fun a => ∀ w' ∈ G.next w a, C w' ∧ ∀ x ∈ mid w a w', C x)
  next := G.next
  hazard := G.hazard

/-- **Recoverable states (Proposition 5.4, parts 1 and 2).** At a state that meets `C`, a ledger state is viable in the
restricted game (recoverable) exactly when it lies in some set that sustains itself in the restricted game and meets `C`
throughout. With `C` always true and no intermediate states this is the definition of `Viable`; in general it says that
the viability kernel of Proposition 5.2, computed on the restricted menu, is the largest recoverable set for the ledger
and the condition together. -/
theorem viable_restrict_iff (G : LedgerGame W A) (C : W → Prop) (mid : W → A → W → Finset W) (w : W) (ℓ : ℝ≥0)
    (hw : C w) :
    Viable (restrict G C mid) w ℓ ↔
      ∃ S : W → ℝ≥0 → Prop, Sustains (restrict G C mid) S ∧ (∀ v m, S v m → C v) ∧ S w ℓ := by
  constructor
  · rintro ⟨S, hS, hSw⟩
    refine ⟨fun v m => S v m ∧ C v, ?_, fun v m h => h.2, hSw, hw⟩
    rintro v m ⟨hv, -⟩
    obtain ⟨a, ha, hne, hle, hnext⟩ := hS v m hv
    refine ⟨a, ha, hne, hle, fun w' hw' => ⟨hnext w' hw', ?_⟩⟩
    have hkeep := (Finset.mem_filter.1 ha).2 w' hw'
    exact hkeep.1
  · rintro ⟨S, hS, -, hSw⟩
    exact ⟨S, hS, hSw⟩

/-- **A step judged on its round alone can lose recovery (Proposition 5.4, part 3).** There is a game with three public
states, ready, committed and lost, and two actions, hold and commit, in which commit at ready passes the round's own
checks (it stays on the restricted menu, since its next state, committed, is not lost, and its hazard `0` is within the
allowance `0`) while every action at committed leads to lost: with `C` = "not lost", ready is viable in the restricted
game (by holding), while committed is not viable there, so taking commit at ready does not keep it viable although it
passes the round's own check. (Stated for `Fin 3` states, `0` ready, `1` committed, `2` lost, and `Bool` actions, `true`
commit.) -/
theorem local_check_insufficient :
    ∃ G : LedgerGame (Fin 3) Bool,
      (∀ a, ∀ w' ∈ G.next 1 a, w' = 2) ∧ (G.next 0 true = {1}) ∧ (G.next 0 false = {0}) ∧
      true ∈ (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)).acts 0 ∧ G.hazard 0 true = 0 ∧
      Viable (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)) 0 0 ∧
      ¬ Viable (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)) 1 0 := by
  refine ⟨⟨fun _ => Finset.univ, fun w a => if w = 0 then (if a then {1} else {0}) else {2}, fun _ _ => 0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a w' hw'
    simpa using hw'
  · simp
  · simp
  · simp [restrict]
  · rfl
  · refine ⟨fun v _ => v = 0, ?_, rfl⟩
    intro v m hv
    subst hv
    refine ⟨false, ?_, ?_, ?_, ?_⟩
    · simp [restrict]
    · simp [restrict]
    · simp [restrict]
    · intro w' hw'
      simpa [restrict] using hw'
  · rintro ⟨S, hS, h1⟩
    obtain ⟨a, ha, -⟩ := hS 1 0 h1
    simp [restrict] at ha

/-! ## C. Grants made at once -/

/-- The states reachable from the results of grants made separately from one recorded state, by merging two
reachable states, any number of times. -/
inductive Generated {S : Type} (leaf : S → Prop) (merge : S → S → S) : S → Prop
  | leaf {s : S} : leaf s → Generated leaf merge s
  | join {a b : S} : Generated leaf merge a → Generated leaf merge b → Generated leaf merge (merge a b)

/-- **The merge criterion (Proposition 13.3, part 1).** Every state reachable by merges keeps the condition `safe`
exactly when every separate result keeps it and the merge of any two reachable states that keep it keeps it. -/
theorem merges_safe_iff {S : Type} (leaf safe : S → Prop) (merge : S → S → S) :
    (∀ s, Generated leaf merge s → safe s) ↔
      (∀ s, leaf s → safe s) ∧
        (∀ a b, Generated leaf merge a → Generated leaf merge b → safe a → safe b → safe (merge a b)) := by
  constructor
  · intro h
    exact ⟨fun s hs => h s (Generated.leaf hs), fun a b ha hb _ _ => h _ (Generated.join ha hb)⟩
  · rintro ⟨hleaf, hmerge⟩ s hs
    induction hs with
    | leaf h => exact hleaf _ h
    | join ha hb iha ihb => exact hmerge _ _ ha hb iha ihb

variable {ι : Type} [Fintype ι]

/-- A separate result under a *divided* budget: one grantor `i` has consumed, since the recorded state, at most its
share `b i`; no other grantor has consumed anything. A state records, for each grantor, what it has consumed; two
states merge by taking for each grantor the larger record (a grantor's consumption seen on two paths is counted
once). -/
def leafDivided (b : ι → ℝ≥0) (s : ι → ℝ≥0) : Prop :=
  ∃ i, (∀ j, j ≠ i → s j = 0) ∧ s i ≤ b i

/-- A separate result under a *copied* budget: one grantor has consumed at most the whole free amount `B` it saw. -/
def leafCopied (B : ℝ≥0) (s : ι → ℝ≥0) : Prop :=
  ∃ i, (∀ j, j ≠ i → s j = 0) ∧ s i ≤ B

/-- **Budgets that divide keep their bound under every merge (Proposition 13.3, part 2).** If the shares sum to at most
the free amount `B`, every state reachable by merges of results under the divided budget has consumed at most `B` in
all. -/
theorem divided_merges_safe (b : ι → ℝ≥0) (B : ℝ≥0) (hb : ∑ i, b i ≤ B) (s : ι → ℝ≥0)
    (hs : Generated (leafDivided b) (· ⊔ ·) s) : ∑ i, s i ≤ B := by
  have key : ∀ i, s i ≤ b i := by
    induction hs with
    | leaf h =>
      obtain ⟨i, hi0, hib⟩ := h
      intro j
      by_cases hj : j = i
      · subst hj
        exact hib
      · rw [hi0 j hj]
        exact zero_le
    | join _ _ iha ihb =>
      intro j
      exact sup_le (iha j) (ihb j)
  calc ∑ i, s i ≤ ∑ i, b i := Finset.sum_le_sum fun i _ => key i
    _ ≤ B := hb

/-- **Budgets that are copied do not (Proposition 13.3, part 3).** With any two grantors `i ≠ j` and any positive free
amount `B`, two results that each consumed at most the free amount they saw merge into a state that has consumed
`2 * B`, more than the free amount. -/
theorem copied_merge_unsafe (B : ℝ≥0) (hB : 0 < B) (i j : ι) (hij : i ≠ j) :
    ∃ s t : ι → ℝ≥0, leafCopied B s ∧ leafCopied B t ∧ ∑ k, (s ⊔ t) k = 2 * B ∧ ¬ (∑ k, (s ⊔ t) k ≤ B) := by
  have hsum : ∀ k, ((fun k => if k = i then B else 0) ⊔ (fun k => if k = j then B else 0)) k =
      (if k = i then B else 0) + (if k = j then B else 0) := by
    intro k
    simp only [Pi.sup_apply]
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · simp [hki]
  have h2 : ∑ k, ((fun k => if k = i then B else 0) ⊔ (fun k => if k = j then B else 0)) k = 2 * B := by
    rw [Finset.sum_congr rfl (fun k _ => hsum k), Finset.sum_add_distrib]
    simp [two_mul]
  refine ⟨fun k => if k = i then B else 0, fun k => if k = j then B else 0, ⟨i, fun k hk => by simp [hk], by simp⟩,
    ⟨j, fun k hk => by simp [hk], by simp⟩, h2, ?_⟩
  rw [h2, two_mul]
  exact not_le.2 (lt_add_of_pos_left B hB)

/-! ## D. The amplification bound, and carrying a record -/

variable {τ : Type} [Fintype τ]

/-- The chance of an event `H` (a set of traces of one unit of exposure) under the weights `P`. -/
def prob (P : τ → ℝ) (H : τ → Prop) : ℝ := ∑ t ∈ Finset.univ.filter H, P t

/-- **The amplification bound, for a finite set of traces (Proposition 8.7, part 1).** Let `P` be a law on the finite
set of traces (nonnegative, summing to one) and `P0` nonnegative weights. If `P t ≤ K * P0 t` for every trace, then
every event has chance at most `min 1 (K * prob P0 H)` under `P`. -/
theorem amplification (P P0 : τ → ℝ) (hP : ∀ t, 0 ≤ P t) (hP1 : ∑ t, P t = 1) (hP0 : ∀ t, 0 ≤ P0 t)
    (K : ℝ) (hK : ∀ t, P t ≤ K * P0 t) (H : τ → Prop) :
    prob P H ≤ min 1 (K * prob P0 H) := by
  unfold prob
  refine le_min ?_ ?_
  · calc ∑ t ∈ Finset.univ.filter H, P t ≤ ∑ t, P t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => hP t)
      _ = 1 := hP1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hK t

/-- **A record carried at a certified ratio, for a finite set of traces (Proposition 8.7, part 2).** If a certified
configuration's chance of the harm per unit of exposure is at most `up` (its record), the changed configuration's law is
within `K ≥ 0` of it on every trace, and the no-record bound `u0` holds for the changed configuration, then its chance
of the harm is at most `min u0 (K * up)`. -/
theorem record_carry (P P0 : τ → ℝ) (hP : ∀ t, 0 ≤ P t) (hP0 : ∀ t, 0 ≤ P0 t)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ t, P t ≤ K * P0 t) (H : τ → Prop) (up u0 : ℝ)
    (hrec : prob P0 H ≤ up) (hnone : prob P H ≤ u0) :
    prob P H ≤ min u0 (K * up) := by
  refine le_min hnone ?_
  unfold prob at hrec ⊢
  calc ∑ t ∈ Finset.univ.filter H, P t ≤ ∑ t ∈ Finset.univ.filter H, K * P0 t :=
        Finset.sum_le_sum fun t _ => hK t
    _ = K * ∑ t ∈ Finset.univ.filter H, P0 t := (Finset.mul_sum _ _ _).symm
    _ ≤ K * up := mul_le_mul_of_nonneg_left hrec hK0

/-- The mass of a path of steps under step weights that may depend on the history so far (most recent first). A step
weight is the chance of the configuration's action times the chance of the world's response, given the history. -/
def pathMass {α : Type} (step : List α → α → ℝ) : List α → List α → ℝ
  | _, [] => 1
  | h, a :: rest => step h a * pathMass step (a :: h) rest

/-- (helper) A path's mass is nonnegative when every step weight is. -/
theorem pathMass_nonneg {α : Type} (step : List α → α → ℝ) (hs : ∀ h a, 0 ≤ step h a) :
    ∀ h p : List α, 0 ≤ pathMass step h p
  | _, [] => by simp [pathMass]
  | h, a :: rest => by
    simp only [pathMass]
    exact mul_nonneg (hs h a) (pathMass_nonneg step hs (a :: h) rest)

/-- **Caps multiply along a path (Proposition 8.7, part 3).** If at every history each step's weight is at most `k`
times the base configuration's (the world's response being the same for both, so that the cap on actions is a cap on
steps), a path of `n` steps has at most `k ^ n` times the base mass. -/
theorem path_cap {α : Type} (step step0 : List α → α → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hs : ∀ h a, 0 ≤ step h a) (hs0 : ∀ h a, 0 ≤ step0 h a) (hcap : ∀ h a, step h a ≤ k * step0 h a)
    (h p : List α) :
    pathMass step h p ≤ k ^ p.length * pathMass step0 h p := by
  induction p generalizing h with
  | nil => simp [pathMass]
  | cons a rest ih =>
    simp only [pathMass, List.length_cons]
    have h1 := ih (a :: h)
    have h2 := hcap h a
    have h3 := pathMass_nonneg step hs (a :: h) rest
    calc step h a * pathMass step (a :: h) rest
        ≤ (k * step0 h a) * (k ^ rest.length * pathMass step0 (a :: h) rest) :=
          mul_le_mul h2 h1 h3 (le_trans (hs h a) h2)
      _ = k ^ (rest.length + 1) * (step0 h a * pathMass step0 (a :: h) rest) := by ring

/-- **A change confined by routing (Proposition 8.7, part 4, the averaging step, for a route drawn independently of the
unit).** If the enforcement point routes a share `r` of the units of exposure to a changed part, whose chance of the
harm per unit is at most the no-record bound `u0`, and the rest to the certified configuration, whose chance on the
units the route keeps is at most its record `up` (the premise `hold ≤ up`), the chance per unit is at most
`(1 - r) * up + r * u0`. -/
theorem routed_bound (r up u0 hold hnew : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hold_le : hold ≤ up) (hnew_le : hnew ≤ u0) :
    (1 - r) * hold + r * hnew ≤ (1 - r) * up + r * u0 := by
  have h1 : (1 - r) * hold ≤ (1 - r) * up := mul_le_mul_of_nonneg_left hold_le (by linarith)
  have h2 : r * hnew ≤ r * u0 := mul_le_mul_of_nonneg_left hnew_le hr0
  linarith

end

end Veil.Levers

end

/-! ## Propositions 6.5, 7.4, 7.10 and 8.7 (part 2, in the round): the claims the statements above leave unstated -/

section

open scoped BigOperators

namespace Veil.Levers

/-! ## Proposition 6.5 (a class charged at every party), in full -/

/-- (helper) For nonnegative exposures `Top_m(e)` is at most the total, for every `m` (it is `0` for `m > n`). -/
theorem more_topSum_le_sum {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (m : ℕ) :
    Veil.topSum m e ≤ ∑ p, e p := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, -, hAe⟩ := Veil.exists_topSum_eq m e hm
    rw [← hAe]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun p _ _ => he p
  · rw [Veil.topSum_of_lt e hm]
    exact Finset.sum_nonneg fun p _ => he p

/-- **Proposition 6.5, first claim.** For a class's exposures `e ≥ 0` over the `n` parties and `c ≥ 0`, the class's
deliberate term charged with `m = n`, `c Σ_p e_p`, is at least `c Top_{m'}(e)` for every `m' ≤ n`. -/
theorem class_total_ge_top {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (c : ℝ)
    (hc : 0 ≤ c) (m' : ℕ) (hm' : m' ≤ Fintype.card ι) :
    c * Veil.topSum m' e ≤ c * ∑ p, e p := by
  clear hm'
  exact mul_le_mul_of_nonneg_left (more_topSum_le_sum e he m') hc

/-- **Proposition 6.5, second claim.** For `e ≥ 0` and `c ≥ 0`, the class total `c Σ_p e_p` is at least the deliberate
term of Proposition 6.3, `c (1 − m_L/n_L) Top_m(e) + (c m_L/n_L) Σ_p e_p`, for every `m_L ≤ n_L` and every `m`. -/
theorem class_total_ge_lineage_term {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (he : ∀ p, 0 ≤ e p)
    (c : ℝ) (hc : 0 ≤ c) (m mL nL : ℕ) (hmL : mL ≤ nL) :
    c * (1 - (mL : ℝ) / nL) * Veil.topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p ≤ c * ∑ p, e p := by
  have hT := more_topSum_le_sum e he m
  have hl1 : (mL : ℝ) / nL ≤ 1 := by
    rcases Nat.eq_zero_or_pos nL with h0 | hpos
    · subst h0
      simp
    · rw [div_le_one (by exact_mod_cast hpos)]
      exact_mod_cast hmL
  have h1 : (1 - (mL : ℝ) / nL) * Veil.topSum m e ≤ (1 - (mL : ℝ) / nL) * ∑ p, e p :=
    mul_le_mul_of_nonneg_left hT (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  calc c * (1 - (mL : ℝ) / nL) * Veil.topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p
      = c * ((1 - (mL : ℝ) / nL) * Veil.topSum m e) + c * ((mL : ℝ) / nL) * ∑ p, e p := by ring
    _ ≤ c * ((1 - (mL : ℝ) / nL) * ∑ p, e p) + c * ((mL : ℝ) / nL) * ∑ p, e p := by linarith
    _ = c * ∑ p, e p := by ring

/-- **Proposition 6.5, "whatever number of parties and lineages act together".** Each party's class exposure is routed
among lineages, `r p ℓ ≥ 0`, so that party `p`'s exposure is `e p = Σ_ℓ r p ℓ` (the routing of `Veil.lineage_lower`).
Any set `A` of parties, of any size, acting with any set `B` of lineages controls the work run by `A` or on `B`; for
`c ≥ 0`, `c` times it is at most the class's term charged with `m = n`, `c Σ_p e_p`. -/
theorem class_total_any_coalition {ι Λ : Type} [Fintype ι] [Fintype Λ] [DecidableEq ι] [DecidableEq Λ]
    (r : ι → Λ → ℝ) (hr : ∀ p ℓ, 0 ≤ r p ℓ) (c : ℝ) (hc : 0 ≤ c) (A : Finset ι) (B : Finset Λ) :
    c * ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ B then r p ℓ else 0) ≤ c * ∑ p, ∑ ℓ, r p ℓ := by
  apply mul_le_mul_of_nonneg_left _ hc
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun ℓ _ => ?_
  split_ifs
  · exact le_rfl
  · exact hr p ℓ

/-- **Proposition 6.5, the common cap.** A class served alone from an allotment `a`, with no demand binding, so every
party is served the same `θ`: charged with `m = n`, its certified hazard `Veil.hazard n c u θ` is `(c n + U) θ` with
`U = Σ_p u_p`, so it is within the allotment exactly when `θ ≤ a/(c n + U)`. The common cap is `a/(c n + U)`. -/
theorem class_common_cap_iff {ι : Type} [Fintype ι] [DecidableEq ι] (c a θ : ℝ) (u : ι → ℝ)
    (hpos : 0 < c * Fintype.card ι + ∑ p, u p) :
    Veil.hazard (Fintype.card ι) c u (fun _ => θ) ≤ a ↔ θ ≤ a / (c * Fintype.card ι + ∑ p, u p) := by
  rw [Veil.hazard_const (Fintype.card ι) c θ u le_rfl, le_div_iff₀ hpos, mul_comm θ]

/-! ## Proposition 7.4 (one seat for a unit): the last claim -/

/-- (helper) The seat product `∏_{i<k} (m c − i)/(U c − i)` is nonnegative when `m ≤ U`: its factors are nonnegative
for `k ≤ m c`, and it has the zero factor at `i = m c` otherwise. -/
theorem more_seat_prod_nonneg (m U c k : ℕ) (hmU : m ≤ U) :
    0 ≤ ∏ i ∈ Finset.range k, (((m : ℝ) * c - i) / ((U : ℝ) * c - i)) := by
  rcases le_or_gt k (m * c) with hk | hk
  · refine Finset.prod_nonneg fun i hi => ?_
    have h1 : i ≤ m * c := ((Finset.mem_range.mp hi).trans_le hk).le
    have h2 : m * c ≤ U * c := Nat.mul_le_mul_right c hmU
    have h1' : (i : ℝ) ≤ (m : ℝ) * c := by exact_mod_cast h1
    have h2' : (m : ℝ) * c ≤ (U : ℝ) * c := by exact_mod_cast h2
    exact div_nonneg (by linarith) (by linarith)
  · refine le_of_eq (Finset.prod_eq_zero (Finset.mem_range.mpr hk) ?_).symm
    simp

/-- (helper) The product form of Proposition 7.4's last claim, for every `k` (the premise `k ≤ U` is not used): for
`k ≤ m` each factor on the left is nonnegative and at most the factor on the right, since
`(m c − i)(U − i) − (m − i)(U c − i) = i (c − 1)(U − m) ≥ 0`; for `k > m` the left product has the zero factor at
`i = m`. -/
theorem more_unit_prod_le (m U c k : ℕ) (hc : 1 ≤ c) (hmU : m ≤ U) :
    ∏ i ∈ Finset.range k, (((m : ℝ) - i) / ((U : ℝ) - i)) ≤
      ∏ i ∈ Finset.range k, (((m : ℝ) * c - i) / ((U : ℝ) * c - i)) := by
  have hmU' : (m : ℝ) ≤ U := by exact_mod_cast hmU
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  rcases le_or_gt k m with hkm | hkm
  · have hlt : ∀ i ∈ Finset.range k, (i : ℝ) + 1 ≤ m := by
      intro i hi
      have h : i + 1 ≤ m := (Finset.mem_range.mp hi).trans_le hkm
      exact_mod_cast h
    refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
    · have hi' := hlt i hi
      exact div_nonneg (by linarith) (by linarith)
    · have hi' := hlt i hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hd1 : (0 : ℝ) < (U : ℝ) - i := by linarith
      have hd2 : (0 : ℝ) < (U : ℝ) * c - i := by nlinarith [mul_nonneg hU0 (sub_nonneg.mpr hc')]
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith [mul_nonneg (mul_nonneg hi0 (sub_nonneg.mpr hc')) (sub_nonneg.mpr hmU')]
  · have hL : ∏ i ∈ Finset.range k, (((m : ℝ) - i) / ((U : ℝ) - i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hkm) (by simp)
    rw [hL]
    exact more_seat_prod_nonneg m U c k hmU

/-- **Proposition 7.4, last claim, as a product of the per-draw factors.** `U` units hold `c ≥ 1` seats each, and
`m ≤ U` of them are honest. A panel of `k ≤ U` distinct units drawn uniformly, one seat from each, holds no adversarial
seat with chance `∏_{i<k} (m − i)/(U − i)`; `k` seats drawn uniformly without replacement hold none with chance
`∏_{i<k} (m c − i)/(U c − i)`. The first is at most the second; `unit_factor_le` is one factor. -/
theorem unit_panel_clean_le (m U c k : ℕ) (hc : 1 ≤ c) (hmU : m ≤ U) (hk : k ≤ U) :
    ∏ i ∈ Finset.range k, (((m : ℝ) - i) / ((U : ℝ) - i)) ≤
      ∏ i ∈ Finset.range k, (((m : ℝ) * c - i) / ((U : ℝ) * c - i)) := by
  clear hk
  exact more_unit_prod_le m U c k hc hmU

/-- (helper) The `k`-sets that lie inside `H` are the `k`-sets of `H`. -/
theorem more_filter_subset_powersetCard {β : Type} [Fintype β] (H : Finset β) (k : ℕ)
    [DecidablePred fun S : Finset β => S ⊆ H] :
    ((Finset.univ : Finset β).powersetCard k).filter (fun S => S ⊆ H) = H.powersetCard k := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact and_comm

/-- (helper) The falling factorial as a real product: `n (n − 1) ⋯ (n − k + 1) = ∏_{i<k} (n − i)`, for every `k` (both
sides are `0` for `k > n`). -/
theorem more_descFactorial_cast (n k : ℕ) :
    ((n.descFactorial k : ℕ) : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    rcases le_or_gt k n with h | h
    · rw [Nat.cast_sub h]
      ring
    · have h0 : ∏ i ∈ Finset.range k, ((n : ℝ) - i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)
      rw [h0]
      simp

/-- (helper) A ratio of binomial coefficients as a product of per-draw factors: `C(n, k)/C(N, k) = ∏_{i<k} (n − i)/(N − i)`
(with Lean's `x/0 = 0` on both sides). -/
theorem more_choose_ratio (n N k : ℕ) :
    ((n.choose k : ℕ) : ℝ) / ((N.choose k : ℕ) : ℝ) = ∏ i ∈ Finset.range k, (((n : ℝ) - i) / ((N : ℝ) - i)) := by
  have hf : ((k.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 : ∀ a : ℕ, ((a.choose k : ℕ) : ℝ) =
      (∏ i ∈ Finset.range k, ((a : ℝ) - i)) / ((k.factorial : ℕ) : ℝ) := by
    intro a
    rw [← more_descFactorial_cast, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp
  rw [h1 n, h1 N, Finset.prod_div_distrib, div_div_div_cancel_right₀ hf]

/-- **Proposition 7.4, last claim, on the panels themselves.** The units form a finite type `α`; each holds the `c ≥ 1`
seats `α × Fin c`; `H` is the set of honest units. Among the `k`-sets of units (`k` at most the number of units; the
panels of distinct units, drawn uniformly) the share with no adversarial unit is at most the share, among the `k`-sets
of seats (the seat draw, uniform without replacement), of those with no adversarial seat. -/
theorem unit_panel_clean_share_le {α : Type} [Fintype α] [DecidableEq α] (c : ℕ) (hc : 1 ≤ c) (H : Finset α)
    (k : ℕ) (hk : k ≤ Fintype.card α) :
    ((((Finset.univ : Finset α).powersetCard k).filter (fun S => S ⊆ H)).card : ℝ) /
        ((Finset.univ : Finset α).powersetCard k).card ≤
      ((((Finset.univ : Finset (α × Fin c)).powersetCard k).filter (fun S => S ⊆ H ×ˢ Finset.univ)).card : ℝ) /
        ((Finset.univ : Finset (α × Fin c)).powersetCard k).card := by
  clear hk
  have hH : H.card ≤ Fintype.card α := Finset.card_le_univ H
  simp only [more_filter_subset_powersetCard, Finset.card_powersetCard, Finset.card_product, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, more_choose_ratio]
  push_cast
  exact more_unit_prod_le H.card (Fintype.card α) c k hc hH

/-! ## Proposition 7.10 (a batch held for its plants), (a) and (b) as statements about chances

Round states `ω` form a finite space with weights `w ω`, as in `Veil.plants_certify` (Proposition 7.2). Chances given
the state are reals; seats drawn independently given the state, and panels drawn independently given the state, are
written as products of those chances. -/

/-- **Proposition 7.10(a).** In state `ω` a drawn seat passes the deliberate attempt with chance `θr ω` and a plant with
chance `θp ω`, with `0 ≤ θr ω ≤ qbar + θp ω` (`Veil.pass_le`); `Nn ω ≥ 0` is the chance that none of the batch's `P`
further plants passes its panel, and the attempt's panel is drawn independently of the plants' panels. The attempt
takes effect (all `k` seats pass it and no plant passes) with chance `Σ_ω w ω θr ω^k Nn ω`, which is at most
`Σ_j C(k, j) qbar^(k−j) π^(P)_j`, with `π^(P)_j = Σ_ω w ω θp ω^j Nn ω` the chance that `j` seats drawn this way all
pass a plant and none of the `P` further plants passes its panel. -/
theorem held_attempt_le {Ω : Type*} [Fintype Ω] (w θr θp Nn : Ω → ℝ) (qbar : ℝ) (k : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hq : 0 ≤ qbar) (hp : ∀ ω, 0 ≤ θp ω) (hr0 : ∀ ω, 0 ≤ θr ω)
    (hr : ∀ ω, θr ω ≤ qbar + θp ω) (hN0 : ∀ ω, 0 ≤ Nn ω) :
    ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * (θp ω ^ j * Nn ω) := by
  clear hq hp
  have h1 : ∀ ω, w ω * (θr ω ^ k * Nn ω) ≤ w ω * ((qbar + θp ω) ^ k * Nn ω) := fun ω =>
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr0 ω) (hr ω) k) (hN0 ω)) (hw ω)
  calc ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤ ∑ ω, w ω * ((qbar + θp ω) ^ k * Nn ω) :=
        Finset.sum_le_sum fun ω _ => h1 ω
    _ = ∑ ω, ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * qbar ^ (k - j) * (w ω * (θp ω ^ j * Nn ω)) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [add_comm qbar (θp ω), add_pow, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]

/-- **Proposition 7.10(a), the hold never raises the bound of Proposition 7.2.** With weights `w ≥ 0`, `θp ≥ 0`,
`qbar ≥ 0` and `Nn ω ≤ 1`, every `π^(P)_j = Σ_ω w ω θp ω^j Nn ω` is at most `π_j = Σ_ω w ω θp ω^j`, so the bound of
(a) is at most Proposition 7.2's `Σ_j C(k, j) qbar^(k−j) π_j`. -/
theorem held_bound_le_unheld {Ω : Type*} [Fintype Ω] (w θp Nn : Ω → ℝ) (qbar : ℝ) (k : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hq : 0 ≤ qbar) (hp : ∀ ω, 0 ≤ θp ω) (hN1 : ∀ ω, Nn ω ≤ 1) :
    (∀ j : ℕ, ∑ ω, w ω * (θp ω ^ j * Nn ω) ≤ ∑ ω, w ω * θp ω ^ j) ∧
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * (θp ω ^ j * Nn ω) ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * θp ω ^ j := by
  have key : ∀ j : ℕ, ∑ ω, w ω * (θp ω ^ j * Nn ω) ≤ ∑ ω, w ω * θp ω ^ j := by
    intro j
    refine Finset.sum_le_sum fun ω _ => ?_
    have h0 : 0 ≤ w ω * θp ω ^ j := mul_nonneg (hw ω) (pow_nonneg (hp ω) j)
    calc w ω * (θp ω ^ j * Nn ω) = (w ω * θp ω ^ j) * Nn ω := by ring
      _ ≤ (w ω * θp ω ^ j) * 1 := mul_le_mul_of_nonneg_left (hN1 ω) h0
      _ = w ω * θp ω ^ j := mul_one _
  refine ⟨key, Finset.sum_le_sum fun j _ => ?_⟩
  exact mul_le_mul_of_nonneg_left (key j) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))

/-- (helper) Proposition 7.10(b) in one state, without the premise `0 ≤ Nn`: if `Nn < 0` the left side is at most `0`
and the right side is nonnegative. The seat's bound `q' + (1 − q')θ` rises with `q'` (as `θ ≤ 1`), and the plant's
`1 − ((1 − q')θ)^kP` rises with `q'` too, and lies in `[0, 1]`. -/
theorem more_state_le_g (q' qbar θ θr Nn : ℝ) (k kP P : ℕ) (hq0 : 0 ≤ q') (hqq : q' ≤ qbar) (hqb : qbar ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr0 : 0 ≤ θr) (hr : θr ≤ q' + (1 - q') * θ)
    (hN : Nn ≤ (1 - ((1 - q') * θ) ^ kP) ^ P) :
    θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  have hA0 : 0 ≤ q' + (1 - q') * θ := le_trans hr0 hr
  have hA : q' + (1 - q') * θ ≤ qbar + (1 - qbar) * θ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqq) (sub_nonneg.mpr hθ1)]
  have hx0 : 0 ≤ (1 - qbar) * θ := mul_nonneg (by linarith) hθ0
  have hx : (1 - qbar) * θ ≤ (1 - q') * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0
  have hx1 : (1 - q') * θ ≤ 1 := by nlinarith [mul_nonneg hq0 hθ0]
  have hB0 : 0 ≤ 1 - ((1 - q') * θ) ^ kP := sub_nonneg.mpr (pow_le_one₀ (le_trans hx0 hx) hx1)
  have hB : 1 - ((1 - q') * θ) ^ kP ≤ 1 - ((1 - qbar) * θ) ^ kP := by
    have := pow_le_pow_left₀ hx0 hx kP
    linarith
  have h1 : θr ^ k ≤ (qbar + (1 - qbar) * θ) ^ k := pow_le_pow_left₀ hr0 (le_trans hr hA) k
  have h2 : Nn ≤ (1 - ((1 - qbar) * θ) ^ kP) ^ P := le_trans hN (pow_le_pow_left₀ hB0 hB P)
  have hR1 : 0 ≤ (qbar + (1 - qbar) * θ) ^ k := pow_nonneg (le_trans hA0 hA) k
  rcases le_or_gt 0 Nn with hN0 | hneg
  · exact mul_le_mul h1 h2 hN0 hR1
  · have h3 : θr ^ k * Nn ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0 k) hneg.le
    exact le_trans h3 (mul_nonneg hR1 (pow_nonneg (le_trans hB0 hB) P))

/-- **Proposition 7.10(b), one state.** A drawn seat is adversarial with chance `q' ∈ [0, qbar]`, `qbar ≤ 1`, and
honest seats pass a plant and an attempt with chance `θ ∈ [0, 1]`. A drawn seat passes the attempt with chance
`θr ≤ q' + (1 − q')θ` (adversarial seats pass every attempt). A plant passes its panel of `kP` seats at least when all
are honest and pass, so the chance `Nn ≥ 0` that none of `P` plants, on panels drawn independently, passes is at most
`(1 − ((1 − q')θ)^kP)^P`. Then the attempt takes effect with chance `θr^k Nn ≤ g_P(θ)
= (qbar + (1 − qbar)θ)^k (1 − ((1 − qbar)θ)^kP)^P`. -/
theorem held_state_le_g (q' qbar θ θr Nn : ℝ) (k kP P : ℕ) (hq0 : 0 ≤ q') (hqq : q' ≤ qbar) (hqb : qbar ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr0 : 0 ≤ θr) (hr : θr ≤ q' + (1 - q') * θ) (hN0 : 0 ≤ Nn)
    (hN : Nn ≤ (1 - ((1 - q') * θ) ^ kP) ^ P) :
    θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  clear hN0
  exact more_state_le_g q' qbar θ θr Nn k kP P hq0 hqq hqb hθ0 hθ1 hr0 hr hN

/-- **Proposition 7.10(b), over the states.** Round states `ω` of a finite space have weights `w ω ≥ 0` summing to `1`,
and in each the premises of `held_state_le_g` hold with `q' ω`, `θ ω`, `θr ω`, `Nn ω`. Let `ρ0 = qbar + (1 − qbar)θ0`,
let `G` bound `g_P` on `[θ0, 1]` (its largest value there, `G_P`, is such a bound), and let the states with
`θ ω > θ0` have chance at most `s`. Then the escape chance `Σ_ω w ω θr ω^k Nn ω` is at most `ρ0^k + s (G − ρ0^k)^+`. -/
theorem held_escape_le {Ω : Type*} [Fintype Ω] (w q' θ θr Nn : Ω → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hq0 : ∀ ω, 0 ≤ q' ω) (hqq : ∀ ω, q' ω ≤ qbar) (hqb : qbar ≤ 1)
    (hθ0 : ∀ ω, 0 ≤ θ ω) (hθ1 : ∀ ω, θ ω ≤ 1) (hr0 : ∀ ω, 0 ≤ θr ω)
    (hr : ∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) (hN0 : ∀ ω, 0 ≤ Nn ω)
    (hN : ∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P)
    (hG : ∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G)
    (hs : ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s) :
    ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
      (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  clear hN0
  have key : ∀ ω, θr ω ^ k * Nn ω ≤ (qbar + (1 - qbar) * θ0) ^ k +
      (if θ0 < θ ω then max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 else 0) := by
    intro ω
    have hg := more_state_le_g (q' ω) qbar (θ ω) (θr ω) (Nn ω) k kP P (hq0 ω) (hqq ω) hqb (hθ0 ω) (hθ1 ω)
      (hr0 ω) (hr ω) (hN ω)
    split_ifs with hlt
    · have h1 := hG (θ ω) hlt.le (hθ1 ω)
      have h2 := le_max_left (G - (qbar + (1 - qbar) * θ0) ^ k) 0
      linarith
    · have hle : θ ω ≤ θ0 := not_lt.mp hlt
      have hqb0 : 0 ≤ qbar := le_trans (hq0 ω) (hqq ω)
      have hx0 : 0 ≤ (1 - qbar) * θ ω := mul_nonneg (by linarith) (hθ0 ω)
      have hx1 : (1 - qbar) * θ ω ≤ 1 := by nlinarith [mul_nonneg hqb0 (hθ0 ω), hθ1 ω]
      have hB0 : 0 ≤ 1 - ((1 - qbar) * θ ω) ^ kP := sub_nonneg.mpr (pow_le_one₀ hx0 hx1)
      have hB1 : 1 - ((1 - qbar) * θ ω) ^ kP ≤ 1 := by linarith [pow_nonneg hx0 kP]
      have hA0 : 0 ≤ qbar + (1 - qbar) * θ ω := by linarith
      have hA : qbar + (1 - qbar) * θ ω ≤ qbar + (1 - qbar) * θ0 := by
        linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hqb)]
      have h1 : (qbar + (1 - qbar) * θ ω) ^ k ≤ (qbar + (1 - qbar) * θ0) ^ k := pow_le_pow_left₀ hA0 hA k
      have h2 : (1 - ((1 - qbar) * θ ω) ^ kP) ^ P ≤ 1 := pow_le_one₀ hB0 hB1
      have h3 : (qbar + (1 - qbar) * θ ω) ^ k * (1 - ((1 - qbar) * θ ω) ^ kP) ^ P ≤
          (qbar + (1 - qbar) * θ ω) ^ k * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hA0 k)
      linarith
  have hM0 : 0 ≤ max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := le_max_right _ _
  calc ∑ ω, w ω * (θr ω ^ k * Nn ω)
      ≤ ∑ ω, w ω * ((qbar + (1 - qbar) * θ0) ^ k +
          (if θ0 < θ ω then max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 else 0)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (key ω) (hw ω)
    _ = (qbar + (1 - qbar) * θ0) ^ k * ∑ ω, w ω + max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 *
          ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω := by
        rw [Finset.mul_sum, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
    _ ≤ (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
        rw [hw1]
        nlinarith [mul_le_mul_of_nonneg_left hs hM0]

/-- **Proposition 7.10(b), the floor's form.** When `G ≥ ρ0^k` (here `r = ρ0^k`), the bound `r + s (G − r)^+` is
`s G + (1 − s) r`: the floor `s` becomes `s G_P`. -/
theorem held_floor_form (r s G : ℝ) (hG : r ≤ G) : r + s * max (G - r) 0 = s * G + (1 - s) * r := by
  rw [max_eq_left (sub_nonneg.mpr hG)]
  ring

/-! ## Proposition 8.7, part 2: the carried record, in the non-deliberate term only -/

noncomputable section RecordCarry

open Classical

variable {τ : Type} [Fintype τ]

/-- **Proposition 8.7, part 2, in the round, for a finite set of traces: the carried record enters the non-deliberate
term only.** One round: parties `ι`, exposures `e ≥ 0`, and an adversary holding a set `A` of at most `m ≤ n` parties.
Each party `p` outside `A` runs a changed configuration whose law `P p` on the traces of a unit of exposure is within
`K ≥ 0` of the certified law `P0 p` on every trace; the certified configuration's chance of the harm `H` is at most its
record `u p ≥ 0`, and the no-record bound `u0 ≥ 0` holds for the changed one (the premises of `record_carry`). A party
in `A` wants harm and is not drawn from the old law: its harm per unit of exposure, `d p`, is bounded only by the
deliberate charge `c = γ ῑ ≥ 0`. Then the round's harm, `Σ_{p∈A} d p e p + Σ_{p∉A} P_p(H) e p`, is at most the certified
hazard with the carried charge `min u0 (K u p)` in the non-deliberate term and the deliberate term `c Top_m(e)`
unchanged. -/
theorem record_carry_round {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (c K u0 : ℝ) (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d : ι → ℝ) (hu : ∀ p, 0 ≤ u p)
    (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m) (hd : ∀ p ∈ A, d p ≤ c)
    (P P0 : ι → τ → ℝ) (H : τ → Prop) (hK : ∀ p, p ∉ A → ∀ t, P p t ≤ K * P0 p t)
    (hrec : ∀ p, p ∉ A → prob (P0 p) H ≤ u p) (hnone : ∀ p, p ∉ A → prob (P p) H ≤ u0) :
    ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, prob (P p) H * e p ≤
      Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  have hTop : ∑ p ∈ A, e p ≤ Veil.topSum m e := by
    obtain ⟨B, hAB, -, hBc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A) hA
      (by rw [Finset.card_univ]; exact hm)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hAB fun p _ _ => he p).trans (Veil.le_topSum m e B hBc)
  have hD : ∑ p ∈ A, d p * e p ≤ c * Veil.topSum m e := by
    calc ∑ p ∈ A, d p * e p ≤ ∑ p ∈ A, c * e p :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hd p hp) (he p)
      _ = c * ∑ p ∈ A, e p := by rw [Finset.mul_sum]
      _ ≤ c * Veil.topSum m e := mul_le_mul_of_nonneg_left hTop hc
  have hP : ∀ p, p ∉ A → prob (P p) H ≤ min u0 (K * u p) := by
    intro p hp
    refine le_min (hnone p hp) ?_
    calc prob (P p) H ≤ K * prob (P0 p) H := by
          unfold prob
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun t _ => hK p hp t
      _ ≤ K * u p := mul_le_mul_of_nonneg_left (hrec p hp) hK0
  have hmin0 : ∀ p, 0 ≤ min u0 (K * u p) := fun p => le_min hu0 (mul_nonneg hK0 (hu p))
  have hNd : ∑ p ∈ Finset.univ \ A, prob (P p) H * e p ≤ ∑ p, min u0 (K * u p) * e p := by
    calc ∑ p ∈ Finset.univ \ A, prob (P p) H * e p
        ≤ ∑ p ∈ Finset.univ \ A, min u0 (K * u p) * e p :=
          Finset.sum_le_sum fun p hp =>
            mul_le_mul_of_nonneg_right (hP p (Finset.mem_sdiff.mp hp).2) (he p)
      _ ≤ ∑ p, min u0 (K * u p) * e p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun p _ _ => mul_nonneg (hmin0 p) (he p)
  simp only [Veil.hazard]
  linarith

end RecordCarry

end Veil.Levers

end
