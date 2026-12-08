/-
veil: spillover: a step judged by what it leaves, an added review, order of service and the exchange rule (Propositions 5.3, 13.4, 13.5 and 13.6). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Spillover.lean` repeats every definition and statement word for word.
Four parts. The first states Proposition 5.4 (a step judged by what it leaves), the first form of Proposition 13.4,
Proposition 13.5 with reviews that cannot be left, and Proposition 13.6 (the exchange rule), on its own `topSum` and
`botSum` (`Top_m` and the least sum of `m` entries, on `Fin n`). The second states Proposition 13.4 with each delayed
unit of the reviewed class charged from its own bound: the change `Δ` cell by cell, the two bounds of part (b), part (a)
and the own hazard of delayed honest work, and part (c). It uses the package's `Veil.topSum` (`Veil.TopSum`), which is
always written in full here, since `Veil.Spillover.topSum` is the first part's (the controls prove the two equal on
`Fin n`). The third states Proposition 13.5 at the queue, in the model of `Veil.backlog_le` and `Veil.wait_le`
(Proposition 13.1): part 1 for any class and for the first, the premise from a strict service guarantee, and part 2. The
fourth states Proposition 13.6 when one more review costs a number of slots, and part 4 when the comparison of separate
ends agrees with the comparison at every point, with the worked numbers at a ratio of 9; its `layerSaving` has the body
of the first part's `saving`.
-/
import Mathlib
import Veil.TopSum

/-! ## Propositions 5.3, 13.4, 13.5 and 13.6: a step judged by what it leaves, an added review, order of service, the exchange rule -/

section

namespace Veil.Spillover
open Finset

/-- `Top_m`: the largest sum of `v` over sets of `m` parties. -/
noncomputable def topSum {n : ℕ} (m : ℕ) (v : Fin n → ℝ) : ℝ :=
  ⨆ s : {s : Finset (Fin n) // s.card = m}, ∑ i ∈ s.1, v i

/-- `B_m` (the paper's $\mathrm{Bot}_m$): the least sum of `v` over sets of `m` parties (the `m` smallest entries). -/
noncomputable def botSum {n : ℕ} (m : ℕ) (v : Fin n → ℝ) : ℝ :=
  ⨅ s : {s : Finset (Fin n) // s.card = m}, ∑ i ∈ s.1, v i

/-! ## Proposition 5.4: a step judged by what it leaves

Along one admitted path, `μ t` is the round's certified hazard, `g t` the margin by which the step taken at round `t`
passes against the plan in force, and `V t` that plan's worst-case allowance at the state reached at round `t`.
Passing at the state reached gives `μ t + g t + V (t + 1) ≤ V t`, since the test takes the largest `V` over the next
states admitted and the one reached is among them. -/

theorem step_judged {μ g V : ℕ → ℝ} {τ : ℕ}
    (hpass : ∀ t < τ, μ t + g t + V (t + 1) ≤ V t) :
    ∀ t ≤ τ, (∑ i ∈ range t, (μ i + g i)) + V t ≤ V 0 := by
  sorry

/-- The plan in force stays funded: what remains of the allowance covers its worst case at every round reached. -/
theorem fallback_funded {μ g V : ℕ → ℝ} {τ : ℕ} {L : ℝ}
    (hg : ∀ t, 0 ≤ g t) (hL : V 0 ≤ L)
    (hpass : ∀ t < τ, μ t + g t + V (t + 1) ≤ V t) :
    ∀ t ≤ τ, V t ≤ L - ∑ i ∈ range t, μ i := by
  sorry

theorem margins_le {μ g V : ℕ → ℝ} {τ : ℕ}
    (hμ : ∀ t, 0 ≤ μ t) (hV : ∀ t, 0 ≤ V t)
    (hpass : ∀ t < τ, μ t + g t + V (t + 1) ≤ V t) :
    ∑ i ∈ range τ, g i ≤ V 0 := by
  sorry

/-- Steps that each claim a margin of at least `g₀` pass at most `V 0 / g₀` times. -/
theorem fixed_margin_count {μ g V : ℕ → ℝ} {τ : ℕ} {g₀ : ℝ}
    (hμ : ∀ t, 0 ≤ μ t) (hV : ∀ t, 0 ≤ V t) (hg : ∀ t < τ, g₀ ≤ g t)
    (hpass : ∀ t < τ, μ t + g t + V (t + 1) ≤ V t) :
    (τ : ℝ) * g₀ ≤ V 0 := by
  sorry

/-! ## Proposition 13.4: what an added review must beat -/

theorem topSum_add_le {n m : ℕ} (hm : m ≤ n) (v y : Fin n → ℝ) :
    topSum m (v + y) ≤ topSum m v + topSum m y := by
  sorry

theorem topSum_sub_le {n m : ℕ} (hm : m ≤ n) (v y : Fin n → ℝ) (hy : 0 ≤ y) :
    topSum m (v - y) ≤ topSum m v - botSum m y := by
  sorry

/-- The adversarial term after the saving `g`, the delay `y₁` and the load `y₂` is at most the term before, less
`B_m(g)`, plus `Top_m(y₁) + Top_m(y₂)`. -/
theorem added_review_le {n m : ℕ} (hm : m ≤ n) (v g y₁ y₂ : Fin n → ℝ) (hg : 0 ≤ g) :
    topSum m (v - g + y₁ + y₂) ≤ topSum m v - botSum m g + topSum m y₁ + topSum m y₂ := by
  sorry

/-- At a common cap every party holds the same class exposure `c`, and `B_m` is `m c`. -/
theorem botSum_const {n m : ℕ} (hm : m ≤ n) (c : ℝ) :
    botSum m (fun _ : Fin n => c) = m * c := by
  sorry

/-- The own-hazard part of a delay is exact: if a share `dl p` of the delayed honest work `z p` leaves and runs at
`uo p` in place of `u p`, the sum of own hazards changes by `∑ (uo p - u p) * dl p * z p`. -/
theorem own_delay_eq {n : ℕ} (u uo dl z e : Fin n → ℝ) :
    (∑ p, (u p * (e p - dl p * z p) + uo p * (dl p * z p))) - ∑ p, u p * e p
      = ∑ p, (uo p - u p) * dl p * z p := by
  sorry

/-! ## Proposition 13.5: order of service with reviews that cannot be left -/

/-- What a class receives, after earlier classes (burst `Y0`, rate `Y1`) and blocking work `b`, is a rate-latency
service with rate `Ω - Y1` and latency `(Ω T + b + Y0) / (Ω - Y1)`. -/
theorem residual_rate_latency (Ω T b Y0 Y1 x : ℝ) (h : Ω - Y1 ≠ 0) :
    Ω * (x - T) - b - (Y0 + Y1 * x) = (Ω - Y1) * (x - (Ω * T + b + Y0) / (Ω - Y1)) := by
  sorry

/-- Through a rate-latency service `R (x - T')`, affine arrivals `Y0 + Y1 x` with `Y1 ≤ R` wait at most
`T' + Y0 / R`. -/
theorem wait_rate_latency (R T' Y0 Y1 : ℝ) (hR : 0 < R) (hY1 : 0 ≤ Y1) (hY1R : Y1 ≤ R) :
    ∀ x ≥ (0 : ℝ), ∀ w ≥ T' + Y0 / R, Y0 + Y1 * x ≤ R * (x + w - T') := by
  sorry

/-- Seats of rate `Ωr` that start no review they cannot leave, beside the rest (blocking work `b'`): the first
class waits at most `T + min (Y0 / Ωr) (b' / Ω + Y0 / Ω)`. -/
theorem urgent_wait_mixed (Ω Ωr T b' Y0 Y1 : ℝ) (hΩr : 0 < Ωr) (hΩ : Ωr ≤ Ω) (hY1 : 0 ≤ Y1)
    (hY1r : Y1 ≤ Ωr) :
    ∀ x ≥ (0 : ℝ), ∀ w ≥ T + min (Y0 / Ωr) (b' / Ω + Y0 / Ω),
      Y0 + Y1 * x ≤ max (Ωr * (x + w - T)) (Ω * (x + w - T) - b') := by
  sorry

/-! ## Proposition 13.6: the exchange rule -/

/-- Saving of an allocation: class `j`, given `k j` reviews, saves its first `k j` steps. -/
def saving {J : ℕ} (δ : Fin J → ℕ → ℝ) (k : Fin J → ℕ) : ℝ :=
  ∑ j, ∑ i ∈ range (k j), δ j i

/-- With steps that never rise, an allocation of `K` reviews that no move of one review improves saves at least as
much as every allocation of at most `K`. -/
theorem exchange_optimal {J : ℕ} (δ : Fin J → ℕ → ℝ) (hanti : ∀ j, Antitone (δ j))
    (hpos : ∀ j i, 0 ≤ δ j i) (k : Fin J → ℕ) (K : ℕ) (hk : ∑ j, k j = K)
    (hswap : ∀ j j', 0 < k j' → δ j (k j) ≤ δ j' (k j' - 1)) :
    ∀ k' : Fin J → ℕ, ∑ j, k' j ≤ K → saving δ k' ≤ saving δ k := by
  sorry

/-- Diminishing returns: `E[θ^k] - E[θ^(k+1)] = E[θ^k (1 - θ)]` never rises with `k`, for every finite law of
`θ ∈ [0, 1]`. -/
theorem moment_steps_antitone {ι : Type*} (s : Finset ι) (w θ : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hθ : ∀ i ∈ s, 0 ≤ θ i ∧ θ i ≤ 1) (k : ℕ) :
    ∑ i ∈ s, w i * (θ i ^ (k + 1) - θ i ^ (k + 2)) ≤ ∑ i ∈ s, w i * (θ i ^ k - θ i ^ (k + 1)) := by
  sorry

/-- When the two savings depend on separate inputs of a box, the move lowers the hazard at every point of the box
exactly when the least saving after the move exceeds the largest saving where the review is. -/
theorem box_dominance_iff {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → ℝ) (g : B → ℝ) :
    (∀ a b, g b < f a) ↔
      (Finset.univ.sup' Finset.univ_nonempty g < Finset.univ.inf' Finset.univ_nonempty f) := by
  sorry

end Veil.Spillover

end

/-! ## Proposition 13.4: what an added review must beat, with each delayed unit charged from its own bound -/

section

open scoped BigOperators

namespace Veil.Spillover

/-- **The adversarial vector, class by class** (Proposition 10.7 with one escape bound per class). Party `p` holds
the exposure `e i p` in class `i`, checked at the escape bound `io i`; `r p` is its refused demand (`D p` less its
exposure), which runs elsewhere with chance `lam`; `g` is the potency. -/
def advVec {ι C : Type} [Fintype C] (g : ℝ) (io : C → ℝ) (lam : ℝ) (e : C → ι → ℝ) (r : ι → ℝ) : ι → ℝ :=
  fun p => g * (∑ i, io i * e i p + lam * r p)

/-- **The escape bounds after the review.** Class `j` is checked at `ij'`; every other class `i` at `i2 i`. -/
def newBound {C : Type} [DecidableEq C] (j : C) (ij' : ℝ) (i2 : C → ℝ) : C → ℝ :=
  fun i => if i = j then ij' else i2 i

/-- **The change `Δ` of Proposition 13.4.** The work of class `j` that still runs, `e j p − z j p`, gains
`io j − ij'`; the work of every other class that still runs loses `i2 i − io i` to the load; the delayed work
`z i p` of every class moves from its old bound `io i` to the outside's `lam`. -/
def reviewDelta {ι C : Type} [Fintype C] [DecidableEq C] (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ)
    (lam : ℝ) (e z : C → ι → ℝ) : ι → ℝ :=
  fun p => g * (-(io j - ij') * (e j p - z j p)
    + ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * (e i p - z i p)
    + ∑ i, (lam - io i) * z i p)

/-- **Part (b), the first bound, as a number.** `Top_m(v) − G`, with the gain `G` on the work of class `j` that
still runs, plus the delay at the price `(lam − iz)^+` per unit counted by `Top_m`, plus the load on the whole
exposure of the other classes. -/
noncomputable def retainedBound {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (m : ℕ)
    (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ) : ℝ :=
  Veil.topSum m (fun p => advVec g io lam e r p - g * (io j - ij') * (e j p - z j p))
    + g * max (lam - iz) 0 * Veil.topSum m (fun p => ∑ i, z i p)
    + g * Veil.topSum m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p)

/-- **Part (c), the bound with the gain on the whole class, as a number.** As `retainedBound`, with the gain
counted on all of `e j p`. Whether it bounds the hazard depends on the price `iz` of the delay. -/
noncomputable def wholeClassBound {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (m : ℕ)
    (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ) : ℝ :=
  Veil.topSum m (fun p => advVec g io lam e r p - g * (io j - ij') * e j p)
    + g * max (lam - iz) 0 * Veil.topSum m (fun p => ∑ i, z i p)
    + g * Veil.topSum m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p)

/-! ## The change, cell by cell -/

/-- **Proposition 13.4, one cell.** Of the exposure `e` of one party in the reviewed class, `e − z` still runs, at
the new bound `inew`, and `z` is delayed and counts at the outside's `lam`. The cell's hazard changes by the gain on
the work that still runs plus the move of the delayed work from its OLD bound to the outside's. -/
theorem retained_cell_eq (g io inew lam e z : ℝ) :
    g * (inew * (e - z) + lam * z) - g * (io * e) = g * (-(io - inew) * (e - z) + (lam - io) * z) := by
  sorry

/-- **Proposition 13.4, the identity for `Δ`.** The adversarial vector of the plan with the review (work that still
runs checked at the new bounds, delayed work added to the refused) is the vector of the plan without it plus `Δ`,
party by party. -/
theorem retained_delta_eq {ι C : Type} [Fintype C] [DecidableEq C] (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ)
    (i2 : C → ℝ) (lam : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ) (p : ι) :
    advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q) p
      = advVec g io lam e r p + reviewDelta g io j ij' i2 lam e z p := by
  sorry

/-! ## Part (b): two sufficient bounds -/

/-- **Proposition 13.4(b), the first bound.** With potency `g ≥ 0`, delayed work never negative, the load never
lowering another class's bound, and `iz` at most the old bound of every class with delayed work, the adversarial
term of the plan with the review is at most `Top_m(v) − G + γ(λ̄_A − ῑ_z)^+ Top_m(z) + γ Top_m(load)`, with the gain
`G` on the work of class `j` that still runs. -/
theorem retained_review_le {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (m : ℕ) (g : ℝ)
    (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ)
    (hg : 0 ≤ g) (hz : ∀ i p, 0 ≤ z i p) (hload : ∀ i, i ≠ j → io i ≤ i2 i)
    (hiz : ∀ i p, 0 < z i p → iz ≤ io i) :
    Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
      ≤ retainedBound m g io j ij' i2 lam iz e z r := by
  sorry

/-- **Proposition 13.4(b), the second bound.** The adversarial term changes by at most `Top_m(Δ)`: the largest
change over one set of `m` parties counted before and after. -/
theorem retained_delta_le {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (m : ℕ) (g : ℝ)
    (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ) :
    Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
      - Veil.topSum m (advVec g io lam e r) ≤ Veil.topSum m (reviewDelta g io j ij' i2 lam e z) := by
  sorry

/-- **Proposition 13.4(a) and `HD`, the own hazard of delayed honest work.** A share `dl p`, between `0` and its
upper end `dlbar p`, of the delayed work `z p ≥ 0` leaves and runs at `uo p` in place of `u p`. The change of the
own hazards, `Σ (uo p − u p)·dl p·z p` (`own_delay_eq`), is at most `Σ (uo p − u p)^+·dlbar p·z p`. -/
theorem own_delay_le {ι : Type} [Fintype ι] (u uo dl dlbar z : ι → ℝ) (hz : ∀ p, 0 ≤ z p)
    (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p) :
    ∑ p, (uo p - u p) * dl p * z p ≤ ∑ p, max (uo p - u p) 0 * dlbar p * z p := by
  sorry

/-! ## Part (c): the gain on the whole class -/

/-- **Proposition 13.4(c), the sound form.** The gain may be counted on the whole class if the price of the delay
counts class `j` at its NEW bound: `iz ≤ ij'` wherever work of class `j` is delayed, and `iz` at most the old bound
of every other class with delayed work. -/
theorem whole_class_review_le {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (m : ℕ)
    (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ)
    (hg : 0 ≤ g) (hz : ∀ i p, 0 ≤ z i p) (hload : ∀ i, i ≠ j → io i ≤ i2 i)
    (hizj : ∀ p, 0 < z j p → iz ≤ ij') (hiz : ∀ i p, i ≠ j → 0 < z i p → iz ≤ io i) :
    Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
      ≤ wholeClassBound m g io j ij' i2 lam iz e z r := by
  sorry

/-! ## Controls -/

/-- **Control for part (c): the gain on the whole class with the delay charged from the OLD bound is not a bound.**
The least case: one party, one class, two units served, one of them delayed by the review; potency `1/10`, bound
`1/2` before and `1/10` after, outside `19/20`. The certified hazard goes from `1/10` to `21/200`, and the claimed
bound is `13/200`. -/
theorem whole_class_old_charge_false :
    ¬ ∀ (m : ℕ) (g : ℝ) (io : Fin 1 → ℝ) (j : Fin 1) (ij' : ℝ) (i2 : Fin 1 → ℝ) (lam iz : ℝ)
        (e z : Fin 1 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
        0 ≤ g → (∀ i p, 0 ≤ z i p) → (∀ i p, z i p ≤ e i p) → ij' ≤ io j → (∀ i, i ≠ j → io i ≤ i2 i) →
        (∀ i p, 0 < z i p → iz ≤ io i) →
        Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
          ≤ wholeClassBound m g io j ij' i2 lam iz e z r := by
  sorry

/-- **Control for part (b): the first bound can be strictly below the second.** Two parties, `m = 1`, one class,
nothing delayed: the review lowers the larger party's entry, the gain `G` counts it, and `Top_m(Δ)` does not. -/
theorem retained_lt_coalition_exists :
    ∃ (g : ℝ) (io : Fin 1 → ℝ) (ij' lam iz : ℝ) (e z : Fin 1 → Fin 2 → ℝ) (r : Fin 2 → ℝ),
      0 ≤ g ∧ (∀ i p, 0 ≤ z i p) ∧ (∀ i p, z i p ≤ e i p) ∧ ij' ≤ io 0 ∧ (∀ i p, 0 < z i p → iz ≤ io i) ∧
      retainedBound 1 g io 0 ij' io lam iz e z r
        < Veil.topSum 1 (advVec g io lam e r) + Veil.topSum 1 (reviewDelta g io 0 ij' io lam e z) := by
  sorry

/-- **Control for part (b): the second bound can be strictly below the first.** One party, one class, one of two
units delayed, and the outside's chance below the old bound: `Top_m(Δ)` counts the fall of the delayed unit, and
the first bound charges it nothing and credits it nothing. -/
theorem coalition_lt_retained_exists :
    ∃ (g : ℝ) (io : Fin 1 → ℝ) (ij' lam iz : ℝ) (e z : Fin 1 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
      0 ≤ g ∧ (∀ i p, 0 ≤ z i p) ∧ (∀ i p, z i p ≤ e i p) ∧ ij' ≤ io 0 ∧ (∀ i p, 0 < z i p → iz ≤ io i) ∧
      Veil.topSum 1 (advVec g io lam e r) + Veil.topSum 1 (reviewDelta g io 0 ij' io lam e z)
        < retainedBound 1 g io 0 ij' io lam iz e z r := by
  sorry

/-- **Control for `own_delay_le`: without the positive part the upper end of the leave chance can understate.**
Where the work's own hazard outside is below its hazard inside, the change is largest at the lower end. -/
theorem own_delay_upper_end_false :
    ∃ (u uo dl dlbar z : Fin 1 → ℝ), (∀ p, 0 ≤ z p) ∧ (∀ p, 0 ≤ dl p) ∧ (∀ p, dl p ≤ dlbar p) ∧
      ∑ p, (uo p - u p) * dlbar p * z p < ∑ p, (uo p - u p) * dl p * z p := by
  sorry

end Veil.Spillover

end

/-! ## Proposition 13.5: order of service with reviews that cannot be left, at the queue -/

section

open scoped BigOperators

namespace Veil.Spillover

/-- **Proposition 13.5, part 1, at the queue.** `H` is the classes served before class `c`, `M` class `c`, `L` the
classes after it. Over every stretch of rounds `s, …, t − 1` that starts with no work of `H` or `M` waiting and
throughout which such work waits, review completes at least `Ω·max(0, t − s − T)` in all (`hserv`), and at most `b`
of it is work of `L` (`hblock`: the reviews in progress that cannot be left). Work of `H` admitted over any rounds
`s, …, t − 1` is at most `Y0H + Y1H·(t − s)`, work of `M` at most `Y0 + Y1·(t − s)`, and `Y1 ≤ R = Ω − Y1H`, `R > 0`.
Then by every round `t ≥ u + 1 + T_c + Y0/R`, with `T_c = (Ω·T + b + Y0H)/R`, review has completed at least all
the work of class `c` admitted in rounds `0, …, u`. Taken first in, first out within the class, the work of class
`c` admitted in round `u` is then done. -/
theorem class_wait_le (aH aM cH cM cL QH QM : ℕ → ℝ) (Y0H Y1H Y0 Y1 Ω T b : ℝ)
    (hQH0 : QH 0 = 0) (hQM0 : QM 0 = 0)
    (hQH : ∀ j, QH (j + 1) = QH j + aH j - cH j) (hQM : ∀ j, QM (j + 1) = QM j + aM j - cM j)
    (hQHnn : ∀ j, 0 ≤ QH j) (hQMnn : ∀ j, 0 ≤ QM j)
    (haM : ∀ j, 0 ≤ aM j) (hcM : ∀ j, 0 ≤ cM j)
    (harrH : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aH j ≤ Y0H + Y1H * ((t : ℝ) - s))
    (harrM : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aM j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j))
    (hblock : ∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
      ∑ j ∈ Finset.Ico s t, cL j ≤ b)
    (hΩ0 : 0 < Ω) (hR : 0 < Ω - Y1H) (hY1 : Y1 ≤ Ω - Y1H) :
    ∀ u t : ℕ, (u : ℝ) + 1 + (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) ≤ t →
      ∑ j ∈ Finset.range (u + 1), aM j ≤ ∑ j ∈ Finset.range t, cM j := by
  sorry

/-- **Proposition 13.5, part 1, the first class.** With no class before it: over every stretch that starts with no
first-class work waiting and throughout which first-class work waits, review completes at least `Ω·max(0, t − s − T)`
in all, of which at most `b` is later work. Then by every round `t ≥ u + 1 + T + (b + Y0)/Ω` review has completed at
least all the first-class work admitted in rounds `0, …, u`. -/
theorem first_class_wait_le (a c cL Q : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j)
    (ha : ∀ j, 0 ≤ a j) (hc : ∀ j, 0 ≤ c j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j))
    (hblock : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      ∑ j ∈ Finset.Ico s t, cL j ≤ b)
    (hΩ0 : 0 < Ω) (hY1 : Y1 ≤ Ω) :
    ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  sorry

/-- **A strict service guarantee gives the premise of part 1 for every class.** If review completes at least
`Ω·max(0, t − s − T)` over every stretch throughout which any work waits, wherever in a busy period the stretch
begins, then it does so over every stretch throughout which work of `H` or `M` waits. -/
theorem strict_gives_class_service (cH cM cL QH QM QL : ℕ → ℝ) (Ω T : ℝ) (hQL : ∀ j, 0 ≤ QL j)
    (hstrict : ∀ s t, s ≤ t → (∀ j, s < j → j ≤ t → 0 < QH j + QM j + QL j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j)) :
    ∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j) := by
  sorry

/-- **Proposition 13.5, part 2, at the queue.** Over every stretch that starts with no first-class work waiting and
throughout which it waits, the first class is completed at least `Ωr·max(0, t − s − T)` by the seats that start
nothing they cannot leave, and at least `Ω·max(0, t − s − T) − b'` by all seats. With `0 < Ωr ≤ Ω` and `Y1 ≤ Ωr`, by
every round `t ≥ u + 1 + T + min(Y0/Ωr, (b' + Y0)/Ω)` review has completed at least all the first-class work
admitted in rounds `0, …, u`. -/
theorem urgent_wait_two_le (a c Q : ℕ → ℝ) (Y0 Y1 Ω Ωr T b' : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j)
    (ha : ∀ j, 0 ≤ a j) (hc : ∀ j, 0 ≤ c j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      max (Ωr * max 0 (((t : ℝ) - s) - T)) (Ω * max 0 (((t : ℝ) - s) - T) - b')
        ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩr : 0 < Ωr) (hΩ : Ωr ≤ Ω) (hY1 : Y1 ≤ Ωr) :
    ∀ u t : ℕ, (u : ℝ) + 1 + T + min (Y0 / Ωr) ((b' + Y0) / Ω) ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  sorry

/-- **Control: service over stretches that start with nothing waiting does not give part 1.** The premise of
Proposition 13.1 on the whole queue (`Q + QL` empty at the start of the stretch) in place of `hserv`. Twelve
ordinary units are admitted in round `0`; review completes two a round in rounds `0–3`, nothing in rounds `4–7`, and
one a round after; an urgent unit admitted in round `4` is completed in round `8`. With `Ω = 1`, `T = 0`, `b = 1`,
`Y0 = 1`, `Y1 = 0` every premise holds, the bound is `2` rounds, and at `u = 4`, `t = 7` the conclusion fails. -/
theorem first_class_wait_from_empty_false :
    ¬ ∀ (a c aL cL Q QL : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ),
        Q 0 = 0 → QL 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) → (∀ j, QL (j + 1) = QL j + aL j - cL j) →
        (∀ j, 0 ≤ Q j) → (∀ j, 0 ≤ QL j) →
        (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ c j) → (∀ j, 0 ≤ aL j) → (∀ j, 0 ≤ cL j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s + QL s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j + QL j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) → ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω → 0 ≤ Y1 → Y1 ≤ Ω → 0 ≤ T → 0 ≤ b →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  sorry

end Veil.Spillover

end

/-! ## Proposition 13.6: the exchange rule, priced reviews and the box of inputs -/

section

open scoped BigOperators

namespace Veil.Spillover

/-- Saving of an allocation by layers: class `j`, given `k j` reviews, saves its first `k j` steps `δ j 0, …`. -/
def layerSaving {J : ℕ} (δ : Fin J → ℕ → ℝ) (k : Fin J → ℕ) : ℝ :=
  ∑ j, ∑ i ∈ Finset.range (k j), δ j i

/-- Saving of an allocation by slots: `x j` slots given to class `j`, whose layer costs `w j` slots, buy
`x j / w j` whole layers. -/
def slotSaving {J : ℕ} (δ : Fin J → ℕ → ℝ) (w x : Fin J → ℕ) : ℝ :=
  layerSaving δ (fun j => x j / w j)

/-- **Proposition 13.6, part 1, with layers of unequal cost.** One more review of class `j` costs `w j` slots. If a
price `lam ≥ 0` per slot separates the steps an allocation `k` uses (each saves at least `lam·w j`) from those it
leaves (each saves at most `lam·w j`), then every allocation of cost at most `K` saves at most `lam` times the
slots `k` leaves idle more than `k`. (The inequality holds whatever `k` costs; it is of use when `k` costs at most
`K`.) -/
theorem priced_allocation_le {J : ℕ} (δ : Fin J → ℕ → ℝ) (w k : Fin J → ℕ) (K : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hused : ∀ j i, i < k j → lam * (w j : ℝ) ≤ δ j i)
    (hleft : ∀ j i, k j ≤ i → δ j i ≤ lam * (w j : ℝ)) :
    ∀ k' : Fin J → ℕ, ∑ j, w j * k' j ≤ K →
      layerSaving δ k' ≤ layerSaving δ k + lam * ((K : ℝ) - ∑ j, (w j : ℝ) * (k j : ℝ)) := by
  sorry

/-- **Proposition 13.6, part 1, with layers of unequal cost: a priced allocation that uses all `K` slots is
least.** -/
theorem priced_allocation_least {J : ℕ} (δ : Fin J → ℕ → ℝ) (w k : Fin J → ℕ) (K : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hK : ∑ j, w j * k j = K) (hused : ∀ j i, i < k j → lam * (w j : ℝ) ≤ δ j i)
    (hleft : ∀ j i, k j ≤ i → δ j i ≤ lam * (w j : ℝ)) :
    ∀ k' : Fin J → ℕ, ∑ j, w j * k' j ≤ K → layerSaving δ k' ≤ layerSaving δ k := by
  sorry

/-- **Control: a review bought for a whole class.** Two slots; class `0` has one request, and a review of it saves
`3/10`; class `1` has two requests, and a review of both, which costs two slots, saves `8/10`; steps never rise and
are never negative. The allocation with both slots on class `0` is not improved by any move of one slot, and saves
`3/10`; both slots on class `1` save `8/10`. -/
theorem bundled_exchange_fails :
    ∃ (δ : Fin 2 → ℕ → ℝ) (w x x' : Fin 2 → ℕ),
      (∀ j, Antitone (δ j)) ∧ (∀ j i, 0 ≤ δ j i) ∧ (∀ j, 0 < w j) ∧ ∑ j, x j = 2 ∧ ∑ j, x' j = 2 ∧
      (∀ j j', 0 < x j' →
        slotSaving δ w (fun l => x l - (if l = j' then 1 else 0) + (if l = j then 1 else 0)) ≤ slotSaving δ w x) ∧
      slotSaving δ w x < slotSaving δ w x' := by
  sorry

/-- **Proposition 13.6, part 4, when the two tests agree.** `va x` is the saving displaced and `vb x` the new
saving at the point `x` of a finite box. If one point `x₀` gives `vb` its least and `va` its largest value, the move
gains at every point exactly when the least `vb` exceeds the largest `va`. Savings that depend on separate inputs
have such a point; the savings need not depend on separate inputs to have one. -/
theorem box_dominance_common_point {X : Type*} [Fintype X] [Nonempty X] (va vb : X → ℝ) (x₀ : X)
    (hb : ∀ x, vb x₀ ≤ vb x) (ha : ∀ x, va x ≤ va x₀) :
    (∀ x, va x < vb x) ↔
      Finset.univ.sup' Finset.univ_nonempty va < Finset.univ.inf' Finset.univ_nonempty vb := by
  sorry

/-- **Proposition 13.6, part 4, the comparison of separate ends is the stronger test.** The least gain over the
box is at least the least new saving less the largest saving displaced. -/
theorem box_gap_ge {X : Type*} [Fintype X] [Nonempty X] (va vb : X → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty vb - Finset.univ.sup' Finset.univ_nonempty va
      ≤ Finset.univ.inf' Finset.univ_nonempty (fun x => vb x - va x) := by
  sorry

/-- **Control: separate inputs are not needed for the two tests to agree.** On the two-point box `x ∈ {0, 1}` the
savings `va = 1 + x` and `vb = 4 − x` depend on the same input, and the least gain equals the least `vb` less the
largest `va` (both are `1`). -/
theorem separate_inputs_not_needed :
    Finset.univ.inf' Finset.univ_nonempty (fun x : Fin 2 => (4 - (x : ℝ)) - (1 + (x : ℝ)))
      = Finset.univ.inf' Finset.univ_nonempty (fun x : Fin 2 => 4 - (x : ℝ))
        - Finset.univ.sup' Finset.univ_nonempty (fun x : Fin 2 => 1 + (x : ℝ)) := by
  sorry

/-- **Proposition 13.6, the worked box at a ratio of 9, every point.** With `ρ ∈ [0.12, 0.154]` and
`s ∈ [0, 0.01]` shared by the two classes, a third authorizer on nine times the exposure saves more than the second
authorizer it displaces, at every point of the box. -/
theorem ratio_nine_pointwise (ρ s : ℝ) (hρ0 : 12 / 100 ≤ ρ) (hρ1 : ρ ≤ 154 / 1000) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 100) :
    (1 - s) * ρ * (1 - ρ) < 9 * ((1 - s) * ρ ^ 2 * (1 - ρ)) := by
  sorry

/-- The largest saving displaced on the worked box is at `ρ = 0.154`, `s = 0`. -/
theorem displaced_end_le (ρ s : ℝ) (hρ0 : 12 / 100 ≤ ρ) (hρ1 : ρ ≤ 154 / 1000) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 100) :
    (1 - s) * ρ * (1 - ρ) ≤ (1 - 0) * (154 / 1000) * (1 - 154 / 1000) := by
  sorry

/-- The least new saving on the worked box is at `ρ = 0.12`, `s = 0.01`. -/
theorem new_end_ge (ρ s : ℝ) (hρ0 : 12 / 100 ≤ ρ) (hρ1 : ρ ≤ 154 / 1000) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 100) :
    (1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100) ≤ (1 - s) * ρ ^ 2 * (1 - ρ) := by
  sorry

/-- **Proposition 13.6, the worked box at a ratio of 9, separate ends.** The least new saving, times nine, does not
exceed the largest saving displaced: the comparison of separate ends fails where the comparison at every point
holds. -/
theorem ratio_nine_ends_fail :
    ¬ ((1 - 0) * (154 / 1000 : ℝ) * (1 - 154 / 1000)
        < 9 * ((1 - 1 / 100) * (12 / 100 : ℝ) ^ 2 * (1 - 12 / 100))) := by
  sorry

end Veil.Spillover

end
