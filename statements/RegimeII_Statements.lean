/-
veil: release 47, the recommended regime in Lean (Section 10). STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/RegimeII.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Claims of Section 10 of the paper, the recommended regime, that no earlier release states, in the round's model of
`Veil.Round` and `Veil.Program` (`Veil.hazard`, `Veil.riskHazard`, `Veil.topSum`). Step 1 of the round: after a breached
outside share the least plans within the allotment form a segment, all at `1/50`, and the round's order picks
`(10/11, 10/11)` from it (`breach_least_segment`). Step 5: under reservations one common level need not be
leximin-optimal (`reservations_level_not_leximin`). Proposition 10.5, item 1, when `θ_R` is below the second term:
the removal-backed parties are held at `θ_R` and the unique leximin allocation serves the other positions at a common
level above it (`removal_round_held`). The worked numbers: `θ_R = 37.5` for five removals
(`worked_removal_five_removals`); `2,986` resolved refusals when the cohort pools all parties (`worked_pooled_count`);
plants held fixed over an unbounded use leave the level at `1` (`fixed_plants_level`); the price of fixing the plan,
`0.06` against `0.02` (`worked_price_of_fixing`); either first-round choice misses the least over two rounds by at
least `0.009` in one of two worlds (`two_worlds_gap`); and recovery by draw `2,000` needs no more than `7,050` clean
draws (`worked_recovery_by_two_thousand`). Results that released theorems already state are not repeated.
-/
import Veil.Rule
import Veil.Frontier
import Veil.Review7

open scoped BigOperators

namespace Veil.RegimeII

open Veil

/-! ## Step 1 of the round: a breached outside share (Section 10, "The round", step 1) -/

/-- (helper) The worst case of step 1's example after the breach, in closed form: `m = 1`, `γ = ῑ = 1/10`, records
`0` and `1/1000`, outside hazards `0` and `1/100`, unit demands, shares `1/2` and `1` (the breached one at `1`):
`H_λ(e) = max(1/20 − e₀/25, 1/10 − 9e₁/100) + 1/100 − 9e₁/1000`. -/
theorem breach_H (e : Fin 2 → ℝ) :
    riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) e =
      max (1 / 20 - e 0 / 25) (1 / 10 - 9 * e 1 / 100) + (1 / 100 - 9 * e 1 / 1000) := by
  sorry

/-- (helper) The inside charge of step 1's example: `(1/100)·max(e₀, e₁) + e₁/1000`. -/
theorem breach_charge (e : Fin 2 → ℝ) :
    (1 / 10 : ℝ) * (1 / 10) * topSum 1 e + ∑ p, ![0, 1 / 1000] p * e p =
      1 / 100 * max (e 0) (e 1) + e 1 / 1000 := by
  sorry

/-- **After a breached outside share, the least plans form a segment (Section 10, "The round", step 1;
`examples/guarantee_routes.py`, part 6).** In the worked case of step 1 (`m = 1`, `γ = ῑ = 1/10`, records `0` and
`1/1000`, outside hazards `0` and `1/100`, unit demands, the second share taken at `1` after its bound fails), among the
plans `0 ≤ e ≤ 1` whose inside charge is within the allotment `1/100` already fixed: (a) every one has `H_λ ≥ 1/50`;
(b) `H_λ = 1/50` exactly on the segment `e₁ = 10/11`, `35/44 ≤ e₀ ≤ 10/11`, every point of which is within the
allotment; so the least plans are not unique; (c) among them `(10/11, 10/11)` alone has the largest floor, `10/11`,
so the round's order (the largest floor first) serves both parties at `10/11`. -/
theorem breach_least_segment :
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      (1 / 10 : ℝ) * (1 / 10) * topSum 1 e + ∑ p, ![0, 1 / 1000] p * e p ≤ 1 / 100 →
      1 / 50 ≤ riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) e) ∧
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      (1 / 10 : ℝ) * (1 / 10) * topSum 1 e + ∑ p, ![0, 1 / 1000] p * e p ≤ 1 / 100 →
      (riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) e = 1 / 50 ↔
        e 1 = 10 / 11 ∧ 35 / 44 ≤ e 0 ∧ e 0 ≤ 10 / 11)) ∧
    (∀ x : ℝ, 35 / 44 ≤ x → x ≤ 10 / 11 →
      (1 / 10 : ℝ) * (1 / 10) * topSum 1 ![x, 10 / 11] + ∑ p, ![0, 1 / 1000] p * ![x, 10 / 11] p ≤ 1 / 100 ∧
      riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) ![x, 10 / 11] = 1 / 50) ∧
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      (1 / 10 : ℝ) * (1 / 10) * topSum 1 e + ∑ p, ![0, 1 / 1000] p * e p ≤ 1 / 100 →
      riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) e = 1 / 50 →
      min (e 0) (e 1) ≤ 10 / 11 ∧ (min (e 0) (e 1) = 10 / 11 → e = fun _ => 10 / 11)) := by
  sorry

/-! ## Step 5 of the round: reservations (Section 10, "The round", step 5) -/

/-- (helper) `Top_1` over three parties is the largest entry. -/
theorem topSum_one_fin3 (v : Fin 3 → ℝ) : topSum 1 v = max (v 0) (max (v 1) (v 2)) := by
  sorry

/-- (helper) The certified hazard of the reservation example: `m = 1`, `c = 1`, own hazards `(0, 0, 1)`:
`C(f) = Top_1(f) + f₂`. -/
theorem reservation_hazard (f : Fin 3 → ℝ) : hazard 1 1 ![0, 0, 1] f = topSum 1 f + f 2 := by
  sorry

/-- **Under reservations one common level need not be leximin-optimal (Section 10, "The round", step 5;
`examples/reservations.py`).** With `m = 1`, `c = 1`, own hazards `u = (0, 0, 1)`, unit demands, committed exposure
`e'' = (1, 0, 0)` and allotment `a_t = 1/2`, the joint constraint is `C(e'' + e') ≤ a_t + C(e'') = 3/2`. Every common
level `ℓ ≤ 1` whose totals `max(e''_p, ℓ)` are within it has `ℓ ≤ 1/2`, and `ℓ = 1/2` is within it, with totals
`(1, 1/2, 1/2)`; the totals `(1, 1, 1/2)` cost the same `3/2`, serve the second party fully, and are leximin-better:
sorted from the least up, the common level's totals are lexicographically below them. -/
theorem reservations_level_not_leximin :
    hazard 1 1 ![0, 0, 1] ![1, 0, 0] = 1 ∧
    (∀ ℓ : ℝ, ℓ ≤ 1 → hazard 1 1 ![0, 0, 1] (fun p => max (![1, 0, 0] p) ℓ) ≤ 1 / 2 + 1 → ℓ ≤ 1 / 2) ∧
    hazard 1 1 ![0, 0, 1] (fun p => max (![1, 0, 0] p) (1 / 2)) = 3 / 2 ∧
    hazard 1 1 ![0, 0, 1] ![1, 1, 1 / 2] = 3 / 2 ∧
    List.Lex (· < ·) (Program.sortedValues (fun p => max ((![1, 0, 0] : Fin 3 → ℝ) p) (1 / 2)))
      (Program.sortedValues (![1, 1, 1 / 2] : Fin 3 → ℝ)) := by
  sorry

/-! ## Proposition 10.5, item 1: the removal-backed parties held at `θ_R` -/

section Removal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The certified hazard of a round with removal (Proposition 10.5), over the positions present: the parties
`Sum.inl p` and `N` newcomers `Sum.inr j`. The parties of `Fs` (past their trial caps, and the unit of unlinked names)
are charged every round through `c·Top_{min(m, |Fs|)}` of their exposures; every party adds its own hazard `u p` per
unit; each unit of the room costs `c + u₀`. The parties outside `Fs` (the removal-backed class) are charged once,
outside the round. With every newcomer at `x` it is the round's hazard of `Veil.Program.removal_round_level`. -/
noncomputable def removalHazard {N : ℕ} (m : ℕ) (c u₀ : ℝ) (u : ι → ℝ) (Fs : Finset ι) (y : ι ⊕ Fin N → ℝ) : ℝ :=
  c * topSum (min m Fs.card) (fun p => if p ∈ Fs then y (Sum.inl p) else 0) + ∑ p, u p * y (Sum.inl p) +
    (c + u₀) * ∑ j, y (Sum.inr j)

/-- The level of the positions charged every round when the removal-backed parties are held at `θR`: what the
allotment `a` leaves after their own hazards `θR·Σ_{p ∉ Fs} u p`, over the per-round charge of one unit of a common
level, `c·min(m, |Fs|) + Σ_{p ∈ Fs} u p + N·(c + u₀)`. -/
noncomputable def heldLevel (m N : ℕ) (c u₀ a θR : ℝ) (u : ι → ℝ) (Fs : Finset ι) : ℝ :=
  (a - θR * ∑ p ∈ Finset.univ \ Fs, u p) / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p ∈ Fs, u p + N * (c + u₀))

/-- The allocation of Proposition 10.5, item 1, when `θR` is below the second term: the removal-backed parties (those
outside `Fs`) at `θR`, every other party and every newcomer at `heldLevel`. -/
noncomputable def heldAlloc (m N : ℕ) (c u₀ a θR : ℝ) (u : ι → ℝ) (Fs : Finset ι) : ι ⊕ Fin N → ℝ
  | Sum.inl p => if p ∈ Fs then heldLevel m N c u₀ a θR u Fs else θR
  | Sum.inr _ => heldLevel m N c u₀ a θR u Fs

/-- **The round with removal when `θ_R` is below the second term (Proposition 10.5, item 1).** Let `c > 0`, every
`u p > 0`, `u₀ ≥ 0` and `θR ≥ 0`, and let some position be charged every round (`Fs` nonempty, or `N > 0`
newcomers). If `θR` is below the second term `a/(c·min(m, |Fs|) + U + N·(c + u₀))`, then (a) the common level `ℓ'`
of the other positions, with the removal-backed parties (those outside `Fs`) held at `θR`, is above `θR`; (b) the
allocation with the removal-backed parties at `θR` and every other position at `ℓ'` uses the whole allotment; (c)
every other allocation within the allotment that keeps the removal-backed parties within `θR` is leximin-worse: its
levels, sorted from the least up, are lexicographically below. So the unique leximin allocation holds the
removal-backed parties at `θR` and serves the other positions above it. -/
theorem removal_round_held (m N : ℕ) (c u₀ a θR : ℝ) (u : ι → ℝ) (Fs : Finset ι) (hc : 0 < c)
    (hu : ∀ p, 0 < u p) (hu₀ : 0 ≤ u₀) (hθR : 0 ≤ θR) (hpos : Fs.Nonempty ∨ 0 < N)
    (hbelow : θR < a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀))) :
    θR < heldLevel m N c u₀ a θR u Fs ∧
      removalHazard m c u₀ u Fs (heldAlloc m N c u₀ a θR u Fs) = a ∧
      ∀ y : ι ⊕ Fin N → ℝ, (∀ p, p ∉ Fs → y (Sum.inl p) ≤ θR) → removalHazard m c u₀ u Fs y ≤ a →
        y ≠ heldAlloc m N c u₀ a θR u Fs →
        List.Lex (· < ·) (Program.sortedValues y) (Program.sortedValues (heldAlloc m N c u₀ a θR u Fs)) := by
  sorry

end Removal

/-! ## The worked removal: five removals (Proposition 10.5, worked example) -/

/-- **Five removals (Proposition 10.5, worked example; `examples/scope_checks.py`, part B).** At the inputs of
`Veil.RoundII.worked_removal_levels`, where `M` bounds only the removals (Proposition 7.20, part 2), the whole
allowance `L_R = 9/1000` buys `θ_R = L_R·κ/(c·M) = 37.5` for `M = 5` removals (within `1/20`; it is `37.51`), the
count that holds when the fronts exit and come back. -/
theorem worked_removal_five_removals (i2 c g κ : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hc : c = 1 / 1000 * i2)
    (hg : g = (1 - 1 / 10 ^ 4) * ((Nat.choose 12 10 : ℝ) * (423 / 500) ^ 10 * (77 / 500) ^ 2 +
      (Nat.choose 12 11 : ℝ) * (423 / 500) ^ 11 * (77 / 500) + (423 / 500) ^ 12))
    (hκ : κ = (1 - i2) * g) :
    |9 / 1000 * κ / (c * 5) - 375 / 10| ≤ 1 / 20 := by
  sorry

/-! ## Who runs refused work: the pooled cohort (Section 10, "Who runs refused work, and on what") -/

set_option exponentiation.threshold 3000 in
/-- **The count when the cohort pools all parties (Section 10, "Who runs refused work, and on what"; Proposition
11.9(d); `examples/service_attacks.py`).** For the `k = 2` switch `p` of `Veil.Frontier.worked_honest_count`, with
the adversary's parties holding `m/n = 3/50` of the pooled cohort the pooled bound must be at most
`p' = (1 − 3/50)·p`, and `2,986` resolved refusals with none run elsewhere certify it at `δ_s = 1/6000` while `2,985`
do not: `(1 − p')^2986 ≤ 1/6000 < (1 − p')^2985`. -/
theorem worked_pooled_count (i2 U p : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (hp : p = (6 * (1 / 1000) * i2 + U) / (U + 100 * (1 / 1000) * 1)) :
    (1 - (1 - 3 / 50) * p) ^ 2986 ≤ 1 / 6000 ∧ 1 / 6000 < (1 - (1 - 3 / 50) * p) ^ 2985 := by
  sorry

/-! ## The confidence level over an unbounded use (Section 10, "The confidence level") -/

/-- **Plants held fixed over an unbounded use: the least point is `1` (Section 10, "The confidence level";
`examples/level_existence.py`, part B).** Let round `t`'s least hazard be `H t δ = K t + g t·(1 − (δ/6)^{1/n})`:
terms `K t` the level does not move, plus the round's potency-weighted adversarial exposure `g t ≥ g₀ > 0` times the
zero-pass bound on the blind-round chance with `n > 0` plants, `n` held fixed (at `866` in the text) in every round.
Then the excess `E δ = Σ_t (H t δ − H t 1) + δ` of `Veil.Guarantee2.level_exists` is infinite at every level
`δ ∈ [0, 1)`, `E 1 = 1`, and `1`, a certificate that claims nothing, is the only least point on `[0, 1]`. -/
theorem fixed_plants_level (H : ℕ → ℝ → ℝ) (K g : ℕ → ℝ) (g₀ : ℝ) (n : ℕ) (hg₀ : 0 < g₀) (hg : ∀ t, g₀ ≤ g t)
    (hn : 0 < n) (hH : ∀ t δ, H t δ = K t + g t * (1 - (δ / 6) ^ ((1 : ℝ) / n))) :
    (∀ δ ∈ Set.Ico (0 : ℝ) 1, (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ = ⊤) ∧
      (∑' t, ENNReal.ofReal (H t 1 - H t 1)) + ENNReal.ofReal 1 = 1 ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) 1, (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ ≤
        (∑' t, ENNReal.ofReal (H t 1 - H t 1)) + ENNReal.ofReal 1 → δ = 1 := by
  sorry

/-! ## The least-hazard rule: the price of fixing the plan (Section 10, "The price") -/

/-- **The price of fixing the plan (Section 10, the least-hazard rule, "The price"; `examples/guarantee_routes.py`,
part 9).** Two parties, `m = 1`, `γ = ῑ = 1/10`, `λ = 1/2` for both, no own hazards. On the projection `(1, 1)` the plan
`(1, 1)` is least, with worst case `1/100` and inside charge `1/100`, the allotment fixed. If the statements are
`(0, 2)`, the plan `(0, 1)` has inside charge `1/100` and worst case `3/50 = 0.06` over every route, no plan within the
allotment does better, and serving `(0, 2)` gives `1/50 = 0.02` at an inside charge of `1/50`. -/
theorem worked_price_of_fixing :
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) →
      riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 1)
          (fun _ : Fin 2 => (1 : ℝ)) ≤
        riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 1) e) ∧
    riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ : Fin 2 => (1 : ℝ)) = 1 / 100 ∧
    (1 / 10 : ℝ) * (1 / 10) * topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 / 100 ∧
    riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) ![0, 2] ![0, 1] = 3 / 50 ∧
    (1 / 10 : ℝ) * (1 / 10) * topSum 1 ![0, 1] = 1 / 100 ∧
    (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ ![0, 2] p) → (1 / 10 : ℝ) * (1 / 10) * topSum 1 e ≤ 1 / 100 →
      3 / 50 ≤ riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) ![0, 2] e) ∧
    riskHazard 1 (1 / 10) (1 / 10) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) ![0, 2] ![0, 2] = 1 / 50 ∧
    (1 / 10 : ℝ) * (1 / 10) * topSum 1 ![0, 2] = 1 / 50 := by
  sorry

/-! ## Round by round, and ever: two worlds (Section 10, "Round by round, and ever") -/

/-- **Either first-round choice misses the least over two rounds by at least `0.009` in one of two worlds (Section 10,
"Round by round, and ever"; `examples/limits_more.py`, part D).** Round one is the same in both worlds (one party, unit
demand, `m = 1`, `γ = 1/10`, `ῑ = 1/10`, refused work running nowhere): `Veil.Rule.rndHazard (1/10) 0`. In the repair
world (`Veil.Rule.greedy_not_least`) round two is at `ῑ = 1/100` after serving and `1/5` after refusing, with
`λ = 1/5`: serving gives `1099/100000` over the two rounds, refusing `1/50`. In the inert world round two is at
`ῑ = λ = 1/5` either way, where every plan has `1/50`: serving gives `149/5000 = 0.0298`, refusing `1/50`. So serving
first exceeds the inert world's least by `49/5000 ≥ 9/1000`, and refusing first exceeds the repair world's least by
`901/100000 ≥ 9/1000`. The same holds for the sums of the two rounds' hazards. -/
theorem two_worlds_gap :
    (∀ e : Fin 1 → ℝ, Rule.rndHazard (1 / 5) (1 / 5) e = 1 / 50) ∧
    Rule.rndHazard (1 / 10) 0 (fun _ => 1) +
        (1 - Rule.rndHazard (1 / 10) 0 (fun _ => 1)) * Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 1) = 149 / 5000 ∧
    Rule.rndHazard (1 / 10) 0 (fun _ => 0) +
        (1 - Rule.rndHazard (1 / 10) 0 (fun _ => 0)) * Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 0) = 1 / 50 ∧
    (9 / 1000 : ℝ) ≤ 149 / 5000 - min (149 / 5000) (1 / 50) ∧
    (9 / 1000 : ℝ) ≤ 1 / 50 - min (1099 / 100000) (1 / 50) ∧
    (9 / 1000 : ℝ) ≤ (Rule.rndHazard (1 / 10) 0 (fun _ => 1) + Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 1)) -
      min (Rule.rndHazard (1 / 10) 0 (fun _ => 1) + Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 1))
        (Rule.rndHazard (1 / 10) 0 (fun _ => 0) + Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 0)) ∧
    (9 / 1000 : ℝ) ≤ (Rule.rndHazard (1 / 10) 0 (fun _ => 0) + Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 0)) -
      min (Rule.rndHazard (1 / 10) 0 (fun _ => 1) + Rule.rndHazard (1 / 100) (1 / 5) (fun _ => 1))
        (Rule.rndHazard (1 / 10) 0 (fun _ => 0) + Rule.rndHazard (1 / 5) (1 / 5) (fun _ => 0)) := by
  sorry

/-! ## Recovery after an event (Section 10, after Proposition 10.17) -/

set_option maxRecDepth 200000 in
/-- **Recovery by draw `2,000` needs no more than `7,050` clean draws (Section 10, after Proposition 10.17;
`examples/recovery_slack.py`, part E).** At `x = δ = 1/1000`, `(999/1000)^7050 + (1/1000)(999/1000)^1999 < 1/1000`, so
some sequence valid for every `n` at once lies below `1/1000` after `7,050` clean draws and, after an event at the first
draw, by draw `2,000`. With `Veil.Guarantee3.recovery_counts`, which shows that every such sequence needs at least
`7,050`, the count is exact. -/
theorem worked_recovery_by_two_thousand :
    (999 / 1000 : ℝ) ^ 7050 + 1 / 1000 * (999 / 1000) ^ 1999 < 1 / 1000 ∧
    ∃ U : ℕ → (ℕ → Bool) → ℝ, Guarantee3.Adapted U ∧ Guarantee3.AnytimeValid (1 / 1000) U ∧
      U 7050 (fun _ => false) < 1 / 1000 ∧
      ∀ r : ℕ → Bool, (∀ i < 2000, r i = decide (i = 0)) → U 2000 r < 1 / 1000 := by
  sorry

end Veil.RegimeII
