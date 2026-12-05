/-
veil: the round's program and the least-hazard rule, completed (Section 10). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/RoundII.lean` repeats every definition and statement word for word.
The model is `Veil.Round`'s: parties form a finite type `ι` with `n = Fintype.card ι` members, `e p` is party `p`'s
exposure in one round, and the certified hazard is `Veil.hazard m c u e = c·Top_m(e) + Σ_p u p·e p`. Proposition 10.6's
total hazard is `Veil.totalHazard`, its tiers `Veil.tier` and `Veil.partCost` (`Veil.Values`); Proposition 10.7's worst
case is `Veil.riskHazard` (`Veil.Risk`), Proposition 10.9's with two shares `Veil.Install.riskHazard2`.
What this module adds to `Veil.Round`, `Veil.Program`, `Veil.Values`, `Veil.Risk`, `Veil.Rule`, `Veil.Install` and
`Veil.Regime`:
A. Proposition 10.2 below and at the critical weight: below `ϖ*` every optimum serves some party nothing and does the
   most work the allotment allows (all or nothing); every mix of two optima is an optimum; the worked tie.
B. Proposition 10.4(b) and 10.5 item 1: uniqueness of the common level.
C. Proposition 10.6: the separated objective `Φ` is convex and affine between the breakpoints `0` and the `D p`; its
   right slope is the paper's formula; the least breakpoint with a nonnegative right slope exists and minimizes `Φ`, so
   its tiers minimize the total hazard; the cases `h p = u p` (a tie), `h p = u p + Δ` and `h p = h` with equal
   records; the allotment moves with the stated demands.
D. Proposition 10.9(d)'s second sentence; Proposition 10.10(d) with continuity proved, not assumed; the least hazard is
   continuous in its inputs.
E. The confidence level: `x − 1 − ln x ≥ 0`, so the model bound `d·ln(6/δ) + δ` has its unique least point at `δ = d`;
   the bound with the exact zero-pass bound has a least point, in `(0, G/n]`; the bound over every route has a least
   point on every closed range of levels.
F. Unnumbered statements of Section 10 and its numbers.
G. Where the confidence level's least point lies (in `[6.65, 6.74] × 10⁻⁴` for the worked report of 100 rounds,
   `[6.65, 6.74] × 10⁻³` for 1,000), and the numbers of Section 10's worked round, removal, exit windows, falling floors,
   crossing times, commit costs and record exposures, each against the script that prints it.
-/
import Veil.Rule
import Veil.Values
import Veil.Install
import Veil.Boundary
import Veil.Regime

open scoped BigOperators

namespace Veil.RoundII

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## A. The price of the floor below and at the critical weight (Proposition 10.2) -/

/-- **Below the critical weight every optimum is all or nothing (Proposition 10.2).** Demand does not bind. Let
`c > 0`, every `u p ≥ 0`, `0 < m ≤ n`, `ϖ ∈ [0, 1]`, let `R` bound work per unit of hazard on sets as in
`Veil.layer_cake`, and let `ϖ` lie strictly below the critical weight: `1/(c·m + U) < ((1 − ϖ)/n)·R`. If an allocation
`e ≥ 0` within the allotment `a`, whose least exposure is `φ`, has role-lottery value `ϖ·φ + ((1 − ϖ)/n)·Σ_p e p` at
least the best set's value `((1 − ϖ)/n)·R·a` (the optimum, by `Veil.role_lottery_bound` and
`Veil.role_lottery_set_attains`), then some party gets nothing (`φ = 0`: there is no floor with extra service on top),
the allocation uses the whole allotment, and its total work is `R·a`. -/
theorem lottery_below_all_or_nothing (m : ℕ) (c a R ϖ φ : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hϖ1 : ϖ ≤ 1)
    (hT : ∀ T : Finset ι, T.Nonempty → (T.card : ℝ) ≤ R * hazard m c u (ind T))
    (hcrit : 1 / (c * m + ∑ p, u p) < (1 - ϖ) / Fintype.card ι * R)
    (he0 : ∀ p, 0 ≤ e p) (he : hazard m c u e ≤ a) (hφ : ∀ p, φ ≤ e p) (hφmin : ∃ p, e p = φ)
    (hval : (1 - ϖ) / Fintype.card ι * R * a ≤ ϖ * φ + (1 - ϖ) / Fintype.card ι * ∑ p, e p) :
    φ = 0 ∧ hazard m c u e = a ∧ ∑ p, e p = R * a := by
  sorry

/-- **Every mix of two allocations attains the mix of their values (Proposition 10.2, at the critical weight).** Let
`c ≥ 0`. If `e₁` and `e₂` are within the allotment `a` with floors `φ₁ ≤ e₁` and `φ₂ ≤ e₂`, then for `t ∈ [0, 1]` the mix
`t·e₁ + (1 − t)·e₂` is within the allotment, has the floor `t·φ₁ + (1 − t)·φ₂`, and its role-lottery value at that
floor is the mix of the two values. So where the role lottery's optimum is attained by two allocations (at `ϖ*`, the
common cap and the best-record allocation, `Veil.Program.price_of_floor`), it is attained by every mix of them. -/
theorem lottery_mix (m : ℕ) (c a ϖ t φ₁ φ₂ : ℝ) (u e₁ e₂ : ι → ℝ) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₁ : hazard m c u e₁ ≤ a) (h₂ : hazard m c u e₂ ≤ a) (hφ₁ : ∀ p, φ₁ ≤ e₁ p) (hφ₂ : ∀ p, φ₂ ≤ e₂ p) :
    hazard m c u (fun p => t * e₁ p + (1 - t) * e₂ p) ≤ a ∧
      (∀ p, t * φ₁ + (1 - t) * φ₂ ≤ t * e₁ p + (1 - t) * e₂ p) ∧
      ϖ * (t * φ₁ + (1 - t) * φ₂) + (1 - ϖ) / Fintype.card ι * ∑ p, (t * e₁ p + (1 - t) * e₂ p) =
        t * (ϖ * φ₁ + (1 - ϖ) / Fintype.card ι * ∑ p, e₁ p) +
          (1 - t) * (ϖ * φ₂ + (1 - ϖ) / Fintype.card ι * ∑ p, e₂ p) := by
  sorry

/-- **The worked tie (Proposition 10.2).** Two parties, `m = 1`, `c = 1/100`, records `(0, 3/100)` and `a = 1/100`.
The best set is the first party alone (`R* = 100`: one unit for hazard `1/100`, against two units for `4/100`), so
`ϖ* = 1 − 2/((1/100 + 3/100)·100) = 1/2`. At `ϖ = 1/2` the allocations `(1/4, 1/4)`, `(1, 0)` and `(5/8, 1/8)` each use
the whole allotment and have value `1/4`, and no allocation within the allotment has more. -/
theorem worked_price_tie :
    (1 : ℝ) - 2 / ((1 / 100 * 1 + (0 + 3 / 100)) * 100) = 1 / 2 ∧
      max (1 / (1 / 100 + 0 : ℝ)) (2 / (1 / 100 + (0 + 3 / 100))) = 100 ∧
      hazard 1 (1 / 100) ![0, 3 / 100] ![1 / 4, 1 / 4] = 1 / 100 ∧
      hazard 1 (1 / 100) ![0, 3 / 100] ![1, 0] = 1 / 100 ∧
      hazard 1 (1 / 100) ![0, 3 / 100] ![5 / 8, 1 / 8] = 1 / 100 ∧
      (1 / 2 : ℝ) * (1 / 4) + (1 - 1 / 2) / 2 * (1 / 4 + 1 / 4) = 1 / 4 ∧
      (1 / 2 : ℝ) * 0 + (1 - 1 / 2) / 2 * (1 + 0) = 1 / 4 ∧
      (1 / 2 : ℝ) * (1 / 8) + (1 - 1 / 2) / 2 * (5 / 8 + 1 / 8) = 1 / 4 ∧
      ∀ (e : Fin 2 → ℝ) (φ : ℝ), (∀ p, φ ≤ e p) → hazard 1 (1 / 100) ![0, 3 / 100] e ≤ 1 / 100 →
        (1 / 2 : ℝ) * φ + (1 - 1 / 2) / 2 * ∑ p, e p ≤ 1 / 4 := by
  sorry

/-- **Newcomers: the common level is unique (Proposition 10.4(b)).** Let `c > 0`, every `u p ≥ 0`, `u₀ ≥ 0` and
`0 < m ≤ n`, and let `N` newcomers hold room `x j` each, all of which the adversary may hold at once, so that the round's
hazard is `c·(Top_m(e) + Σ_j x j) + Σ_p u p·e p + u₀·Σ_j x j`. If the round is within the allotment `a` and every
position, established or new, is served at least `ℓ = a/(c·m + U + N·(c + u₀))` (the most every position can share,
`Veil.room_level`), then every position is served exactly `ℓ`. So the leximin allocation over every position present is
the one common level. -/
theorem room_level_unique (m N : ℕ) (c u₀ a : ℝ) (u e : ι → ℝ) (x : Fin N → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hu₀ : 0 ≤ u₀) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hround : c * (topSum m e + ∑ j, x j) + ∑ p, u p * e p + u₀ * ∑ j, x j ≤ a)
    (he : ∀ p, a / (c * m + ∑ p, u p + N * (c + u₀)) ≤ e p)
    (hx : ∀ j, a / (c * m + ∑ p, u p + N * (c + u₀)) ≤ x j) :
    (∀ p, e p = a / (c * m + ∑ p, u p + N * (c + u₀))) ∧ ∀ j, x j = a / (c * m + ∑ p, u p + N * (c + u₀)) := by
  sorry

/-- **The round with removal: the common level is unique (Proposition 10.5, item 1).** In the model of
`Veil.Program.removal_round_level` (parties `Fs` charged every round through `c·Top_{min(m, |Fs|)}`, every party its own
hazard `u p > 0`, `N ≥ 0` newcomers at `x` each, at `c + u₀` per unit), let the parties be nonempty. If the round is within
the allotment `a` and every party and every newcomer is served at least the second term
`ℓ = a/(c·min(m, |Fs|) + U + N·(c + u₀))` (so, when `θR ≥ ℓ`, at least the largest common level of
`Veil.Program.removal_round_level`), then every party is served exactly `ℓ`, and so is every newcomer when `N > 0`.
The parties with a trial left are therefore held at `ℓ`, below their own cap `θR`, and the leximin allocation is the
common level. -/
theorem removal_round_unique [Nonempty ι] (m : ℕ) (N c u₀ a x : ℝ) (u e : ι → ℝ) (Fs : Finset ι) (hc : 0 < c)
    (hu : ∀ p, 0 < u p) (hu₀ : 0 ≤ u₀) (hN : 0 ≤ N)
    (hround : c * topSum (min m Fs.card) (fun p => if p ∈ Fs then e p else 0) + ∑ p, u p * e p +
      N * (c + u₀) * x ≤ a)
    (he : ∀ p, a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀)) ≤ e p)
    (hx : a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀)) ≤ x) :
    (∀ p, e p = a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀))) ∧
      (0 < N → x = a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀))) := by
  sorry

/-- **Proposition 10.6's separated objective.** `Φ(ν) = c·m·ν + Σ_p [c·(x_p − ν)⁺ + (u_p − h_p)·x_p]`, with `x_p` the
tier of party `p` at the level `ν` (`Veil.tier`, `Veil.partCost`). -/
def sepObj (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (ν : ℝ) : ℝ :=
  c * m * ν + ∑ p, partCost c ν (u p) (h p) (tier c ν (u p) (h p) (D p))

/-- **A party's right slope of `Φ` at `ν`.** `0` for a party not served (`h ≤ u`); `−c` for a party served in full
(`u + c < h`) with `D > ν`; `−(h − u)` for a party of the middle tier with `D > ν`; `0` otherwise. -/
def partSlope (c ν u h D : ℝ) : ℝ :=
  if h ≤ u then 0 else if u + c < h then (if ν < D then -c else 0) else (if ν < D then u - h else 0)

/-- **A party's left slope of `Φ` at `ν`.** As `partSlope`, with `D ≥ ν` in place of `D > ν`. -/
def partSlopeL (c ν u h D : ℝ) : ℝ :=
  if h ≤ u then 0 else if u + c < h then (if ν ≤ D then -c else 0) else (if ν ≤ D then u - h else 0)

/-- **The right slope of `Φ` (Proposition 10.6).** `c·m − c·#{p : u_p + c < h_p, D_p > ν} −
Σ_{p : u_p < h_p ≤ u_p + c, D_p > ν} (h_p − u_p)`, written party by party. -/
def slopeR (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (ν : ℝ) : ℝ :=
  c * m + ∑ p, partSlope c ν (u p) (h p) (D p)

/-- **The left slope of `Φ`.** As `slopeR`, with `D_p ≥ ν` in place of `D_p > ν`. -/
def slopeL (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (ν : ℝ) : ℝ :=
  c * m + ∑ p, partSlopeL c ν (u p) (h p) (D p)

/-- **The right slope is the paper's formula (Proposition 10.6).** -/
theorem slopeR_eq (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (ν : ℝ) (hc : 0 ≤ c) :
    slopeR m c u h D ν = c * m - c * ((Finset.univ.filter (fun p => u p + c < h p ∧ ν < D p)).card : ℝ) -
      ∑ p ∈ Finset.univ.filter (fun p => u p < h p ∧ h p ≤ u p + c ∧ ν < D p), (h p - u p) := by
  sorry

/-- **The right slope is a subgradient of `Φ` (Proposition 10.6).** For `c ≥ 0` and levels `ν, θ ≥ 0`,
`Φ(θ) ≥ Φ(ν) + slopeR(ν)·(θ − ν)`. -/
theorem sepObj_subgrad (m : ℕ) (c ν θ : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    sepObj m c u h D ν + slopeR m c u h D ν * (θ - ν) ≤ sepObj m c u h D θ := by
  sorry

/-- **`Φ` is convex (Proposition 10.6).** For `c ≥ 0`, `Φ` is convex on `[0, ∞)`. -/
theorem sepObj_convex (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ici 0) (sepObj m c u h D) := by
  sorry

/-- **`Φ` is affine between breakpoints (Proposition 10.6).** If no demand lies strictly between `ν ≥ 0` and `θ ≥ ν`,
then `Φ(θ) = Φ(ν) + slopeR(ν)·(θ − ν)`: `Φ` is piecewise linear with breakpoints at `0` and the `D_p`. -/
theorem sepObj_affine (m : ℕ) (c ν θ : ℝ) (u h D : ι → ℝ) (hν : 0 ≤ ν) (hνθ : ν ≤ θ)
    (hD : ∀ p, D p ≤ ν ∨ θ ≤ D p) :
    sepObj m c u h D θ = sepObj m c u h D ν + slopeR m c u h D ν * (θ - ν) := by
  sorry

/-- **A level where the left slope is at most `0` and the right slope at least `0` minimizes `Φ`.** -/
theorem sepObj_min_of_slopes (m : ℕ) (c ν : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) (hν : 0 ≤ ν)
    (hR : 0 ≤ slopeR m c u h D ν) (hL : ν = 0 ∨ slopeL m c u h D ν ≤ 0) :
    ∀ θ : ℝ, 0 ≤ θ → sepObj m c u h D ν ≤ sepObj m c u h D θ := by
  sorry

/-- **The least breakpoint exists (Proposition 10.6).** For `c ≥ 0` there is a level `ν* ≥ 0`, equal to `0` or to some
demand `D_p`, at which the right slope of `Φ` is no longer negative, while it is negative at every level in `[0, ν*)`. -/
theorem least_breakpoint_exists (m : ℕ) (c : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) :
    ∃ ν : ℝ, 0 ≤ ν ∧ (ν = 0 ∨ ∃ p, D p = ν) ∧ 0 ≤ slopeR m c u h D ν ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < ν → slopeR m c u h D θ < 0 := by
  sorry

/-- **The least breakpoint minimizes `Φ`, and its tiers minimize the total hazard (Proposition 10.6).** Let `c ≥ 0`,
`m ≤ n` and every `D p ≥ 0`. If `ν ≥ 0` has a nonnegative right slope and every level in `[0, ν)` a negative one (the
least breakpoint at which the right slope is no longer negative, which exists by `least_breakpoint_exists`), then `ν`
minimizes `Φ` over `[0, ∞)`, and serving every party its tier at `ν` minimizes the total hazard `H` over `0 ≤ e ≤ D`. -/
theorem least_breakpoint_least (m : ℕ) (c ν : ℝ) (u h D : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hD : ∀ p, 0 ≤ D p) (hν : 0 ≤ ν) (hR : 0 ≤ slopeR m c u h D ν)
    (hless : ∀ θ : ℝ, 0 ≤ θ → θ < ν → slopeR m c u h D θ < 0) :
    (∀ θ : ℝ, 0 ≤ θ → sepObj m c u h D ν ≤ sepObj m c u h D θ) ∧
      ∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
        totalHazard m c u h D (fun p => tier c ν (u p) (h p) (D p)) ≤ totalHazard m c u h D e := by
  sorry

/-- **At `u_q = h_q` serving up to the common level and not serving tie (Proposition 10.6).** Let `c ≥ 0`, `m ≤ n`,
every `D p ≥ 0`, and let `ν ≥ 0` minimize `Φ`. If party `q`'s own hazard equals the outside's, `u q = h q`, then the
plan that gives every other party its tier at `ν` and `q` any amount `y` between `0` and `min (D q) ν` (not served, or
served up to the common level) is a least plan: its total hazard is at most that of every allocation in the box. -/
theorem tie_at_outside_equal (m : ℕ) (c ν y : ℝ) (u h D : ι → ℝ) (q : ι) (hc : 0 ≤ c)
    (hm : m ≤ Fintype.card ι) (hD : ∀ p, 0 ≤ D p) (hν : 0 ≤ ν)
    (hmin : ∀ θ : ℝ, 0 ≤ θ → sepObj m c u h D ν ≤ sepObj m c u h D θ) (huq : u q = h q)
    (hy0 : 0 ≤ y) (hy : y ≤ min (D q) ν) :
    ∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
      totalHazard m c u h D (Function.update (fun p => tier c ν (u p) (h p) (D p)) q y) ≤
        totalHazard m c u h D e := by
  sorry

/-- **When the party itself would do the work outside (Proposition 10.6, `h_p = u_p + Δ`).** For `0 < Δ ≤ c` no
party is excluded and none is served in full beyond the common level: every party's tier at `ν` is `min (D p) ν`; and
the right slope is `c·m − Δ·#{p : D_p > ν}`, so the least-harm level is the least `ν` with `#{p : D_p > ν}·Δ ≤ c·m`
(`least_breakpoint_least`). -/
theorem outside_self (m : ℕ) (c Δ ν : ℝ) (u D : ι → ℝ) (hΔ : 0 < Δ) (hΔc : Δ ≤ c) :
    (∀ p, tier c ν (u p) (u p + Δ) (D p) = min (D p) ν) ∧
      slopeR m c u (fun p => u p + Δ) D ν =
        c * m - Δ * ((Finset.univ.filter (fun p => ν < D p)).card : ℝ) := by
  sorry

/-- **A common outside route with equal records: all or nothing (Proposition 10.6, `h_p = h`).** Let `c ≥ 0`, `m ≤ n`,
`n > 0`, every party with the same record `u` and the same demand `d ≥ 0`, and refused work carrying `h` outside. If the
inside's certified hazard per unit of work is below the outside's, `(c·m + n·u)/n < h`, serving everyone in full is a
least plan and every least plan serves everyone in full; if it is above, `h < (c·m + n·u)/n`, serving no one is least
and every least plan serves no one. -/
theorem common_outside_all_or_nothing (m : ℕ) (c uu hh d : ℝ) (e : ι → ℝ) (hc : 0 ≤ c)
    (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) (hd : 0 ≤ d) (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ d) :
    ((c * m + Fintype.card ι * uu) / Fintype.card ι < hh →
        totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) (fun _ : ι => d) ≤
          totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) e ∧
        (totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) e ≤
          totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) (fun _ : ι => d) → ∀ p, e p = d)) ∧
      (hh < (c * m + Fintype.card ι * uu) / Fintype.card ι →
        totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) (fun _ : ι => 0) ≤
          totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) e ∧
        (totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) e ≤
          totalHazard m c (fun _ : ι => uu) (fun _ : ι => hh) (fun _ : ι => d) (fun _ : ι => 0) → ∀ p, e p = 0)) := by
  sorry

/-- **The allotment moves with the stated demands (Proposition 10.6).** Raising any stated demand never raises the
right slope of `Φ` at any level; so if `ν` is the least breakpoint for the demands `D` and `ν'` that for larger demands
`D' ≥ D` (each as in `least_breakpoint_exists`), then `ν ≤ ν'`: a party that overstates its demand raises the common
level for everyone, itself included. -/
theorem breakpoint_mono_demand (m : ℕ) (c ν ν' : ℝ) (u h D D' : ι → ℝ) (hc : 0 ≤ c)
    (hDD : ∀ p, D p ≤ D' p) (hν' : 0 ≤ ν')
    (hless : ∀ θ : ℝ, 0 ≤ θ → θ < ν → slopeR m c u h D θ < 0) (hR' : 0 ≤ slopeR m c u h D' ν') :
    (∀ θ : ℝ, slopeR m c u h D' θ ≤ slopeR m c u h D θ) ∧ ν ≤ ν' := by
  sorry

/-- **Custody alone never makes refusal least (Proposition 10.9(d), second sentence).** At `f_out = 1`, so that a refused
unit's own hazard outside is `u°_p = u_p + γ·1`, and `λ_H = 1`, the margin condition of 10.9(d),
`γ·(ῑ − λ_A,p)⁺ ≤ λ_H·u°_p − u_p`, holds for every `λ_A ≥ 0` (given `ῑ ≤ 1`, which the paper leaves implicit: `ῑ` is a
chance), so serving all is least whatever the demands, the records and the adversary's share. -/
theorem custody_alone (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib : ℝ) (lamA u D e : ι → ℝ) (hg : 0 ≤ g)
    (hib : ib ≤ 1) (hlamA : ∀ p, 0 ≤ lamA p) (he : ∀ p, e p ≤ D p) :
    (∀ p, g * max (ib - lamA p) 0 ≤ 1 * (u p + g * 1) - u p) ∧
      Install.riskHazard2 m g ib lamA (fun _ => 1) u (fun p => u p + g * 1) D D ≤
        Install.riskHazard2 m g ib lamA (fun _ => 1) u (fun p => u p + g * 1) D e := by
  sorry

/-- **The least worst-case hazard of a round (Proposition 10.7's `H*`).** The least of `Veil.riskHazard` over the plans
`0 ≤ e ≤ D`. -/
def leastHazard (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) : ℝ :=
  sInf ((fun e => riskHazard m g ib lam u uo D e) '' Set.Icc 0 D)

/-- **The least hazard is continuous in its inputs.** If the potency, the escape chance, the outside shares and the
parties' own hazards inside and outside move continuously with a parameter `x`, so does the round's least worst-case
hazard `H*` (the least over the compact box `0 ≤ e ≤ D` of a jointly continuous function). -/
theorem leastHazard_continuous {X : Type} [TopologicalSpace X] (m : ℕ) (g ib : X → ℝ) (lam u uo : X → ι → ℝ)
    (D : ι → ℝ) (hg : Continuous g) (hib : Continuous ib) (hlam : Continuous lam) (hu : Continuous u)
    (huo : Continuous uo) :
    Continuous fun x => leastHazard m (g x) (ib x) (lam x) (u x) (uo x) D := by
  sorry

/-- **Coverage or checks: the three cases, with continuity proved (Proposition 10.10(d)).** Let a design's outside share
move with a parameter `t` (its coverage), continuously and upward in every party (`λ t ≥ 0`, as `t` rises so does every
`λ t p`), with `γ, ῑ ≥ 0`, every `u°_p ≥ 0` and demands `D ≥ 0`. Then the design's least hazard `t ↦ H*(λ t)` is
monotone and continuous (both proved here, not assumed), so against a rival's least hazard `c`, on the shares in
`[0, 1]`: either the design is never below the rival, or always below it, or there is one threshold `t ∈ (0, 1]` at
which it ties the rival and below which, exactly, it is below the rival (`Veil.Boundary.threshold_trichotomy`). -/
theorem coverage_trichotomy (m : ℕ) (g ib : ℝ) (lam : ℝ → ι → ℝ) (u uo D : ι → ℝ) (hD : ∀ p, 0 ≤ D p)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hlam0 : ∀ t p, 0 ≤ lam t p) (hlamc : Continuous lam)
    (hlamm : ∀ t t' : ℝ, t ≤ t' → ∀ p, lam t p ≤ lam t' p) (huo : ∀ p, 0 ≤ uo p) (c : ℝ) :
    Monotone (fun t => leastHazard m g ib (lam t) u uo D) ∧
      Continuous (fun t => leastHazard m g ib (lam t) u uo D) ∧
      ((∀ x : ℝ, 0 ≤ x → x ≤ 1 → c ≤ leastHazard m g ib (lam x) u uo D) ∨
        (∀ x : ℝ, 0 ≤ x → x ≤ 1 → leastHazard m g ib (lam x) u uo D < c) ∨
        ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ leastHazard m g ib (lam t) u uo D = c ∧
          ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (leastHazard m g ib (lam x) u uo D < c ↔ x < t)) := by
  sorry

/-- **The cost of a level not at the least point is never negative (the confidence level).** For `x > 0`,
`x − 1 − ln x ≥ 0`, with equality exactly at `x = 1`. -/
theorem commit_cost_nonneg (x : ℝ) (hx : 0 < x) : 0 ≤ x - 1 - Real.log x ∧ (x - 1 - Real.log x = 0 ↔ x = 1) := by
  sorry

/-- **The model bound has its least point at `δ = G/n` (the confidence level).** With the bound read as
`d·ln(6/δ) + δ`, where `d = G/n > 0` is the potency-weighted adversarial exposure that one plant's worth of evidence
certifies, every level `δ > 0` gives at least the bound at `δ = d`, and only `δ = d` attains it; a level `x` times the
least point costs `d·(x − 1 − ln x)` more (`Veil.Rule.level_commit_cost`). -/
theorem model_least_point (d δ : ℝ) (hd : 0 < d) (hδ : 0 < δ) :
    d * Real.log (6 / d) + d ≤ d * Real.log (6 / δ) + δ ∧
      (d * Real.log (6 / δ) + δ = d * Real.log (6 / d) + d ↔ δ = d) := by
  sorry

/-- **The design's bound with the exact zero-pass bound.** Over a report whose adversarial exposure, weighted by
potency, is `G`, with no pass expected in `n` plants: `K + G·(1 − (δ/6)^{1/n}) + δ`, where `1 − (δ/6)^{1/n}` is the
zero-pass bound on the blind-round chance at the share `δ/6` and `K` collects the terms the level does not move
(`examples/level.py`, part C). -/
def zeroPassBound (K G : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  K + G * (1 - (δ / 6) ^ ((1 : ℝ) / n)) + δ

/-- **The bound has a least point, near `G/n` (the confidence level).** Let `G > 0`, `n > 0` plants and
`d = G/n < 6`. (a) Every level above `d` gives a strictly larger bound than `d`. (b) The bound has a least point over all
levels `δ ≥ 0`, and every least point lies in `[0, d]`. (c) If the bound at `d` is below its value at level `0` (the
trivial bound, which certifies nothing), `d < G·(d/6)^{1/n}`, every least point is positive: the least point lies in
`(0, G/n]`. -/
theorem zeroPass_least_point (K G : ℝ) (n : ℕ) (hG : 0 < G) (hn : 0 < n) (hd6 : G / n < 6) :
    (∀ δ : ℝ, G / n < δ → zeroPassBound K G n (G / n) < zeroPassBound K G n δ) ∧
      (∃ δs : ℝ, 0 ≤ δs ∧ δs ≤ G / n ∧ ∀ δ : ℝ, 0 ≤ δ → zeroPassBound K G n δs ≤ zeroPassBound K G n δ) ∧
      (∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ → zeroPassBound K G n δs ≤ zeroPassBound K G n δ) → δs ≤ G / n) ∧
      (G / n < G * (G / n / 6) ^ ((1 : ℝ) / n) →
        ∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ → zeroPassBound K G n δs ≤ zeroPassBound K G n δ) → 0 < δs) := by
  sorry

/-- **The bound over every route has a least point on every closed range of levels (the confidence level).** Over a
report of `T` rounds, let round `t`'s inputs at the level `δ` (potency, escape chance, outside shares, own hazards,
read at their upper confidence ends) move continuously with `δ`, and its demands `D t` be fixed. Then the design's
certified bound over every route, `Σ_t H*_t(δ) + δ` with `H*_t` the least worst-case hazard of round `t`, attains its
least on every range `[δ₀, δ₁]` of levels (`δ₀ ≤ δ₁`); the regime commits to such a least point. -/
theorem route_bound_least_point (m : ℕ) (T : ℕ) (g ib : Fin T → ℝ → ℝ) (lam u uo : Fin T → ℝ → ι → ℝ)
    (D : Fin T → ι → ℝ) (hg : ∀ t, Continuous (g t)) (hib : ∀ t, Continuous (ib t)) (hlam : ∀ t, Continuous (lam t))
    (hu : ∀ t, Continuous (u t)) (huo : ∀ t, Continuous (uo t)) (δ₀ δ₁ : ℝ) (h01 : δ₀ ≤ δ₁) :
    ∃ δs ∈ Set.Icc δ₀ δ₁, ∀ δ ∈ Set.Icc δ₀ δ₁,
      ∑ t, leastHazard m (g t δs) (ib t δs) (lam t δs) (u t δs) (uo t δs) (D t) + δs ≤
        ∑ t, leastHazard m (g t δ) (ib t δ) (lam t δ) (u t δ) (uo t δ) (D t) + δ := by
  sorry

/-- **Ranks of entry and their levels (step 1 of the round).** With the share `δ_p = δ/(2p(p+1))` of the `p`-th party
to enter, a later rank gets a strictly smaller level, so the record a zero-harm bound needs to reach the same rate `u`,
`ln(1/δ_p)/u`, is strictly longer; and parties that enter together and share their ranks' levels evenly keep the sum. -/
theorem rank_levels (δ u : ℝ) (hδ : 0 < δ) (hu : 0 < u) (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    δ / (2 * q * (q + 1)) < δ / (2 * p * (p + 1)) ∧
      Real.log (1 / (δ / (2 * p * (p + 1)))) / u < Real.log (1 / (δ / (2 * q * (q + 1)))) / u := by
  sorry

/-- **Sharing the ranks' levels evenly keeps the sum (step 1 of the round).** If the parties of a nonempty set `S` of
ranks share their levels evenly, each receiving the mean, the total is unchanged. -/
theorem shared_levels_keep_sum (S : Finset ℕ) (hS : S.Nonempty) (lvl : ℕ → ℝ) :
    ∑ _p ∈ S, (∑ q ∈ S, lvl q) / S.card = ∑ q ∈ S, lvl q := by
  sorry

/-- **The common cap moves by formula ("How it moves").** With demand not binding, `θ* = a/(c·m + U)`: it falls as
`c = γ·ῑ` rises (so as `ρ_A` rises, at fixed `k`), as `m` rises, and as `U` rises (a better record anywhere raises every
cap); with `N` newcomers the common level `a/(c·m + U + N·(c + u₀))` falls as `N` rises. -/
theorem cap_moves (a c c' m m' U U' N N' u₀ : ℝ) (ha : 0 ≤ a) (hpos : 0 < c * m + U) (hc : c ≤ c') (hm0 : 0 ≤ m)
    (hm : m ≤ m') (hc0 : 0 ≤ c) (hU : U ≤ U') (hN0 : 0 ≤ N) (hN : N ≤ N') (hcu : 0 ≤ c + u₀) :
    a / (c' * m' + U') ≤ a / (c * m + U) ∧ a / (c * m + U + N' * (c + u₀)) ≤ a / (c * m + U + N * (c + u₀)) := by
  sorry

/-- **The price of the floor is zero exactly when the common cap buys the most work (Proposition 10.2).** With
`c·m + U > 0` and `R > 0`, `ϖ* = 1 − n/((c·m + U)·R) = 0` exactly when `R = n/(c·m + U)`: the common cap's work per unit of
hazard is the most any set buys. -/
theorem price_zero_iff (n cm U R : ℝ) (hK : 0 < cm + U) (hR : 0 < R) :
    1 - n / ((cm + U) * R) = 0 ↔ R = n / (cm + U) := by
  sorry

/-- **Identities are per identity (the exit rule).** A person who uses `j` identities in turn, each with a chance of a
wrongful finding of at most `ε_W`, has a chance of a wrongful finding over them of at most `j·ε_W` (the union bound). -/
theorem identities_union {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (j : ℕ) (A : ℕ → Set Ω)
    (ε : ENNReal) (hA : ∀ i < j, μ (A i) ≤ ε) :
    μ (⋃ i ∈ Finset.range j, A i) ≤ j * ε := by
  sorry

/-- **The stakes margin (Risk aversion).** Value a plan at `(1 − P)·(V + B)`, with `V > 0` and work worth between `0` and
`B_max`. A plan whose chance exceeds another's by more than `B_max/V` is worth strictly less, whatever the two plans'
work: no plan whose chance exceeds the least by more than `B_max/V` is chosen. -/
theorem stakes_margin (V Bmax B B' P P' : ℝ) (hV : 0 < V) (hB : 0 ≤ B) (hBm : B ≤ Bmax) (hB'0 : 0 ≤ B')
    (hB' : B' ≤ Bmax) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hgap : P + Bmax / V < P') :
    (1 - P') * (V + B') < (1 - P) * (V + B) := by
  sorry

/-- **Who runs refused work: the outside's potency (Proposition 10.7).** With an outside potency `γ_out > 0`, the first
comparison `γ_out·λ ≥ γ·ῑ` holds exactly when `λ ≥ (γ/γ_out)·ῑ`: the switch for `λ_A` scales by `γ/γ_out`. -/
theorem switch_scales (γ γo ib lam : ℝ) (hγo : 0 < γo) : γ * ib ≤ γo * lam ↔ γ / γo * ib ≤ lam := by
  sorry

/-- **Removal is a refusal that lasts.** A party's adversarial term `γ·(ῑ·e + λ̄·(D − e))` falls as its service rises
when `λ̄ > ῑ` (and `γ ≥ 0`): more service never raises it, so removal, which sets the service to zero, never lowers it. -/
theorem adversarial_term_falls (γ ib lam D e e' : ℝ) (hγ : 0 ≤ γ) (hlam : ib < lam) (hee : e ≤ e') :
    γ * (ib * e' + lam * (D - e')) ≤ γ * (ib * e + lam * (D - e)) := by
  sorry

/-- **A composite's chance: the ratio of steps and the last authorizer (Prices that follow).** With
`P(k) = C(S, k)/C(N, k)`, `k ≤ S < N`: `P(k + 1) = P(k)·(S − k)/(N − k)`, and `P(S + 1) = 0`, so authorizers are added
until `P(k) = 0` at `k = S + 1`. -/
theorem composite_ratio (S N k : ℕ) (hk : k ≤ S) (hSN : S < N) :
    (S.choose (k + 1) : ℝ) / N.choose (k + 1) =
        (S.choose k : ℝ) / N.choose k * (((S : ℝ) - k) / ((N : ℝ) - k)) ∧
      (S.choose (S + 1) : ℝ) / N.choose (S + 1) = 0 := by
  sorry

/-- **The marginal values of the two channels (after Proposition 10.9).** In the mixed case of 10.9(b) with a common
share `λ` (`λ_A = λ_H = λ`) and the partition fixed (parties `Z` with `a_p ≤ 0` served, `Mid` with `0 < a_p < Δ_λ`
served, the `b` parties of `Ref` refused, `U° = Σ_Z u° + Σ_Mid u° + Σ_Ref u°`), and `S > 0`, the closed form
`H* = m·γ·λ + λ·U° + Σ_Z a_p − (γ·(λ − ῑ)·(m − b) − Σ_Mid a_p)` with `a_p = u_p − λ·u°_p` is affine in `(ῑ, λ)` with
`∂H*/∂ῑ = γ·(m − b)` and `∂H*/∂λ = γ·b + Σ_Ref u°_p`. -/
theorem channel_margins (Z Mid Ref : Finset ι) (m b g ib ib' lam lam' Uo : ℝ) (u uo : ι → ℝ)
    (hUo : Uo = ∑ p ∈ Z, uo p + ∑ p ∈ Mid, uo p + ∑ p ∈ Ref, uo p) :
    (m * g * lam' + lam' * Uo + ∑ p ∈ Z, (u p - lam' * uo p) -
        (g * (lam' - ib') * (m - b) - ∑ p ∈ Mid, (u p - lam' * uo p))) -
      (m * g * lam + lam * Uo + ∑ p ∈ Z, (u p - lam * uo p) -
        (g * (lam - ib) * (m - b) - ∑ p ∈ Mid, (u p - lam * uo p))) =
      g * (m - b) * (ib' - ib) + (g * b + ∑ p ∈ Ref, uo p) * (lam' - lam) := by
  sorry

/-- **Where the least point lies (the confidence level).** With `G > 0` and `n > 0`: if `lo > 0` has
`lo < (G/n)·(lo/6)^{1/n}` and `hi > 0` has `(G/n)·(hi/6)^{1/n} < hi`, every least point of the bound over `δ ≥ 0` lies in
`[lo, hi]`. -/
theorem zeroPass_brackets (K G : ℝ) (n : ℕ) (hG : 0 < G) (hn : 0 < n) (lo hi : ℝ) (hlo0 : 0 < lo) (hhi0 : 0 < hi)
    (hlo : lo < G / n * (lo / 6) ^ ((1 : ℝ) / n)) (hhi : G / n * (hi / 6) ^ ((1 : ℝ) / n) < hi) :
    ∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ → zeroPassBound K G n δs ≤ zeroPassBound K G n δ) → lo ≤ δs ∧ δs ≤ hi := by
  sorry

/-- **The worked least points (the confidence level, `examples/level.py`).** Section 10's inputs (`γ = 1/1000`, `m = 6`,
unit demand, `ρ_A = 77/500`, `k = 2`, `866` plants planned, no pass): the potency-weighted adversarial exposure the
bound covers is `G = T·γ·m·(1 − ρ_A²)`. The design's bound `K + G·(1 − (δ/6)^{1/866}) + δ` has a least point, and every
least point lies in `[6.65 × 10⁻⁴, 6.74 × 10⁻⁴]` for a report of `100` rounds and in `[6.65 × 10⁻³, 6.74 × 10⁻³]` for
`1,000`: the paper's `6.7 × 10⁻⁴` and `6.7 × 10⁻³` (the script's `6.693 × 10⁻⁴` and `6.711 × 10⁻³`; `G/n` itself is
`6.764 × 10⁻⁴`, which would print as `6.8 × 10⁻⁴`). -/
theorem worked_least_points (K : ℝ) :
    (∃ δs : ℝ, 0 ≤ δs ∧ ∀ δ : ℝ, 0 ≤ δ →
      zeroPassBound K (100 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δs ≤
        zeroPassBound K (100 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δ) ∧
    (∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ →
      zeroPassBound K (100 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δs ≤
        zeroPassBound K (100 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δ) →
      665 / 10 ^ 6 ≤ δs ∧ δs ≤ 674 / 10 ^ 6) ∧
    (∃ δs : ℝ, 0 ≤ δs ∧ ∀ δ : ℝ, 0 ≤ δ →
      zeroPassBound K (1000 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δs ≤
        zeroPassBound K (1000 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δ) ∧
    (∀ δs : ℝ, 0 ≤ δs → (∀ δ : ℝ, 0 ≤ δ →
      zeroPassBound K (1000 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δs ≤
        zeroPassBound K (1000 * (1 / 1000) * 6 * (1 - (77 / 500) ^ 2)) 866 δ) →
      665 / 10 ^ 5 ≤ δs ∧ δs ≤ 674 / 10 ^ 5) := by
  sorry

/-- **Records from the absence of severe harm (step 1 of the round, `examples/record_exposure.py`).** At
`δ_p = δ/(2p(p+1))` with `δ = 1/1000` and `u = 10⁻⁷`, the exposure `ln(1/δ_p)/u` is `ln 4000·10⁷ ∈
[8.29395 × 10⁷, 8.29405 × 10⁷)` for the first party (`8.2940 × 10⁷`, about `8.3 × 10⁷`) and `ln 20,200,000·10⁷ ∈
[1.68205 × 10⁸, 1.68215 × 10⁸)` for the hundredth (`1.6821 × 10⁸`, about `1.7 × 10⁸`). -/
theorem worked_record_exposure :
    (1 / 1000 : ℝ) / (2 * 1 * (1 + 1)) = 1 / 4000 ∧ (1 / 1000 : ℝ) / (2 * 100 * (100 + 1)) = 1 / 20200000 ∧
      (82939500 : ℝ) ≤ Real.log 4000 / (1 / 10 ^ 7) ∧ Real.log 4000 / (1 / 10 ^ 7) < 82940500 ∧
      (168205000 : ℝ) ≤ Real.log 20200000 / (1 / 10 ^ 7) ∧ Real.log 20200000 / (1 / 10 ^ 7) < 168215000 := by
  sorry

/-- **The proportional rule's figure (Proposition 10.3(c), the caption).** In the worked round, a party demanding `1`
with a record of `10⁻⁷`, when the others state `1000`, is served within `5 × 10⁻⁶` of `0.00029` (`0.000290535`). -/
theorem worked_caption_proportional (c a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (ha : a = 9 / 100000) :
    |a / (c * 6 * 1000 + (89 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * 1000 + 1 / 10 ^ 7) - 29 / 100000| ≤
      1 / 200000 := by
  sorry

/-- **The worked tie and the box, the one-party examples (Proposition 10.7).** One party, unit demand, `m = 1`,
`γ = 1/10`, `ῑ = 1/2`, `λ = 1`, `u = 1/5`, `u° = 0`: serving all has `H_λ = 1/4`, refusing all `1/10`
(`examples/refused_own_hazard.py`): a party whose work is more hazardous inside is not covered by 10.7(b). -/
theorem worked_refused_own_hazard :
    riskHazard 1 (1 / 10) (1 / 2) (fun _ : Fin 1 => 1) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 1) (fun _ => 1) =
        1 / 4 ∧
      riskHazard 1 (1 / 10) (1 / 2) (fun _ : Fin 1 => 1) (fun _ => 1 / 5) (fun _ => 0) (fun _ => 1) (fun _ => 0) =
        1 / 10 := by
  sorry

/-- **The switch of Proposition 10.7(d) in the worked round.** With `u° = u`, `U = 1.09 × 10⁻⁴`, `m·γ = 6/1000`, the switch
`λ* = (m·γ·ῑ + U)/(m·γ + U°)` is `0.0507` at two authorizers (`ῑ = 0.0335`; about `1.5·ῑ`) and `0.0312` at three
(`ῑ = 0.0136`); `m·γ·ῑ = 2.0 × 10⁻⁴`; at a common `λ = 0.04` refusing all has `2.44 × 10⁻⁴` and serving all
`3.10 × 10⁻⁴`. -/
theorem worked_switch (i2 i3 U : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hi3 : i3 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3) (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) :
    U = 109 / 10 ^ 6 ∧
      |(6 / 1000 * i2 + U) / (6 / 1000 + U) - 507 / 10000| ≤ 1 / 20000 ∧
      |(6 / 1000 * i3 + U) / (6 / 1000 + U) - 312 / 10000| ≤ 1 / 20000 ∧
      |(6 / 1000 * i2 + U) / (6 / 1000 + U) / i2 - 3 / 2| ≤ 1 / 20 ∧
      |6 / 1000 * i2 - 2 / 10 ^ 4| ≤ 1 / 10 ^ 5 ∧
      |4 / 100 * (6 / 1000 + U) - 244 / 10 ^ 6| ≤ 1 / 200000 ∧
      |6 / 1000 * i2 + U - 310 / 10 ^ 6| ≤ 1 / 200000 ∧
      4 / 100 * (6 / 1000 + U) < 6 / 1000 * i2 + U := by
  sorry

/-- **The worked removal (Proposition 10.5, `examples/removal.py`, `k = 2`, `T = 100`, `M = m_P = 5`).** The panel of
`12` judges finding against at `10` or more has power `g = (1 − 10⁻⁴)·P[Bin(12, 423/500) ≥ 10]`, and with every refusal
referred `κ = (1 − ῑ)·g`. Then: the break-even horizon `M/(m_P·κ)` is `1.43` rounds; removal's level
`L/(T·D_R + M·c/κ)` is `0.621` with the unlinked unit open, `0.808` with it closed, and `0.155` with the room of ten
newcomers; with `U = 0`, no room and the unlinked unit closed, the whole allowance buys `θ_R = L·κ/(c·(M − L)) = 37.6`,
full service costs the one-time charge `M·c/(c + κ) = 2.4 × 10⁻⁴`, and the ledger alone gives `L/(c·m) = 44.8` rounds
(`44` whole rounds); laundering returns the common level to `(1 − once/L)·L/(T·(c·m + U)) = 0.283`; holding the
per-round class below the common level costs `(c·6 + 6·10⁻⁷)/((U − 10⁻⁷)/99) = 183` units of removal-backed work per
unit of its level. -/
theorem worked_removal_levels (i2 c U g κ : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hc : c = 1 / 1000 * i2) (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))
    (hg : g = (1 - 1 / 10 ^ 4) * ((Nat.choose 12 10 : ℝ) * (423 / 500) ^ 10 * (77 / 500) ^ 2 +
      (Nat.choose 12 11 : ℝ) * (423 / 500) ^ 11 * (77 / 500) + (423 / 500) ^ 12))
    (hκ : κ = (1 - i2) * g) :
    |5 / (5 * κ) - 143 / 100| ≤ 1 / 200 ∧
      |9 / 1000 / (100 * (c * 1 + U) + 5 * c / κ) - 621 / 1000| ≤ 1 / 2000 ∧
      |9 / 1000 / (100 * U + 5 * c / κ) - 808 / 1000| ≤ 1 / 2000 ∧
      |9 / 1000 / (100 * (c * 1 + U + 10 * (c + 1 / 10 ^ 5)) + 5 * c / κ) - 155 / 1000| ≤ 1 / 2000 ∧
      |9 / 1000 * κ / (c * (5 - 9 / 1000)) - 376 / 10| ≤ 1 / 20 ∧
      |5 * c / (c + κ) - 24 / 10 ^ 5| ≤ 1 / 200000 ∧
      |9 / 1000 / (c * 6) - 448 / 10| ≤ 1 / 20 ∧
      (44 : ℝ) ≤ 9 / 1000 / (c * 6) ∧ 9 / 1000 / (c * 6) < 45 ∧
      |(1 - 5 * c / (c + κ) / (9 / 1000)) * (9 / 1000) / (100 * (c * 6 + U)) - 283 / 1000| ≤ 1 / 2000 ∧
      |(c * 6 + 6 / 10 ^ 7) / ((U - 1 / 10 ^ 7) / 99) - 183| ≤ 1 / 2 := by
  sorry

/-- **The exit rule's windows (`examples/removal.py`, `k = 2`, `J̄ = 50`).** An honest request is refused with chance
`ψ = 1 − (99/100)²` with honest authorizers and `1 − ((94/100)·(99/100))²` with adversarial authorizers refusing at will;
the expected removal-backed window `J̄/(ψ·π_H)` is `2,513` and `373` rounds when every refusal is referred (`π_H = 1`),
and `251,256` and `37,318` rounds when referral reads evidence (`π_H = 1/100`), each within one half. With `n = 100`
parties exits run at `n/W`: `0.04` with the shorter window and `4 × 10⁻⁴` with the longer. A person framed for `10,000`
rounds at a window of `373` rounds passes through `27` identities (`26 < 10,000/W ≤ 27`). -/
theorem worked_windows :
    |50 / (1 - (99 / 100 : ℝ) ^ 2) - 2513| ≤ 1 / 2 ∧
      |50 / (1 - (94 / 100 * (99 / 100) : ℝ) ^ 2) - 373| ≤ 1 / 2 ∧
      |50 / ((1 - (99 / 100 : ℝ) ^ 2) * (1 / 100)) - 251256| ≤ 1 / 2 ∧
      |50 / ((1 - (94 / 100 * (99 / 100) : ℝ) ^ 2) * (1 / 100)) - 37318| ≤ 1 / 2 ∧
      |100 / (50 / (1 - (99 / 100 : ℝ) ^ 2)) - 4 / 100| ≤ 1 / 200 ∧
      |100 / (50 / ((1 - (99 / 100 : ℝ) ^ 2) * (1 / 100))) - 4 / 10 ^ 4| ≤ 1 / 20000 ∧
      (26 : ℝ) < 10000 / (50 / (1 - (94 / 100 * (99 / 100) : ℝ) ^ 2)) ∧
      10000 / (50 / (1 - (94 / 100 * (99 / 100) : ℝ) ^ 2)) ≤ 27 := by
  sorry

/-- **A floor that falls (the bottleneck alone buys time).** For a floor `q > 0` falling by a constant factor `ρ ∈ [0, 1)`,
the total `Σ_t q·ρ^t` is within `L > 0` exactly when the fall `1 − ρ` is at least `q/L`. In the example (`q = 6 × 10⁻⁵`,
`L = 9/1000`) that is a fall of at least `1/150 ≈ 0.67%` a round, which halves the floor every `104` rounds
(`(149/150)^104 ≤ 1/2 < (149/150)^103`); within `1/10` (`L = 1/10 − 1/1000`) a fall of `0.061%`; a floor held at `q` for
`100` rounds and then removed spends `0.006` of the `0.009`. -/
theorem worked_floor_falls (q L ρ : ℝ) (hq : 0 < q) (hL : 0 < L) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' t : ℕ, q * ρ ^ t ≤ L ↔ q / L ≤ 1 - ρ) ∧
      (6 / 10 ^ 5 : ℝ) / (9 / 1000) = 1 / 150 ∧ |(1 / 150 : ℝ) - 67 / 10000| ≤ 1 / 20000 ∧
      (149 / 150 : ℝ) ^ 104 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (149 / 150) ^ 103 ∧
      |(6 / 10 ^ 5 : ℝ) / (1 / 10 - 1 / 1000) - 61 / 10 ^ 5| ≤ 1 / 200000 ∧
      100 * (6 / 10 ^ 5 : ℝ) = 6 / 1000 := by
  sorry

/-- **More crossing times and the certificate's time (Proposition 10.8, `examples/horizon_labels.py`).** If the six
parties' harms coincide (`q = 10⁻⁵`) the chance of a harm first reaches `1/10` at `10,536` rounds; if the units harm
independently in a blind round (`q = (1/100)·(1 − (999/1000)^6)`) it first reaches `1/2` at `11,582`. At the charge of
two authorizers, `m·γ·ῑ + U`, the certified total `L = 9/1000` is spent in `29` whole rounds (`29.04`). -/
theorem worked_crossings_more (i2 U : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) :
    ((1 - 1 / 100000 : ℝ) ^ 10536 ≤ 9 / 10 ∧ (9 / 10 : ℝ) < (1 - 1 / 100000) ^ 10535) ∧
      ((1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6) : ℝ) ^ 11582 ≤ 1 / 2 ∧
        (1 / 2 : ℝ) < (1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6)) ^ 11581) ∧
      (29 : ℝ) ≤ 9 / 1000 / (6 / 1000 * i2 + U) ∧ 9 / 1000 / (6 / 1000 * i2 + U) < 30 := by
  sorry

/-- **What a level fixed away from the least point costs, in the worked report (the confidence level).** With the
script's least point `δ* = 6.693 × 10⁻⁴` and 100-round bound `2.1023 × 10⁻²` (`examples/level.py`), the cost
`δ*·(x − 1 − ln x)` of a level fixed at `x` times the least point is under `1%` of the bound at `x = 1/2` and `x = 2`,
`4.5%` at `x = 1/10` and `21%` at `x = 10`. -/
theorem worked_commit_costs :
    6693 / 10 ^ 7 * (1 / 2 - 1 - Real.log (1 / 2)) / (21023 / 10 ^ 6) < 1 / 100 ∧
      6693 / 10 ^ 7 * (2 - 1 - Real.log 2) / (21023 / 10 ^ 6) < 1 / 100 ∧
      |6693 / 10 ^ 7 * (1 / 10 - 1 - Real.log (1 / 10)) / (21023 / 10 ^ 6) - 45 / 1000| ≤ 1 / 2000 ∧
      |6693 / 10 ^ 7 * (10 - 1 - Real.log 10) / (21023 / 10 ^ 6) - 21 / 100| ≤ 1 / 200 := by
  sorry

/-- **A composite's steps (Prices that follow, `examples/spillover.py`, part I).** With `6` of `20` roles held,
`P(k) = C(6, k)/C(20, k)` falls from `k = 1` in steps `0.221`, `0.061`, `0.0144` and `0.0027` (the third is
`0.014448`, which the script prints as `0.01445`; it rounds to `0.0144`, not `0.0145`). -/
theorem worked_composite_steps :
    |((Nat.choose 6 1 : ℝ) / Nat.choose 20 1 - Nat.choose 6 2 / Nat.choose 20 2) - 221 / 1000| ≤ 1 / 2000 ∧
      |((Nat.choose 6 2 : ℝ) / Nat.choose 20 2 - Nat.choose 6 3 / Nat.choose 20 3) - 61 / 1000| ≤ 1 / 2000 ∧
      |((Nat.choose 6 3 : ℝ) / Nat.choose 20 3 - Nat.choose 6 4 / Nat.choose 20 4) - 144 / 10000| ≤ 1 / 20000 ∧
      |((Nat.choose 6 3 : ℝ) / Nat.choose 20 3 - Nat.choose 6 4 / Nat.choose 20 4) - 1445 / 100000| ≤ 1 / 200000 ∧
      |((Nat.choose 6 4 : ℝ) / Nat.choose 20 4 - Nat.choose 6 5 / Nat.choose 20 5) - 27 / 10000| ≤ 1 / 20000 := by
  sorry

/-- **Measuring who runs refused work: the widths (Who runs refused work).** With a fifth of refusals unresolved, tracing
that leaves `1/100` of the traced unresolved leaves a width `v·v₂ = 0.002`, below the target `0.0031`, and tracing that
leaves `1/20` leaves `0.01`, above it. -/
theorem worked_trace_widths :
    (1 / 5 : ℝ) * (1 / 100) = 2 / 1000 ∧ (2 / 1000 : ℝ) < 31 / 10000 ∧ (1 / 5 : ℝ) * (1 / 20) = 1 / 100 ∧
      (31 / 10000 : ℝ) < 1 / 100 := by
  sorry

end

end Veil.RoundII
