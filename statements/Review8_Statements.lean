/-
veil: W23, the propositions of the eighth review (Sections 10 and 12, Appendix D, and the program of experiments, Section S14). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Review8.lean` repeats every definition and statement word for word,
helper lemmas included. This file was made from the proof file by replacing each proof with `sorry`.
Propositions 10.7(e), 10.17(2) and (5), 10.13(a), 12.2(5), the guarantee with removal with the lives counted over the
horizon, the level criterion signed and clipped, and Appendix D.4's confirmation keyed on the case, and
The program of experiments, Section S14's attempts that share one level.
-/
import Veil.Guarantee3
import Veil.Guarantee2
import Veil.Panels4
import Veil.Capstone
import Veil.BottleneckII
import Veil.Levers

open scoped BigOperators
open Filter Topology

namespace Veil.Review8

open Veil

noncomputable section

/-! ## A. Proposition 10.17(2): the exact condition for recovery -/

section Recovery

open Veil.Guarantee3

/-- **The chance at rate `p` that the draws begin with `N` clean ones or with a given record** of `m` draws holding
`k` events: `f_N(p) = (1 − p)^N + p^k (1 − p)^(m − k)`. -/
def fTwo (N m k : ℕ) (p : ℝ) : ℝ := (1 - p) ^ N + p ^ k * (1 - p) ^ (m - k)

/-- (helper) `f_N` is continuous. -/
theorem fTwo_continuous (N m k : ℕ) : Continuous (fTwo N m k) := by
  sorry

/-- (helper) `f_N` is nonnegative on `[0, 1]`. -/
theorem fTwo_nonneg (N m k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ fTwo N m k p := by
  sorry

/-- (helper, as W22's `Veil.Review7.binom_antitoneOn`) `y^k (1 − y)^(m − k)` does not rise on `[k/m, 1]`. -/
theorem binom_antitoneOn (k m : ℕ) (hkm : k ≤ m) :
    AntitoneOn (fun y : ℝ => y ^ k * (1 - y) ^ (m - k)) (Set.Icc ((k : ℝ) / m) 1) := by
  sorry

/-- (helper, as W22's `Veil.Review7.twoCyl_valid`) **Two cylinders.** A sequence of bounds that is at least `v`
everywhere and below `1` only on the clean cylinder of `N` draws (from draw `N` on) or on the cylinder of a record `g`'s
first `m` draws (from draw `m` on) is valid for every `n` at once at level `δ ≥ 0` when
`(1 − y)^N + y^k (1 − y)^(m − k) ≤ δ` for every rate `y ∈ (v, 1)`, `k` the events among `g`'s first `m` draws. -/
theorem twoCyl_valid (U : ℕ → (ℕ → Bool) → ℝ) (v δ : ℝ) (N m : ℕ) (g : ℕ → Bool) (hδ : 0 ≤ δ)
    (hlow : ∀ n r, v ≤ U n r)
    (htrig : ∀ n r, U n r < 1 → (N ≤ n ∧ ∀ i < N, r i = false) ∨ (m ≤ n ∧ ∀ i < m, r i = g i))
    (hf : ∀ y, v < y → y < 1 → (1 - y) ^ N + y ^ evCount g m * (1 - y) ^ (m - evCount g m) ≤ δ) :
    AnytimeValid δ U := by
  sorry

/-- (helper) The events of a record of `m` draws are at most `m`. -/
theorem evCount_le (r : ℕ → Bool) (m : ℕ) : evCount r m ≤ m := by
  sorry

/-- (helper) The sequence that reports `v` once the record begins with `N` clean draws or with the first `m` draws of
`g`, and `1` until then, reads the record through its first `n` draws. -/
theorem twoCyl_adapted (v : ℝ) (N m : ℕ) (g : ℕ → Bool) :
    Adapted (fun n r => if (N ≤ n ∧ ∀ i < N, r i = false) ∨ (m ≤ n ∧ ∀ i < m, r i = g i) then v else 1) := by
  sorry

/-- **Proposition 10.17(2), the exact condition for recovery.** Let `0 < x < 1` and let a record `r` of `m` draws have
its first event at an index `i < N` (so `k = evCount r m ≥ 1`). Some adapted sequence valid for every `n` at once at
level `δ` lies below `x` after `N` clean draws and after the record exactly when some `v < x` has
`f_N(p) = (1 − p)^N + p^k (1 − p)^(m − k) ≤ δ` at every rate `p ∈ (v, 1]`. -/
theorem recovery_iff_sup (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N m : ℕ) (r : ℕ → Bool)
    (hfirst : ∃ i < N, i < m ∧ r i = true) :
    (∃ U, Adapted U ∧ AnytimeValid δ U ∧ U N (fun _ => false) < x ∧ U m r < x) ↔
      ∃ v < x, ∀ p, v < p → p ≤ 1 → fTwo N m (evCount r m) p ≤ δ := by
  sorry

/-- (helper) The slope of `f_N` at `x`: `−N(1 − x)^(N−1) + k x^(k−1)(1 − x)^(m−k) − (m − k) x^k (1 − x)^(m−k−1)`. -/
theorem fTwo_hasDerivAt (N m k : ℕ) (x : ℝ) :
    HasDerivAt (fTwo N m k)
      ((N : ℝ) * (1 - x) ^ (N - 1) * (-1) +
        ((k : ℝ) * x ^ (k - 1) * (1 - x) ^ (m - k) + x ^ k * (((m - k : ℕ) : ℝ) * (1 - x) ^ (m - k - 1) * (-1))))
      x := by
  sorry

/-- (helper) At `k/m ≤ x < 1` with `N ≥ 1` and `k ≥ 1`, the slope of `f_N` at `x` is negative. -/
theorem fTwo_slope_neg (N m k : ℕ) (x : ℝ) (hN : 1 ≤ N) (hk : 1 ≤ k) (hkm : k ≤ m) (hm : 0 < m)
    (hmode : (k : ℝ) / m ≤ x) (hx1 : x < 1) :
    (N : ℝ) * (1 - x) ^ (N - 1) * (-1) +
      ((k : ℝ) * x ^ (k - 1) * (1 - x) ^ (m - k) + x ^ k * (((m - k : ℕ) : ℝ) * (1 - x) ^ (m - k - 1) * (-1))) < 0 := by
  sorry

/-- **Proposition 10.17(2), the strict form at `x ≥ k/m`.** Under the premises of `recovery_iff_sup`, with the events
`k` of the record at most `m·x`, some adapted sequence valid for every `n` at once at level `δ` lies below `x` after `N`
clean draws and after the record exactly when `f_N(x) < δ`, that is, `(1 − x)^N < δ − x^k (1 − x)^(m − k)`. The case of
equality is excluded, and `k = m·x` is included. -/
theorem recovery_iff_strict (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N m : ℕ) (r : ℕ → Bool)
    (hfirst : ∃ i < N, i < m ∧ r i = true) (hmode : (evCount r m : ℝ) / m ≤ x) :
    (∃ U, Adapted U ∧ AnytimeValid δ U ∧ U N (fun _ => false) < x ∧ U m r < x) ↔
      fTwo N m (evCount r m) x < δ := by
  sorry

/-- **Recovery at a given clean count, spend against slack.** Under the premises of `recovery_iff_strict`, recovery
at the clean count `N` is possible exactly when the spend `x^k (1 − x)^(m − k)` is strictly less than the slack
`δ − (1 − x)^N` that `N` leaves; a spend at least the slack costs a clean draw. -/
theorem recovery_spend_lt_slack (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N m : ℕ) (r : ℕ → Bool)
    (hfirst : ∃ i < N, i < m ∧ r i = true) (hmode : (evCount r m : ℝ) / m ≤ x) :
    (∃ U, Adapted U ∧ AnytimeValid δ U ∧ U N (fun _ => false) < x ∧ U m r < x) ↔
      x ^ evCount r m * (1 - x) ^ (m - evCount r m) < δ - (1 - x) ^ N := by
  sorry

/-- **A clean count below part 1's is never enough.** If an adapted sequence valid for every `n` at once lies below
`x ∈ (0, 1)` after `N ≥ 1` clean draws, then `(1 − x)^N < δ`: so a clean count that recovers is at least part 1's
count `N_x`, the least `N` with `(1 − x)^N < δ`. -/
theorem clean_count_strict (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hV : AnytimeValid δ U) (N : ℕ) (hN : 1 ≤ N) (hclean : U N (fun _ => false) < x) :
    (1 - x) ^ N < δ := by
  sorry

/-- **A spend equal to the slack costs a clean draw** (the paper's example): at `x = 1/2` and `δ = 3/8`, after an event
and two clean draws (`N = 2`, `m = 3`, `k = 1`), `f_2(1/2) = 3/8` exactly, and `f_2(p) > 3/8` at every rate
`p ∈ [0, 1/2)`. -/
theorem recovery_equality_fails :
    fTwo 2 3 1 (1 / 2) = 3 / 8 ∧ ∀ p : ℝ, 0 ≤ p → p < 1 / 2 → 3 / 8 < fTwo 2 3 1 p := by
  sorry

/-- **Three clean draws recover** in the same example: `f_3(p) = (1 − p)^2 ≤ (11/20)^2 = 121/400 < 3/8` at every rate
`p ∈ (9/20, 1]`. -/
theorem recovery_three_draws : ∀ p : ℝ, 9 / 20 < p → p ≤ 1 → fTwo 3 3 1 p ≤ 121 / 400 := by
  sorry

/-- **A third clean draw recovers** (the paper's example): at `δ = 3/8`, some adapted sequence valid for every `n` at
once lies below `1/2` after `3` clean draws and after the record of an event followed by two clean draws. -/
theorem recovery_third_draw :
    ∃ U, Adapted U ∧ AnytimeValid (3 / 8) U ∧ U 3 (fun _ => false) < 1 / 2 ∧ U 3 (fun i => decide (i = 0)) < 1 / 2 := by
  sorry

/-- **After a record of events only, no recovery**: `f_N(1) ≥ 1 > δ` for `δ < 1`, so no `v < 1` has `f_N ≤ δ` on
`(v, 1]`. -/
theorem recovery_all_events_never (N m : ℕ) (δ : ℝ) (hδ : δ < 1) :
    ∀ v < 1, ∃ p, v < p ∧ p ≤ 1 ∧ δ < fTwo N m m p := by
  sorry

/-- (helper) The worked strict inequality from integers: with `y = 999/1000`, `y^N < 1/1000 − (1/1000) y^m'` when
`999^N·1000^(m'+1) + 999^m'·1000^N < 1000^(N+m')`. -/
theorem rec_lt_of_nat (N m' : ℕ) (h : 999 ^ N * 1000 ^ (m' + 1) + 999 ^ m' * 1000 ^ N < 1000 ^ (N + m')) :
    (1 - (1 : ℝ) / 1000) ^ N < 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ m' := by
  sorry

set_option maxRecDepth 200000 in
/-- **The worked slack, strict** (`examples/recovery_slack.py`, part B): at `x = δ = 1/1000`, `N₁ = 6,905` clean draws
and an event at the first draw, `f_N(1/1000) < 1/1000` with the record of `7,263` draws, and `f_N(1/1000) ≥ 1/1000` with
`7,262`: recovery fits within the slack exactly from draw `7,263`, with strict inequality there. -/
theorem worked_recovery_slack_strict :
    fTwo 6905 7263 1 (1 / 1000) < 1 / 1000 ∧ 1 / 1000 ≤ fTwo 6905 7262 1 (1 / 1000) := by
  sorry

end Recovery

/-! ## B. Proposition 10.7(e): the least hazard moves with the escape bound, the least plans need not -/

section Escape

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 10.7(e), the least hazard rises with the escape bound.** With `γ ≥ 0`, `0 ≤ ι₁ ≤ ι₂`, `λ ≥ 0`,
`u° ≥ 0` and demands `D ≥ 0`, the least worst-case total hazard `H*` over the plans `0 ≤ e ≤ D` at `ι₁` is at most
that at `ι₂`. -/
theorem leastHazard_mono_iota (m : ℕ) (g ib₁ ib₂ : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib₁)
    (h : ib₁ ≤ ib₂) (hlam : ∀ p, 0 ≤ lam p) (huo : ∀ p, 0 ≤ uo p) (hD : ∀ p, 0 ≤ D p) :
    Guarantee2.leastHazard m g ib₁ lam u uo D ≤ Guarantee2.leastHazard m g ib₂ lam u uo D := by
  sorry

/-- **Proposition 10.7(e), within a fixed bound the plans allowed only grow as the escape bound falls.** Under the
premises of `leastHazard_mono_iota`, every plan `0 ≤ e ≤ D` with `H_λ(e) ≤ τ` at `ι₂` has `H_λ(e) ≤ τ` at `ι₁ ≤ ι₂`. -/
theorem tolerance_set_grows (m : ℕ) (g ib₁ ib₂ τ : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib₁)
    (h : ib₁ ≤ ib₂) (hlam : ∀ p, 0 ≤ lam p) (huo : ∀ p, 0 ≤ uo p) :
    {e | e ∈ Set.Icc 0 D ∧ riskHazard m g ib₂ lam u uo D e ≤ τ} ⊆
      {e | e ∈ Set.Icc 0 D ∧ riskHazard m g ib₁ lam u uo D e ≤ τ} := by
  sorry

/-- **Proposition 10.7(e), at a fixed allotment the common cap rises as the escape bound falls.** With an allotment
`a ≥ 0`, `m ≥ 0` parties held, `U` the sum of the own-hazard rates and `c₁ = γῑ₁ ≤ c₂ = γῑ₂` with `c₁ m + U > 0`, the
common cap `a/(c₂ m + U)` is at most `a/(c₁ m + U)`. -/
theorem common_cap_anti (a c₁ c₂ m U : ℝ) (ha : 0 ≤ a) (hm : 0 ≤ m) (hc : c₁ ≤ c₂) (hpos : 0 < c₁ * m + U) :
    a / (c₂ * m + U) ≤ a / (c₁ * m + U) := by
  sorry

/-- The worked round of Proposition 10.7(e): `D = (1, 2)`, `m = 1`, `γ = 1/10`, `λ = (1/4, 1/20)`, `u = 0`,
`u° = (1/20, 1/20)`, at the escape bound `ι`. -/
def hEx (ib : ℝ) (e : Fin 2 → ℝ) : ℝ :=
  riskHazard 1 (1 / 10) ib ![1 / 4, 1 / 20] (fun _ => 0) ![1 / 20, 1 / 20] ![1, 2] e

/-- (helper) The worked round in closed form: the larger adversarial entry plus the outside terms. -/
theorem hEx_eq (ib : ℝ) (e : Fin 2 → ℝ) :
    hEx ib e = max (1 / 10 * (ib * e 0 + 1 / 4 * (1 - e 0))) (1 / 10 * (ib * e 1 + 1 / 20 * (2 - e 1))) +
      (1 / 4 * (1 / 20) * (1 - e 0) + 1 / 20 * (1 / 20) * (2 - e 1)) := by
  sorry

/-- (helper) A plan of two parties other than `(a, b)` differs from it at one of them. -/
theorem fin2_ne {e : Fin 2 → ℝ} {a b : ℝ} (h : e ≠ ![a, b]) : e 0 ≠ a ∨ e 1 ≠ b := by
  sorry

/-- **Proposition 10.7(e), the worked round (`examples/escape_floor.py`, part A).** The only least plan is `(1, 3/4)` at
`ῑ = 1/4`, with `H* = 9/320`, and `(1, 2/3)` at `ῑ = 1/5`, with `H* = 7/300`: the lower escape bound lowers the least
hazard and the second party's service, by `1/12`. -/
theorem escape_lowers_floor :
    (∀ e ∈ Set.Icc (0 : Fin 2 → ℝ) ![1, 2], e ≠ ![1, 3 / 4] → hEx (1 / 4) ![1, 3 / 4] < hEx (1 / 4) e) ∧
      hEx (1 / 4) ![1, 3 / 4] = 9 / 320 ∧
    (∀ e ∈ Set.Icc (0 : Fin 2 → ℝ) ![1, 2], e ≠ ![1, 2 / 3] → hEx (1 / 5) ![1, 2 / 3] < hEx (1 / 5) e) ∧
      hEx (1 / 5) ![1, 2 / 3] = 7 / 300 := by
  sorry

/-- The one-party round of Proposition 10.7(e): `D = 1`, `m = 1`, `γ = 1`, `λ = 1/5`, no own hazard, at the escape
bound `ι` and service `e`. -/
def hOne (ib e : ℝ) : ℝ :=
  riskHazard 1 1 ib (fun _ : Fin 1 => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => e)

/-- (helper) The one-party round in closed form: `ι e + (1 − e)/5`. -/
theorem hOne_eq (ib e : ℝ) : hOne ib e = ib * e + 1 / 5 * (1 - e) := by
  sorry

/-- **Proposition 10.7(e), the other direction (`examples/escape_floor.py`, part C).** With one party, the only least
plan refuses it at `ῑ = 1/4` and serves it in full at `ῑ = 1/10`: the floor of the least plans has no order in `ῑ`. -/
theorem escape_raises_floor_one_party :
    (∀ e ∈ Set.Icc (0 : ℝ) 1, e ≠ 0 → hOne (1 / 4) 0 < hOne (1 / 4) e) ∧
      (∀ e ∈ Set.Icc (0 : ℝ) 1, e ≠ 1 → hOne (1 / 10) 1 < hOne (1 / 10) e) := by
  sorry

end Escape

/-! ## C. Proposition 10.13(a): the slope of an affine hazard is a subgradient -/

section Subgradient

open Veil.Guarantee3

variable {ι : Type} [Fintype ι]

/-- (helper) A convex function equal to an affine one on the box with every demand positive lies above it
everywhere. -/
theorem affine_below_convex (H : (ι → ℝ) → ℝ) (hH : ConvexOn ℝ Set.univ H) (D g : ι → ℝ) (hD : ∀ p, 0 < D p)
    (c : ℝ) (haff : ∀ e ∈ planBox D, H e = c + ∑ p, g p * e p) (e : ι → ℝ) : c + ∑ p, g p * e p ≤ H e := by
  sorry

/-- **Proposition 10.13(a), the slope of an affine hazard is a subgradient.** Let `H` be convex on `ℝⁿ` and affine on
the box `0 ≤ e ≤ D`, `H(e) = c + g·e` there, with every `D_p > 0`. Then `g` is a subgradient of `H` at every plan `e*`
of the box: `H(e*) + g·(e − e*) ≤ H(e)` for every `e`. -/
theorem affine_slope_subgrad (H : (ι → ℝ) → ℝ) (hH : ConvexOn ℝ Set.univ H) (D g : ι → ℝ) (hD : ∀ p, 0 < D p)
    (c : ℝ) (haff : ∀ e ∈ planBox D, H e = c + ∑ p, g p * e p) :
    ∀ e es, es ∈ planBox D → H es + ∑ p, g p * (e p - es p) ≤ H e := by
  sorry

/-- The round of the counterexample to Proposition 10.13(a)'s old reading: `m = 1`, `γ = 1`, `ῑ = 1/2`,
`λ = (1/4, 1/2)`, `D = (2, 1)` and no own hazard. -/
def hSub (e : Fin 2 → ℝ) : ℝ :=
  riskHazard 1 1 (1 / 2) ![1 / 4, 1 / 2] (fun _ => 0) (fun _ => 0) ![2, 1] e

/-- (helper) The counterexample's hazard in closed form. -/
theorem hSub_eq (e : Fin 2 → ℝ) : hSub e = max (1 / 2 * e 0 + 1 / 4 * (2 - e 0)) (1 / 2 * e 1 + 1 / 2 * (1 - e 1)) := by
  sorry

/-- **Proposition 10.13(a), another qualifying subgradient prices less (`examples/statement_boundaries.py`, part A).**
In the round of `hSub`, `g = 0` is a subgradient at `e* = 0` (`H(0) ≤ H(e)` for every `e`, so `g·(e − e*) ≥ 0` on the box
trivially and its price of any floor is `0`), `H = 1/2 + e₁/4` on the box, and the floor `(1, 0)` costs `1/4`. -/
theorem floor_price_other_subgrad :
    (∀ e, hSub ![0, 0] ≤ hSub e) ∧ (∀ e ∈ planBox ![(2 : ℝ), 1], hSub e = 1 / 2 + e 0 / 4) ∧
      sInf (hSub '' {e | ![(1 : ℝ), 0] ≤ e ∧ e ∈ planBox ![(2 : ℝ), 1]}) - hSub ![0, 0] = 1 / 4 := by
  sorry

end Subgradient

/-! ## D. Proposition 10.17(5): the cap-only installations, the equal share and the clipped rate -/

section Renewal

open Veil.Guarantee3

/-- The draw chances of the three-seat installation: `h`, `a` and `1 − h − a`. -/
def wThree (h a : ℝ) : Fin 3 → ℝ := ![h, a, 1 - h - a]

/-- The verdicts of the three seats: the first two pass every plant, the third none. -/
def passThree : Fin 3 → Bool := ![true, true, false]

/-- **Proposition 10.17(5a) with the cap only.** Let `h ≥ 0`, `0 ≤ a ≤ q̄`, `h + a ≤ 1` and `x < h + a`. With three seats
drawn with chances `h`, `a` and `1 − h − a`, the first two passing every plant and the third none, the adversary holding
the second seat in the first installation (a share `a ≤ q̄`) and no seat in the second, the honest seats contribute `h`
and the adversary's `a` in the first and `h + a` and nothing in the second; every seat gives the same verdict in both,
so every plant record has the same law, and a plan valid for a bound at or below `x` on `π⁰₁` certifies in the first
with chance at most `δ`. -/
theorem honest_not_identified_cap (h a qbar x δ : ℝ) (hh : 0 ≤ h) (ha : 0 ≤ a) (haq : a ≤ qbar)
    (hfit : h + a ≤ 1) (hx : x < h + a) :
    ∃ w : Fin 3 → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧ ∃ I₁ I₂ : Installation 3,
      wAdvWeight w I₁ ≤ qbar ∧ wAdvWeight w I₂ ≤ qbar ∧
      wHonestShare w I₁ = h ∧ wAdvShare w I₁ = a ∧ wHonestShare w I₂ = h + a ∧ wAdvShare w I₂ = 0 ∧
      (∀ s, verdict I₁ s = verdict I₂ s) ∧
      (∀ n (rec : Fin n → Fin 3 × Bool), wRecordLaw w I₁ rec = wRecordLaw w I₂ rec) ∧
      ∀ n (plan : (Fin n → Fin 3 × Bool) → ℝ), ValidPlanW w qbar x δ plan → wCertifyChance w I₁ plan ≤ δ := by
  sorry

/-- **Proposition 10.17(5a), the share `q̄` with no contribution needs `h + a + q̄ ≤ 1`.** Whatever the seats and their
draw chances (nonnegative, summing to `1`), an installation in which the adversary holds a share `q̄` of the draws and
the honest seats contribute `h + a` has `h + a + q̄ ≤ 1`: the adversary's draws and the honest passes are apart. -/
theorem equal_share_needs_fit {M : ℕ} (w : Fin M → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (I : Installation M) (h a qbar : ℝ) (hq : wAdvWeight w I = qbar) (hs : wHonestShare w I = h + a) :
    h + a + qbar ≤ 1 := by
  sorry

/-- **Proposition 10.17(5b), the rate `b = min(1, h + q̄)`.** As `Veil.Guarantee3.renew_ge_binom`, with `h + q̄ ≤ 1`
replaced by the chances being chances (`hon + adv ≤ 1`): the plan renews with chance at least
`P(Bin(n, min(1, h + q̄)) ≤ c)` whatever the adversary's seats do, with equality when every plant is passed with chance
`min(1, h + q̄)`. -/
theorem renew_ge_binom_clip (hon adv : List Bool → ℝ) (h qbar : ℝ) (hh : ∀ s, 0 ≤ hon s ∧ hon s ≤ h)
    (hq : ∀ s, 0 ≤ adv s ∧ adv s ≤ qbar) (hsum : ∀ s, hon s + adv s ≤ 1) (n c : ℕ) :
    binCdf n c (min 1 (h + qbar)) ≤ renewChance (fun s => hon s + adv s) n c [] ∧
    renewChance (fun _ => min 1 (h + qbar)) n c [] = binCdf n c (min 1 (h + qbar)) := by
  sorry

/-- **Proposition 10.17(5b), the case of equality.** With the adversary holding the share `q̄`
of the draws and passing every plant, and honest seats contributing `min(h, 1 − q̄)`, a plant passes with chance
`q̄ + min(h, 1 − q̄) = min(1, h + q̄)`. -/
theorem clip_rate_eq (h qbar : ℝ) : qbar + min h (1 - qbar) = min 1 (h + qbar) := by
  sorry

end Renewal

/-! ## E. Proposition 12.2(5): admission against committed obligations -/

section Admission

open Veil.Panels4 Finset

variable {ι κ σ β ρ : Type*} [Fintype ι] [Fintype κ]

/-- **Proposition 12.2(5), admission while others hold the reserve.** Obligations `ι` already hold the reserve under
rules `rO` they have committed to (a route promised or dispatched); obligations `κ` are admitted. With finitely many
outages, classes and routes, if some rules for the newcomers make the joint choice eligible in every outage, there is a
least reserve `R₀`, attained by some newcomers' rules `rN₀` with the committed rules fixed, such that rules for the
newcomers keep every admitted outage within `R` exactly when `R ≥ R₀`. -/
theorem joint_admit_committed [Fintype σ] [Nonempty σ] [Fintype β] [Fintype ρ] [DecidableEq κ] [DecidableEq β]
    (c : ι ⊕ κ → ℝ) (obs : ι ⊕ κ → σ → β) (eligJ : (ι ⊕ κ → ρ) → σ → Prop) (v : ι ⊕ κ → ρ → σ → ℝ)
    (rO : ι → β → ρ) (helig : ∃ rN : κ → β → ρ, ∀ s, eligJ (fun i => Sum.elim rO rN i (obs i s)) s) :
    ∃ rN₀ : κ → β → ρ, (∀ s, eligJ (fun i => Sum.elim rO rN₀ i (obs i s)) s) ∧ ∀ R,
      (∃ rN : κ → β → ρ, JointKeeps R c obs eligJ v (Sum.elim rO rN)) ↔
        ∑ i, c i + univ.sup' univ_nonempty (fun s => ∑ i, v i (Sum.elim rO rN₀ i (obs i s)) s) ≤ R := by
  sorry

/-- **Proposition 12.2(5), the committed charge is at least the least over all rules.** Rules that keep the committed
obligations' rules and keep every admitted outage within `R` are rules; so the least reserve with the commitments kept
is at least the least over all rules of part 4. -/
theorem joint_admit_ge_free (R : ℝ) (c : ι ⊕ κ → ℝ) (obs : ι ⊕ κ → σ → β) (eligJ : (ι ⊕ κ → ρ) → σ → Prop)
    (v : ι ⊕ κ → ρ → σ → ℝ) (rO : ι → β → ρ) :
    (∃ rN : κ → β → ρ, JointKeeps R c obs eligJ v (Sum.elim rO rN)) →
      ∃ rules : ι ⊕ κ → β → ρ, JointKeeps R c obs eligJ v rules := by
  sorry

/-- The charge of route `j` in outage `s` in the example of Proposition 12.2(5): route `0` charges `(2, 0)` and route
`1` charges `(0, 2)` in the two outages. -/
def exRoute (j s : Fin 2) : ℝ := if j = s then 2 else 0

/-- The joint eligibility of the example: the second obligation (the newcomer) has route `0` only. -/
def exElig (ch : Unit ⊕ Unit → Fin 2) (_s : Fin 2) : Prop := ch (Sum.inr ()) = 0

/-- **Proposition 12.2(5), the example.** One obligation committed to route `0` (charging `(2, 0)`) where route `1`
(charging `(0, 2)`) was open to it, and a newcomer whose only route charges `(2, 0)`, with nothing charged before the
outage is known. Alone, the first needs `2`. The least over all rules is `2` (the first moved to route `1`), but with
the first kept on its route the admission needs `4`. -/
theorem joint_reassign_undercharges :
    ((∃ r : Unit → Unit → Fin 2, JointKeeps 2 (fun _ : Unit => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) (fun _ _ => True)
        (fun _ j s => exRoute j s) r) ∧
      ∀ (r : Unit → Unit → Fin 2) R, JointKeeps R (fun _ : Unit => (0 : ℝ)) (fun _ (_ : Fin 2) => ())
        (fun _ _ => True) (fun _ j s => exRoute j s) r → 2 ≤ R) ∧
    ((∃ rules : Unit ⊕ Unit → Unit → Fin 2, JointKeeps 2 (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) rules) ∧
      ∀ (rules : Unit ⊕ Unit → Unit → Fin 2) R, JointKeeps R (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) rules → 2 ≤ R) ∧
    ((∃ rN : Unit → Unit → Fin 2, JointKeeps 4 (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) (Sum.elim (fun _ _ => 0) rN)) ∧
      ∀ (rN : Unit → Unit → Fin 2) R, JointKeeps R (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) (Sum.elim (fun _ _ => 0) rN) → 4 ≤ R) := by
  sorry

/-- **Proposition 12.2(5), finitely many routes.** With one outage and routes `j = 1, 2, …` charging `1 + 1/j`, the
least reserve `1` is an infimum that no route attains. -/
theorem reserve_inf_not_attained : (⨅ j : ℕ, (1 : ℝ) + 1 / ((j : ℝ) + 1)) = 1 ∧ ∀ j : ℕ, 1 < 1 + 1 / ((j : ℝ) + 1) := by
  sorry

end Admission

/-! ## F. The guarantee with removal, the lives counted over the horizon only -/

section RemovalTotal

open Veil.GuaranteeStopped

variable {α : Type} [Fintype α]

open Classical in
/-- **The catches entered while the certificate held**, counted along a history: the sum of `nc h x` over the rounds
`x :: h` whose history `h` the certificate has held throughout. -/
def catchesAlongCert (G : List α → Bool) (nc : List α → α → ℝ) (h : List α) : ℝ :=
  catchesAlong (fun h x => if certHeld G h then nc h x else 0) h

/-- (helper) **The total over the horizon bounds the expected total.** If the catches along every reachable history
of `T` rounds are at most `K`, then from every reachable history `h` with `|h| + n = T`, the expected catches within
the next `n` rounds plus those already counted are at most `K`. -/
theorem expTotal_le_of_paths (P : Process α) (f : List α → α → ℝ) (K : ℝ) (T : ℕ)
    (hK : ∀ h, Reach P h → h.length = T → catchesAlong f h ≤ K) :
    ∀ n h, Reach P h → h.length + n = T → expTotal P.law f n h + catchesAlong f h ≤ K := by
  sorry

open Classical in
/-- **The guarantee with removal, stopped, with the lives counted over the horizon.** As
`Veil.GuaranteeStopped.guarantee_with_removal_stopped`, with its premise on the lives through each round replaced by
one on the whole horizon: on every reachable path of `T` rounds, the catches entered while the certificate held are at
most `M₀ + Σ_{t<T} λ t`. Then the chance of a harm within `T` rounds is at most the chance that the certificate fails
within `T` rounds, plus `(M₀ + Σ_{t<T} λ t)·ρ`, plus `L₀`. -/
theorem guarantee_with_removal_total (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool)
    (L₀ : ℝ) (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
    (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
    (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
    (hlivesT : ∀ h, Reach P h → h.length = T → catchesAlongCert G nc h ≤ M₀ + ∑ t ∈ Finset.range T, lam t) :
    harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
      failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  sorry

/-- **The prefix form asks more than the total (`examples/statement_boundaries.py`, part E).** With `T = 2`, `M₀ = 0`,
lives `λ = (0, 1)` and a catch in round `0` only, the catches through round `0`, `1`, exceed the lives by then, `0`,
while the total over the horizon, `1`, is within `M₀ + λ 0 + λ 1 = 1`. -/
theorem lives_prefix_stronger : ¬ (1 ≤ (0 : ℝ) + 0) ∧ (1 ≤ (0 : ℝ) + 0 + 1) := by
  sorry

end RemovalTotal

section CapstoneTotal

open MeasureTheory
open Veil.LedgerForever Veil.KernelExec Veil.Capstone
open Veil.Kernel (Params)

variable {α β : Type} {n : ℕ}

/-- **The capstone with removal, the lives counted over the horizon only.** As `Veil.Capstone.capstone_with_removal`,
with its premise `hlives` (the catches through each round `t < T`, the round in which the certificates fail included,
at most `M₀ + Σ_{s ≤ t} λ s`) replaced by the total over the horizon: on every reachable path of `T` rounds, the catches
entered while the certificates held are at most `M₀ + Σ_{t<T} λ t`. The conclusion is the same:
`Pr(a harm of either kind within T rounds) ≤ δ_stat + δ_str + (M₀ + Σ_{t<T} λ_t)·ρ̄ + L₀`. -/
theorem capstone_with_removal_total [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq β]
    (Q : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw Q μ) (obs : α → β) (harm₁ harm₂ : List α → α → Bool)
    (P : Params n) (s₀ : KernelLimits.State n) (B : Broker n β) (scale : ℝ)
    (Yo : List β → β → ℝ) (lamo : List β → ℝ) (ρ δstat δstr : ℝ) (Gstr : List α → Bool)
    (γ ρk : ℝ) (A : List α → Finset (Fin n)) (att esc hm : List α → Fin n → ℝ) (own : List α → ℝ)
    (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρbar M₀ : ℝ) (T : ℕ)
    (hmn : P.m ≤ n) (hscale : 0 < scale) (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false)
    (hacc : ∀ h, Reach Q h → (KernelLimits.run P s₀ (B.through (h.map obs))).isSome = true)
    (hpause : ∀ o, ρk < Panels3.betU Yo lamo δstat o → ∀ p, B.lim o p = 0)
    (hc : γ * ρk ≤ (P.c : ℝ) / scale) (hγ : 0 ≤ γ) (hρk0 : 0 ≤ ρk)
    (hδ0 : 0 < δstat) (hδ1 : δstat < 1)
    (hY : ∀ o y, 0 ≤ Yo o y ∧ Yo o y ≤ 1) (hlam' : ∀ o, 0 ≤ lamo o ∧ lamo o ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hmean : ∀ h, Reach Q h → ρ ≤ ∑ x, Q.law h x * Yo (h.map obs) (obs x))
    (hesc : ∀ h p, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h → esc h p ≤ ρ)
    (hGstr : Gstr [] = true) (hstr : μ.real {ω | ∃ t, Gstr (pathHist ω (t + 1)) = false} ≤ δstr)
    (hA : ∀ h, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h → (A h).card ≤ P.m)
    (hatt1 : ∀ h p, att h p ≤ 1) (hesc0 : ∀ h p, 0 ≤ esc h p)
    (hhm0 : ∀ h p, 0 ≤ hm h p)
    (hhm : ∀ h p, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      hm h p ≤ γ * B.exposure P s₀ (h.map obs) p)
    (hharm : ∀ h, Reach Q h → GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      harmNext Q harm₂ h ≤ ∑ p ∈ A h, att h p * esc h p * hm h p + own h)
    (hown : ∀ h, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      own h ≤ ∑ p, (P.u p : ℝ) / scale * B.exposure P s₀ (h.map obs) p)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρbar0 : 0 ≤ ρbar) (hρbar : ∀ t, η t / κ t ≤ ρbar)
    (hratio : ∀ h, Reach Q h → GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      κ h.length * ∑ x, Q.law h x * nh h x ≤ η h.length * ∑ x, Q.law h x * nc h x)
    (hlivesT : ∀ h, Reach Q h → h.length = T →
      catchesAlongCert (capG obs Yo lamo ρ δstat Gstr) nc h ≤ M₀ + ∑ t ∈ Finset.range T, lam t) :
    μ.real {ω | ∃ t < T, (harm₁ (pathHist ω t) (ω t) || harm₂ (pathHist ω t) (ω t)) = true} ≤
      δstat + δstr + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρbar + (s₀.remaining : ℝ) / scale := by
  sorry

end CapstoneTotal

/-! ## G. The level criterion, signed and clipped -/

section Level

/-- **The level criterion: signed and clipped coincide under order.** If each round's least hazard is at least its value
at level `1` on `[0, 1]` (as upper ends nonincreasing in the level give by Proposition 10.7(a)), then at every level
`δ ∈ [0, 1]` with the signed terms summable, the criterion with each term read as its positive part,
`Σ_t (H_t(δ) − H_t(1))⁺ + δ` in `[0, ∞]`, is the signed criterion `E(δ) = Σ_t (H_t(δ) − H_t(1)) + δ`. -/
theorem level_signed_eq_clipped (H : ℕ → ℝ → ℝ) (hord : ∀ t δ, δ ∈ Set.Icc (0 : ℝ) 1 → H t 1 ≤ H t δ) (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hs : Summable fun t => H t δ - H t 1) :
    (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ = ENNReal.ofReal ((∑' t, (H t δ - H t 1)) + δ) := by
  sorry

/-- **The level criterion over finitely many rounds: signed and clipped coincide under order.** Under the order of
`level_signed_eq_clipped`, `Σ_{t<T} max (H_t(δ) − H_t(1)) 0 + δ = Σ_{t<T} (H_t(δ) − H_t(1)) + δ` at every
`δ ∈ [0, 1]`. -/
theorem level_signed_eq_clipped_finite (H : ℕ → ℝ → ℝ) (hord : ∀ t δ, δ ∈ Set.Icc (0 : ℝ) 1 → H t 1 ≤ H t δ)
    (T : ℕ) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ t ∈ Finset.range T, max (H t δ - H t 1) 0 + δ = ∑ t ∈ Finset.range T, (H t δ - H t 1) + δ := by
  sorry

/-- **Without the order the two criteria differ (`examples/statement_boundaries.py`, part D).** One round with
`H(δ) = (2δ − 1)²`, so `H(δ) − H(1) = (2δ − 1)² − 1`: the signed criterion is least at `3/8`, the clipped one at `0`, and
the signed one is not least at `0`. -/
theorem level_signed_ne_clipped :
    IsMinOn (fun δ : ℝ => (2 * δ - 1) ^ 2 - 1 + δ) (Set.Icc 0 1) (3 / 8) ∧
    IsMinOn (fun δ : ℝ => max ((2 * δ - 1) ^ 2 - 1) 0 + δ) (Set.Icc 0 1) 0 ∧
    ¬ IsMinOn (fun δ : ℝ => (2 * δ - 1) ^ 2 - 1 + δ) (Set.Icc 0 1) 0 := by
  sorry

end Level

/-! ## H. Appendix D.4: a confirmation keyed on the case -/

section CaseKeyed

open Veil.BottleneckII

/-- **A log entry with its case.** A confirmation or a forfeit for party `p` in case `k`; every other entry. -/
inductive CaseEntry where
  | confirm (p : Fin 8) (k : ℕ)
  | forfeit (p : Fin 8) (k : ℕ)
  | other
  deriving DecidableEq

/-- The entry as `Veil.BottleneckII`'s log keeps it: the case dropped. -/
def CaseEntry.toAppB : CaseEntry → AppBEntry
  | .confirm p _ => .confirm p
  | .forfeit p _ => .forfeit p
  | .other => .certFailed

/-- **The case-keyed check.** Whether every forfeit of a list stands on an unspent confirmation for the same party
and the same case earlier in it, given the confirmations `c` already recorded and unspent; each forfeit spends its
confirmation. -/
def forfeitsConfirmedCase (c : List (Fin 8 × ℕ)) : List CaseEntry → Bool
  | [] => true
  | .confirm p k :: l => forfeitsConfirmedCase ((p, k) :: c) l
  | .forfeit p k :: l => decide ((p, k) ∈ c) && forfeitsConfirmedCase (c.erase (p, k)) l
  | .other :: l => forfeitsConfirmedCase c l

/-- **Credit for one case does not carry to another (Appendix D.4, the deployment's two-case test).** A confirmation
for party `2` in case `0` followed by a forfeit of party `2` in case `1`: the case-keyed check refuses it, the
party-keyed check of `Veil.BottleneckII.forfeitsConfirmed` (the one Appendix D's replay runs) accepts it. -/
theorem case_credit_does_not_carry :
    forfeitsConfirmedCase [] [.confirm 2 0, .forfeit 2 1] = false ∧
      forfeitsConfirmed [] ([CaseEntry.confirm 2 0, .forfeit 2 1].map CaseEntry.toAppB) = true := by
  sorry

/-- **A confirmation is spent on one forfeit.** One confirmation followed by two forfeits of the same party in the
same case: the case-keyed check refuses the second, the party-keyed check accepts both. Two cases, each confirmed and
each forfeited once, pass the case-keyed check. -/
theorem case_credit_spent :
    forfeitsConfirmedCase [] [.confirm 2 0, .forfeit 2 0, .forfeit 2 0] = false ∧
      forfeitsConfirmed [] ([CaseEntry.confirm 2 0, .forfeit 2 0, .forfeit 2 0].map CaseEntry.toAppB) = true ∧
      forfeitsConfirmedCase [] [.confirm 2 0, .confirm 2 1, .forfeit 2 1, .forfeit 2 0] = true := by
  sorry

/-- (helper) The party-keyed check only gains from more confirmations. -/
theorem forfeitsConfirmed_mono : ∀ (l : List AppBEntry) (c c' : List (Fin 8)), c ⊆ c' →
    forfeitsConfirmed c l = true → forfeitsConfirmed c' l = true := by
  sorry

/-- **The case-keyed check is stronger than the party-keyed one.** A log the case-keyed check accepts, with the cases
dropped, passes `Veil.BottleneckII.forfeitsConfirmed`. -/
theorem case_implies_party : ∀ (l : List CaseEntry) (c : List (Fin 8 × ℕ)),
    forfeitsConfirmedCase c l = true → forfeitsConfirmed (c.map Prod.fst) (l.map CaseEntry.toAppB) = true := by
  sorry

end CaseKeyed

/-! ## I. The program of experiments, Section S14, rules of reporting: attempts share one level -/

section Attempts

/-- **The shares of the attempts sum to at most `α`.** The `j`-th attempt (from `j = 1`) is run at `α / (j (j+1))`;
over any number `J` of attempts the shares sum to `α (1 - 1/(J+1)) ≤ α` (`Veil.Levers.telescope`). -/
theorem attempt_shares_le (α : ℝ) (hα : 0 ≤ α) (J : ℕ) :
    ∑ l ∈ Finset.range J, α / (((l : ℝ) + 1) * ((l : ℝ) + 2)) ≤ α := by
  sorry

/-- **Repeated qualification keeps one level.** `FP l` is the event that attempt `l + 1` qualifies a candidate above
its ceiling; each attempt's test is valid given the history that led to it, so its marginal chance is at most its
share `α / ((l+1)(l+2))`. Then the chance of a false qualification at any of the first `J` attempts is at most `α`,
whatever the dependence between attempts: the union bound (`MeasureTheory.measure_biUnion_finset_le`, the measure form
of `Veil.Guarantee2.union_le`), then `attempt_shares_le`. -/
theorem attempts_share_level {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (α : ℝ) (hα : 0 ≤ α) (J : ℕ) (FP : ℕ → Set Ω)
    (hFP : ∀ l < J, (μ (FP l)).toReal ≤ α / (((l : ℝ) + 1) * ((l : ℝ) + 2))) :
    (μ (⋃ l ∈ Finset.range J, FP l)).toReal ≤ α := by
  sorry

/-- **The worked quotas.** The least `n` with `(19/20)^n ≤ (1/20)/(j(j+1))` is `72` at `j = 1` and `177` at
`j = 20`. -/
theorem worked_quotas :
    (19 / 20 : ℝ) ^ 72 ≤ (1 / 20) / 2 ∧ (1 / 20) / 2 < (19 / 20 : ℝ) ^ 71 ∧
    (19 / 20 : ℝ) ^ 177 ≤ (1 / 20) / 420 ∧ (1 / 20) / 420 < (19 / 20 : ℝ) ^ 176 := by
  sorry

end Attempts

end

end Veil.Review8
