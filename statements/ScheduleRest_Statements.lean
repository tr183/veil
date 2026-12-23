/-
veil: release 57, what the paper's proofs of Propositions 10.28 and 5.9 still held on paper.
STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ScheduleRest.lean` repeats every statement word for word. Helper
lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof
with `sorry`.
-/
import Mathlib
import Veil.AdviceRest
import Veil.Decompose
import Veil.Formulas

/-!
# Veil.ScheduleRest: prices, rotated configurations, and the split of the allowance

Two propositions of the monograph whose released proofs (`Veil.AdviseProps`, `Veil.Decompose`) left steps to the paper.

1. *Prices, and configurations rotated over rounds (Proposition 10.28).* There are finitely many configurations, each
   with a cost and a bound. `hull` is the least average bound over lotteries of configurations within an average cost
   (`hull_least`); it is convex and does not rise (`hull_convex`), it is the largest convex function below `Φ*`
   (`hull_greatest_convex`), prices reach it (`hull_eq_max_price`, the equality of (a)), and it equals `Φ*` at its
   vertices (`hull_eq_at_vertex`). (b): a configuration is best at some price exactly when it lies on the hull
   (`supported_iff`), at a vertex or inside a straight piece (`vertex_or_piece`); the prices on a piece
   (`price_on_piece`) and at every budget, a vertex included (`prices_at_budget`); prices never rise with the budget
   (`prices_fall`). (c): no schedule fixed in advance is below the hull, its switches counted (`no_schedule_below`,
   and `no_schedule_below_long_run` for a long-run average); two stretches at two vertices attain it less one switch
   (`schedule_attains`); a fixed configuration has `T Φ*(B)` (`fixed_total`). (d): the rounds the allowance lasts are
   convex on a piece (`rounds_convex_on_piece`), and a price on time supports only what a price on the bound supports
   (`time_price_supported`).
2. *Splitting the allowance, and moving it (Proposition 5.9).* (a) `pooling_never_worse`, `split_serves_half`. (b) for
   differentiable values: `marginal_iff`, `equal_marginals_optimal`. (c) the closed forms: `linear_greedy`,
   `isoelastic_split`, `equal_lifetimes`, and for rounds of service `lifetime_whole`, `growing_split`,
   `corner_optimal`, and `falling_split`. (d) `best_split_merged`, `hull_rule`, and for whole rounds under growing
   charges `growing_vertices` and `growing_rounds_lose_one`. (e) `chosen_allotment_covered`, `moves_keep_total`,
   `allotment_measurable`, `moved_allowance_safe`, and the example at every `p` and `T`, `private_move`.

Letters: `F` the configurations, or a subsystem's options; `c` a cost, or an allowance taken; `Φ` a bound; `υ` a
price; `B` a budget; `w` a switch's cost; `θ` a share of rounds; `L₀` the allowance; `C`, `ζ` a charge and its factor
a round; `Λ` the price of the allowance; `H x` a round's harm event at the allotment `x`; `𝓕` a ledger's information.

What stays a premise, as in the paper: that a schedule's rounds are each charged their configuration's own bound, and
the certificate's cover at every allotment fixed in advance. The controls are in `Veil.ScheduleRestControls`. -/

open Finset Veil.AdviceRest

namespace Veil.ScheduleRest

/-! ## 1. Prices and the lower convex hull (Proposition 10.28(a)) -/

section Hull
variable {ι : Type*}

/-- (definition) **A lottery** over the configurations `F`: chances at least `0` that add up to `1`. -/
def IsLottery (F : Finset ι) (p : ι → ℝ) : Prop := (∀ σ ∈ F, 0 ≤ p σ) ∧ ∑ σ ∈ F, p σ = 1

/-- (definition) The average bounds of the lotteries whose average cost is within `B`. -/
def lotteryBounds (F : Finset ι) (c Φ : ι → ℝ) (B : ℝ) : Set ℝ :=
  {y | ∃ p, IsLottery F p ∧ ∑ σ ∈ F, p σ * c σ ≤ B ∧ y = ∑ σ ∈ F, p σ * Φ σ}

/-- (definition) **`Φ̌(B)`**, read as the least average bound over lotteries of configurations whose average cost is
within `B`. `hull_greatest_convex` shows that it is the lower convex hull of `Φ*`, the largest convex function below
it. -/
noncomputable def hull (F : Finset ι) (c Φ : ι → ℝ) (B : ℝ) : ℝ := sInf (lotteryBounds F c Φ B)

/-- (definition) The value of the price `υ` at the budget `B`: the least over configurations of the bound plus `υ` times
the cost, less `υ B` (Proposition 10.28(a)). -/
noncomputable def priceVal (F : Finset ι) (hF : F.Nonempty) (c Φ : ι → ℝ) (υ B : ℝ) : ℝ :=
  F.inf' hF (fun σ => Φ σ + υ * c σ) - υ * B

/-- (definition) The budgets that some configuration is within. -/
def budgets (F : Finset ι) (c : ι → ℝ) : Set ℝ := {B | ∃ σ ∈ F, c σ ≤ B}

variable {F : Finset ι} {c Φ : ι → ℝ}

/-- (helper) A larger budget is a budget. -/
theorem budgets_mono {B B' : ℝ} (h : B ∈ budgets F c) (hB : B ≤ B') : B' ∈ budgets F c := by
  sorry

/-- (helper) One configuration as a lottery. -/
theorem point_lottery {σ : ι} (hσ : σ ∈ F) :
    ∃ p, IsLottery F p ∧ ∀ f : ι → ℝ, ∑ ρ ∈ F, p ρ * f ρ = f σ := by
  sorry

/-- (helper) A mix of two lotteries is a lottery, and averages mix. -/
theorem mix_lottery {p q : ι → ℝ} (hp : IsLottery F p) (hq : IsLottery F q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : IsLottery F (fun σ => s * p σ + t * q σ) ∧
      ∀ f : ι → ℝ, ∑ σ ∈ F, (s * p σ + t * q σ) * f σ = s * ∑ σ ∈ F, p σ * f σ + t * ∑ σ ∈ F, q σ * f σ := by
  sorry

/-- (helper) A lottery's average is at least the least value. -/
theorem lottery_ge {p : ι → ℝ} (hp : IsLottery F p) {f : ι → ℝ} {m : ℝ} (hm : ∀ σ ∈ F, m ≤ f σ) :
    m ≤ ∑ σ ∈ F, p σ * f σ := by
  sorry

/-- (helper) No price's value exceeds the average bound of a lottery within the budget. -/
theorem priceVal_le (hF : F.Nonempty) {υ B : ℝ} (hυ : 0 ≤ υ) {y : ℝ} (hy : y ∈ lotteryBounds F c Φ B) :
    priceVal F hF c Φ υ B ≤ y := by
  sorry

/-- **The least average bound is attained (Proposition 10.28(a)).** Within a budget that some configuration meets, some
lottery has the average bound `Φ̌(B)`, and none within the budget has a smaller one. -/
theorem hull_least {B : ℝ} (hB : B ∈ budgets F c) : IsLeast (lotteryBounds F c Φ B) (hull F c Φ B) := by
  sorry

/-- (helper) `Φ̌` is at most the bound of each configuration within the budget. -/
theorem hull_le_bound {B : ℝ} {σ : ι} (hσ : σ ∈ F) (hc : c σ ≤ B) : hull F c Φ B ≤ Φ σ := by
  sorry

/-- **The equality of Proposition 10.28(a): prices reach the hull.** Within a budget that some configuration meets,
`Φ̌(B)` is the greatest, over prices `υ ≥ 0`, of the least of bound plus `υ` times cost, less `υ B`, and some price
attains it. -/
theorem hull_eq_max_price {B : ℝ} (hB : B ∈ budgets F c) (hF : F.Nonempty) :
    IsGreatest {y | ∃ υ, 0 ≤ υ ∧ y = priceVal F hF c Φ υ B} (hull F c Φ B) := by
  sorry

/-- **`Φ̌` is convex, and does not rise with the budget (Proposition 10.28(a)).** -/
theorem hull_convex (F : Finset ι) (c Φ : ι → ℝ) :
    ConvexOn ℝ (budgets F c) (hull F c Φ) ∧ AntitoneOn (hull F c Φ) (budgets F c) := by
  sorry

/-- (helper) A function below `Φ*` is one below the bound of each configuration within the budget. -/
theorem le_leastBound_iff {B y : ℝ} : (y : WithTop ℝ) ≤ leastBound F c Φ B ↔ ∀ σ ∈ F, c σ ≤ B → y ≤ Φ σ := by
  sorry

/-- **`Φ̌` is the largest convex function below `Φ*` (Proposition 10.28).** `Φ̌ ≤ Φ*` at every budget that some
configuration meets, and every convex function `g` there with `g ≤ Φ*` is at most `Φ̌`. -/
theorem hull_greatest_convex (F : Finset ι) (c Φ : ι → ℝ) :
    (∀ B ∈ budgets F c, (hull F c Φ B : WithTop ℝ) ≤ leastBound F c Φ B) ∧
      ∀ g : ℝ → ℝ, ConvexOn ℝ (budgets F c) g → (∀ B ∈ budgets F c, (g B : WithTop ℝ) ≤ leastBound F c Φ B) →
        ∀ B ∈ budgets F c, g B ≤ hull F c Φ B := by
  sorry

end Hull

/-! ## 2. What a price supports (Proposition 10.28(b)) -/

section Prices
variable {ι : Type*} {F : Finset ι} {c Φ : ι → ℝ}

/-- (definition) The configuration `σ` is least for the bound plus `υ` times the cost. -/
def Supported (F : Finset ι) (c Φ : ι → ℝ) (υ : ℝ) (σ : ι) : Prop :=
  σ ∈ F ∧ ∀ ρ ∈ F, Φ σ + υ * c σ ≤ Φ ρ + υ * c ρ

/-- (definition) **`υ` is a price of the resource at the budget `B`**: a line of slope `−υ`, `υ ≥ 0`, through the
point of the hull at `B` leaves the hull on or above it. -/
def PriceAt (F : Finset ι) (c Φ : ι → ℝ) (υ B : ℝ) : Prop :=
  0 ≤ υ ∧ ∀ x ∈ budgets F c, hull F c Φ B - υ * (x - B) ≤ hull F c Φ x

/-- (definition) **A vertex of the hull**: its point at `B` is an extreme point of the set on or above the hull. -/
def Vertex (F : Finset ι) (c Φ : ι → ℝ) (B : ℝ) : Prop :=
  (B, hull F c Φ B) ∈ Set.extremePoints ℝ {q : ℝ × ℝ | q.1 ∈ budgets F c ∧ hull F c Φ q.1 ≤ q.2}

/-- (helper) A price at `B` is one whose value attains the hull there; and then `Φ̌(B) + υ B` is the least over
configurations of the bound plus `υ` times the cost. -/
theorem priceAt_iff (hF : F.Nonempty) {υ B : ℝ} (hυ : 0 ≤ υ) (hB : B ∈ budgets F c) :
    PriceAt F c Φ υ B ↔ priceVal F hF c Φ υ B = hull F c Φ B := by
  sorry

/-- (helper) Every budget that some configuration meets has a price. -/
theorem exists_price {B : ℝ} (hB : B ∈ budgets F c) : ∃ υ, PriceAt F c Φ υ B := by
  sorry

/-- **What a price supports (Proposition 10.28(b)).** A configuration minimizes the bound plus `υ` times the cost, for
some price `υ ≥ 0`, exactly when its point lies on the hull, `Φ(σ) = Φ̌(cost σ)`; and the prices that support it are the
prices of the resource at its cost. -/
theorem supported_iff {σ : ι} (hσ : σ ∈ F) :
    ((∃ υ, 0 ≤ υ ∧ Supported F c Φ υ σ) ↔ Φ σ = hull F c Φ (c σ)) ∧
      ∀ υ, 0 ≤ υ → (Supported F c Φ υ σ ↔ Φ σ = hull F c Φ (c σ) ∧ PriceAt F c Φ υ (c σ)) := by
  sorry

/-- **Prices never rise as the budget grows (Proposition 10.28(b)).** -/
theorem prices_fall {υ υ' B B' : ℝ} (hB : B ∈ budgets F c) (hB' : B' ∈ budgets F c) (h : PriceAt F c Φ υ B)
    (h' : PriceAt F c Φ υ' B') (hlt : B < B') : υ' ≤ υ := by
  sorry

/-- (helper) A price is at least minus the slope from `B` to any later budget, and at most minus the slope from any
earlier one. -/
theorem price_between {υ B : ℝ} (h : PriceAt F c Φ υ B) :
    (∀ y ∈ budgets F c, B < y → (hull F c Φ B - hull F c Φ y) / (y - B) ≤ υ) ∧
      ∀ x ∈ budgets F c, x < B → υ ≤ (hull F c Φ x - hull F c Φ B) / (B - x) := by
  sorry

/-- (helper) A line below the hull on a stretch around `B` that it touches at `B` is below it everywhere: convexity. -/
theorem line_right {υ B y : ℝ} (hB : B ∈ budgets F c) (hy : B < y) (hv : hull F c Φ B - υ * (y - B) ≤ hull F c Φ y)
    {t : ℝ} (ht : y ≤ t) : hull F c Φ B - υ * (t - B) ≤ hull F c Φ t := by
  sorry

/-- (helper) The same to the left. -/
theorem line_left {υ B x : ℝ} (hB : B ∈ budgets F c) (hx : x < B) (hv : hull F c Φ B - υ * (x - B) ≤ hull F c Φ x)
    {t : ℝ} (htd : t ∈ budgets F c) (ht : t ≤ x) : hull F c Φ B - υ * (t - B) ≤ hull F c Φ t := by
  sorry

/-- **On a straight piece `υ` is the price (Proposition 10.28(b)).** If the hull is a straight line of slope `−υ₀`
from `x` to `y`, the one price of the resource at each budget strictly between is `υ₀`, and it is what the next unit
of the budget, while on the piece, removes from the bound along the hull. -/
theorem price_on_piece {x y υ₀ : ℝ} (hx : x ∈ budgets F c)
    (hline : ∀ t ∈ Set.Icc x y, hull F c Φ t = hull F c Φ x - υ₀ * (t - x)) {B : ℝ} (hB : B ∈ Set.Ioo x y) :
    (∀ υ, PriceAt F c Φ υ B ↔ υ = υ₀) ∧ (B + 1 ≤ y → hull F c Φ B - hull F c Φ (B + 1) = υ₀) := by
  sorry

/-- **The prices at a vertex (Proposition 10.28(b)).** Let the hull be straight just to the right of `B`, of slope
`−υr` as far as some `y > B`. If it is also straight just to the left, of slope `−υl` from some `x < B`, then the
prices at `B` are those from minus the slope on the right to minus the slope on the left, `υr ≤ υ ≤ υl`. At the least
budget that some configuration meets, the first vertex, they are all `υ ≥ υr`, with no upper end. -/
theorem prices_at_vertex {B y υr : ℝ} (hB : B ∈ budgets F c) (hy : B < y)
    (hr : ∀ t ∈ Set.Icc B y, hull F c Φ t = hull F c Φ B - υr * (t - B)) :
    (∀ x υl, x ∈ budgets F c → x < B → (∀ t ∈ Set.Icc x B, hull F c Φ t = hull F c Φ B - υl * (t - B)) →
        ∀ υ, PriceAt F c Φ υ B ↔ υr ≤ υ ∧ υ ≤ υl) ∧
      ((∀ x ∈ budgets F c, B ≤ x) → ∀ υ, PriceAt F c Φ υ B ↔ υr ≤ υ) := by
  sorry

/-- (helper) A lottery that attains the hull at `B` uses only configurations that the price at `B` supports, and
spends the budget when the price is positive. -/
theorem lottery_active (hF : F.Nonempty) {υ B : ℝ} (hB : B ∈ budgets F c) (h : PriceAt F c Φ υ B) {p : ι → ℝ}
    (hp : IsLottery F p) (hpc : ∑ σ ∈ F, p σ * c σ ≤ B) (hpy : hull F c Φ B = ∑ σ ∈ F, p σ * Φ σ) :
    (∀ σ ∈ F, 0 < p σ → Supported F c Φ υ σ) ∧ (0 < υ → ∑ σ ∈ F, p σ * c σ = B) := by
  sorry

/-- (helper) Two numbers on one side of their mix are both equal to it. -/
theorem split_eq {s t x₁ x₂ a : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) (h1 : a ≤ x₁) (h2 : a ≤ x₂)
    (e : s * x₁ + t * x₂ = a) : x₁ = a ∧ x₂ = a := by
  sorry

/-- (helper) A supported configuration's cost is a vertex when no supported configuration costs less. -/
theorem vertex_of_least {υ : ℝ} {a : ι} (hυ : 0 ≤ υ) (ha : Supported F c Φ υ a)
    (hmin : ∀ σ, Supported F c Φ υ σ → c a ≤ c σ) : Vertex F c Φ (c a) := by
  sorry

/-- (helper) The same for the greatest cost, at a positive price. -/
theorem vertex_of_greatest {υ : ℝ} {b : ι} (hυ : 0 < υ) (hb : Supported F c Φ υ b)
    (hmax : ∀ σ, Supported F c Φ υ σ → c σ ≤ c b) : Vertex F c Φ (c b) := by
  sorry

/-- **The configurations at the vertices on either side of a budget (Proposition 10.28(b), (c)).** At each budget `B`
that some configuration meets there is a price `υ ≥ 0`, and either a configuration `a` at a vertex of the hull, within
`B`, whose bound is `Φ̌(B)`; or two configurations `a` and `b` at vertices, at costs on either side of `B`, that the
price supports, and a share `θ` of the first that spends exactly `B` and averages the bound `Φ̌(B)`. -/
theorem vertices_either_side {B : ℝ} (hB : B ∈ budgets F c) :
    ∃ υ, PriceAt F c Φ υ B ∧
      ((∃ a, Supported F c Φ υ a ∧ Vertex F c Φ (c a) ∧ c a ≤ B ∧ (c a = B ∨ υ = 0) ∧ hull F c Φ B = Φ a) ∨
        ∃ a b θ, 0 < υ ∧ Supported F c Φ υ a ∧ Supported F c Φ υ b ∧ Vertex F c Φ (c a) ∧ Vertex F c Φ (c b) ∧
          c a < B ∧ B < c b ∧ 0 < θ ∧ θ < 1 ∧ θ * c a + (1 - θ) * c b = B ∧
          θ * Φ a + (1 - θ) * Φ b = hull F c Φ B) := by
  sorry

/-- **At a vertex the hull and `Φ*` agree (Proposition 10.28(a)):** some configuration costs that budget and has that
bound. -/
theorem hull_eq_at_vertex {B : ℝ} (hv : Vertex F c Φ B) :
    (hull F c Φ B : WithTop ℝ) = leastBound F c Φ B ∧ ∃ σ ∈ F, c σ ≤ B ∧ Φ σ = hull F c Φ B := by
  sorry

/-- **Every point of the hull is a vertex or lies inside a straight piece (Proposition 10.28(b)).** -/
theorem vertex_or_piece {B : ℝ} (hB : B ∈ budgets F c) :
    Vertex F c Φ B ∨ ∃ x y υ, x ∈ budgets F c ∧ x < B ∧ B < y ∧ PriceAt F c Φ υ B ∧
      ∀ t ∈ Set.Icc x y, hull F c Φ t = hull F c Φ x - υ * (t - x) := by
  sorry

/-- (helper) Between the costs of neighboring configurations the hull is straight. Let `B` be no configuration's cost.
Some configuration costs less than `B`, and from its cost to the least cost above `B`, or without end when there is
none, the hull is a line of slope `−υ`, `υ ≥ 0`. -/
theorem straight_between {B : ℝ} (hB : B ∈ budgets F c) (hne : ∀ σ ∈ F, c σ ≠ B) :
    ∃ υ, 0 ≤ υ ∧ ∃ a ∈ F, c a < B ∧ ∀ t, c a ≤ t → (∀ σ ∈ F, B < c σ → t ≤ c σ) →
      hull F c Φ t = hull F c Φ (c a) - υ * (t - c a) := by
  sorry

/-- (helper) To the right of each budget the hull is straight for a while. -/
theorem straight_right {B : ℝ} (hB : B ∈ budgets F c) :
    ∃ y υ, B < y ∧ 0 ≤ υ ∧ ∀ t ∈ Set.Icc B y, hull F c Φ t = hull F c Φ B - υ * (t - B) := by
  sorry

/-- (helper) To the left of each budget but the least the hull is straight for a while. -/
theorem straight_left {B : ℝ} (hB : ∃ σ ∈ F, c σ < B) :
    ∃ x υ, x ∈ budgets F c ∧ x < B ∧ ∀ t ∈ Set.Icc x B, hull F c Φ t = hull F c Φ B - υ * (t - B) := by
  sorry

/-- **The prices at every budget (Proposition 10.28(b)).** At a budget `B` that some configuration meets, the hull is
straight just to the right, of slope `−υr` with `υr ≥ 0`. If `B` is the least such budget, the first vertex, the prices
at `B` are all `υ ≥ υr`. Otherwise the hull is also straight just to the left, of slope `−υl`, and the prices are those
from `υr` to `υl`. -/
theorem prices_at_budget {B : ℝ} (hB : B ∈ budgets F c) :
    ∃ y υr, B < y ∧ 0 ≤ υr ∧ (∀ t ∈ Set.Icc B y, hull F c Φ t = hull F c Φ B - υr * (t - B)) ∧
      (((∀ x ∈ budgets F c, B ≤ x) ∧ ∀ υ, PriceAt F c Φ υ B ↔ υr ≤ υ) ∨
        ∃ x υl, x ∈ budgets F c ∧ x < B ∧ (∀ t ∈ Set.Icc x B, hull F c Φ t = hull F c Φ B - υl * (t - B)) ∧
          ∀ υ, PriceAt F c Φ υ B ↔ υr ≤ υ ∧ υ ≤ υl) := by
  sorry

end Prices

/-! ## 3. Configurations rotated over rounds (Proposition 10.28(c)) -/

section Schedules
variable {ι : Type*} {F : Finset ι} {c Φ : ι → ℝ}

open Classical in
/-- (definition) The number of switches of a schedule in its first `T` rounds: the rounds after the first whose
configuration is not that of the round before. -/
noncomputable def switches (T : ℕ) (s : ℕ → ι) : ℕ := ((range (T - 1)).filter fun t => s t ≠ s (t + 1)).card

/-- **No schedule is below the hull (Proposition 10.28(c)).** A schedule fixed in advance runs the configuration `s t`
in round `t`; each switch costs `w ≥ 0`. If its costs and switches come to at most `T B` over `T` rounds, its total
charge, the sum of the rounds' bounds, is at least `T Φ̌(B)`. -/
theorem no_schedule_below {T : ℕ} (s : ℕ → ι) (hs : ∀ t, s t ∈ F) {w B : ℝ} (hw : 0 ≤ w)
    (hbud : ∑ t ∈ range T, c (s t) + w * switches T s ≤ T * B) :
    T * hull F c Φ B ≤ ∑ t ∈ range T, Φ (s t) := by
  sorry

/-- **The same for a long-run average (Proposition 10.28(c)).** If the average cost of a schedule over its first `T`
rounds is, in the long run, at most `B`, its average charge is, in the long run, at least `Φ̌(B)`: for every `ε > 0`
there is a round from which on the average cost is at most `B + ε`, and then one from which on the average charge is
at least `Φ̌(B) − ε`. -/
theorem no_schedule_below_long_run (s : ℕ → ι) (hs : ∀ t, s t ∈ F) {B : ℝ} (hB : B ∈ budgets F c)
    (hbud : ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, (∑ t ∈ range T, c (s t)) / T ≤ B + ε) :
    ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, hull F c Φ B - ε ≤ (∑ t ∈ range T, Φ (s t)) / T := by
  sorry

/-- **The best fixed configuration has `T Φ*(B)` (Proposition 10.28(c)):** some configuration within `B` has the bound
`Φ*(B)`, and `T` rounds of any one within `B` are charged at least `T` times it. -/
theorem fixed_total {B : ℝ} (hB : B ∈ budgets F c) (T : ℕ) :
    ∃ σ ∈ F, c σ ≤ B ∧ (Φ σ : WithTop ℝ) = leastBound F c Φ B ∧
      ∀ ρ ∈ F, c ρ ≤ B → ∑ _t ∈ range T, Φ σ ≤ ∑ _t ∈ range T, Φ ρ := by
  sorry

/-- (helper) A sum over two stretches of rounds. -/
theorem sum_two_stretches (f : ι → ℝ) (a b : ι) {T₁ T : ℕ} (h : T₁ ≤ T) :
    ∑ t ∈ range T, f (if t < T₁ then a else b) = T₁ * f a + ((T : ℝ) - T₁) * f b := by
  sorry

/-- (helper) Two stretches switch once at most. -/
theorem switches_two_stretches (a b : ι) (T₁ T : ℕ) : switches T (fun t => if t < T₁ then a else b) ≤ 1 := by
  sorry

/-- **The schedule that attains the hull (Proposition 10.28(c)).** Let a switch cost `w ≥ 0`, counted in the budget `T
B`, and let some configuration be within `B − w/T`. There are configurations `a` and `b` at vertices of the hull, `a`
at a cost at most `B − w/T`, and a share `θ` of the rounds, such that, when `θ T` is a whole number `T₁`, the schedule
that runs `a` in the first `T₁` rounds and `b` in the rest keeps its costs and its switch within `T B` and has the
total charge `T Φ̌(B − w/T)`. Unless one configuration does it alone (`a = b`, and no switch), the two costs lie on
either side of `B − w/T` and the shares spend the budget less the one switch: `θ cost a + (1 − θ) cost b = B − w/T`.
-/
theorem schedule_attains {T : ℕ} (hT : 0 < T) {w B : ℝ} (hw : 0 ≤ w) (hB : B - w / T ∈ budgets F c) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ θ : ℝ, Vertex F c Φ (c a) ∧ Vertex F c Φ (c b) ∧ Φ a = hull F c Φ (c a) ∧
      Φ b = hull F c Φ (c b) ∧ 0 < θ ∧ θ ≤ 1 ∧ c a ≤ B - w / T ∧
      (a = b ∨ (B - w / T < c b ∧ θ * c a + (1 - θ) * c b = B - w / T)) ∧
      ∀ T₁ : ℕ, (T₁ : ℝ) = θ * T → let s : ℕ → ι := fun t => if t < T₁ then a else b
        ∑ t ∈ range T, c (s t) + w * switches T s ≤ T * B ∧
          ∑ t ∈ range T, Φ (s t) = T * hull F c Φ (B - w / T) := by
  sorry

end Schedules

/-! ## 4. The rounds the allowance lasts (Proposition 10.28(d)) -/

section Rounds

/-- (helper) `L₀ / u` is convex in `u > 0`, strictly when `L₀ > 0`. -/
theorem inv_mix {u v s t : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    1 / (s * u + t * v) ≤ s * (1 / u) + t * (1 / v) ∧ (u ≠ v → 1 / (s * u + t * v) < s * (1 / u) + t * (1 / v)) := by
  sorry

/-- **On a straight piece the rounds are convex in the budget (Proposition 10.28(d)).** On a piece from `x` to `y` the
bound is `h t = h x − υ (t − x)`, with `U ≥ 0` what the round's charge adds, and the round's charge `h t + U` is
positive. The rounds `L₀ / (h t + U)` are convex on the piece, strictly when the piece has a positive price; so of two
equal steps `e > 0` of the budget on the piece, the later buys more rounds. -/
theorem rounds_convex_on_piece {h : ℝ → ℝ} {x y υ U L₀ : ℝ} (hL : 0 < L₀)
    (hline : ∀ t ∈ Set.Icc x y, h t = h x - υ * (t - x)) (hpos : ∀ t ∈ Set.Icc x y, 0 < h t + U) :
    ConvexOn ℝ (Set.Icc x y) (fun t => L₀ / (h t + U)) ∧
      (0 < υ → StrictConvexOn ℝ (Set.Icc x y) (fun t => L₀ / (h t + U)) ∧
        ∀ t t' e, x ≤ t → t < t' → 0 < e → t' + e ≤ y →
          L₀ / (h (t + e) + U) - L₀ / (h t + U) < L₀ / (h (t' + e) + U) - L₀ / (h t' + U)) := by
  sorry

/-- **A price on time supports only what a price on the bound supports (Proposition 10.28(d)).** If a configuration
maximizes the rounds `L₀ / (Φ + U)` less `υ'` times the cost, it is least for the bound plus `υ' (Φ(σ) + U)² / L₀` times
the cost. -/
theorem time_price_supported {ι : Type*} {F : Finset ι} {c Φ : ι → ℝ} {U L₀ υ' : ℝ} (hL : 0 < L₀)
    (hpos : ∀ σ ∈ F, 0 < Φ σ + U) {σ : ι} (hσ : σ ∈ F)
    (hmax : ∀ ρ ∈ F, L₀ / (Φ ρ + U) - υ' * c ρ ≤ L₀ / (Φ σ + U) - υ' * c σ) :
    Supported F c Φ (υ' * (Φ σ + U) ^ 2 / L₀) σ := by
  sorry

end Rounds

/-! ## 5. Splitting the allowance among subsystems (Proposition 5.9(a) to (c)) -/

section Split
variable {κ : Type*}

/-- **Pooling is never worse (Proposition 5.9(a)).** Let a plan `x` spend `s x i ω` from subsystem `i`'s allotment on
the path `ω`. Every plan that keeps each subsystem within its share `L i`, on every path, for shares that add up to at
most `L₀`, keeps the total within `L₀` on every path. So whatever a plan is worth, the best plan on one ledger is
worth at least as much as the best under the split. -/
theorem pooling_never_worse {X Ω : Type*} (I : Finset κ) (s : X → κ → Ω → ℝ) {L : κ → ℝ} {L₀ : ℝ}
    (hL : ∑ i ∈ I, L i ≤ L₀) :
    {x | ∀ i ∈ I, ∀ ω, s x i ω ≤ L i} ⊆ {x | ∀ ω, ∑ i ∈ I, s x i ω ≤ L₀} ∧
      ∀ (v : X → EReal), ⨆ x ∈ {x | ∀ i ∈ I, ∀ ω, s x i ω ≤ L i}, v x ≤
        ⨆ x ∈ {x | ∀ ω, ∑ i ∈ I, s x i ω ≤ L₀}, v x := by
  sorry

/-- **What a split loses when one subsystem will need everything (Proposition 5.9(a)).** One of two subsystems,
unknown in advance, will need all of `L₀`. One ledger serves it in full whichever it is, for the needs then add up to
`L₀`. Under a split into `l₁` and `l₂` a subsystem that needs `L₀` is served `min(L₀, lᵢ)`; the worse of the two cases
is served at most half of `L₀`, and exactly half when the split is in halves. -/
theorem split_serves_half {L₀ : ℝ} (hL : 0 ≤ L₀) :
    (∀ d₁ d₂ : ℝ, (d₁ = L₀ ∧ d₂ = 0) ∨ (d₁ = 0 ∧ d₂ = L₀) → d₁ + d₂ ≤ L₀) ∧
      (∀ l₁ l₂ : ℝ, l₁ + l₂ ≤ L₀ → min (min L₀ l₁) (min L₀ l₂) ≤ L₀ / 2) ∧
      min (min L₀ (L₀ / 2)) (min L₀ (L₀ / 2)) = L₀ / 2 := by
  sorry

/-- **The condition for differentiable values (Proposition 5.9(b)).** Let `V` be concave on allowances `x ≥ 0`, with the
derivative `d` at `a ≥ 0` (from the right when `a = 0`). The line of slope `Λ` through the point at `a` is above `V`
everywhere exactly when `d = Λ`, if `a > 0`, and exactly when `d ≤ Λ`, if `a = 0`. -/
theorem marginal_iff {V : ℝ → ℝ} (hV : ConcaveOn ℝ (Set.Ici 0) V) {a d Λ : ℝ} (ha : 0 ≤ a)
    (hd : HasDerivWithinAt V d (Set.Ici 0) a) :
    (∀ x, 0 ≤ x → V x ≤ V a + Λ * (x - a)) ↔ (0 < a → d = Λ) ∧ (a = 0 → d ≤ Λ) := by
  sorry

/-- **Equal marginal value, for differentiable values (Proposition 5.9(b)).** Let every subsystem's value `V i` be
concave on allowances `x ≥ 0`, with the derivative `d i` at `Lstar i ≥ 0`, and let the `Lstar i` add up to `L₀`. If
for some `Λ ≥ 0` the derivative is `Λ` wherever `Lstar i > 0`, and at most `Λ` wherever `Lstar i = 0`, no split of
`L₀` gives more total value. -/
theorem equal_marginals_optimal (I : Finset κ) (V : κ → ℝ → ℝ) (Lstar d : κ → ℝ) {L₀ Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hV : ∀ i ∈ I, ConcaveOn ℝ (Set.Ici 0) (V i)) (hpos : ∀ i ∈ I, 0 ≤ Lstar i) (hsum : ∑ i ∈ I, Lstar i = L₀)
    (hd : ∀ i ∈ I, HasDerivWithinAt (V i) (d i) (Set.Ici 0) (Lstar i))
    (h1 : ∀ i ∈ I, 0 < Lstar i → d i = Λ) (h2 : ∀ i ∈ I, Lstar i = 0 → d i ≤ Λ)
    (L : κ → ℝ) (hL : ∀ i ∈ I, 0 ≤ L i) (hLs : ∑ i ∈ I, L i ≤ L₀) :
    ∑ i ∈ I, V i (L i) ≤ ∑ i ∈ I, V i (Lstar i) := by
  sorry

/-- (helper) Weights that never rise turn larger partial sums into a larger weighted sum. -/
theorem abel_le {n : ℕ} {r x : ℕ → ℝ} (hr : ∀ i, i + 1 < n → r (i + 1) ≤ r i) (hr0 : ∀ i < n, 0 ≤ r i)
    (hx : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, x i) : 0 ≤ ∑ i ∈ range n, r i * x i := by
  sorry

/-- (definition) The greedy split of `L₀` in the order `0, 1, 2, …`: each takes its cap `cap i`, or what is left. -/
def greedy (cap : ℕ → ℝ) (L₀ : ℝ) (i : ℕ) : ℝ := min (cap i) (max 0 (L₀ - ∑ j ∈ range i, cap j))

/-- (helper) What the greedy split has given out after `k` subsystems. -/
theorem greedy_sum {cap : ℕ → ℝ} {L₀ : ℝ} (hcap : ∀ i, 0 ≤ cap i) (hL : 0 ≤ L₀) (k : ℕ) :
    ∑ i ∈ range k, greedy cap L₀ i = min (∑ i ∈ range k, cap i) L₀ := by
  sorry

/-- **Linear values: the largest rate first (Proposition 5.9(c)).** Subsystem `i`'s work is `r i L i`, with the
subsystems `0, …, n − 1` numbered so that the rates `r i ≥ 0` never rise, and with `cap i ≥ 0` the allowance at its
cap on work. The greedy split fills them in that order, each up to its cap; it stays within `L₀`, and no split within
the caps and `L₀` sustains more work. (With no cap on the first subsystem, `cap 0 ≥ L₀`, the first takes all of `L₀`.)
-/
theorem linear_greedy {n : ℕ} {r cap : ℕ → ℝ} {L₀ : ℝ} (hr : ∀ i, i + 1 < n → r (i + 1) ≤ r i)
    (hr0 : ∀ i < n, 0 ≤ r i) (hcap : ∀ i, 0 ≤ cap i) (hL : 0 ≤ L₀) :
    ((∀ i, 0 ≤ greedy cap L₀ i ∧ greedy cap L₀ i ≤ cap i) ∧ ∑ i ∈ range n, greedy cap L₀ i ≤ L₀) ∧
      (∀ L : ℕ → ℝ, (∀ i < n, 0 ≤ L i ∧ L i ≤ cap i) → ∑ i ∈ range n, L i ≤ L₀ →
        ∑ i ∈ range n, r i * L i ≤ ∑ i ∈ range n, r i * greedy cap L₀ i) ∧
      (L₀ ≤ cap 0 → greedy cap L₀ 0 = L₀ ∧ ∀ i, 0 < i → greedy cap L₀ i = 0) := by
  sorry

/-- (helper) For `t > 0` and a power `p ≤ 1` other than `0`, `(t^p − 1)/p ≤ t − 1`. -/
theorem power_tangent {t p : ℝ} (ht : 0 < t) (hp : p ≤ 1) (hp0 : p ≠ 0) : (t ^ p - 1) / p ≤ t - 1 := by
  sorry

/-- **Isoelastic values (Proposition 5.9(c)).** Let subsystem `i`'s value be `v i (r i L i)^(1−ϑ)/(1−ϑ)`, with `v i`
and `r i` positive, `ϑ > 0`, and `ϑ ≠ 1`. The split of `L₀ > 0` in proportion to `v i^(1/ϑ) r i^(1/ϑ − 1)` adds up to
`L₀` and is at least as good as any split of it into positive shares. (For `ϑ > 1` a share of `0` is worth minus
infinity.) -/
theorem isoelastic_split (I : Finset κ) (hI : I.Nonempty) {v r : κ → ℝ} (hv : ∀ i ∈ I, 0 < v i)
    (hr : ∀ i ∈ I, 0 < r i) {ϑ L₀ : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≠ 1) (hL₀ : 0 < L₀) :
    let w : κ → ℝ := fun i => v i ^ (1 / ϑ) * r i ^ (1 / ϑ - 1)
    let Lstar : κ → ℝ := fun i => L₀ * w i / ∑ j ∈ I, w j
    ∑ i ∈ I, Lstar i = L₀ ∧ ∀ L : κ → ℝ, (∀ i ∈ I, 0 < L i) → ∑ i ∈ I, L i ≤ L₀ →
      ∑ i ∈ I, v i * (r i * L i) ^ (1 - ϑ) / (1 - ϑ) ≤ ∑ i ∈ I, v i * (r i * Lstar i) ^ (1 - ϑ) / (1 - ϑ) := by
  sorry

/-- **Subsystems that are to last equally long (Proposition 5.9(c)).** Subsystem `i` charges `h i > 0` a round. The
shares that add up to `L₀` and last equally long are `L₀ h i / Σ h`; they last `L₀ / Σ h` rounds, as long as one
ledger that pays all the charges; and under every split some subsystem lasts no longer. -/
theorem equal_lifetimes (I : Finset κ) (hI : I.Nonempty) {h : κ → ℝ} (hh : ∀ i ∈ I, 0 < h i) {L₀ : ℝ} :
    (∀ L : κ → ℝ, ∑ i ∈ I, L i = L₀ → ((∃ τ, ∀ i ∈ I, L i / h i = τ) ↔ ∀ i ∈ I, L i = L₀ * h i / ∑ j ∈ I, h j)) ∧
      (∑ i ∈ I, L₀ * h i / ∑ j ∈ I, h j = L₀) ∧
      (∀ i ∈ I, L₀ * h i / (∑ j ∈ I, h j) / h i = L₀ / ∑ j ∈ I, h j) ∧
      ∀ L : κ → ℝ, ∑ i ∈ I, L i ≤ L₀ → ∃ i ∈ I, L i / h i ≤ L₀ / ∑ j ∈ I, h j := by
  sorry

end Split

/-! ## 6. Splitting the allowance for rounds of service (Proposition 5.9(c)) -/

section Lifetimes
variable {κ : Type*}

/-- (definition) **The rounds of service of Proposition 8.9, read as a real number**: with the charge `C ζ^t` in round
`t` against an allowance `L`, `ln(1 + (ζ − 1) L/C) / ln ζ`. `lifetime_whole` shows that its whole part is the number
of rounds that fit. -/
noncomputable def lifetime (C ζ L : ℝ) : ℝ := Real.log (1 + (ζ - 1) * L / C) / Real.log ζ

/-- (helper) The threshold of a falling charge: below `C/(1 − ζ)` the number under the logarithm is positive. -/
theorem below_threshold {C ζ L : ℝ} (hC : 0 < C) (hζ1 : ζ < 1) :
    0 < 1 + (ζ - 1) * L / C ↔ L < C / (1 - ζ) := by
  sorry

/-- **The rounds that fit (Propositions 5.9(c) and 8.9).** For `C > 0` and an allowance `L ≥ 0`, `T` rounds of charges
`C ζ^t` fit within `L` exactly when `T` is at most `lifetime C ζ L`: for charges that grow, `ζ > 1`, at every `L`; for
charges that fall, `0 ≤ ζ < 1`, at every `L` below `C/(1 − ζ)`. From `C/(1 − ζ)` on, a falling charge is served for
good, and below it not. -/
theorem lifetime_whole {C ζ L : ℝ} (hC : 0 < C) (hL : 0 ≤ L) :
    (1 < ζ → ∀ T : ℕ, ∑ t ∈ range T, C * ζ ^ t ≤ L ↔ (T : ℝ) ≤ lifetime C ζ L) ∧
      (0 ≤ ζ → ζ < 1 →
        (L < C / (1 - ζ) → ∀ T : ℕ, ∑ t ∈ range T, C * ζ ^ t ≤ L ↔ (T : ℝ) ≤ lifetime C ζ L) ∧
          ((∀ T : ℕ, ∑ t ∈ range T, C * ζ ^ t ≤ L) ↔ C / (1 - ζ) ≤ L)) := by
  sorry

/-- (helper) The logarithm is concave. -/
theorem log_mix {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log u + b * Real.log v ≤ Real.log (a * u + b * v) := by
  sorry

/-- (helper) No allowance, no rounds. -/
theorem lifetime_zero (C ζ : ℝ) : lifetime C ζ 0 = 0 := by
  sorry

/-- **Charges that grow give concave rounds (Proposition 5.9(c)).** For `C > 0` and `ζ > 1`, the rounds are concave in
the allowance `L ≥ 0`, and one more unit of allowance buys them at the rate `(ζ − 1) / ((C + (ζ − 1) L) ln ζ) > 0`. -/
theorem lifetime_growing {C ζ : ℝ} (hC : 0 < C) (hζ : 1 < ζ) :
    ConcaveOn ℝ (Set.Ici 0) (lifetime C ζ) ∧
      ∀ L, 0 ≤ L → HasDerivWithinAt (lifetime C ζ) ((ζ - 1) / ((C + (ζ - 1) * L) * Real.log ζ)) (Set.Ici 0) L ∧
        0 < (ζ - 1) / ((C + (ζ - 1) * L) * Real.log ζ) := by
  sorry

/-- **Growing charges: the split equalizes the marginal rounds (Proposition 5.9(c)).** Let each subsystem's charge be
`C i ζ i^t` with `C i > 0` and `ζ i > 1`. A split of `L₀` at which one more unit of allowance buys the same rate of
rounds `Λ` in every subsystem that has a share, and no more in one that has none, buys the most rounds in all. -/
theorem growing_split (I : Finset κ) {C ζ Lstar : κ → ℝ} {L₀ Λ : ℝ} (hΛ : 0 ≤ Λ) (hC : ∀ i ∈ I, 0 < C i)
    (hζ : ∀ i ∈ I, 1 < ζ i) (hpos : ∀ i ∈ I, 0 ≤ Lstar i) (hsum : ∑ i ∈ I, Lstar i = L₀)
    (h1 : ∀ i ∈ I, 0 < Lstar i → (ζ i - 1) / ((C i + (ζ i - 1) * Lstar i) * Real.log (ζ i)) = Λ)
    (h2 : ∀ i ∈ I, Lstar i = 0 → (ζ i - 1) / ((C i + (ζ i - 1) * Lstar i) * Real.log (ζ i)) ≤ Λ)
    (L : κ → ℝ) (hL : ∀ i ∈ I, 0 ≤ L i) (hLs : ∑ i ∈ I, L i ≤ L₀) :
    ∑ i ∈ I, lifetime (C i) (ζ i) (L i) ≤ ∑ i ∈ I, lifetime (C i) (ζ i) (Lstar i) := by
  sorry

/-- **Charges that fall give convex rounds (Proposition 5.9(c)).** For `C > 0` and `0 ≤ ζ < 1`, below the allowance
`C/(1 − ζ)` that serves for good the rounds are convex in the allowance, and at least `0`. -/
theorem lifetime_falling {C ζ : ℝ} (hC : 0 < C) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    ConvexOn ℝ (Set.Ico 0 (C / (1 - ζ))) (lifetime C ζ) ∧ ∀ L ∈ Set.Ico 0 (C / (1 - ζ)), 0 ≤ lifetime C ζ L := by
  sorry

/-- **Convex values make the split a corner (Proposition 5.9(c)).** Let each `V i` be convex on allowances from `0` to
`R`, with `V i 0 = 0` and `V i R ≥ 0`. Giving all of `R` to a subsystem `j` with the largest `V j R` is at least as
good as any split of `R`; and so in whole rounds: the whole parts of any split's values add up to at most the whole
part of `V j R`. -/
theorem corner_optimal (I : Finset κ) (hI : I.Nonempty) (V : κ → ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hV : ∀ i ∈ I, ConvexOn ℝ (Set.Icc 0 R) (V i)) (h0 : ∀ i ∈ I, V i 0 = 0) (hpos : ∀ i ∈ I, 0 ≤ V i R) :
    ∃ j ∈ I, ∀ L : κ → ℝ, (∀ i ∈ I, 0 ≤ L i) → ∑ i ∈ I, L i ≤ R →
      ∑ i ∈ I, V i (L i) ≤ V j R ∧ ∑ i ∈ I, ⌊V i (L i)⌋ ≤ ⌊V j R⌋ := by
  sorry

/-- **Falling charges: one subsystem up to its threshold before the next (Proposition 5.9(c)).** Each subsystem's
charge is `C i ζ i^t`, with `C i > 0` and `0 ≤ ζ i < 1`, and is served for good from the threshold `θ i = C i / (1 − ζ
i)` on. Take any split of `L₀`, let `G` be the subsystems that it serves for good, and suppose some are left. Put
those of `G` at their thresholds, which leaves `R`, at least what the split gives to the rest. Either `R` reaches the
threshold of one of the rest, which can then be served for good too; or all of `R` is best given to one subsystem `j`
of the rest: that buys at least as many rounds as the split does for the rest together, in real numbers and in whole
rounds. -/
theorem falling_split [DecidableEq κ] (I : Finset κ) {C ζ L : κ → ℝ} {L₀ : ℝ} (hC : ∀ i ∈ I, 0 < C i)
    (hζ0 : ∀ i ∈ I, 0 ≤ ζ i) (hζ1 : ∀ i ∈ I, ζ i < 1) (hL : ∀ i ∈ I, 0 ≤ L i) (hLs : ∑ i ∈ I, L i ≤ L₀)
    {G : Finset κ} (hGI : G ⊆ I) (hG : ∀ i ∈ I, i ∈ G ↔ C i / (1 - ζ i) ≤ L i) (hne : (I \ G).Nonempty) :
    let R := L₀ - ∑ i ∈ G, C i / (1 - ζ i)
    ∑ i ∈ I \ G, L i ≤ R ∧
      ((∃ j ∈ I \ G, C j / (1 - ζ j) ≤ R) ∨
        ∃ j ∈ I \ G, R < C j / (1 - ζ j) ∧
          ∑ i ∈ I \ G, lifetime (C i) (ζ i) (L i) ≤ lifetime (C j) (ζ j) R ∧
            ∑ i ∈ I \ G, ⌊lifetime (C i) (ζ i) (L i)⌋ ≤ ⌊lifetime (C j) (ζ j) R⌋) := by
  sorry

end Lifetimes

/-! ## 7. Values that are not concave (Proposition 5.9(d)) -/

section NotConcave
open scoped Pointwise

/-- (definition) What a subsystem reports: its frontier of value against allowance, over the finitely many options
`F`, an option `σ` taking the allowance `c σ` and giving the value `v σ`. Less allowance and more value are better. -/
def report {α : Type*} (F : Finset α) (c v : α → ℝ) : Set (ℝ × ℝᵒᵈ) :=
  Decompose.front ((fun σ => (c σ, OrderDual.toDual (v σ))) '' (F : Set α))

/-- (helper) The frontier of a sum may be taken from the frontiers of its parts. -/
theorem front_sum_fronts {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] (l : List (Set M))
    (hl : ∀ A ∈ l, A.Finite) : Decompose.front (l.map Decompose.front).sum = Decompose.front l.sum := by
  sorry

/-- **The best split is read off the merged frontiers (Proposition 5.9(d)).** Each subsystem `i` has finitely many
options `F i`, an option taking an allowance and giving a value, and reports its frontier. Merge the reports, one
after another. Every point of the merged frontier is the total allowance and the total value of some choice of an
option for each subsystem; and for every choice within `L₀` some point of the merged frontier within `L₀` has at least
its value. So the point of greatest value within `L₀` is the best split, with nothing asked of the values. -/
theorem best_split_merged {κ α : Type*} [Nonempty α] (I : Finset κ) (F : κ → Finset α) (c v : κ → α → ℝ) (L₀ : ℝ) :
    let M := Decompose.mergeAll (I.toList.map fun i => report (F i) (c i) (v i))
    (∀ p ∈ M, ∃ σ : κ → α, (∀ i ∈ I, σ i ∈ F i) ∧ ∑ i ∈ I, c i (σ i) = p.1 ∧
        ∑ i ∈ I, v i (σ i) = OrderDual.ofDual p.2) ∧
      ∀ σ : κ → α, (∀ i ∈ I, σ i ∈ F i) → ∑ i ∈ I, c i (σ i) ≤ L₀ →
        ∃ p ∈ M, p.1 ≤ L₀ ∧ ∑ i ∈ I, v i (σ i) ≤ OrderDual.ofDual p.2 := by
  sorry

variable {α : Type*} {F : Finset α} {c : α → ℝ}

/-- (definition) **The concave hull of a subsystem's value** at the allowance `L`: the greatest average value over
lotteries of its options whose average allowance is within `L`. -/
noncomputable def valueHull (F : Finset α) (c v : α → ℝ) (L : ℝ) : ℝ := -hull F c (fun σ => -v σ) L

/-- (definition) **Adjacent vertices** of a hull: two vertices with none between. -/
def Adjacent (F : Finset α) (c Φ : α → ℝ) (x y : ℝ) : Prop :=
  x < y ∧ Vertex F c Φ x ∧ Vertex F c Φ y ∧ ∀ t ∈ Set.Ioo x y, ¬Vertex F c Φ t

/-- (helper) Two options that one price supports have no vertex strictly between them. -/
theorem no_vertex_between {Φ : α → ℝ} {υ : ℝ} {a b : α} (hυ : 0 ≤ υ) (ha : Supported F c Φ υ a)
    (hb : Supported F c Φ υ b) : ∀ t ∈ Set.Ioo (c a) (c b), ¬Vertex F c Φ t := by
  sorry

/-- (helper) At each price, the supported options of least and of greatest allowance are at vertices, with no vertex
between. -/
theorem ends_of_price (hF : F.Nonempty) (Φ : α → ℝ) {υ : ℝ} (hυ : 0 ≤ υ) :
    ∃ a b, Supported F c Φ υ a ∧ Supported F c Φ υ b ∧ (∀ σ, Supported F c Φ υ σ → c a ≤ c σ ∧ c σ ≤ c b) ∧
      Vertex F c Φ (c a) ∧ (0 < υ → Vertex F c Φ (c b)) := by
  sorry

variable {κ : Type*} [Fintype κ]

/-- (helper) A choice for all subsystems that a price supports is, subsystem by subsystem, one that it supports. -/
theorem supported_parts [DecidableEq κ] {F : κ → Finset α} {c Φ : κ → α → ℝ} {υ : ℝ} {a : κ → α}
    (ha : Supported (Fintype.piFinset F) (fun σ => ∑ i, c i (σ i)) (fun σ => ∑ i, Φ i (σ i)) υ a) (i : κ) :
    Supported (F i) (c i) (Φ i) υ (a i) := by
  sorry

/-- **The rule of (b) on the concave hulls (Proposition 5.9(d)).** Each subsystem `i` has finitely many options `F i`,
an option `σ` taking the allowance `c i σ` and giving the value `v i σ`, and some choice of one option each is within
`L₀`. Then there is a price `Λ ≥ 0` of the allowance, the same in every subsystem, and a choice `σ` of one option
each, within `L₀`, such that every `σ i` gives the most value less `Λ` times its allowance and lies at a vertex of its
subsystem's concave hull, and such that no split of `L₀` over the concave hulls, and so no split over the values
themselves, gives more than its total value by more than `Δ`. Here `Δ` is `0` or the rise in value between two
adjacent vertices of one subsystem's hull, from its `σ j` to the next. -/
theorem hull_rule (F : κ → Finset α) (c v : κ → α → ℝ) {L₀ : ℝ}
    (hfeas : ∃ σ : κ → α, (∀ i, σ i ∈ F i) ∧ ∑ i, c i (σ i) ≤ L₀) :
    ∃ Λ, 0 ≤ Λ ∧ ∃ σ : κ → α, ∑ i, c i (σ i) ≤ L₀ ∧
      (∀ i, σ i ∈ F i ∧ (∀ ρ ∈ F i, v i ρ - Λ * c i ρ ≤ v i (σ i) - Λ * c i (σ i)) ∧
        Vertex (F i) (c i) (fun ρ => -v i ρ) (c i (σ i))) ∧
      ∃ Δ, (Δ = 0 ∨ ∃ j, ∃ b ∈ F j, Adjacent (F j) (c j) (fun ρ => -v j ρ) (c j (σ j)) (c j b) ∧
          Δ = v j b - v j (σ j)) ∧
        (∀ L : κ → ℝ, (∀ i, L i ∈ budgets (F i) (c i)) → ∑ i, L i ≤ L₀ →
          ∑ i, valueHull (F i) (c i) (v i) (L i) ≤ ∑ i, v i (σ i) + Δ) ∧
        ∀ ρ : κ → α, (∀ i, ρ i ∈ F i) → ∑ i, c i (ρ i) ≤ L₀ → ∑ i, v i (ρ i) ≤ ∑ i, v i (σ i) + Δ := by
  sorry

/-- **Under growing charges, adjacent vertices differ by one round (Proposition 5.9(d)).** Let the options be `0` to
`N` whole rounds, `T` rounds taking the allowance `∑_{t<T} h t`, with charges `h t > 0` that grow each round. Every
number of rounds is at a vertex of the hull of rounds against allowance, and so adjacent vertices differ by one round.
-/
theorem growing_vertices {h : ℕ → ℝ} (h0 : 0 < h 0) (hgrow : StrictMono h) (N : ℕ) :
    let c : ℕ → ℝ := fun T => ∑ t ∈ range T, h t
    (∀ T ∈ range (N + 1), Vertex (range (N + 1)) c (fun T => -(T : ℝ)) (c T)) ∧
      ∀ T ∈ range (N + 1), ∀ T' ∈ range (N + 1),
        Adjacent (range (N + 1)) c (fun T => -(T : ℝ)) (c T) (c T') → T' = T + 1 := by
  sorry

/-- **Growing charges in whole rounds: the rule loses at most one round (Proposition 5.9(c), (d)).** Subsystem `i`
charges `h i t > 0` in round `t`, more each round. There is a price `Λ ≥ 0` of the allowance, and there are whole
numbers of rounds `T i` whose charges fit `L₀ ≥ 0`, each the most rounds less `Λ` times their charges for its
subsystem, such that no whole numbers of rounds whose charges fit `L₀` add up to more than one round more. -/
theorem growing_rounds_lose_one {h : κ → ℕ → ℝ} (h0 : ∀ i, 0 < h i 0) (hgrow : ∀ i, StrictMono (h i)) {L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) :
    ∃ Λ, 0 ≤ Λ ∧ ∃ T : κ → ℕ, ∑ i, ∑ t ∈ range (T i), h i t ≤ L₀ ∧
      (∀ i, ∀ S : ℕ, ∑ t ∈ range S, h i t ≤ L₀ →
        (S : ℝ) - Λ * ∑ t ∈ range S, h i t ≤ T i - Λ * ∑ t ∈ range (T i), h i t) ∧
      ∀ S : κ → ℕ, ∑ i, ∑ t ∈ range (S i), h i t ≤ L₀ → ∑ i, S i ≤ ∑ i, T i + 1 := by
  sorry

end NotConcave

/-! ## 8. Moving allowance that is unspent (Proposition 5.9(e)) -/

section Moving
open MeasureTheory
open scoped ENNReal NNReal

variable {Ω ι : Type*}

/-- **An allotment chosen on the certificate's own information is covered (Proposition 5.9(e)).** Let `H x` be the
harm event of a round at the allotment `x`, larger at a larger one, and let the certificate cover each allotment fixed
in advance on the information `𝓕`: on every event `A` that `𝓕` contains, the harm while the certificate `G` holds has
chance at most `x μ(A)`, which is to say its chance given `𝓕` is at most `x`. Then an allotment `a` that depends on
the path, and is measurable in `𝓕`, is covered too: on every such `A` the harm has chance at most the mean of `a` over
`A`. -/
theorem chosen_allotment_covered {𝓕 mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h𝓕 : 𝓕 ≤ mΩ) {H : ℝ≥0 → Set Ω} {G : Set Ω} (hH : Monotone H)
    (hcert : ∀ x A, MeasurableSet[𝓕] A → μ (A ∩ (H x ∩ G)) ≤ x * μ A) {a : Ω → ℝ≥0} (ha : Measurable[𝓕] a)
    {A : Set Ω} (hA : MeasurableSet[𝓕] A) :
    μ (A ∩ ({ω | ω ∈ H (a ω)} ∩ G)) ≤ ∫⁻ ω in A, a ω ∂μ := by
  sorry

/-- (definition) **The unspent balance of ledger `i`** at the start of round `t`. It starts at its allowance `L i`. In
round `t` it gives the amounts `mv i j t`, receives the amounts `mv j i t`, and then spends what its rule says, at
most what it then holds. Spent allowance is gone; nothing puts it back. -/
noncomputable def balance (I : Finset ι) (L : ι → ℝ≥0) (mv : ι → ι → ℕ → Ω → ℝ≥0)
    (rule : ι → ℕ → ℝ≥0 → Ω → ℝ≥0) (i : ι) : ℕ → Ω → ℝ≥0
  | 0, _ => L i
  | t + 1, ω =>
    let held := balance I L mv rule i t ω - ∑ j ∈ I, mv i j t ω + ∑ j ∈ I, mv j i t ω
    held - min (rule i t held ω) held

/-- (definition) What ledger `i` holds in round `t`, after the moves of that round. -/
noncomputable def held (I : Finset ι) (L : ι → ℝ≥0) (mv : ι → ι → ℕ → Ω → ℝ≥0) (rule : ι → ℕ → ℝ≥0 → Ω → ℝ≥0)
    (i : ι) (t : ℕ) (ω : Ω) : ℝ≥0 :=
  balance I L mv rule i t ω - ∑ j ∈ I, mv i j t ω + ∑ j ∈ I, mv j i t ω

/-- (definition) **The allotment of ledger `i` in round `t`**: what its rule says, at most what it holds. -/
noncomputable def allotment (I : Finset ι) (L : ι → ℝ≥0) (mv : ι → ι → ℕ → Ω → ℝ≥0)
    (rule : ι → ℕ → ℝ≥0 → Ω → ℝ≥0) (i : ι) (t : ℕ) (ω : Ω) : ℝ≥0 :=
  min (rule i t (held I L mv rule i t ω) ω) (held I L mv rule i t ω)

variable {I : Finset ι} {L : ι → ℝ≥0} {mv : ι → ι → ℕ → Ω → ℝ≥0} {rule : ι → ℕ → ℝ≥0 → Ω → ℝ≥0}

/-- **Moving unspent allowance leaves the joint spend unchanged (Proposition 5.9(e)).** If every ledger gives only
from its unspent balance, then on every path all the ledgers' allotments over `T` rounds, and what is left, add up to
what the ledgers were given at the start. -/
theorem moves_keep_total {T : ℕ} {ω : Ω}
    (hgive : ∀ i ∈ I, ∀ t < T, ∑ j ∈ I, mv i j t ω ≤ balance I L mv rule i t ω) :
    ∑ i ∈ I, ∑ t ∈ range T, allotment I L mv rule i t ω + ∑ i ∈ I, balance I L mv rule i T ω = ∑ i ∈ I, L i := by
  sorry

/-- (helper) A rule read at an amount that may be read gives an amount that may be read. -/
theorem rule_measurable [MeasurableSpace Ω] {r : ℝ≥0 → Ω → ℝ≥0} {f : Ω → ℝ≥0}
    (hr : Measurable (Function.uncurry r)) (hf : Measurable f) : Measurable fun ω => r (f ω) ω := by
  sorry

/-- **Allotments stay measurable in the ledger's own information (Proposition 5.9(e)).** Let ledger `i`'s information
`𝓕 t` grow with `t`, let its rule read only that information and what the ledger holds, and let every amount that it
gives or receives in round `t` be measurable in `𝓕 t`, as an amount fixed in advance is. Then so are its balance and
its allotment in every round. -/
theorem allotment_measurable {𝓕 : ℕ → MeasurableSpace Ω} (hmono : Monotone 𝓕) {i : ι}
    (hrule : ∀ t, @Measurable _ _ (@Prod.instMeasurableSpace _ _ _ (𝓕 t)) _ (Function.uncurry (rule i t)))
    (hgive : ∀ j ∈ I, ∀ t, Measurable[𝓕 t] (mv i j t)) (hget : ∀ j ∈ I, ∀ t, Measurable[𝓕 t] (mv j i t)) (t : ℕ) :
    Measurable[𝓕 t] (balance I L mv rule i t) ∧ Measurable[𝓕 t] (allotment I L mv rule i t) := by
  sorry

/-- **Allowance that is unspent may be moved (Proposition 5.9(e)).** Finitely many ledgers `i ∈ I` start with
allowances that add up to at most `L₀`. Ledger `i`'s information `𝓕 i t` grows with `t`. Its harm event in round `t`
at the allotment `x` is `H i t x`, larger at a larger one, and its certificate covers every allotment fixed in
advance, on its own information. In every round, ledgers give one another amounts from their unspent balances, each
amount measurable both in the giver's information and in the receiver's; then each allots what its rule says, on its
own information and what it holds. If every severe harm of a round is charged by some ledger at its allotment, the
certificates fall and stay fallen, and the chance that one has failed by `T` is at most `δ`, then the chance of a
severe harm by `T` is at most `δ + L₀`: Proposition 5.8 holds as if nothing had been moved. -/
theorem moved_allowance_safe {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℕ)
    (𝓕 : ι → ℕ → MeasurableSpace Ω) (h𝓕 : ∀ i t, 𝓕 i t ≤ mΩ) (hmono : ∀ i, Monotone (𝓕 i))
    (harm : ℕ → Set Ω) (G : ι → ℕ → Set Ω) (H : ι → ℕ → ℝ≥0 → Set Ω) (δ : ℝ≥0∞) (L₀ : ℝ≥0)
    (hL : ∑ i ∈ I, L i ≤ L₀) (hH : ∀ i ∈ I, ∀ t < T, Monotone (H i t))
    (hcert : ∀ i ∈ I, ∀ t < T, ∀ x A, MeasurableSet[𝓕 i t] A → μ (A ∩ (H i t x ∩ G i t)) ≤ x * μ A)
    (hrule : ∀ i ∈ I, ∀ t, @Measurable _ _ (@Prod.instMeasurableSpace _ _ _ (𝓕 i t)) _ (Function.uncurry (rule i t)))
    (hmv : ∀ i ∈ I, ∀ j ∈ I, ∀ t, Measurable[𝓕 i t] (mv i j t) ∧ Measurable[𝓕 j t] (mv i j t))
    (hunspent : ∀ i ∈ I, ∀ t < T, ∀ ω, ∑ j ∈ I, mv i j t ω ≤ balance I L mv rule i t ω)
    (hattr : ∀ t < T, harm (t + 1) ⊆ ⋃ i ∈ I, {ω | ω ∈ H i t (allotment I L mv rule i t ω)})
    (hF : Decompose.Falls I T G) (hG : Decompose.Certs μ I T G δ) :
    μ (⋃ t ∈ range T, harm (t + 1)) ≤ δ + L₀ := by
  sorry

/-- **Moved by amounts fixed in advance (Proposition 5.9(e)).** An amount fixed in advance is measurable in every
ledger's information, so `moved_allowance_safe` holds for it. -/
theorem moved_on_schedule_safe {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℕ)
    (𝓕 : ι → ℕ → MeasurableSpace Ω) (h𝓕 : ∀ i t, 𝓕 i t ≤ mΩ) (hmono : ∀ i, Monotone (𝓕 i)) (move : ι → ι → ℕ → ℝ≥0)
    (harm : ℕ → Set Ω) (G : ι → ℕ → Set Ω) (H : ι → ℕ → ℝ≥0 → Set Ω) (δ : ℝ≥0∞) (L₀ : ℝ≥0)
    (hL : ∑ i ∈ I, L i ≤ L₀) (hH : ∀ i ∈ I, ∀ t < T, Monotone (H i t))
    (hcert : ∀ i ∈ I, ∀ t < T, ∀ x A, MeasurableSet[𝓕 i t] A → μ (A ∩ (H i t x ∩ G i t)) ≤ x * μ A)
    (hrule : ∀ i ∈ I, ∀ t, @Measurable _ _ (@Prod.instMeasurableSpace _ _ _ (𝓕 i t)) _ (Function.uncurry (rule i t)))
    (hunspent : ∀ i ∈ I, ∀ t < T, ∀ ω, ∑ j ∈ I, move i j t ≤ balance I L (fun i j t _ => move i j t) rule i t ω)
    (hattr : ∀ t < T, harm (t + 1) ⊆
      ⋃ i ∈ I, {ω | ω ∈ H i t (allotment I L (fun i j t _ => move i j t) rule i t ω)})
    (hF : Decompose.Falls I T G) (hG : Decompose.Certs μ I T G δ) :
    μ (⋃ t ∈ range T, harm (t + 1)) ≤ δ + L₀ := by
  sorry

end Moving

/-! ## 9. Allowance moved on information that the receiver lacks (Proposition 5.9(e)) -/

section Private

/-- (definition) A path of the example of Proposition 5.9(e): whether the hidden state is bad in each of `T` rounds, and
whether the harm comes when the receiver spends in a bad state. -/
abbrev HiddenPath (T : ℕ) : Type := (Fin T → Bool) × Bool

/-- (definition) The chance of a path: the state is bad with chance `p` each round, independently, and the harm comes
with chance `q` when the receiver spends in a bad state. -/
def pathChance {T : ℕ} (p q : ℝ) (ω : HiddenPath T) : ℝ :=
  (∏ t, if ω.1 t = true then p else 1 - p) * if ω.2 = true then q else 1 - q

/-- (definition) Round `t` is the first bad round. -/
def FirstBad {T : ℕ} (ω : HiddenPath T) (t : Fin T) : Prop := ω.1 t = true ∧ ∀ s < t, ω.1 s = false

/-- (helper) `FirstBad` is decidable. -/
instance {T : ℕ} (ω : HiddenPath T) (t : Fin T) : Decidable (FirstBad ω t) := by
  unfold FirstBad; infer_instance

/-- (helper) A sum over paths of a product over rounds, with the last coin. -/
theorem sum_paths {T : ℕ} (f : Fin T → Bool → ℝ) (g : Bool → ℝ) :
    ∑ ω : HiddenPath T, (∏ t, f t (ω.1 t)) * g ω.2 = (∏ t, (f t true + f t false)) * (g true + g false) := by
  sorry

/-- (helper) The chances of the paths add up to `1`. -/
theorem pathChance_total (T : ℕ) (p q : ℝ) : ∑ ω : HiddenPath T, pathChance p q ω = 1 := by
  sorry

/-- (helper) The chance that some round is bad and the coin is up. -/
theorem some_bad_chance (T : ℕ) (p q : ℝ) :
    ∑ ω : HiddenPath T, (if (∃ t, ω.1 t = true) ∧ ω.2 = true then pathChance p q ω else 0) =
      (1 - (1 - p) ^ T) * q := by
  sorry

/-- (helper) Some round is the first bad one exactly when some round is bad. -/
theorem exists_firstBad {T : ℕ} (ω : HiddenPath T) : (∃ t, FirstBad ω t) ↔ ∃ t, ω.1 t = true := by
  sorry

/-- (helper) There is at most one first bad round. -/
theorem firstBad_unique {T : ℕ} {ω : HiddenPath T} {s t : Fin T} (hs : FirstBad ω s) (ht : FirstBad ω t) : s = t := by
  sorry

/-- **Moved on information that the receiver's certificate does not condition on, allowance can multiply the harm
(Proposition 5.9(e)).** A hidden state is bad with chance `p` each round, independently, `0 < p ≤ 1`. The giver sees
it; the receiver does not, and its escape chance is `1` in the bad state and `0` otherwise, so that its certified rate
is `p`. At the first bad round the giver hands over its unspent `L ≥ 0`, and the receiver spends it at once, on an
exposure that does harm in a bad state with chance `min(1, L/p)`. - On every path the receiver allots at most `L`. -
The chances of the paths are at least `0` and add up to `1`. - The first bad round is round `t` (counted from `0`) and
the harm comes there with chance `p (1 − p)^t min(1, L/p)`. - So the chance of a harm in `T` rounds is `(1 − (1 −
p)^T) min(1, L/p)`, against `L` charged. - Spent at a round `t` fixed in advance, the same amount brings a harm with
chance `p min(1, L/p) ≤ L`, as charged, and exactly `L` when `L ≤ p`. -/
theorem private_move {T : ℕ} {p L : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hL : 0 ≤ L) :
    let q := min 1 (L / p)
    (∀ ω : HiddenPath T, ∑ t, (if FirstBad ω t then L else 0) ≤ L) ∧
      ((∀ ω : HiddenPath T, 0 ≤ pathChance p q ω) ∧ ∑ ω : HiddenPath T, pathChance p q ω = 1) ∧
      (∀ t : Fin T, ∑ ω : HiddenPath T, (if FirstBad ω t ∧ ω.2 = true then pathChance p q ω else 0) =
        p * (1 - p) ^ (t : ℕ) * q) ∧
      ∑ ω : HiddenPath T, (if (∃ t, FirstBad ω t) ∧ ω.2 = true then pathChance p q ω else 0) =
        (1 - (1 - p) ^ T) * q ∧
      ∀ t : Fin T, ∑ ω : HiddenPath T, (if ω.1 t = true ∧ ω.2 = true then pathChance p q ω else 0) = p * q ∧
        p * q ≤ L ∧ (L ≤ p → p * q = L) := by
  sorry

end Private

end Veil.ScheduleRest
