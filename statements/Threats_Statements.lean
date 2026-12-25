/-
veil: the procedure selected, the cap owed, changes counted from the settlement, access before intake, and equal laws
of observation (Propositions 5.6, 12.16, 12.17, S10.6 and the remark after Proposition 4.2). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Threats.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
Every quantity is a rational number, or a natural number in the kernel's units; laws are finite and given by their
weights, so no probability theory is needed.
Proposition 5.6: the chance `F` that an assignment of cases to procedures fails is at most the sum of the procedures'
rates, and at most the average of bounds on the selected procedure's failure given each observed value of positive
chance; rates on the whole population alone do not bound it: whenever `K·r ≤ 1`, `K` procedures each of rate `r` can
be assigned so that `F = K·r`.
Proposition 12.16: with `K` = `Veil.Kernel.capCost`, or any nondecreasing cost, every cap below the largest that fits
passes the kernel's check; a cap is owed exactly when it passes and serves every party `min (D p) θ_K`; a cap that
passes and is not owed serves the party with the largest demand at least one unit less than it is owed.
Proposition 12.17: a test of each version against the one before admits a fall that grows with the number of
versions; a test against the last settlement keeps every version within `G` of its settlement, and the falls approved
explicitly cover the net fall less `G`. Version `0` counts as a settlement whether or not `S 0` holds, since
`Nat.findGreatest` returns `0` when no version from `1` to `i` is a settlement.
Proposition S10.6: access is the share that reaches intake times the rate among applicants, so bounds on both factors
bound it; the rate among applicants alone bounds it by nothing, and can rise in every group while access falls.
Section 4: where the harmful and the useful requests of a class have the same law of what a gate observes, every
randomized gate passes the same share of the class's harmful mass as it serves of its useful mass.
-/
import Mathlib
import Veil.Kernel

open scoped BigOperators
open Finset

namespace Veil.Threats

/-! ### Proposition 5.6 (the procedure actually selected) -/

/-- The chance that the assignment fails: cases `x` of weight `P x`, observed as `o x`, assigned to procedure
`π (o x)` among `K`, where `f k x` says whether procedure `k` fails on `x`: `F = Σ_x P x · f_{π(o x)}(x)`. -/
def failChance {X O : Type*} [Fintype X] {K : ℕ} (P : X → ℚ) (o : X → O) (π : O → Fin K)
    (f : Fin K → X → Bool) : ℚ :=
  ∑ x, P x * (if f (π (o x)) x then 1 else 0)

/-- Procedure `k`'s rate on the whole population, `Pr(f_k = 1)`. -/
def rate {X : Type*} [Fintype X] {K : ℕ} (P : X → ℚ) (f : Fin K → X → Bool) (k : Fin K) : ℚ :=
  ∑ x, P x * (if f k x then 1 else 0)

/-- The chance of the observed value `v`, `Pr(o = v)`. -/
def obsChance {X O : Type*} [Fintype X] [DecidableEq O] (P : X → ℚ) (o : X → O) (v : O) : ℚ :=
  ∑ x ∈ univ.filter (fun x => o x = v), P x

/-- The chance that the observed value is `v` and the procedure selected for `v` fails, `Pr(o = v, f_{π(v)} = 1)`;
divided by `obsChance P o v`, it is the conditional chance `Pr(f_{π(o)} = 1 | o = v)`. -/
def failOn {X O : Type*} [Fintype X] [DecidableEq O] {K : ℕ} (P : X → ℚ) (o : X → O) (π : O → Fin K)
    (f : Fin K → X → Bool) (v : O) : ℚ :=
  ∑ x ∈ univ.filter (fun x => o x = v), P x * (if f (π v) x then 1 else 0)

/-- **Proposition 5.6(2).** The assignment fails with chance at most the sum of the procedures' rates, for every
assignment `π` and every observation `o`. -/
theorem fail_le_sum {X O : Type*} [Fintype X] {K : ℕ} (P : X → ℚ) (hP : ∀ x, 0 ≤ P x) (o : X → O)
    (π : O → Fin K) (f : Fin K → X → Bool) :
    failChance P o π f ≤ ∑ k, rate P f k := by
  sorry

/-- **Proposition 5.6(3), first inequality.** If the selected procedure fails with conditional chance at most `u v`
given each observed value `v` of positive chance, `Pr(f_{π(o)} = 1 | o = v) ≤ u v`, then
`F ≤ Σ_v Pr(o = v) · u v`. -/
theorem fail_le_strata {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O] {K : ℕ} (P : X → ℚ)
    (hP : ∀ x, 0 ≤ P x) (o : X → O) (π : O → Fin K) (f : Fin K → X → Bool) (u : O → ℚ)
    (hu : ∀ v, 0 < obsChance P o v → failOn P o π f v / obsChance P o v ≤ u v) :
    failChance P o π f ≤ ∑ v, obsChance P o v * u v := by
  sorry

/-- **Proposition 5.6(3), second inequality.** With total weight `1`, `Σ_v Pr(o = v) · u v ≤ U` for every `U` at
least `u v` on every observed value `v` of positive chance (so for `U = max_v u v`). -/
theorem strata_le_max {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O] (P : X → ℚ) (hP : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (o : X → O) (u : O → ℚ) (U : ℚ) (hU : ∀ v, 0 < obsChance P o v → u v ≤ U) :
    ∑ v, obsChance P o v * u v ≤ U := by
  sorry

/-- **Proposition 5.6(3), both inequalities.** Under the bounds given each observed value of positive chance, the
assignment fails with chance at most `U`. -/
theorem fail_le_max {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O] {K : ℕ} (P : X → ℚ)
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (o : X → O) (π : O → Fin K) (f : Fin K → X → Bool) (u : O → ℚ)
    (hu : ∀ v, 0 < obsChance P o v → failOn P o π f v / obsChance P o v ≤ u v) (U : ℚ)
    (hU : ∀ v, 0 < obsChance P o v → u v ≤ U) :
    failChance P o π f ≤ U := by
  sorry

/-- **Proposition 5.6(1).** Bounds on the procedures' rates do not bound the assignment's failure by the same
number: whenever `K·r ≤ 1`, some finite law of cases, failures and assignment, observing the case itself, have every
procedure's rate equal to `r` and the assignment failing with chance `K·r`. -/
theorem rates_do_not_bound (K : ℕ) (hK : 0 < K) (r : ℚ) (hr : 0 ≤ r) (hKr : K * r ≤ 1) :
    ∃ (N : ℕ) (P : Fin N → ℚ) (π : Fin N → Fin K) (f : Fin K → Fin N → Bool),
      (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ k, rate P f k = r) ∧ failChance P id π f = K * r := by
  sorry

/-- **Proposition 5.6, the worked example.** `100` equally likely cases, two procedures, procedure `k` failing on case
`k` alone: both rates are `1/100`; the assignment that sends case `0` to procedure `0` and every other case to
procedure `1` fails with chance `2/100`, the assignment that ignores the observation with `1/100`, and part 2 gives
`2/100`. -/
theorem worked_assignment :
    let P : Fin 100 → ℚ := fun _ => 1 / 100
    let f : Fin 2 → Fin 100 → Bool := fun k x => decide (x.val = k.val)
    let send : Fin 100 → Fin 2 := fun x => if x.val = 0 then 0 else 1
    let ignore : Fin 100 → Fin 2 := fun _ => 0
    rate P f 0 = 1 / 100 ∧ rate P f 1 = 1 / 100 ∧ failChance P id send f = 2 / 100 ∧
      failChance P id ignore f = 1 / 100 ∧ ∑ k, rate P f k = 2 / 100 := by
  sorry

/-! ### Proposition 12.16 (the cap owed) -/

open Veil.Kernel (Params capCost step State)

/-- The largest stated demand, `D̄ = max_p D_p` (`0` when there are no parties). -/
def maxDemand {ι : Type*} [Fintype ι] (D : ι → ℕ) : ℕ := Finset.univ.sup D

/-- `θ_K` for a cost `K` of the cap: the largest `θ ≤ D̄` with `K θ ≤ a` (`0` if there is none). -/
def owedCapOf {ι : Type*} [Fintype ι] (K : ℕ → ℕ) (a : ℕ) (D : ι → ℕ) : ℕ :=
  Nat.findGreatest (fun t => K t ≤ a) (maxDemand D)

/-- A cap `θ` is owed under a cost `K` when it fits the allotment and either reaches the largest demand or the next
unit does not fit. -/
def OwedOf {ι : Type*} [Fintype ι] (K : ℕ → ℕ) (a : ℕ) (D : ι → ℕ) (θ : ℕ) : Prop :=
  K θ ≤ a ∧ (maxDemand D ≤ θ ∨ a < K (θ + 1))

/-- `θ_K` for the kernel's cost `capCost`. -/
def owedCap {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) : ℕ :=
  owedCapOf (fun t => capCost P t D) a D

/-- A cap owed under the kernel's cost `capCost`. -/
def Owed {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) (θ : ℕ) : Prop :=
  OwedOf (fun t => capCost P t D) a D θ

/-- **Proposition 12.16(1), any nondecreasing cost.** `θ_K` fits when `K 0` does, and so does every cap below it. -/
theorem fits_below_of_monotone {ι : Type*} [Fintype ι] (K : ℕ → ℕ) (hK : Monotone K) (a : ℕ) (hK0 : K 0 ≤ a)
    (D : ι → ℕ) {θ : ℕ} (h : θ ≤ owedCapOf K a D) : K θ ≤ a := by
  sorry

/-- **Proposition 12.16(3), any cost.** A cap that fits and is not owed is below `D̄` and below `θ_K`, and serves
every party with the largest demand at least one unit less than `θ_K` serves it. -/
theorem short_cap_of_cost {ι : Type*} [Fintype ι] (K : ℕ → ℕ) (a : ℕ) (D : ι → ℕ) {θ : ℕ} (hfit : K θ ≤ a)
    (hno : ¬ OwedOf K a D θ) :
    θ < maxDemand D ∧ θ < owedCapOf K a D ∧
      ∀ p, D p = maxDemand D → min (D p) θ + 1 ≤ min (D p) (owedCapOf K a D) := by
  sorry

/-- **Proposition 12.16(2), any nondecreasing cost.** A cap is owed exactly when it fits and serves every party
`min (D p) θ_K`. -/
theorem owed_iff_of_monotone {ι : Type*} [Fintype ι] (K : ℕ → ℕ) (hK : Monotone K) (a : ℕ) (D : ι → ℕ) (θ : ℕ) :
    OwedOf K a D θ ↔ K θ ≤ a ∧ ∀ p, min (D p) θ = min (D p) (owedCapOf K a D) := by
  sorry

/-- **Proposition 12.16(1).** The kernel's cost `capCost` is nondecreasing in the cap. -/
theorem capCost_mono {n : ℕ} (P : Params n) (D : Fin n → ℕ) : Monotone (fun θ => capCost P θ D) := by
  sorry

/-- `capCost P 0 D = 0`, so `θ_K` exists. -/
theorem capCost_zero {n : ℕ} (P : Params n) (D : Fin n → ℕ) : capCost P 0 D = 0 := by
  sorry

/-- **Proposition 12.16(1).** `θ_K` fits the allotment. -/
theorem owedCap_fits {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) : capCost P (owedCap P a D) D ≤ a := by
  sorry

/-- **Proposition 12.16(1).** Every cap at or below `θ_K` passes the kernel's check of feasibility, `0` included. -/
theorem fits_below {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) {θ : ℕ} (h : θ ≤ owedCap P a D) :
    capCost P θ D ≤ a := by
  sorry

/-- **Proposition 12.16(1), in the kernel.** From every state with at least `a` remaining, the kernel accepts a
round of allotment `a` at every cap at or below `θ_K`. -/
theorem kernel_accepts_below {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) (s : State n) (hs : a ≤ s.remaining)
    {θ : ℕ} (h : θ ≤ owedCap P a D) : (step P s (.newRound a θ D)).isSome = true := by
  sorry

/-- **Proposition 12.16(1), the largest.** Every cap at most `D̄` that passes the kernel's check is at most `θ_K`. -/
theorem le_owedCap {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) {θ : ℕ} (h : θ ≤ maxDemand D)
    (hfit : capCost P θ D ≤ a) : θ ≤ owedCap P a D := by
  sorry

/-- **Proposition 12.16(2).** A cap is owed exactly when it passes the kernel's check and serves every party
`min (D p) θ_K`. -/
theorem owed_iff {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) (θ : ℕ) :
    Owed P a D θ ↔ capCost P θ D ≤ a ∧ ∀ p, min (D p) θ = min (D p) (owedCap P a D) := by
  sorry

/-- **Proposition 12.16(3).** A cap that passes the kernel's check and is not owed is below `D̄` and below `θ_K`, and
serves every party with the largest demand at least one unit less than it is owed. -/
theorem short_cap {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) {θ : ℕ} (hfit : capCost P θ D ≤ a)
    (hno : ¬ Owed P a D θ) :
    θ < maxDemand D ∧ θ < owedCap P a D ∧
      ∀ p, D p = maxDemand D → min (D p) θ + 1 ≤ min (D p) (owedCap P a D) := by
  sorry

/-- **Proposition 12.16, the worked example.** Three parties demanding `4`, `m = 1`, `c = 3`, `u p = 1`, allotment
`12`: `K θ = 6 θ` up to the demands, the cap owed is `2`, serving `6` units in all; a cap of `1` passes the check,
serves `3`, and is not owed, since `K 2 = 12`. -/
theorem worked_service :
    let P : Params 3 := ⟨1, 3, fun _ => 1⟩
    let D : Fin 3 → ℕ := fun _ => 4
    owedCap P 12 D = 2 ∧ capCost P 1 D ≤ 12 ∧ capCost P 2 D = 12 ∧ ¬ Owed P 12 D 1 ∧ Owed P 12 D 2 ∧
      ∑ p, min (D p) 1 = 3 ∧ ∑ p, min (D p) (owedCap P 12 D) = 6 := by
  sorry

/-- **Proposition 12.16, in the kernel.** The kernel itself accepts the short cap of the worked example: a round of
`12` at cap `1` is a step it takes from every state with at least `12` remaining. -/
theorem kernel_accepts_short_cap (s : State 3) (hs : 12 ≤ s.remaining) :
    (step ⟨1, 3, fun _ => 1⟩ s (.newRound 12 1 (fun _ => 4))).isSome = true := by
  sorry

/-! ### Proposition 12.17 (changes counted from the settlement) -/

/-- `b(i)`: the last settlement at or before version `i`, where `S j` says that version `j` was approved explicitly;
version `0` counts as a settlement (`Nat.findGreatest` returns `0` when no version from `1` to `i` is one). -/
def lastSettlement (S : ℕ → Prop) [DecidablePred S] (i : ℕ) : ℕ := Nat.findGreatest S i

/-- The step test of ordinary approval: every version `i` from `1` to `n` that is not approved explicitly has
`f i ≥ f (i - 1) - g`. -/
def StepTest (S : ℕ → Prop) (g : ℚ) (f : ℕ → ℚ) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ¬ S i → f (i - 1) - g ≤ f i

/-- The settlement test of ordinary approval: every version `i` from `1` to `n` that is not approved explicitly has
`f i ≥ f (b(i - 1)) - G`. -/
def SettlementTest (S : ℕ → Prop) [DecidablePred S] (G : ℚ) (f : ℕ → ℚ) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ¬ S i → f (lastSettlement S (i - 1)) - G ≤ f i

/-- `d_j = max(0, f (b(j - 1)) - f j)`: the fall from the previous settlement that settlement `j` approved. -/
def explicitFall (S : ℕ → Prop) [DecidablePred S] (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  max 0 (f (lastSettlement S (j - 1)) - f j)

/-- **Proposition 12.17(1).** Under the step test, the versions `f i = f₀ - i·g` all pass by ordinary approval (no
version approved explicitly), so `n` versions bring the floor to `f₀ - n·g`. -/
theorem step_test_ratchet (f₀ g : ℚ) (n : ℕ) :
    StepTest (fun i => i = 0) g (fun i => f₀ - i * g) n := by
  sorry

/-- **Proposition 12.17(1), as a negative statement.** With `g > 0`, no bound on the fall holds that does not grow
with the number of versions: for every `B`, some number of versions passing the step test by ordinary approval alone
bring the floor below `f₀ - B`. -/
theorem step_test_unbounded (f₀ g : ℚ) (hg : 0 < g) (B : ℚ) :
    ∃ n : ℕ, ∃ f : ℕ → ℚ, f 0 = f₀ ∧ StepTest (fun i => i = 0) g f n ∧ f n < f₀ - B := by
  sorry

/-- **Proposition 12.17(2), every version.** Under the settlement test, with `G ≥ 0`, every version `i ≤ n` has
`f i ≥ f (b(i)) - G`. -/
theorem settlement_floor (S : ℕ → Prop) [DecidablePred S] (G : ℚ) (hG : 0 ≤ G) (f : ℕ → ℚ) (n : ℕ)
    (hT : SettlementTest S G f n) : ∀ i ≤ n, f (lastSettlement S i) - G ≤ f i := by
  sorry

/-- **Proposition 12.17(2), the total.** Under the settlement test, with `G ≥ 0`,
`f n ≥ f 0 - G - Σ_j d_j`, the sum over the settlements `j` with `0 < j ≤ n`. -/
theorem settlement_total (S : ℕ → Prop) [DecidablePred S] (G : ℚ) (hG : 0 ≤ G) (f : ℕ → ℚ) (n : ℕ)
    (hT : SettlementTest S G f n) :
    f 0 - G - ∑ j ∈ (Finset.Icc 1 n).filter S, explicitFall S f j ≤ f n := by
  sorry

/-- **Proposition 12.17(2), with no explicit approval.** Under the settlement test with no version approved
explicitly, no number of versions brings the floor more than `G` below `f 0`. -/
theorem no_settlement_within (G : ℚ) (hG : 0 ≤ G) (f : ℕ → ℚ) (n : ℕ)
    (hT : SettlementTest (fun i => i = 0) G f n) : ∀ i ≤ n, f 0 - G ≤ f i := by
  sorry

/-- **Proposition 12.17(3).** Under the settlement test, with `G ≥ 0`, the falls approved explicitly add up to at
least `f 0 - f n - G`, however the change is split into versions. -/
theorem explicit_covers_net (S : ℕ → Prop) [DecidablePred S] (G : ℚ) (hG : 0 ≤ G) (f : ℕ → ℚ) (n : ℕ)
    (hT : SettlementTest S G f n) :
    f 0 - f n - G ≤ ∑ j ∈ (Finset.Icc 1 n).filter S, explicitFall S f j := by
  sorry

/-- **Proposition 12.17, the worked example.** From a floor of `95`, ten versions of one point each pass the step
test with `g = 1` by ordinary approval alone and bring the floor to `85`; under the settlement test with `G = 1` they
fail with no explicit approval, pass with the even versions approved explicitly (five approvals), and the falls those
approvals cover add up to the ten points. -/
theorem worked_ratchet :
    StepTest (fun i => i = 0) 1 (fun i => 95 - i) 10 ∧ (fun i : ℕ => (95 : ℚ) - i) 10 = 85 ∧
      ¬ SettlementTest (fun i => i = 0) 1 (fun i => 95 - i) 10 ∧
      SettlementTest (fun i => i % 2 = 0) 1 (fun i => 95 - i) 10 ∧
      ((Finset.Icc 1 10).filter (fun i => i % 2 = 0)).card = 5 ∧
      ∑ j ∈ (Finset.Icc 1 10).filter (fun i => i % 2 = 0), explicitFall (fun i => i % 2 = 0) (fun i => 95 - i) j
        = 10 := by
  sorry

/-! ### Proposition S10.6 (access before intake) -/

/-- **Proposition S10.6(1).** Of `N > 0` eligible people, `A > 0` reach intake and `S` are served on time: access
`S/N` is the share that reaches intake `A/N` times the rate among applicants `S/A`. -/
theorem access_split (N A S : ℕ) (hN : 0 < N) (hA : 0 < A) :
    (S : ℚ) / N = ((A : ℚ) / N) * ((S : ℚ) / A) := by
  sorry

/-- **Proposition S10.6(2).** If the share that reaches intake is at least `α` and the rate among applicants at least
`r ≥ 0`, access is at least `α·r`. -/
theorem access_lower (N A S : ℕ) (hN : 0 < N) (hA : 0 < A) (α r : ℚ) (hr0 : 0 ≤ r) (hα : α ≤ (A : ℚ) / N)
    (hr : r ≤ (S : ℚ) / A) : α * r ≤ (S : ℚ) / N := by
  sorry

/-- **Proposition S10.6(3), first sentence.** The rate among applicants bounds access from below by nothing: for every
`r ≤ 1` and every `ε > 0`, some counts `S ≤ A ≤ N` with `A > 0` have the rate among applicants `1`, at least `r`,
and access below `ε`. -/
theorem rate_bounds_nothing (r ε : ℚ) (hr : r ≤ 1) (hε : 0 < ε) :
    ∃ N A S : ℕ, 0 < N ∧ S ≤ A ∧ A ≤ N ∧ 0 < A ∧ (S : ℚ) / A = 1 ∧ r ≤ (S : ℚ) / A ∧ (S : ℚ) / N < ε := by
  sorry

/-- **Proposition S10.6(3), second sentence.** A change can raise the rate among applicants in every group while
access falls in one group and in total: two groups of `50` eligible people, before the change `50` applicants and
`40` served on time in each, after it `50` and `20` applicants with `45` and `18` served. -/
theorem rate_rises_access_falls :
    ∃ N A S A' S' : Fin 2 → ℕ,
      (∀ g, 0 < N g ∧ S g ≤ A g ∧ A g ≤ N g ∧ 0 < A g ∧ S' g ≤ A' g ∧ A' g ≤ N g ∧ 0 < A' g) ∧
      (∀ g, (S g : ℚ) / A g < (S' g : ℚ) / A' g) ∧ (∃ g, (S' g : ℚ) / N g < (S g : ℚ) / N g) ∧
      ((∑ g, S' g : ℕ) : ℚ) / (∑ g, N g : ℕ) < ((∑ g, S g : ℕ) : ℚ) / (∑ g, N g : ℕ) := by
  sorry

/-- **Proposition S10.6, the worked example.** The rate among applicants rises from `40/50` to `45/50` and `18/20`;
access in the second group falls from `40/50` to `18/50 = 36/100`; the total served on time falls from `80` to
`63`; a share reaching intake of at least `40/100` and a rate of at least `90/100` give access at least `36/100`. -/
theorem worked_intake :
    (40 : ℚ) / 50 < 45 / 50 ∧ (40 : ℚ) / 50 < 18 / 20 ∧ (18 : ℚ) / 50 < 40 / 50 ∧ (18 : ℚ) / 50 = 36 / 100 ∧
      (45 + 18 : ℕ) = 63 ∧ (63 : ℕ) < 40 + 40 ∧ (40 : ℚ) / 100 * (90 / 100) = 36 / 100 := by
  sorry

/-! ### Section 4: equal laws of observation (the remark after Proposition 4.2) -/

/-- **Equal laws of observation.** If the useful and the harmful mass of a class on each value `o` of what the gate
observes are `α·q o` and `γ·q o` (one law `q`, `α > 0`), every randomized gate, passing value `o` with chance `g o`,
passes harmful mass equal to `γ/α` times the useful mass it serves. -/
theorem equal_law_same_share {O : Type*} [Fintype O] (q g : O → ℚ) (α γ : ℚ) (hα : 0 < α) :
    ∑ o, g o * (γ * q o) = (γ / α) * ∑ o, g o * (α * q o) := by
  sorry

/-- **Equal laws of observation, as shares.** Under the same premises with `γ > 0`, the share of the class's harmful
mass that a randomized gate passes equals the share of its useful mass that it serves. -/
theorem equal_law_share_eq {O : Type*} [Fintype O] (q g : O → ℚ) (α γ : ℚ) (hα : 0 < α) (hγ : 0 < γ) :
    (∑ o, g o * (γ * q o)) / (∑ o, γ * q o) = (∑ o, g o * (α * q o)) / (∑ o, α * q o) := by
  sorry

end Veil.Threats
