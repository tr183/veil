/-
veil: the procedure selected, the cap owed, changes counted from the settlement, access before intake, and equal laws
of observation (Propositions 5.6, 12.16, 12.17, S10.6 and the remark after Proposition 4.2). PROOFS, 5 December 2026.
The definitions and statements are those of statements/Threats_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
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

/-- (helper) An indicator lies in `[0, 1]`. -/
lemma ind_nonneg (b : Bool) : (0 : ℚ) ≤ (if b then 1 else 0) := by
  split_ifs <;> norm_num

/-- (helper) An indicator lies in `[0, 1]`. -/
lemma ind_le_one (b : Bool) : (if b then (1 : ℚ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

/-- (helper) The failure chance, regrouped by the observed value. -/
lemma failChance_eq_sum_failOn {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O] {K : ℕ} (P : X → ℚ)
    (o : X → O) (π : O → Fin K) (f : Fin K → X → Bool) :
    failChance P o π f = ∑ v, failOn P o π f v := by
  unfold failChance failOn
  rw [← Finset.sum_fiberwise Finset.univ o]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

/-- (helper) The observed values' chances add up to the total weight. -/
lemma sum_obsChance {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O] (P : X → ℚ) (o : X → O) :
    ∑ v, obsChance P o v = ∑ x, P x := by
  unfold obsChance
  exact Finset.sum_fiberwise Finset.univ o P

/-- (helper) `0 ≤ Pr(o = v, f_{π(v)} = 1) ≤ Pr(o = v)`. -/
lemma failOn_bounds {X O : Type*} [Fintype X] [DecidableEq O] {K : ℕ} (P : X → ℚ) (hP : ∀ x, 0 ≤ P x)
    (o : X → O) (π : O → Fin K) (f : Fin K → X → Bool) (v : O) :
    0 ≤ failOn P o π f v ∧ failOn P o π f v ≤ obsChance P o v := by
  unfold failOn obsChance
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (ind_nonneg _)
  · exact Finset.sum_le_sum fun x _ => by
      simpa using mul_le_mul_of_nonneg_left (ind_le_one (f (π v) x)) (hP x)

/-- (helper) `0 ≤ Pr(o = v)`. -/
lemma obsChance_nonneg {X O : Type*} [Fintype X] [DecidableEq O] (P : X → ℚ) (hP : ∀ x, 0 ≤ P x) (o : X → O)
    (v : O) : 0 ≤ obsChance P o v :=
  Finset.sum_nonneg fun x _ => hP x

/-- **Proposition 5.6(2).** The assignment fails with chance at most the sum of the procedures' rates, for every
assignment `π` and every observation `o`. -/
theorem fail_le_sum {X O : Type*} [Fintype X] {K : ℕ} (P : X → ℚ) (hP : ∀ x, 0 ≤ P x) (o : X → O)
    (π : O → Fin K) (f : Fin K → X → Bool) :
    failChance P o π f ≤ ∑ k, rate P f k := by
  unfold failChance rate
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hP x)
  exact Finset.single_le_sum (f := fun k => if f k x then (1 : ℚ) else 0) (fun k _ => ind_nonneg _)
    (Finset.mem_univ (π (o x)))

/-- **Proposition 5.6(3), first inequality.** If the selected procedure fails with conditional chance at most `u v`
given each observed value `v` of positive chance, `Pr(f_{π(o)} = 1 | o = v) ≤ u v`, then
`F ≤ Σ_v Pr(o = v) · u v`. -/
theorem fail_le_strata {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O] {K : ℕ} (P : X → ℚ)
    (hP : ∀ x, 0 ≤ P x) (o : X → O) (π : O → Fin K) (f : Fin K → X → Bool) (u : O → ℚ)
    (hu : ∀ v, 0 < obsChance P o v → failOn P o π f v / obsChance P o v ≤ u v) :
    failChance P o π f ≤ ∑ v, obsChance P o v * u v := by
  rw [failChance_eq_sum_failOn]
  refine Finset.sum_le_sum fun v _ => ?_
  obtain ⟨h0, h1⟩ := failOn_bounds P hP o π f v
  rcases (obsChance_nonneg P hP o v).lt_or_eq with hpos | hz
  · have := hu v hpos
    rw [div_le_iff₀ hpos] at this
    linarith
  · rw [← hz] at h1 ⊢
    linarith

/-- **Proposition 5.6(3), second inequality.** With total weight `1`, `Σ_v Pr(o = v) · u v ≤ U` for every `U` at
least `u v` on every observed value `v` of positive chance (so for `U = max_v u v`). -/
theorem strata_le_max {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O] (P : X → ℚ) (hP : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (o : X → O) (u : O → ℚ) (U : ℚ) (hU : ∀ v, 0 < obsChance P o v → u v ≤ U) :
    ∑ v, obsChance P o v * u v ≤ U := by
  calc ∑ v, obsChance P o v * u v ≤ ∑ v, obsChance P o v * U := by
        refine Finset.sum_le_sum fun v _ => ?_
        rcases (obsChance_nonneg P hP o v).lt_or_eq with hpos | hz
        · exact mul_le_mul_of_nonneg_left (hU v hpos) hpos.le
        · rw [← hz]; simp
    _ = U := by rw [← Finset.sum_mul, sum_obsChance, hP1, one_mul]

/-- **Proposition 5.6(3), both inequalities.** Under the bounds given each observed value of positive chance, the
assignment fails with chance at most `U`. -/
theorem fail_le_max {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O] {K : ℕ} (P : X → ℚ)
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (o : X → O) (π : O → Fin K) (f : Fin K → X → Bool) (u : O → ℚ)
    (hu : ∀ v, 0 < obsChance P o v → failOn P o π f v / obsChance P o v ≤ u v) (U : ℚ)
    (hU : ∀ v, 0 < obsChance P o v → u v ≤ U) :
    failChance P o π f ≤ U := by
  exact (fail_le_strata P hP o π f u hu).trans (strata_le_max P hP hP1 o u U hU)

/-- (helper) Over `N` cases of weight `c` each, the weight of the cases `x` with `a ≤ x < b`, for `b ≤ N`. -/
lemma sum_interval (N a b : ℕ) (hb : b ≤ N) (c : ℚ) :
    ∑ x : Fin N, c * (if a ≤ x.val ∧ x.val < b then 1 else 0) = c * ((b - a : ℕ) : ℚ) := by
  rw [← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i < b then (1 : ℚ) else 0) N, Finset.sum_boole]
  have : (Finset.range N).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]

/-- (helper) The selected block: with `p` cases in each of `K` blocks, the case `i` lies in the block
`min (i / p) (K - 1)` exactly when it lies in one of the `K` blocks. -/
lemma sel_block (K p i : ℕ) (hK : 0 < K) :
    (min (i / p) (K - 1) * p ≤ i ∧ i < (min (i / p) (K - 1) + 1) * p) ↔ i < K * p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  constructor
  · rintro ⟨-, h⟩
    have : min (i / p) (K - 1) + 1 ≤ K := by have := min_le_right (i / p) (K - 1); omega
    exact lt_of_lt_of_le h (Nat.mul_le_mul_right p this)
  · intro h
    have hlt : i / p < K := (Nat.div_lt_iff_lt_mul hp).mpr h
    rw [min_eq_left (by omega)]
    refine ⟨Nat.div_mul_le_self i p, ?_⟩
    have := Nat.lt_mul_div_succ i hp
    rw [mul_comm] at this
    exact this

/-- **Proposition 5.6(1).** Bounds on the procedures' rates do not bound the assignment's failure by the same
number: whenever `K·r ≤ 1`, some finite law of cases, failures and assignment, observing the case itself, have every
procedure's rate equal to `r` and the assignment failing with chance `K·r`. -/
theorem rates_do_not_bound (K : ℕ) (hK : 0 < K) (r : ℚ) (hr : 0 ≤ r) (hKr : K * r ≤ 1) :
    ∃ (N : ℕ) (P : Fin N → ℚ) (π : Fin N → Fin K) (f : Fin K → Fin N → Bool),
      (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ k, rate P f k = r) ∧ failChance P id π f = K * r := by
  set q := r.den with hq
  set p := r.num.toNat with hp
  have hqpos : 0 < q := r.den_pos
  have hpr : (p : ℚ) = r.num := by
    rw [hp]; exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
  have hr' : r = (p : ℚ) / q := by rw [hpr, hq]; exact (Rat.num_div_den r).symm
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hqpos
  have hKp : K * p ≤ q := by
    have : (K : ℚ) * p ≤ q := by
      rw [hr', ← mul_div_assoc, div_le_iff₀ hqQ, one_mul] at hKr; exact hKr
    exact_mod_cast this
  refine ⟨q, fun _ => 1 / q, fun x => ⟨min (x.val / p) (K - 1), by omega⟩,
    fun k x => decide (k.val * p ≤ x.val ∧ x.val < (k.val + 1) * p), fun _ => by positivity, ?_, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro k
    unfold rate
    simp only [decide_eq_true_eq]
    have hk : (k.val + 1) * p ≤ q := le_trans (Nat.mul_le_mul_right p (by omega)) hKp
    rw [sum_interval q (k.val * p) ((k.val + 1) * p) hk]
    rw [hr', show (k.val + 1) * p - k.val * p = p by rw [add_mul, one_mul]; omega]
    ring
  · unfold failChance
    simp only [id, decide_eq_true_eq]
    have : ∀ x : Fin q, (if min (x.val / p) (K - 1) * p ≤ x.val ∧ x.val < (min (x.val / p) (K - 1) + 1) * p
        then (1 : ℚ) else 0) = if 0 ≤ x.val ∧ x.val < K * p then 1 else 0 := by
      intro x
      simp [sel_block K p x.val hK]
    simp only [this]
    rw [sum_interval q 0 (K * p) hKp, hr', Nat.sub_zero]
    push_cast
    ring

/-- (helper) A constant weight times an indicator, summed: the weight times the count. -/
lemma sum_const_ind {X : Type*} [Fintype X] (c : ℚ) (b : X → Bool) :
    ∑ x, c * (if b x then 1 else 0) = c * ((univ.filter (fun x => b x = true)).card : ℚ) := by
  rw [← Finset.mul_sum, Finset.sum_boole]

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
  intro P f send ignore
  have h0 : rate P f 0 = 1 / 100 := by
    unfold rate; rw [sum_const_ind]
    have : (univ.filter (fun x : Fin 100 => f 0 x = true)).card = 1 := by decide
    rw [this]; norm_num
  have h1 : rate P f 1 = 1 / 100 := by
    unfold rate; rw [sum_const_ind]
    have : (univ.filter (fun x : Fin 100 => f 1 x = true)).card = 1 := by decide
    rw [this]; norm_num
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · unfold failChance; rw [sum_const_ind]
    have : (univ.filter (fun x : Fin 100 => f (send (id x)) x = true)).card = 2 := by decide
    rw [this]; norm_num
  · unfold failChance; rw [sum_const_ind]
    have : (univ.filter (fun x : Fin 100 => f (ignore (id x)) x = true)).card = 1 := by decide
    rw [this]; norm_num
  · rw [Fin.sum_univ_two, h0, h1]; norm_num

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

/-- (helper) `θ_K ≤ D̄`. -/
lemma owedCapOf_le {ι : Type*} [Fintype ι] (K : ℕ → ℕ) (a : ℕ) (D : ι → ℕ) : owedCapOf K a D ≤ maxDemand D :=
  Nat.findGreatest_le _

/-- (helper) Every cap up to `D̄` that fits is at most `θ_K`. -/
lemma le_owedCapOf {ι : Type*} [Fintype ι] (K : ℕ → ℕ) (a : ℕ) (D : ι → ℕ) {θ : ℕ} (h : θ ≤ maxDemand D)
    (hfit : K θ ≤ a) : θ ≤ owedCapOf K a D :=
  Nat.le_findGreatest h hfit

/-- (helper) Every demand is at most `D̄`. -/
lemma le_maxDemand {ι : Type*} [Fintype ι] (D : ι → ℕ) (p : ι) : D p ≤ maxDemand D :=
  Finset.le_sup (Finset.mem_univ p)

/-- **Proposition 12.16(1), any nondecreasing cost.** `θ_K` fits when `K 0` does, and so does every cap below it. -/
theorem fits_below_of_monotone {ι : Type*} [Fintype ι] (K : ℕ → ℕ) (hK : Monotone K) (a : ℕ) (hK0 : K 0 ≤ a)
    (D : ι → ℕ) {θ : ℕ} (h : θ ≤ owedCapOf K a D) : K θ ≤ a := by
  have hfit : K (owedCapOf K a D) ≤ a := Nat.findGreatest_spec (P := fun t => K t ≤ a) (Nat.zero_le _) hK0
  exact (hK h).trans hfit

/-- **Proposition 12.16(3), any cost.** A cap that fits and is not owed is below `D̄` and below `θ_K`, and serves
every party with the largest demand at least one unit less than `θ_K` serves it. -/
theorem short_cap_of_cost {ι : Type*} [Fintype ι] (K : ℕ → ℕ) (a : ℕ) (D : ι → ℕ) {θ : ℕ} (hfit : K θ ≤ a)
    (hno : ¬ OwedOf K a D θ) :
    θ < maxDemand D ∧ θ < owedCapOf K a D ∧
      ∀ p, D p = maxDemand D → min (D p) θ + 1 ≤ min (D p) (owedCapOf K a D) := by
  simp only [OwedOf, not_and, not_or, not_le, not_lt] at hno
  obtain ⟨hlt, hnext⟩ := hno hfit
  have hge : θ + 1 ≤ owedCapOf K a D := le_owedCapOf K a D (by omega) hnext
  refine ⟨hlt, by omega, fun p hp => ?_⟩
  have := owedCapOf_le K a D
  rw [hp, min_eq_right hlt.le, min_eq_right this]
  exact hge

/-- **Proposition 12.16(2), any nondecreasing cost.** A cap is owed exactly when it fits and serves every party
`min (D p) θ_K`. -/
theorem owed_iff_of_monotone {ι : Type*} [Fintype ι] (K : ℕ → ℕ) (hK : Monotone K) (a : ℕ) (D : ι → ℕ) (θ : ℕ) :
    OwedOf K a D θ ↔ K θ ≤ a ∧ ∀ p, min (D p) θ = min (D p) (owedCapOf K a D) := by
  constructor
  · rintro ⟨hfit, hcase⟩
    refine ⟨hfit, fun p => ?_⟩
    have hp := le_maxDemand D p
    by_cases hD : maxDemand D ≤ θ
    · have hfD : K (maxDemand D) ≤ a := (hK hD).trans hfit
      have heq : owedCapOf K a D = maxDemand D := Nat.findGreatest_eq (P := fun t => K t ≤ a) hfD
      rw [heq, min_eq_left (hp.trans hD), min_eq_left hp]
    · have hnext : a < K (θ + 1) := hcase.resolve_left hD
      have h1 : θ ≤ owedCapOf K a D := le_owedCapOf K a D (by omega) hfit
      have h2 : owedCapOf K a D ≤ θ := by
        by_contra hc
        have hfK : K (owedCapOf K a D) ≤ a :=
          Nat.findGreatest_spec (P := fun t => K t ≤ a) (Nat.zero_le _) ((hK (Nat.zero_le θ)).trans hfit)
        have := (hK (show θ + 1 ≤ owedCapOf K a D by omega)).trans hfK
        omega
      rw [le_antisymm h1 h2]
  · rintro ⟨hfit, hall⟩
    by_contra hno
    obtain ⟨hlt, -, hshort⟩ := short_cap_of_cost K a D hfit hno
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      simp [maxDemand, he] at hlt
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup _ hne D
    have := hshort p hp.symm
    rw [hall p] at this
    omega

/-- **Proposition 12.16(1).** The kernel's cost `capCost` is nondecreasing in the cap. -/
theorem capCost_mono {n : ℕ} (P : Params n) (D : Fin n → ℕ) : Monotone (fun θ => capCost P θ D) := by
  intro x y h
  simp only [capCost]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (min_le_min_left _ h))

/-- `capCost P 0 D = 0`, so `θ_K` exists. -/
theorem capCost_zero {n : ℕ} (P : Params n) (D : Fin n → ℕ) : capCost P 0 D = 0 := by
  simp [capCost]

/-- **Proposition 12.16(1).** `θ_K` fits the allotment. -/
theorem owedCap_fits {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) : capCost P (owedCap P a D) D ≤ a := by
  exact fits_below_of_monotone _ (capCost_mono P D) a (by rw [capCost_zero]; exact Nat.zero_le a) D le_rfl

/-- **Proposition 12.16(1).** Every cap at or below `θ_K` passes the kernel's check of feasibility, `0` included. -/
theorem fits_below {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) {θ : ℕ} (h : θ ≤ owedCap P a D) :
    capCost P θ D ≤ a := by
  exact fits_below_of_monotone _ (capCost_mono P D) a (by rw [capCost_zero]; exact Nat.zero_le a) D h

/-- **Proposition 12.16(1), in the kernel.** From every state with at least `a` remaining, the kernel accepts a
round of allotment `a` at every cap at or below `θ_K`. -/
theorem kernel_accepts_below {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) (s : State n) (hs : a ≤ s.remaining)
    {θ : ℕ} (h : θ ≤ owedCap P a D) : (step P s (.newRound a θ D)).isSome = true := by
  simp [step, hs, fits_below P a D h]

/-- **Proposition 12.16(1), the largest.** Every cap at most `D̄` that passes the kernel's check is at most `θ_K`. -/
theorem le_owedCap {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) {θ : ℕ} (h : θ ≤ maxDemand D)
    (hfit : capCost P θ D ≤ a) : θ ≤ owedCap P a D := by
  exact le_owedCapOf _ a D h hfit

/-- **Proposition 12.16(2).** A cap is owed exactly when it passes the kernel's check and serves every party
`min (D p) θ_K`. -/
theorem owed_iff {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) (θ : ℕ) :
    Owed P a D θ ↔ capCost P θ D ≤ a ∧ ∀ p, min (D p) θ = min (D p) (owedCap P a D) := by
  exact owed_iff_of_monotone _ (capCost_mono P D) a D θ

/-- **Proposition 12.16(3).** A cap that passes the kernel's check and is not owed is below `D̄` and below `θ_K`, and
serves every party with the largest demand at least one unit less than it is owed. -/
theorem short_cap {n : ℕ} (P : Params n) (a : ℕ) (D : Fin n → ℕ) {θ : ℕ} (hfit : capCost P θ D ≤ a)
    (hno : ¬ Owed P a D θ) :
    θ < maxDemand D ∧ θ < owedCap P a D ∧
      ∀ p, D p = maxDemand D → min (D p) θ + 1 ≤ min (D p) (owedCap P a D) := by
  exact short_cap_of_cost _ a D hfit hno

/-- **Proposition 12.16, the worked example.** Three parties demanding `4`, `m = 1`, `c = 3`, `u p = 1`, allotment
`12`: `K θ = 6 θ` up to the demands, the cap owed is `2`, serving `6` units in all; a cap of `1` passes the check,
serves `3`, and is not owed, since `K 2 = 12`. -/
theorem worked_service :
    let P : Params 3 := ⟨1, 3, fun _ => 1⟩
    let D : Fin 3 → ℕ := fun _ => 4
    owedCap P 12 D = 2 ∧ capCost P 1 D ≤ 12 ∧ capCost P 2 D = 12 ∧ ¬ Owed P 12 D 1 ∧ Owed P 12 D 2 ∧
      ∑ p, min (D p) 1 = 3 ∧ ∑ p, min (D p) (owedCap P 12 D) = 6 := by
  simp only [Owed, OwedOf]
  decide

/-- **Proposition 12.16, in the kernel.** The kernel itself accepts the short cap of the worked example: a round of
`12` at cap `1` is a step it takes from every state with at least `12` remaining. -/
theorem kernel_accepts_short_cap (s : State 3) (hs : 12 ≤ s.remaining) :
    (step ⟨1, 3, fun _ => 1⟩ s (.newRound 12 1 (fun _ => 4))).isSome = true := by
  exact kernel_accepts_below _ 12 _ s hs (by decide)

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
  intro i hi _ _
  have : ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 := by push_cast [Nat.cast_sub hi]; ring
  simp only [this]
  linarith

/-- **Proposition 12.17(1), as a negative statement.** With `g > 0`, no bound on the fall holds that does not grow
with the number of versions: for every `B`, some number of versions passing the step test by ordinary approval alone
bring the floor below `f₀ - B`. -/
theorem step_test_unbounded (f₀ g : ℚ) (hg : 0 < g) (B : ℚ) :
    ∃ n : ℕ, ∃ f : ℕ → ℚ, f 0 = f₀ ∧ StepTest (fun i => i = 0) g f n ∧ f n < f₀ - B := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / g)
  refine ⟨n, fun i => f₀ - i * g, by simp, step_test_ratchet f₀ g n, ?_⟩
  have : B < n * g := by rwa [div_lt_iff₀ hg] at hn
  simp only
  linarith

/-- (helper) At a version approved explicitly, `b(i) = i`. -/
lemma lastSettlement_of {S : ℕ → Prop} [DecidablePred S] {i : ℕ} (h : S i) : lastSettlement S i = i :=
  Nat.findGreatest_eq h

/-- (helper) At a version `i + 1` not approved explicitly, `b(i + 1) = b(i)`. -/
lemma lastSettlement_of_not {S : ℕ → Prop} [DecidablePred S] {i : ℕ} (h : ¬ S (i + 1)) :
    lastSettlement S (i + 1) = lastSettlement S i :=
  Nat.findGreatest_of_not h

/-- **Proposition 12.17(2), every version.** Under the settlement test, with `G ≥ 0`, every version `i ≤ n` has
`f i ≥ f (b(i)) - G`. -/
theorem settlement_floor (S : ℕ → Prop) [DecidablePred S] (G : ℚ) (hG : 0 ≤ G) (f : ℕ → ℚ) (n : ℕ)
    (hT : SettlementTest S G f n) : ∀ i ≤ n, f (lastSettlement S i) - G ≤ f i := by
  intro i hi
  by_cases hS : S i
  · rw [lastSettlement_of hS]; linarith
  · rcases i with _ | j
    · simp [lastSettlement]; linarith
    · rw [lastSettlement_of_not hS]
      exact hT (j + 1) (by omega) hi hS

/-- (helper) Along the settlements, `f (b(k)) ≥ f 0 - Σ_{settlements 0 < j ≤ k} d_j`, for every `k`. -/
lemma chain_bound (S : ℕ → Prop) [DecidablePred S] (f : ℕ → ℚ) (k : ℕ) :
    f 0 - ∑ j ∈ (Finset.Icc 1 k).filter S, explicitFall S f j ≤ f (lastSettlement S k) := by
  induction k with
  | zero => simp [lastSettlement]
  | succ k ih =>
    rw [Finset.sum_filter, Finset.sum_Icc_succ_top (by omega), ← Finset.sum_filter]
    by_cases hS : S (k + 1)
    · simp only [hS, ↓reduceIte, lastSettlement_of hS]
      have : f (lastSettlement S k) - f (k + 1) ≤ explicitFall S f (k + 1) := by
        unfold explicitFall; simp only [Nat.add_sub_cancel]; exact le_max_right _ _
      linarith
    · simp only [hS, ↓reduceIte, lastSettlement_of_not hS, add_zero]
      exact ih

/-- **Proposition 12.17(2), the total.** Under the settlement test, with `G ≥ 0`,
`f n ≥ f 0 - G - Σ_j d_j`, the sum over the settlements `j` with `0 < j ≤ n`. -/
theorem settlement_total (S : ℕ → Prop) [DecidablePred S] (G : ℚ) (hG : 0 ≤ G) (f : ℕ → ℚ) (n : ℕ)
    (hT : SettlementTest S G f n) :
    f 0 - G - ∑ j ∈ (Finset.Icc 1 n).filter S, explicitFall S f j ≤ f n := by
  have h1 := chain_bound S f n
  have h2 := settlement_floor S G hG f n hT n le_rfl
  linarith

/-- **Proposition 12.17(2), with no explicit approval.** Under the settlement test with no version approved
explicitly, no number of versions brings the floor more than `G` below `f 0`. -/
theorem no_settlement_within (G : ℚ) (hG : 0 ≤ G) (f : ℕ → ℚ) (n : ℕ)
    (hT : SettlementTest (fun i => i = 0) G f n) : ∀ i ≤ n, f 0 - G ≤ f i := by
  intro i hi
  have h := settlement_floor (fun i => i = 0) G hG f n hT i hi
  have hb : lastSettlement (fun i => i = 0) i = 0 := by
    unfold lastSettlement
    rw [Nat.findGreatest_eq_zero_iff]
    intro k hk _ hk0
    omega
  rwa [hb] at h

/-- **Proposition 12.17(3).** Under the settlement test, with `G ≥ 0`, the falls approved explicitly add up to at
least `f 0 - f n - G`, however the change is split into versions. -/
theorem explicit_covers_net (S : ℕ → Prop) [DecidablePred S] (G : ℚ) (hG : 0 ≤ G) (f : ℕ → ℚ) (n : ℕ)
    (hT : SettlementTest S G f n) :
    f 0 - f n - G ≤ ∑ j ∈ (Finset.Icc 1 n).filter S, explicitFall S f j := by
  have := settlement_total S G hG f n hT
  linarith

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
  refine ⟨?_, by norm_num, ?_, ?_, by decide, ?_⟩
  · have := step_test_ratchet 95 1 10
    simpa using this
  · intro h
    have := h 2 (by norm_num) (by norm_num) (by norm_num)
    have hb : lastSettlement (fun i => i = 0) (2 - 1) = 0 := by decide
    rw [hb] at this
    norm_num at this
  · intro i hi1 _ hodd
    have hb : lastSettlement (fun i => i % 2 = 0) (i - 1) = i - 1 := lastSettlement_of (by omega)
    rw [hb]
    push_cast [Nat.cast_sub hi1]
    linarith
  · rw [show (Finset.Icc 1 10).filter (fun i => i % 2 = 0) = {2, 4, 6, 8, 10} by decide]
    have hb : ∀ j ∈ ({2, 4, 6, 8, 10} : Finset ℕ),
        explicitFall (fun i => i % 2 = 0) (fun i => (95 : ℚ) - i) j = 2 := by
      intro j hj
      have hj' : j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 10 := by simpa using hj
      have h2 : 2 ≤ j := by omega
      have hev : j % 2 = 0 := by omega
      have hl : lastSettlement (fun i => i % 2 = 0) (j - 1) = j - 2 := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        rw [show k + 2 - 1 = k + 1 by omega, lastSettlement_of_not (by omega), lastSettlement_of (by omega)]
        omega
      unfold explicitFall
      rw [hl]
      push_cast [Nat.cast_sub h2]
      norm_num
    rw [Finset.sum_congr rfl hb]
    norm_num

/-! ### Proposition S10.6 (access before intake) -/

/-- **Proposition S10.6(1).** Of `N > 0` eligible people, `A > 0` reach intake and `S` are served on time: access
`S/N` is the share that reaches intake `A/N` times the rate among applicants `S/A`. -/
theorem access_split (N A S : ℕ) (hN : 0 < N) (hA : 0 < A) :
    (S : ℚ) / N = ((A : ℚ) / N) * ((S : ℚ) / A) := by
  have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- **Proposition S10.6(2).** If the share that reaches intake is at least `α` and the rate among applicants at least
`r ≥ 0`, access is at least `α·r`. -/
theorem access_lower (N A S : ℕ) (hN : 0 < N) (hA : 0 < A) (α r : ℚ) (hr0 : 0 ≤ r) (hα : α ≤ (A : ℚ) / N)
    (hr : r ≤ (S : ℚ) / A) : α * r ≤ (S : ℚ) / N := by
  rw [access_split N A S hN hA]
  calc α * r ≤ ((A : ℚ) / N) * r := mul_le_mul_of_nonneg_right hα hr0
    _ ≤ ((A : ℚ) / N) * ((S : ℚ) / A) := mul_le_mul_of_nonneg_left hr (by positivity)

/-- **Proposition S10.6(3), first sentence.** The rate among applicants bounds access from below by nothing: for every
`r ≤ 1` and every `ε > 0`, some counts `S ≤ A ≤ N` with `A > 0` have the rate among applicants `1`, at least `r`,
and access below `ε`. -/
theorem rate_bounds_nothing (r ε : ℚ) (hr : r ≤ 1) (hε : 0 < ε) :
    ∃ N A S : ℕ, 0 < N ∧ S ≤ A ∧ A ≤ N ∧ 0 < A ∧ (S : ℚ) / A = 1 ∧ r ≤ (S : ℚ) / A ∧ (S : ℚ) / N < ε := by
  refine ⟨⌈1 / ε⌉₊ + 1, 1, 1, by omega, le_rfl, by omega, one_pos, by norm_num, by norm_num; exact hr, ?_⟩
  have hc : 1 / ε ≤ (⌈1 / ε⌉₊ : ℚ) := Nat.le_ceil _
  have hNpos : (0 : ℚ) < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℚ) := by positivity
  have hlt : 1 / ε < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℚ) := by push_cast; linarith
  rw [Nat.cast_one]
  exact (one_div_lt hNpos hε).mpr hlt

/-- **Proposition S10.6(3), second sentence.** A change can raise the rate among applicants in every group while
access falls in one group and in total: two groups of `50` eligible people, before the change `50` applicants and
`40` served on time in each, after it `50` and `20` applicants with `45` and `18` served. -/
theorem rate_rises_access_falls :
    ∃ N A S A' S' : Fin 2 → ℕ,
      (∀ g, 0 < N g ∧ S g ≤ A g ∧ A g ≤ N g ∧ 0 < A g ∧ S' g ≤ A' g ∧ A' g ≤ N g ∧ 0 < A' g) ∧
      (∀ g, (S g : ℚ) / A g < (S' g : ℚ) / A' g) ∧ (∃ g, (S' g : ℚ) / N g < (S g : ℚ) / N g) ∧
      ((∑ g, S' g : ℕ) : ℚ) / (∑ g, N g : ℕ) < ((∑ g, S g : ℕ) : ℚ) / (∑ g, N g : ℕ) := by
  refine ⟨![50, 50], ![50, 50], ![40, 40], ![50, 20], ![45, 18], ?_, ?_, ⟨1, ?_⟩, ?_⟩
  · intro g; fin_cases g <;> simp
  · intro g; fin_cases g <;> norm_num
  · norm_num
  · simp [Fin.sum_univ_two]; norm_num

/-- **Proposition S10.6, the worked example.** The rate among applicants rises from `40/50` to `45/50` and `18/20`;
access in the second group falls from `40/50` to `18/50 = 36/100`; the total served on time falls from `80` to
`63`; a share reaching intake of at least `40/100` and a rate of at least `90/100` give access at least `36/100`. -/
theorem worked_intake :
    (40 : ℚ) / 50 < 45 / 50 ∧ (40 : ℚ) / 50 < 18 / 20 ∧ (18 : ℚ) / 50 < 40 / 50 ∧ (18 : ℚ) / 50 = 36 / 100 ∧
      (45 + 18 : ℕ) = 63 ∧ (63 : ℕ) < 40 + 40 ∧ (40 : ℚ) / 100 * (90 / 100) = 36 / 100 := by
  norm_num

/-! ### Section 4: equal laws of observation (the remark after Proposition 4.2) -/

/-- **Equal laws of observation.** If the useful and the harmful mass of a class on each value `o` of what the gate
observes are `α·q o` and `γ·q o` (one law `q`, `α > 0`), every randomized gate, passing value `o` with chance `g o`,
passes harmful mass equal to `γ/α` times the useful mass it serves. -/
theorem equal_law_same_share {O : Type*} [Fintype O] (q g : O → ℚ) (α γ : ℚ) (hα : 0 < α) :
    ∑ o, g o * (γ * q o) = (γ / α) * ∑ o, g o * (α * q o) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [div_mul_eq_mul_div, eq_div_iff hα.ne']
  ring

/-- **Equal laws of observation, as shares.** Under the same premises with `γ > 0`, the share of the class's harmful
mass that a randomized gate passes equals the share of its useful mass that it serves. -/
theorem equal_law_share_eq {O : Type*} [Fintype O] (q g : O → ℚ) (α γ : ℚ) (hα : 0 < α) (hγ : 0 < γ) :
    (∑ o, g o * (γ * q o)) / (∑ o, γ * q o) = (∑ o, g o * (α * q o)) / (∑ o, α * q o) := by
  have h1 : ∀ c : ℚ, ∑ o, g o * (c * q o) = c * ∑ o, g o * q o := fun c => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun o _ => by ring
  have h2 : ∀ c : ℚ, ∑ o, c * q o = c * ∑ o, q o := fun c => by rw [Finset.mul_sum]
  rw [h1, h1, h2, h2, mul_div_mul_left _ _ hγ.ne', mul_div_mul_left _ _ hα.ne']

end Veil.Threats
