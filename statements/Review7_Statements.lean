/-
veil: W22, the propositions of the seventh review (Sections 10, 11 and 13, supplement Section S4). STATEMENTS,
5 December 2026. Every proof here is `sorry`; the proof file `Veil/Review7.lean` repeats every definition
and statement word for word, helper lemmas included.
Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Part A: Proposition 10.17(2), recovery spends from the slack, and the converse (`Veil.Guarantee3`'s records and
validity for every `n` at once). Part B: Proposition 11.10(1) and (4): an unbounded slope, doses in quanta, the
unbounded case, and part 4 on the compact domain `[0, m·D_max]` (`Veil.Review5`'s pooled potency). Part C:
Proposition S4.3 on the attainable set and its vertex test. Part D: Proposition 13.15(5b) from a start with marked
standbys holding seats (`Veil.Panels4`'s appointments). Part E: Proposition 11.4(d) and (f), the checks end with zero
thresholds (the support lemma by Cayley-Hamilton, `Veil.Stock3`'s per-admission gate). Part F: Proposition 10.22(b),
the baseline. Part G: the ledger invariant of the race over chains (`Veil.Leftovers.race_chains_guarantee`'s
`hlives`), discharged for the lives that step 3 debits.
-/
import Veil.Review5
import Veil.Guarantee3
import Veil.Panels4
import Veil.Stock3
import Veil.Leftovers

open scoped BigOperators
open Filter Topology

namespace Veil.Review7

open Veil

noncomputable section

/-! ## A. Proposition 10.17(2): recovery spends from the slack, and the converse -/

section Recovery

open Veil.Guarantee3

/-- Part 1's count for a bound below `x`: the least `n` with `(1 − x)^n < δ`. -/
def nBelow (δ x : ℝ) (hδ : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) : ℕ :=
  Nat.find (exists_pow_lt_of_lt_one hδ (by linarith : 1 - x < 1))

/-- **When recovery costs clean draws.** Under the premises of `recovery_price`, the least clean count meeting
`(1 − x)^N ≤ δ − x^k (1 − x)^(m − k)` is `nBelow δ x` exactly when the spend is at most the slack. -/
theorem recovery_slack_iff (δ x : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx0 : 0 < x) (hx1 : x < 1) (k m : ℕ) :
    (1 - x) ^ nBelow δ x hδ0 hx0 hx1 ≤ δ - x ^ k * (1 - x) ^ (m - k) ↔
      x ^ k * (1 - x) ^ (m - k) ≤ δ - (1 - x) ^ nBelow δ x hδ0 hx0 hx1 := by
  sorry

/-- (helper) `nBelow` is part 1's count: `(1 − x)^n < δ` at `n = nBelow δ x` and at no smaller `n`. -/
theorem nBelow_spec (δ x : ℝ) (hδ : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - x) ^ nBelow δ x hδ hx0 hx1 < δ ∧ ∀ n, n < nBelow δ x hδ hx0 hx1 → δ ≤ (1 - x) ^ n := by
  sorry

/-- **When recovery costs clean draws, the least count.** For `0 < x < 1`, every clean count `N` meeting
`(1 − x)^N ≤ δ − x^k (1 − x)^(m − k)` is at least part 1's count `nBelow δ x` (the spend is positive), and the least
such `N` is `nBelow δ x` exactly when the spend `x^k (1 − x)^(m − k)` is at most the slack `δ − (1 − x)^(nBelow δ x)`. -/
theorem recovery_least_count (δ x : ℝ) (hδ0 : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) (k m : ℕ) :
    (∀ N : ℕ, (1 - x) ^ N ≤ δ - x ^ k * (1 - x) ^ (m - k) → nBelow δ x hδ0 hx0 hx1 ≤ N) ∧
    ((1 - x) ^ nBelow δ x hδ0 hx0 hx1 ≤ δ - x ^ k * (1 - x) ^ (m - k) ↔
      x ^ k * (1 - x) ^ (m - k) ≤ δ - (1 - x) ^ nBelow δ x hδ0 hx0 hx1) := by
  sorry

/-- (helper) `y^k (1 − y)^(m − k)` does not rise on `[k/m, 1]`. -/
theorem binom_antitoneOn (k m : ℕ) (hkm : k ≤ m) :
    AntitoneOn (fun y : ℝ => y ^ k * (1 - y) ^ (m - k)) (Set.Icc ((k : ℝ) / m) 1) := by
  sorry

/-- (helper) **Two cylinders.** A sequence of bounds that is at least `v` everywhere and below `1` only on the clean
cylinder of `N` draws (from draw `N` on) or on the cylinder of a record `g`'s first `m` draws (from draw `m` on) is
valid for every `n` at once at level `δ ≥ 0` when `(1 − y)^N + y^k (1 − y)^(m − k) ≤ δ` for every rate `y ∈ (v, 1)`,
`k` the events among `g`'s first `m` draws. -/
theorem twoCyl_valid (U : ℕ → (ℕ → Bool) → ℝ) (v δ : ℝ) (N m : ℕ) (g : ℕ → Bool) (hδ : 0 ≤ δ)
    (hlow : ∀ n r, v ≤ U n r)
    (htrig : ∀ n r, U n r < 1 → (N ≤ n ∧ ∀ i < N, r i = false) ∨ (m ≤ n ∧ ∀ i < m, r i = g i))
    (hf : ∀ y, v < y → y < 1 → (1 - y) ^ N + y ^ evCount g m * (1 - y) ^ (m - evCount g m) ≤ δ) :
    AnytimeValid δ U := by
  sorry

/-- **The converse.** Let a record `g` of `m` draws hold `k ≥ 1` events, the first at an index `i < N`. If
`k ≤ m·x` and `(1 − x)^N + x^k (1 − x)^(m − k) < δ`, some adapted sequence valid for every `n` at once lies below `x`
on the clean record at `N` and on every record that begins with `g` at `m`. -/
theorem recovery_converse (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N m : ℕ) (g : ℕ → Bool)
    (hfirst : ∃ i < N, i < m ∧ g i = true) (hk : (evCount g m : ℝ) ≤ m * x)
    (hlt : (1 - x) ^ N + x ^ evCount g m * (1 - x) ^ (m - evCount g m) < δ) :
    ∃ U : ℕ → (ℕ → Bool) → ℝ, Adapted U ∧ AnytimeValid δ U ∧ U N (fun _ => false) < x ∧
      ∀ r : ℕ → Bool, (∀ i < m, r i = g i) → U m r < x := by
  sorry

/-- **Recovery's price is strict when `k < m·x`.** Under the premises of `recovery_price`, with the events `k` of
the record fewer than `m·x`, `(1 − x)^N + x^k (1 − x)^(m − k) < δ`: the boundary case `=` is excluded. (The bounds lie
strictly below `x`, so `recovery_price` applies at a rate `y < x`, and the left side falls strictly from `y` to `x`.) -/
theorem recovery_price_strict (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hV : AnytimeValid δ U) (N m : ℕ) (h : ℕ → Bool) (hclean : U N (fun _ => false) < x) (hrec : U m h < x)
    (hfirst : ∃ i < N, i < m ∧ h i = true) (hk : (evCount h m : ℝ) < m * x) :
    (1 - x) ^ N + x ^ evCount h m * (1 - x) ^ (m - evCount h m) < δ := by
  sorry

/-- **When `N_x` clean draws suffice for recovery, boundary included.** For a record `g` of `m` draws whose first
event comes before draw `nBelow δ x` (part 1's count `N_x`) and with `k < m·x` events, some adapted sequence valid for
every `n` at once lies below `x` after `N_x` clean draws and after every record that begins with `g` exactly when the
spend `x^k (1 − x)^(m − k)` is strictly less than the slack `δ − (1 − x)^(N_x)`. At equality, `N_x` draws do not
suffice. -/
theorem recovery_slack_strict_iff (δ x : ℝ) (hδ0 : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) (m : ℕ) (g : ℕ → Bool)
    (hfirst : ∃ i < nBelow δ x hδ0 hx0 hx1, i < m ∧ g i = true) (hk : (evCount g m : ℝ) < m * x) :
    (∃ U : ℕ → (ℕ → Bool) → ℝ, Adapted U ∧ AnytimeValid δ U ∧ U (nBelow δ x hδ0 hx0 hx1) (fun _ => false) < x ∧
      ∀ r : ℕ → Bool, (∀ i < m, r i = g i) → U m r < x) ↔
      x ^ evCount g m * (1 - x) ^ (m - evCount g m) < δ - (1 - x) ^ nBelow δ x hδ0 hx0 hx1 := by
  sorry

/-- **The boundary case** (outside check of 10.17(2)): at `x = 1/2` and `δ = 3/8`, part 1's count is `2`
(`(1/2)^1 ≥ 3/8 > (1/2)^2`), and a record of `3` draws with one event, at the first, spends `(1/2)(1/2)^2 = 1/8`,
exactly the slack `3/8 − (1/2)^2`. No sequence valid for every `n` at once at `3/8` lies below `1/2` both after `2`
clean draws and after that record: at equality, part 1's count does not suffice. -/
theorem recovery_boundary_example :
    (1 - (1 : ℝ) / 2) ^ 1 ≥ 3 / 8 ∧ (1 - (1 : ℝ) / 2) ^ 2 < 3 / 8 ∧
      (1 / 2 : ℝ) ^ 1 * (1 - 1 / 2) ^ (3 - 1) = 3 / 8 - (1 - 1 / 2) ^ 2 ∧
      ∀ U : ℕ → (ℕ → Bool) → ℝ, Adapted U → AnytimeValid (3 / 8) U → U 2 (fun _ => false) < 1 / 2 →
        1 / 2 ≤ U 3 (fun i => decide (i = 0)) := by
  sorry

open Classical in
/-- **The two-trigger sequence at `δ = 1/10`, `x = 1/5`** (`examples/recovery_slack.py`, part A): `1` until the
first `11` draws are clean or the first is an event followed by `19` clean draws, `39/200` from then on. -/
def twoTrigger : ℕ → (ℕ → Bool) → ℝ := fun n r =>
  if (11 ≤ n ∧ ∀ i < 11, r i = false) ∨ (20 ≤ n ∧ r 0 = true ∧ ∀ i, 0 < i → i < 20 → r i = false)
  then 39 / 200 else 1

/-- (helper) The record of the second trigger: an event at the first draw, then clean. -/
def firstOnly : ℕ → Bool := fun i => decide (i = 0)

/-- (helper) The second trigger is the cylinder of `firstOnly`'s first `20` draws. -/
theorem firstOnly_iff (r : ℕ → Bool) :
    (r 0 = true ∧ ∀ i, 0 < i → i < 20 → r i = false) ↔ ∀ i < 20, r i = firstOnly i := by
  sorry

theorem worked_two_trigger :
    Adapted twoTrigger ∧ AnytimeValid (1 / 10) twoTrigger ∧ twoTrigger 11 (fun _ => false) < 1 / 5 ∧
      (4 / 5 : ℝ) ^ 10 ≥ 1 / 10 ∧ (4 / 5 : ℝ) ^ 11 < 1 / 10 ∧
      (1 - 39 / 200 : ℝ) ^ 11 + 39 / 200 * (1 - 39 / 200) ^ 19 < 952 / 10000 := by
  sorry

set_option maxRecDepth 200000 in
/-- **The slack at the worked values** (`examples/recovery_slack.py`, part B): at `x = δ = 1/1000`, `N₁ = 6,905`,
and recovery after an event at the first draw fits within the slack exactly from `m = 7,263`. -/
theorem worked_recovery_slack :
    (999 / 1000 : ℝ) ^ 6905 + 1 / 1000 * (999 / 1000) ^ 7262 ≤ 1 / 1000 ∧
      1 / 1000 < (999 / 1000 : ℝ) ^ 6905 + 1 / 1000 * (999 / 1000) ^ 7261 := by
  sorry

/-- (helper) The worked recovery inequality from integers, strict: with `y = 999/1000`,
`y^N < 1/1000 − (1/1000) y^m'` when `999^N·1000^(m'+1) + 999^m'·1000^N < 1000^(N+m')`. -/
theorem rec_lt_of_nat (N m' : ℕ) (h : 999 ^ N * 1000 ^ (m' + 1) + 999 ^ m' * 1000 ^ N < 1000 ^ (N + m')) :
    (1 - (1 : ℝ) / 1000) ^ N < 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ m' := by
  sorry

set_option maxRecDepth 200000 in
/-- **The worked recovery is strictly within the slack** (`examples/recovery_slack.py`, part B): at
`x = δ = 1/1000`, `(999/1000)^6905 + (1/1000)(999/1000)^7262 < 1/1000`, so by `recovery_converse` some sequence valid
for every `n` at once lies below `1/1000` after `6,905` clean draws and after an event at the first draw followed by
`7,262` clean draws: recovery by draw `7,263` costs no clean draw. -/
theorem worked_recovery_within_slack :
    (999 / 1000 : ℝ) ^ 6905 + 1 / 1000 * (999 / 1000) ^ 7262 < 1 / 1000 ∧
    ∃ U : ℕ → (ℕ → Bool) → ℝ, Adapted U ∧ AnytimeValid (1 / 1000) U ∧ U 6905 (fun _ => false) < 1 / 1000 ∧
      ∀ r : ℕ → Bool, (∀ i < 7263, r i = decide (i = 0)) → U 7263 r < 1 / 1000 := by
  sorry

end Recovery

/-! ## B. Proposition 11.10(1) and (4): an unbounded slope, doses in quanta, a compact domain -/

section Pooled

open Veil.Review5

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- **No finite potency for `√z`.** `P(z) = √z` on `[0, 1]` has `P(0) = 0`, and for every `γ ≥ 1` the dose
`z = 1/(4γ²)` has `P(z) = 2γz > γz`; the ratios `P(z)/z` are not bounded above. -/
theorem sqrt_no_potency :
    (∀ γ : ℝ, 1 ≤ γ → Real.sqrt (1 / (4 * γ ^ 2)) = 2 * γ * (1 / (4 * γ ^ 2))) ∧
      ¬ BddAbove ((fun z => Real.sqrt z / z) '' Set.Ioc (0 : ℝ) 1) := by
  sorry

/-- **Part 1 with doses in quanta.** If the escaped part takes values in `𝒵 ⊆ {0} ∪ [z_min, Z̄]`, `z_min > 0`, and
`0 ≤ P ≤ 1`, `P 0 = 0`, then the chance of harm is at most `γ_𝒵·ῑ·Z` with `γ_𝒵 = sSup {P z / z | z ∈ 𝒵, 0 < z}`,
and `γ_𝒵 ≤ 1/z_min`. No bound on `P` between the quanta is assumed. -/
theorem pooled_potency_quantized (P : ℝ → ℝ) (Zset : Set ℝ) (zmin : ℝ) (hzmin : 0 < zmin)
    (hZ : ∀ z ∈ Zset, z = 0 ∨ zmin ≤ z) (hP0 : P 0 = 0) (hP : ∀ z ∈ Zset, 0 ≤ P z ∧ P z ≤ 1)
    (ib Z : ℝ) (μ Z' : Ω → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω) (hin : ∀ ω, Z' ω ∈ Zset)
    (hE : ∑ ω, μ ω * Z' ω ≤ ib * Z) (hib : 0 ≤ ib) :
    sSup ((fun z => P z / z) '' {z ∈ Zset | 0 < z}) ≤ 1 / zmin ∧
      ∑ ω, μ ω * P (Z' ω) ≤ sSup ((fun z => P z / z) '' {z ∈ Zset | 0 < z}) * ib * Z := by
  sorry

/-- **Part 1, the unbounded case.** If the ratios are not bounded above on `(0, Z̄]` and `ῑ > 0`, then for every
finite `γ` some all-or-nothing law of the escaped part breaks the deliberate term (`pooled_potency_sharp`). -/
theorem pooled_potency_unbounded (P : ℝ → ℝ) (Zb ib : ℝ) (hib0 : 0 < ib) (hib1 : ib ≤ 1) (hP0 : P 0 = 0)
    (hunb : ¬ BddAbove ((fun z => P z / z) '' Set.Ioc 0 Zb)) :
    ∀ γ : ℝ, ∃ z₀ ∈ Set.Ioc 0 Zb,
      ∑ b, allOrNothing ib b * P (if b then z₀ else 0) > γ * ∑ b, allOrNothing ib b * (if b then z₀ else 0) := by
  sorry

/-- (helper) A convex `P ≥ 0` on `[0, b]` with `P(0) = 0` is nondecreasing there. -/
theorem convex_mono_Icc (P : ℝ → ℝ) (b : ℝ) (hc : ConvexOn ℝ (Set.Icc 0 b) P) (hP0 : P 0 = 0)
    (hP : ∀ z, 0 ≤ z → z ≤ b → 0 ≤ P z) : MonotoneOn P (Set.Icc 0 b) := by
  sorry

/-- **Part 4 on a compact domain.** `cap_term_le` with `P` convex on `[0, m·D_max]` only, `θ ≤ D_max`. -/
theorem cap_term_le_Icc (P : ℝ → ℝ) (m : ℕ) (θ Dmax ib : ℝ) (e : ι → ℝ) (A : Finset ι) (μ Z' : Ω → ℝ)
    (hc : ConvexOn ℝ (Set.Icc 0 (m * Dmax)) P) (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ m * Dmax → 0 ≤ P z)
    (hib : 0 ≤ ib) (hθ : 0 ≤ θ) (hθD : θ ≤ Dmax) (hm : m ≤ Fintype.card ι) (he : ∀ p, 0 ≤ e p)
    (hcap : ∀ p, e p ≤ θ) (hA : A.card ≤ m) (hμ0 : ∀ ω, 0 ≤ μ ω) (hZ0 : ∀ ω, 0 ≤ Z' ω)
    (hZ : ∀ ω, Z' ω ≤ ∑ p ∈ A, e p) (hE : ∑ ω, μ ω * Z' ω ≤ ib * ∑ p ∈ A, e p) :
    ∑ ω, μ ω * P (Z' ω) ≤ ib * P (m * θ) := by
  sorry

/-- **Part 4 on a compact domain, the condition does not fall.** `cap_condition_mono` with `P` convex and `≥ 0` on
`[0, m·D_max]` only: `ῑ·P(mθ) + U·θ` is nondecreasing in `θ ∈ [0, D_max]`. -/
theorem cap_condition_mono_Icc (P : ℝ → ℝ) (m : ℕ) (ib U Dmax : ℝ) (hc : ConvexOn ℝ (Set.Icc 0 (m * Dmax)) P)
    (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ m * Dmax → 0 ≤ P z) (hib : 0 ≤ ib) (hU : 0 ≤ U) :
    MonotoneOn (fun θ => ib * P (m * θ) + U * θ) (Set.Icc 0 Dmax) := by
  sorry

/-- **Part 4 on a compact domain, the largest cap exists.** `cap_largest_exists` with `P` continuous on
`[0, m·D_max]` only. -/
theorem cap_largest_exists_Icc (P : ℝ → ℝ) (m : ℕ) (ib U a Dmax : ℝ) (hcont : ContinuousOn P (Set.Icc 0 (m * Dmax)))
    (hP0 : P 0 = 0) (ha : 0 ≤ a) (hD : 0 ≤ Dmax) :
    ∃ θ, IsGreatest {θ | 0 ≤ θ ∧ θ ≤ Dmax ∧ ib * P (m * θ) + U * θ ≤ a} θ := by
  sorry

/-- **Part 4 on a compact domain, within the allotment.** `cap_within_allotment` with `P` convex and `≥ 0` on
`[0, m·D_max]` only and `θ ≤ D_max`: if `ῑ·P(mθ) + U·θ ≤ a` the common cap `min(D, θ)` is within the allotment, and
when demand does not bind its charge is exactly `ῑ·P(mθ) + U·θ`. -/
theorem cap_within_allotment_Icc (P : ℝ → ℝ) (m : ℕ) (ib θ a Dmax : ℝ) (u D : ι → ℝ)
    (hc : ConvexOn ℝ (Set.Icc 0 (m * Dmax)) P) (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ m * Dmax → 0 ≤ P z)
    (hib : 0 ≤ ib) (hu : ∀ p, 0 ≤ u p) (hD : ∀ p, 0 ≤ D p) (hm : m ≤ Fintype.card ι) (hθ : 0 ≤ θ)
    (hθD : θ ≤ Dmax) :
    (ib * P (m * θ) + (∑ p, u p) * θ ≤ a → convexCharge m ib P u (fun p => min (D p) θ) ≤ a) ∧
    ((∀ p, θ ≤ D p) → convexCharge m ib P u (fun p => min (D p) θ) = ib * P (m * θ) + (∑ p, u p) * θ) := by
  sorry

end Pooled

/-! ## C. Proposition S4.3: the attainable set, its vertex test, a zero axis -/

section Resources

open Veil.Review5

variable {ι R Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype Ω]

/-- The doses the adversary's parties can hold: some set `A` of `min(m, n)` parties and `0 ≤ z ≤ Σ_{p∈A} e_p`. -/
def attainable (m : ℕ) (e : ι → R → ℝ) : Set (R → ℝ) :=
  {z | ∃ A : Finset ι, A.card = min m (Fintype.card ι) ∧ ∀ r, 0 ≤ z r ∧ z r ≤ ∑ p ∈ A, e p r}

/-- **The attainable set lies in the box** `B = Π_r [0, Top_m(e_{·,r})]`, for `m ≤ n` and `e ≥ 0`. (For `m > n`,
`Top_m` is `0` by convention and the inclusion fails unless `e = 0`.) -/
theorem attainable_subset_box (m : ℕ) (e : ι → R → ℝ) (he : ∀ p r, 0 ≤ e p r) (hm : m ≤ Fintype.card ι) :
    attainable m e ⊆ {z | ∀ r, 0 ≤ z r ∧ z r ≤ topSum m (fun p => e p r)} := by
  sorry

/-- (helper) A set of at most `min(m, n)` parties lies in one of exactly `min(m, n)`, and its doses are attainable. -/
theorem mem_attainable_of_le (m : ℕ) (e : ι → R → ℝ) (he : ∀ p r, 0 ≤ e p r) (A : Finset ι) (hA : A.card ≤ m)
    (z : R → ℝ) (hz : ∀ r, 0 ≤ z r ∧ z r ≤ ∑ p ∈ A, e p r) : z ∈ attainable m e := by
  sorry

/-- **S4.3(1) on the attainable set.** `vector_chance_bound` with `hP` asked on `attainable m e` only. -/
theorem vector_chance_bound_attainable (m : ℕ) (ib : ℝ) (γ : R → ℝ) (e : ι → R → ℝ) (A : Finset ι)
    (P : (R → ℝ) → ℝ) (μ : Ω → ℝ) (z' : Ω → R → ℝ) (hib : 0 ≤ ib) (hγ : ∀ r, 0 ≤ γ r) (he : ∀ p r, 0 ≤ e p r)
    (hm : m ≤ Fintype.card ι) (hA : A.card ≤ m) (hμ0 : ∀ ω, 0 ≤ μ ω) (hz0 : ∀ ω r, 0 ≤ z' ω r)
    (hz : ∀ ω r, z' ω r ≤ ∑ p ∈ A, e p r) (hE : ∀ r, ∑ ω, μ ω * z' ω r ≤ ib * ∑ p ∈ A, e p r)
    (hP : ∀ z ∈ attainable m e, P z ≤ ∑ r, γ r * z r) :
    ∑ ω, μ ω * P (z' ω) ≤ ib * topSum m (fun p => ∑ r, γ r * e p r) := by
  sorry

/-- **S4.3(2) on the attainable set**: with `P` convex in each resource on each box, the bound holds on the
attainable set exactly when it holds at the vertices of the box of every set of `min(m, n)` parties. -/
theorem vertex_test_attainable [DecidableEq R] (m : ℕ) (e : ι → R → ℝ) (γ : R → ℝ) (P : (R → ℝ) → ℝ)
    (he : ∀ p r, 0 ≤ e p r)
    (hconv : ∀ A : Finset ι, ∀ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ ∑ p ∈ A, e p r) → ∀ a,
      ConvexOn ℝ (Set.Icc 0 (∑ p ∈ A, e p a)) (fun t => P (Function.update z a t))) :
    (∀ z ∈ attainable m e, P z ≤ ∑ r, γ r * z r) ↔
      ∀ A : Finset ι, A.card = min m (Fintype.card ι) →
        ∀ v : R → ℝ, (∀ r, v r = 0 ∨ v r = ∑ p ∈ A, e p r) → P v ≤ ∑ r, γ r * v r := by
  sorry

/-- **The box asks more** (`examples/premise_boundaries.py`, part B): `m = 1`, parties `(1, 0)` and `(0, 1)`,
`P = xy`: `P` vanishes on the attainable set, while on `[0, 1]²` the bound needs `γ_x + γ_y ≥ 1`. -/
theorem attainable_weaker :
    (∀ z ∈ attainable 1 (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ), z 0 * z 1 = 0) ∧
      ∀ gx gy : ℝ, 0 ≤ gx → 0 ≤ gy →
        ((∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ gx * x + gy * y) ↔ 1 ≤ gx + gy) := by
  sorry

end Resources

/-! ## D. Proposition 13.15(5b) from a start with marked seats held -/

section Warm

open Veil.Panels4

variable {α : Type} [Fintype α]

/-- (helper) A chain at level `g`: the appointments `S` were each marked, at each the earlier ones of `S` held seats,
and at each at least `g` marked incumbents still held seats. -/
def chainEventW (mark : α → Bool) (held : List α → Finset ℕ) (inc : List α → ℕ) (g : ℕ) (S : Finset ℕ)
    (h : List α) : Prop :=
  ∀ i ∈ S, (h[i]?).any mark = true ∧ (∀ i' ∈ S, i' < i → i' ∈ held (h.take i)) ∧ g ≤ inc (h.take i)

omit [Fintype α] in
/-- (helper) The incumbents still holding seats do not rise along a history. -/
theorem inc_take_antitone (inc : List α → ℕ) (hinc : ∀ h x, inc (h ++ [x]) ≤ inc h) (H : List α) :
    Antitone fun t => inc (H.take t) := by
  sorry

omit [Fintype α] in
/-- (helper) If `j` marked hold seats at once, counting the incumbents, the appointments that brought the others form
a chain at the level of the incumbents still holding then (at most `min(h₀, j)`). -/
theorem ever_chain_warm (mark : α → Bool) (held : List α → Finset ℕ) (inc : List α → ℕ) (h₀ : ℕ)
    (hinc0 : inc [] = h₀) (hinc : ∀ h x, inc (h ++ [x]) ≤ inc h)
    (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k)) (j : ℕ) (H : List α)
    (hE : ∃ t ≤ H.length, j ≤ inc (H.take t) + markedHeld mark held (H.take t)) :
    ∃ g ∈ Finset.range (min h₀ j + 1), ∃ S ∈ (Finset.range H.length).powersetCard (j - g),
      chainEventW mark held inc g S H := by
  sorry

/-- (helper) The chain of a set `S` of appointments at level `g`: from a history with `r` of its members already made,
the chance is at most `∏_{r ≤ l < |S|} (A − (g + l))/e_min`. -/
theorem chain_le_warm (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ) (inc : List α → ℕ)
    (e : List α → ℕ) (A emin : ℕ) (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤
      ((A - (inc h + markedHeld mark held h) : ℕ) : ℝ) / e h)
    (g : ℕ) (S : Finset ℕ) :
    ∀ k h, seqChance P (chainEventW mark held inc g S) k h ≤
      ∏ l ∈ Finset.Ico (S.filter (· < h.length)).card S.card, ((A - (g + l) : ℕ) : ℝ) / emin := by
  sorry

/-- **13.15(5b), warm start.** As `sequence_union_bound`, with `h₀` marked standbys holding seats before the first
appointment (counted in `A` and in `markedHeld` until they leave: `heldInit`, a decreasing set of incumbents), the
chance that at some moment `j` or more marked standbys hold seats at once is at most
`Σ_{g ≤ min(h₀, j)} C(n, j − g) ∏_{l=g}^{j−1} (A − l)/e_min`. -/
theorem sequence_union_bound_warm (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ)
    (inc : List α → ℕ) (h₀ : ℕ) (hinc0 : inc [] = h₀) (hinc : ∀ h x, inc (h ++ [x]) ≤ inc h)
    (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k))
    (e : List α → ℕ) (A emin n j : ℕ) (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤
      ((A - (inc h + markedHeld mark held h) : ℕ) : ℝ) / e h) :
    seqChance P (fun g => ∃ t ≤ g.length, j ≤ inc (g.take t) + markedHeld mark held (g.take t)) n [] ≤
      ∑ g ∈ Finset.range (min h₀ j + 1),
        ((n.choose (j - g) : ℝ) * ∏ l ∈ Finset.Ico g j, ((A - l : ℕ) : ℝ) / emin) := by
  sorry

/-- **13.15(5b), warm start, from an empty start.** With no marked incumbent (`h₀ = 0`) the warm-start bound is the
empty-start bound of `sequence_union_bound`. -/
theorem warm_bound_at_zero (A emin n j : ℕ) :
    ∑ g ∈ Finset.range (min 0 j + 1), ((n.choose (j - g) : ℝ) * ∏ l ∈ Finset.Ico g j, ((A - l : ℕ) : ℝ) / emin) =
      (n.choose j : ℝ) * ∏ l ∈ Finset.range j, ((A - l : ℕ) : ℝ) / emin := by
  sorry

end Warm

/-! ## E. Proposition 11.4(d) and (f): the checks end, zero thresholds included -/

section Checks

open Matrix Veil.Stock2 Veil.Stock3

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (helper) A sequence that obeys a linear recurrence of order `n` and is `0` at `n` consecutive terms from `J` is
`0` from `J` on. -/
theorem rec_zero_run (s : ℕ → ℝ) (n : ℕ) (c : ℕ → ℝ)
    (hrec : ∀ t, s (t + n) = -∑ l ∈ Finset.range n, c l * s (t + l)) (J : ℕ)
    (hz : ∀ l < n, s (J + l) = 0) : ∀ j, J ≤ j → s j = 0 := by
  sorry

omit [DecidableEq ι] in
/-- (helper) **Cayley-Hamilton as a recurrence.** `A^(t+n) = −Σ_{l<n} c_l A^(t+l)`, `c` the coefficients of the
characteristic polynomial of the `n × n` matrix `A`. -/
theorem pow_charpoly_rec [DecidableEq ι] (A : Matrix ι ι ℝ) (t : ℕ) :
    A ^ (t + Fintype.card ι) = -∑ l ∈ Finset.range (Fintype.card ι), A.charpoly.coeff l • A ^ (t + l) := by
  sorry

/-- **The support lemma.** For an `n × n` matrix `Abar` and a vector `v`, if `(Abar^j v) i = 0` for `n` consecutive
`j` from `J`, then for every `j ≥ J`. (Cayley-Hamilton: `j ↦ (Abar^j v) i` obeys a linear recurrence of order `n`;
nonnegativity is not needed.) -/
theorem zero_run_stays_zero (Abar : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) (J : ℕ)
    (hz : ∀ l < Fintype.card ι, (Abar ^ (J + l) *ᵥ v) i = 0) :
    ∀ j, J ≤ j → (Abar ^ j *ᵥ v) i = 0 := by
  sorry

/-- (helper) An entry of a power is a coordinate of the power applied to a unit vector. -/
theorem pow_entry_eq (Abar : Matrix ι ι ℝ) (j : ℕ) (i m : ι) :
    (Abar ^ j) i m = (Abar ^ j *ᵥ Pi.single m 1) i := by
  sorry

omit [DecidableEq ι] in
/-- (helper) An orbit coordinate is nonnegative for `Abar, v ≥ 0`. -/
theorem orbit_nonneg [DecidableEq ι] (Abar : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ Abar i j) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (k : ℕ) (i : ι) : 0 ≤ (Abar ^ k *ᵥ v) i := by
  sorry

/-- (helper) With `N (1 − Abar) = 1` and `N, Abar, v ≥ 0`, every orbit coordinate tends to `0` (its sum is at most
`(N v) i`). -/
theorem orbit_tendsto_zero (N Abar : Matrix ι ι ℝ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j)
    (hinv : N * (1 - Abar) = 1) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (i : ι) :
    Tendsto (fun k => (Abar ^ k *ᵥ v) i) atTop (𝓝 0) := by
  sorry

/-- **The check of (d) ends, for a given `K`.** For `Abar, v ≥ 0` and `x* ≥ 0`, if from round `K` on the orbit is
below every positive threshold (as it is from the first `K` at which `w' Abar^K v ≤ w_i x*_i` for every `i` with
`x*_i > 0`, by `Veil.Final.coupled_check_finite`), then the orbit is below `x*` at every `k` exactly when it is at every
`k ≤ max(n − 1, K)`. -/
theorem coupled_check_ends_of (Abar : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ Abar i j) (v xstar : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hx : ∀ i, 0 ≤ xstar i) (K : ℕ)
    (hK : ∀ k, K ≤ k → ∀ i, 0 < xstar i → (Abar ^ k *ᵥ v) i ≤ xstar i) :
    (∀ k i, (Abar ^ k *ᵥ v) i ≤ xstar i) ↔ ∀ k ≤ max (Fintype.card ι - 1) K, ∀ i, (Abar ^ k *ᵥ v) i ≤ xstar i := by
  sorry

/-- **The check of (d) ends.** Under the premises of `coupled_check_finite` (`N (1 − Abar) = 1`, `N, Abar ≥ 0`), with
`v ≥ 0` and `x* ≥ 0`, there is `K`, a round from which the orbit is below every positive threshold, such that the
orbit is below `x*` at every `k` exactly when it is at every `k ≤ max(n − 1, K)`: the stocks with a zero threshold need
only the first `n` terms. -/
theorem coupled_check_ends (Abar N : Matrix ι ι ℝ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j)
    (hinv : N * (1 - Abar) = 1) (v xstar : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hx : ∀ i, 0 ≤ xstar i) :
    ∃ K : ℕ, (∀ k, K ≤ k → ∀ i, 0 < xstar i → (Abar ^ k *ᵥ v) i ≤ xstar i) ∧
      ((∀ k i, (Abar ^ k *ᵥ v) i ≤ xstar i) ↔
        ∀ k ≤ max (Fintype.card ι - 1) K, ∀ i, (Abar ^ k *ᵥ v) i ≤ xstar i) := by
  sorry

/-- (helper) A per-admission charge that is `0` at `n` consecutive ages from `k₀` is `0` at every age from `k₀` on
(`Abar, bbar ≥ 0`). -/
theorem delayCharge_zero_run (Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (hA : ∀ i j, 0 ≤ Abar i j)
    (hb : ∀ i, 0 ≤ bbar i) (Δ : ℕ) (i : ι) (k0 : ℕ)
    (hz : ∀ l < Fintype.card ι, delayCharge Abar bbar Δ (k0 + l) i = 0) :
    ∀ k, k0 ≤ k → delayCharge Abar bbar Δ k i = 0 := by
  sorry

/-- (helper) **Zero-threshold stocks of (f).** With the record of admissions before step `n₀ ≤ t`, if the gate's
bound on stock `i` is `0` at the `n` rounds `t, …, t + n − 1`, it is `0` at every round from `t` on. -/
theorem delayBound_zero_run (Abar : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (hA : ∀ i j, 0 ≤ Abar i j) (hb : ∀ i, 0 ≤ bbar i) (hX : ∀ i, 0 ≤ X0bar i) (he : ∀ s, 0 ≤ e s)
    (n₀ t : ℕ) (hrec : ∀ s, n₀ ≤ s → e s = 0) (ht : n₀ ≤ t) (i : ι)
    (hz : ∀ l < Fintype.card ι, delayBound Abar bbar X0bar e Δ (t + l) i ≤ 0) :
    ∀ u, t ≤ u → delayBound Abar bbar X0bar e Δ u i = 0 := by
  sorry

/-- **The check of (f) ends, zero thresholds included.** With the record of admissions before step `n₀ ≤ t`, the
gate's condition `P_u ≤ x*` for every `u ≥ t` holds exactly when it holds for `u` from `t` to
`max (t + card ι − 1) u₀`, `u₀ ≥ n₀` a round given by `delay_check_ends` at a level `y* > 0` with `y* ≤ w_i x*_i`
for every positive threshold (as `y* = min {w_i x*_i | x*_i > 0}` is): the zero-threshold stocks need the rounds
`t, …, t + n − 1` only. -/
theorem delay_check_ends_zero (N Abar : Matrix ι ι ℝ) (bbar X0bar xstar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (ρ ystar : ℝ) (n₀ t : ℕ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1)
    (hρ0 : 0 < ρ) (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (hX : ∀ i, 0 ≤ X0bar i)
    (he : ∀ s, 0 ≤ e s) (hrec : ∀ s, n₀ ≤ s → e s = 0) (ht : n₀ ≤ t) (hx : ∀ i, 0 ≤ xstar i)
    (hy : 0 < ystar) (hys : ∀ i, 0 < xstar i → ystar ≤ coupledW N i * xstar i) :
    ∃ u₀, n₀ ≤ u₀ ∧ delayTail N bbar X0bar e Δ ρ u₀ ≤ ystar ∧
      ((∀ u, t ≤ u → ∀ i, delayBound Abar bbar X0bar e Δ u i ≤ xstar i) ↔
        ∀ u, t ≤ u → u ≤ max (t + Fintype.card ι - 1) u₀ → ∀ i, delayBound Abar bbar X0bar e Δ u i ≤ xstar i) := by
  sorry

end Checks

/-! ## F. Proposition 10.22(b): the baseline and its boundary -/

section Baseline

open Veil.Review5

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **10.22(b), the baseline.** Under `slack_equal_demand`'s premises (`c' = γ(ῑ − λ) > 0`), `H* = H(0)` with
`H(0) = m γ λ d + λ d Σ_p u°_p`, and `H(e) − H* = c'·Top_m(e) + Σ_p (u_p − λu°_p) e_p`. -/
theorem slack_equal_demand_baseline [Nonempty ι] (m : ℕ) (g ib l d : ℝ) (lam u uo D : ι → ℝ)
    (hc : 0 < g * (ib - l)) (hu : ∀ p, l * uo p ≤ u p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hd : 0 ≤ d)
    (hDd : ∀ p, D p = d) (hlam : ∀ p, lam p = l) :
    Guarantee2.leastHazard m g ib lam u uo D = m * g * l * d + l * d * ∑ p, uo p ∧
      ∀ e, riskHazard m g ib lam u uo D e - Guarantee2.leastHazard m g ib lam u uo D =
        hazard m (g * (ib - l)) (fun p => u p - l * uo p) e := by
  sorry

end Baseline

/-! ## G. The race over chains: the lives that step 3 debits meet `hlives` -/

section RaceDebits

open Veil.Leftovers

variable {α : Type} [Fintype α]

omit [Fintype α] in
/-- **The lives step 3 debits for one chain along a path** (Section 10, "The guarantee", last paragraph): reading the
outcomes `xs` (oldest first) after the history `h`, each rise of the ratio, `max 0 (r (x :: h) − r h)`, is debited
while the chain can still harm, that is, until the attempt that ends it in a harm or a catch. With `r` the largest
ratio certified so far, `r` does not fall and `max 0 (r (x :: h) − r h)` is the rise. -/
def lifeDebit (harm caught : List α → α → Bool) (r : List α → ℝ) : List α → List α → ℝ
  | [], _ => 0
  | x :: xs, h => if harm h x || caught h x then 0 else max 0 (r (x :: h) - r h) + lifeDebit harm caught r xs (x :: h)

omit [Fintype α] in
/-- (helper) The debits are nonnegative. -/
theorem lifeDebit_nonneg (harm caught : List α → α → Bool) (r : List α → ℝ) :
    ∀ xs h, 0 ≤ lifeDebit harm caught r xs h := by
  sorry

omit [Fintype α] in
/-- **The step-3 debit invariant.** In the process stopped when the certificates fail, the ratio at which a chain ends
is at most its ratio at the start plus the rises debited while it could still harm: whatever the certificates do,
the stopped chain ends no later than the chain itself. -/
theorem chainEnd_stop_le_debit (G : List α → Bool) (harm caught : List α → α → Bool) (r : List α → ℝ) :
    ∀ xs h, chainEnd (stopHarm G harm) (stopCaught G caught) r xs h ≤ r h + lifeDebit harm caught r xs h := by
  sorry

omit [Fintype α] in
/-- **`hlives` holds for the lives that step 3 debits.** On every path, the sum over the chains of the ratios at which
they end in the process stopped when the certificates fail is at most the lives debited: each chain's ratio at the
start plus every rise while it can still harm. -/
theorem hlives_of_debits {ι : Type} (G : List α → Bool) (C : Finset ι) (harmc caught : ι → List α → α → Bool)
    (r : ι → List α → ℝ) (h : List α) :
    ∑ c ∈ C, chainEnd (stopHarm G (harmc c)) (stopCaught G (caught c)) (r c) h.reverse [] ≤
      ∑ c ∈ C, (r c [] + lifeDebit (harmc c) (caught c) (r c) h.reverse []) := by
  sorry

/-- **The race with a ratio that rises, summed over the chains, with step 3's debits (Section 10, "The guarantee",
the last paragraph): `Pr(severe harm by T) ≤ Pr(G fails) + L₀`.** `race_chains_guarantee` with its premise `hlives`
discharged: the lives debited along a path are each chain's ratio at the start plus each rise while the chain can
still harm (`lifeDebit`), and the ledger's premise is that these debits and the allotments of the rounds before `T`
sum to at most `L₀` on every reachable path. -/
theorem race_chains_debited {β ι : Type} [DecidableEq β] (P : Process α) (obs : α → β) (G : List α → Bool)
    (harm harmO : List α → α → Bool) (C : Finset ι) (harmc caught : ι → List α → α → Bool) (r : ι → List α → ℝ)
    (a : List β → ℝ) (L₀ : ℝ) (T : ℕ)
    (hG : G [] = true) (hGmono : ∀ h x, G (x :: h) = true → G h = true)
    (hsplit : ∀ h x, G h = true → harm h x = true →
      harmO h x = true ∨ ∃ c ∈ C, harmc c h x = true ∧ chainLive (caught c) h = true)
    (hr0 : ∀ c h, 0 ≤ r c h)
    (hratio : ∀ c ∈ C, ∀ h, Reach P h → G h = true →
      raceHarmNext P.law (harmc c) h ≤
        r c h * (raceHarmNext P.law (harmc c) h + raceCatchNext P.law (harmc c) (caught c) h))
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harmO G t o ≤ a o * Measured.obsMass P obs t o)
    (hledger : ∀ h, Reach P h → h.length = T → ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs) +
      ∑ c ∈ C, (r c [] + lifeDebit (harmc c) (caught c) (r c) h.reverse []) ≤ L₀) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  sorry

end RaceDebits

end

end Veil.Review7
