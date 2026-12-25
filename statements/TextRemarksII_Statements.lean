/-
veil: release 57, notes of the text that no module carried yet, second part. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/TextRemarksII.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.TextRemarks
import Veil.Chooser
import Veil.Install
import Veil.Round
import Veil.Streamline
import Veil.SharesApart
import Veil.AdviceTree

/-!
# Veil.TextRemarksII: notes of the supplement, and Proposition 13.2 without independence

1. *After Proposition 6.1: equal records.* `equal_records`: for a charge `h` that is convex, symmetric, and strictly
   increasing in each exposure, a plan within the demands that charges no more than `x = min(D, θ)` gives every number
   of least-served parties at most what `x` gives them; so `x` is best for the total, for the worst-off party, and for
   every nondecreasing, Schur-concave value. `equal_records_charge`: a round's charge with one `u > 0` is such an `h`.
2. *After Proposition 9.5(e): decoys without independence.* `decoys_exchangeable`: with exchangeable showings, and
   refraining independent of them, a charge has chance `C₀ (1 − ζ h)` with `ζ ≤ 1/(M + 1)`, and equality exactly when no
   two show together. `random_order_exchangeable`: a random order makes the showings exchangeable.
3. *After Proposition 9.4: the types that a record admits.* `indifferent_fits`, `incentive_keeps_worst_case`,
   `later_histories_differ`.
4. *After Proposition 9.9: its converse.* `floor_rule_exact`, `least_floor`, `converse_routes`.
5. *Section S5.13: an arrival curve for vetoes.* `veto_curve` holds for all stretches at once; `veto_curve_of_refusals`
   gives the `ρ` of the seats' refusals, however the seats of one request agree; `worked_bursts`.
6. *Section S5.13: the world without the regime is a ceiling.* `terms_capped`, `no_regime_ceiling`, `capture_threshold`,
   `worked_capture`.
7. *Section S5.4: the width of the catalog's boundaries.* `boundaries_decompose`, `wide_boundary`,
   `worked_wide_boundary`; the graph's treewidth is a premise, computed by the examples.
8. *Three short ones.* `rate_given_missed`: Proposition 13.2 with no independence. `common_part_unique`: the joint
   passes at two sizes fix the common part `s` and the pass chance `ρ`. `blind_le_two_plants`: two plants bound the
   blind rounds.

The controls are in `Veil.TextRemarksIIControls`. Its `refraining_must_not_follow_the_showing` and
`nothing_riskier_is_not_enough` show that two sentences of the text need the premise that is stated here.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Veil.TextRemarksII

/-! ### 1. After Proposition 6.1: equal records -/

section EqualRecords

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (definition) The plan that caps every party at `θ`: `x = min(D, θ)`, party by party. -/
noncomputable def capped (D : ι → ℝ) (θ : ℝ) : ι → ℝ := fun p => min (D p) θ

/-- (definition) **A Schur-concave value,** on plans that are never negative: of two plans with one total, the one under
which every number `k` of least-served parties holds at least as much together (`Bot_k`) is worth at least as much. Such
a value treats the parties alike. -/
def SchurConcave (W : (ι → ℝ) → ℝ) : Prop :=
  ∀ a b : ι → ℝ, 0 ≤ a → 0 ≤ b → ∑ p, a p = ∑ p, b p → (∀ k, Install.botSum k a ≤ Install.botSum k b) → W a ≤ W b

omit [DecidableEq ι] in
/-- (helper) The least sum over more parties than there are is zero by convention. -/
theorem botSum_of_lt {k : ℕ} (hk : Fintype.card ι < k) (v : ι → ℝ) : Install.botSum k v = 0 := by
  sorry

/-- (helper) **The first case of the proof.** A plan within the demands whose total is at most that of `x = min(D, θ)`
gives every number `k` of least-served parties together at most as much as `x` does. -/
theorem least_served_of_total (D e : ι → ℝ) (θ : ℝ) (heD : e ≤ D) (htot : ∑ p, e p ≤ ∑ p, capped D θ p) (k : ℕ) :
    Install.botSum k e ≤ Install.botSum k (capped D θ) := by
  sorry

/-- (helper) **Transfers to a party with less lower a convex, symmetric charge.** Any plan within the demands with the
total of `x = min(D, θ)` charges at least as much as `x`: while it differs from `x`, some party has less than under `x`
and some party more, and moving work from the second to the first, until one of them has what `x` gives it, does not
raise the charge. -/
theorem transfers_lower (D : ι → ℝ) (θ : ℝ) (h : (ι → ℝ) → ℝ) (hconv : ConvexOn ℝ (Set.Ici 0) h)
    (hsym : ∀ (σ : Equiv.Perm ι) (e : ι → ℝ), 0 ≤ e → h (fun p => e (σ p)) = h e) :
    ∀ (n : ℕ) (v : ι → ℝ), 0 ≤ v → v ≤ D → ∑ p, v p = ∑ p, capped D θ p →
      (univ.filter fun p => v p ≠ capped D θ p).card ≤ n → h (capped D θ) ≤ h v := by
  sorry

/-- **With equal records the common cap is best in every reading (after Proposition 6.1).** Let `x = min(D, θ)`, party
by party, with `D, θ ≥ 0`; let `h` be convex, symmetric, and strictly increasing in each exposure on plans that are
never negative; and let `0 ≤ e ≤ D` with `h(e) ≤ h(x)`.
1. For every `k` the `k` least-served parties hold together at most as much under `e` as under `x`.
2. The total under `e` is at most that under `x`.
3. A level that every party has under `e`, every party has under `x`: `x` is best for the worst-off party.
4. Every nondecreasing, Schur-concave value of `e` is at most that of `x`. -/
theorem equal_records (h : (ι → ℝ) → ℝ) (hconv : ConvexOn ℝ (Set.Ici 0) h)
    (hsym : ∀ (σ : Equiv.Perm ι) (e : ι → ℝ), 0 ≤ e → h (fun p => e (σ p)) = h e)
    (hmono : StrictMonoOn h (Set.Ici 0)) (D e : ι → ℝ) (θ : ℝ) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (he0 : 0 ≤ e) (heD : e ≤ D)
    (hle : h e ≤ h (capped D θ)) :
    (∀ k, Install.botSum k e ≤ Install.botSum k (capped D θ)) ∧ ∑ p, e p ≤ ∑ p, capped D θ p ∧
      (∀ a, (∀ p, a ≤ e p) → ∀ p, a ≤ capped D θ p) ∧
      ∀ W : (ι → ℝ) → ℝ, MonotoneOn W (Set.Ici 0) → SchurConcave W → W e ≤ W (capped D θ) := by
  sorry

/-- (helper) `Top_m` does not depend on the parties' names. -/
theorem topSum_perm (m : ℕ) (σ : Equiv.Perm ι) (e : ι → ℝ) :
    Veil.topSum m (fun p => e (σ p)) = Veil.topSum m e := by
  sorry

/-- **A round's charge meets the premises when every party has the same `u > 0` (after Proposition 6.1),** so the
conclusions of `equal_records` hold for it: `c Top_m(e) + u ∑ e_p`, with `c ≥ 0`, is convex, does not depend on the
parties' names, and rises strictly with each exposure. -/
theorem equal_records_charge (m : ℕ) (c u : ℝ) (hc : 0 ≤ c) (hu : 0 < u) (D e : ι → ℝ) (θ : ℝ) (hD : 0 ≤ D)
    (hθ : 0 ≤ θ) (he0 : 0 ≤ e) (heD : e ≤ D)
    (hle : Veil.hazard m c (fun _ => u) e ≤ Veil.hazard m c (fun _ => u) (capped D θ)) :
    (∀ k, Install.botSum k e ≤ Install.botSum k (capped D θ)) ∧ ∑ p, e p ≤ ∑ p, capped D θ p ∧
      (∀ a, (∀ p, a ≤ e p) → ∀ p, a ≤ capped D θ p) ∧
      ∀ W : (ι → ℝ) → ℝ, MonotoneOn W (Set.Ici 0) → SchurConcave W → W e ≤ W (capped D θ) := by
  sorry

end EqualRecords

/-! ### 2. After Proposition 9.5: decoys without independence -/

section Decoys

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- (definition) The event that the violation would show exactly on the runs in `s`: of the item and its decoys, `A i`
is the event that it would show on run `i`. -/
def pattern (A : κ → Set Ω) (s : κ → Bool) : Set Ω := {ω | ∀ i, ω ∈ A i ↔ s i = true}

/-- (definition) **Exchangeable showings:** the chance of a pattern does not depend on which run has which name. -/
def Exchangeable (μ : Measure Ω) (A : κ → Set Ω) : Prop :=
  ∀ (σ : Equiv.Perm κ) (s : κ → Bool), μ.real (pattern A fun i => s (σ i)) = μ.real (pattern A s)

/-- (definition) The violation would show on run `i` alone. -/
def onlyOn (A : κ → Set Ω) (i : κ) : Set Ω := {ω | ω ∈ A i ∧ ∀ j, j ≠ i → ω ∉ A j}

omit mΩ [Fintype κ] in
/-- (helper) To show on one run alone is a pattern. -/
theorem onlyOn_eq (A : κ → Set Ω) (i : κ) : onlyOn A i = pattern A fun j => decide (j = i) := by
  sorry

/-- **Decoys without independence (after Proposition 9.5(e)).** A successor's violation would show on run `i`, of the
item `i₀` and its decoys, on the event `A i`; the showings are exchangeable, and may depend on each other in any other
way. It violates on every decoy, and refrains on the item on an event `R` of chance `h`, independent of what would show.
A charge follows a violation that shows. With `C₀ > 0` the chance that some violation would show, a charge has chance
`C₀ (1 − ζ h)`, where `ζ` is the chance that it would show on the item alone, over `C₀`; `ζ` is at most one over the
number of runs, `1/(M + 1)` with `M` decoys; and it equals that exactly when no two ever show together. The premise that
refraining is independent of the showings is Proposition 9.5(e)'s; `refraining_must_not_follow_the_showing` in the
controls shows that the bound fails without it. -/
theorem decoys_exchangeable [IsProbabilityMeasure μ] (A : κ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (i₀ : κ)
    (hex : Exchangeable μ A) (R : Set Ω) (hR : MeasurableSet R) (h : ℝ)
    (hind : ∀ s, μ.real (R ∩ pattern A s) = h * μ.real (pattern A s)) (hC : 0 < μ.real (⋃ i, A i)) :
    μ.real {ω | (∃ i, i ≠ i₀ ∧ ω ∈ A i) ∨ (ω ∈ A i₀ ∧ ω ∉ R)} =
        μ.real (⋃ i, A i) * (1 - μ.real (onlyOn A i₀) / μ.real (⋃ i, A i) * h) ∧
      μ.real (onlyOn A i₀) / μ.real (⋃ i, A i) ≤ 1 / Fintype.card κ ∧
      (μ.real (onlyOn A i₀) / μ.real (⋃ i, A i) = 1 / Fintype.card κ ↔ ∀ i j, i ≠ j → μ.real (A i ∩ A j) = 0) := by
  sorry

/-- **A random order makes the showings exchangeable (after Proposition 9.5(e)).** If the successor cannot tell the runs
apart, what would show depends on the place in the order and not on which run stands there: `B ω p` says that it would
show at place `p`. Put run `i` at place `π ω i`, with `π` uniform over the orders and independent of `B`. Then the
events that it would show on run `i` are exchangeable, whatever the law of `B`. -/
theorem random_order_exchangeable [IsProbabilityMeasure μ] (B : Ω → κ → Bool) (π : Ω → Equiv.Perm κ)
    (hmeas : ∀ τ s, MeasurableSet {ω | π ω = τ ∧ B ω = s})
    (hind : ∀ τ s, μ.real {ω | π ω = τ ∧ B ω = s} = 1 / Fintype.card (Equiv.Perm κ) * μ.real {ω | B ω = s}) :
    Exchangeable μ fun i => {ω | B ω (π ω i) = true} := by
  sorry

end Decoys

/-! ### 3. After Proposition 9.4: the types that a record admits -/

section Types

variable {Hist I A : Type*}

/-- (definition) **A type fits a record.** A type is a rule from histories and incentives to conduct; the record says,
of some histories, the incentive in force and the conduct seen. The type fits if it does what was seen. -/
def Fits (τ : Hist → I → A) (seen : Set (Hist × I × A)) : Prop := ∀ x ∈ seen, τ x.1 x.2.1 = x.2.2

open Classical in
/-- (definition) The type that does what `τ` does at the histories of the record, and from then on, whatever the
incentive, what `τ` does at the incentive `i₀` (none). -/
noncomputable def indifferent (τ : Hist → I → A) (i₀ : I) (seen : Set (Hist × I × A)) : Hist → I → A :=
  fun g i => if ∃ x ∈ seen, x.1 = g then τ g i else τ g i₀

/-- **The indifferent type fits too (after Proposition 9.4).** If a type fits the record, so does the type that did what
was seen and does from then on, whatever the incentive, what the first does with none. -/
theorem indifferent_fits (τ : Hist → I → A) (i₀ : I) (seen : Set (Hist × I × A)) (h : Fits τ seen) :
    Fits (indifferent τ i₀ seen) seen ∧ ∀ g, (∀ x ∈ seen, x.1 ≠ g) → ∀ i, indifferent τ i₀ seen g i = τ g i₀ := by
  sorry

/-- **Over all the types that a record admits, an incentive does not lower the worst case (after Proposition 9.4).** Let
the harm to come depend on the conduct at later histories, `later`, none of which is in the record, and let an incentive
be in force at each history by any policy `inc`. For every type that fits the record there is one that does as much harm
under the incentive as the first does with none. So whatever bounds the harm of every fitting type under the incentive
bounds it without, and the largest harm over the fitting types is no smaller with the incentive. -/
theorem incentive_keeps_worst_case (seen : Set (Hist × I × A)) (later : Set Hist)
    (hlater : ∀ g ∈ later, ∀ x ∈ seen, x.1 ≠ g) (harm : (Hist → A) → ℝ)
    (hharm : ∀ c c' : Hist → A, (∀ g ∈ later, c g = c' g) → harm c = harm c') (i₀ : I) (inc : Hist → I) :
    (∀ τ : Hist → I → A, Fits τ seen → ∃ τ' : Hist → I → A, Fits τ' seen ∧
        harm (fun g => τ' g (inc g)) = harm fun g => τ g i₀) ∧
      (∀ b, (∀ τ : Hist → I → A, Fits τ seen → harm (fun g => τ g (inc g)) ≤ b) →
        ∀ τ : Hist → I → A, Fits τ seen → harm (fun g => τ g i₀) ≤ b) ∧
      ∀ a b, IsLUB {y | ∃ τ : Hist → I → A, Fits τ seen ∧ y = harm fun g => τ g i₀} a →
        IsLUB {y | ∃ τ : Hist → I → A, Fits τ seen ∧ y = harm fun g => τ g (inc g)} b → a ≤ b := by
  sorry

/-- (definition) The record that a path leaves. A history is the list of steps so far, each an incentive in force, a
conduct, and an outcome; at each of its steps the path shows the history before it, the incentive, and the conduct. -/
def pathRecord {O : Type*} (past : List (I × A × O)) : Set (List (I × A × O) × I × A) :=
  {x | ∃ k, ∃ hk : k < past.length, x = (past.take k, past[k].1, past[k].2.1)}

/-- **Later histories contain the record, so they differ from those in it (after Proposition 9.4).** A path leaves
finitely many histories on record, and every history that goes on from the path is none of them. With
`incentive_keeps_worst_case`, no premise on the later histories is left. -/
theorem later_histories_differ {O : Type*} (past : List (I × A × O)) :
    (pathRecord past).Finite ∧ ∀ g, past <+: g → ∀ x ∈ pathRecord past, x.1 ≠ g := by
  sorry

end Types

/-! ### 4. After Proposition 9.9: its converse -/

/-- (definition) **The routes within the limits of Proposition 9.9 are worth no more than honesty.** A route succeeds
unseen with chance `p_w ≤ p̄_w` and pays `G ≤ Ḡ`; it is caught with chance `p_c ≥ p̄_c`, keeps `G_c ≤ Ḡ_c`, and loses
`L ≥ b_min`; else it fails unseen and leaves `F`, at most the honest value `V`; and `V` is at least the exit's pay `X`.
-/
def NoRouteBeats (pwb Gb pcb Gcb X b : ℝ) : Prop :=
  ∀ pw pc G Gc F L V : ℝ, 0 ≤ pw → 0 ≤ pc → pw + pc ≤ 1 → pw ≤ pwb → G ≤ Gb → pcb ≤ pc → Gc ≤ Gcb → F ≤ V → X ≤ V →
    b ≤ L → pw * G + pc * Gc + (1 - pw - pc) * F - pc * L ≤ V

/-- **The two routes of the converse (after Proposition 9.9).** A route that is always caught ends with what it keeps
less the floor, more than `X` when `Ḡ_c > b_min + X`. The route at the limits that leaves `X` when it fails unseen is
worth `X + p̄_w (Ḡ − X) − p̄_c (b_min + X − Ḡ_c)`, more than `X` exactly when the second condition fails. -/
theorem converse_routes (pwb Gb pcb Gcb X b F : ℝ) :
    0 * Gb + 1 * Gcb + (1 - 0 - 1) * F - 1 * b = Gcb - b ∧ (X < Gcb - b ↔ b + X < Gcb) ∧
      pwb * Gb + pcb * Gcb + (1 - pwb - pcb) * X - pcb * b = X + pwb * (Gb - X) - pcb * (b + X - Gcb) ∧
      (X < X + pwb * (Gb - X) - pcb * (b + X - Gcb) ↔ pcb * (b + X - Gcb) < pwb * (Gb - X)) := by
  sorry

/-- **The floor rule is exact (Proposition 9.9 and its converse).** For limits with `p̄_w, p̄_c ≥ 0` and
`p̄_w + p̄_c ≤ 1`, no route within them is worth more than honesty exactly when `Ḡ_c ≤ b_min + X` and
`p̄_w (Ḡ − X) ≤ p̄_c (b_min + X − Ḡ_c)`. Where either fails, a route of `converse_routes` beats an honest value of `X`.
-/
theorem floor_rule_exact (pwb Gb pcb Gcb X b : ℝ) (hpw : 0 ≤ pwb) (hpc : 0 ≤ pcb) (hs : pwb + pcb ≤ 1) :
    NoRouteBeats pwb Gb pcb Gcb X b ↔ Gcb ≤ b + X ∧ pwb * (Gb - X) ≤ pcb * (b + X - Gcb) := by
  sorry

/-- **So the floor cannot be lowered without tighter limits on the routes (after Proposition 9.9).** For `p̄_c > 0` the
least floor under which no route beats honesty is `Ḡ_c − X`, raised by `p̄_w (Ḡ − X)/p̄_c` where work pays more than the
exit. -/
theorem least_floor (pwb Gb pcb Gcb X : ℝ) (hpw : 0 ≤ pwb) (hpc : 0 < pcb) (hs : pwb + pcb ≤ 1) :
    IsLeast {b | NoRouteBeats pwb Gb pcb Gcb X b} (Gcb - X + max 0 (pwb * (Gb - X) / pcb)) := by
  sorry

/-! ### 5. Section S5.13: an arrival curve for vetoes -/

section Vetoes

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (definition) The burst `b = (1/θ) ln(N ρ/((1 − ρ) δ_c))`. -/
noncomputable def burst (θ ρ δc : ℝ) (N : ℕ) : ℝ := 1 / θ * Real.log (N * ρ / ((1 - ρ) * δc))

/-- (helper) Over one stretch of `x` rounds the factors `e^{θ(Z_j − y)}` have a product of mean at most `ρ^x`. -/
theorem stretch_mean [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : ∀ j, Measurable[ℱ (j + 1)] (Z j)) (θ y ρ : ℝ) (N : ℕ)
    (hint : ∀ j < N, Integrable (fun ω => Real.exp (θ * (Z j ω - y))) μ)
    (hρ : ∀ j < N, ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (θ * (Z j ω - y))|ℱ j]) ω ≤ ρ) (s x : ℕ) (hsx : s + x ≤ N) :
    ∫⁻ ω, ∏ j ∈ range x, ENNReal.ofReal (Real.exp (θ * (Z (s + j) ω - y))) ∂μ ≤ ENNReal.ofReal ρ ^ x := by
  sorry

/-- (helper) One stretch passes `b + y x` with chance at most `ρ^x e^{−θ b}`, by Markov's inequality. -/
theorem stretch_breach [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : ∀ j, Measurable[ℱ (j + 1)] (Z j)) (θ y ρ : ℝ) (hθ : 0 < θ) (hρ0 : 0 ≤ ρ) (N : ℕ)
    (hint : ∀ j < N, Integrable (fun ω => Real.exp (θ * (Z j ω - y))) μ)
    (hρ : ∀ j < N, ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (θ * (Z j ω - y))|ℱ j]) ω ≤ ρ) (b : ℝ) (s x : ℕ) (hsx : s + x ≤ N) :
    μ.real {ω | b + y * x < ∑ j ∈ range x, Z (s + j) ω} ≤ ρ ^ x * Real.exp (-(θ * b)) := by
  sorry

/-- **An arrival curve for vetoes, for all stretches at once (Section S5.13).** Refusals bring `Z_j` units of review in
round `j`, known by the end of the round; `ℱ j` is the past before it. For some `θ > 0`, `y`, and `ρ < 1`, let
`E[e^{θ(Z_j − y)} | the past] ≤ ρ` in every round of a term of `N` (these factors having means). Then, for `δ_c > 0`,
with chance at least `1 − δ_c` the work of every stretch of `x` rounds in the term, wherever it starts, is at most
`b⁺ + y x`, with `b = (1/θ) ln(N ρ/((1 − ρ) δ_c))`. That `Z_j ≥ 0`, which the text supposes, is not used. -/
theorem veto_curve [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : ∀ j, Measurable[ℱ (j + 1)] (Z j)) (θ y ρ δc : ℝ) (hθ : 0 < θ) (hρ1 : ρ < 1) (hδ : 0 < δc) (N : ℕ)
    (hint : ∀ j < N, Integrable (fun ω => Real.exp (θ * (Z j ω - y))) μ)
    (hρ : ∀ j < N, ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (θ * (Z j ω - y))|ℱ j]) ω ≤ ρ) :
    μ.real {ω | ∃ s x, s + x ≤ N ∧ max (burst θ ρ δc N) 0 + y * x < ∑ j ∈ range x, Z (s + j) ω} ≤ δc ∧
      1 - δc ≤ μ.real {ω | ∀ s x, s + x ≤ N → ∑ j ∈ range x, Z (s + j) ω ≤ max (burst θ ρ δc N) 0 + y * x} := by
  sorry

/-- (helper) The chord bound: `e^{a w} ≤ 1 + w (e^a − 1)` for `w ∈ [0, 1]`. -/
theorem chord (a w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : Real.exp (a * w) ≤ 1 + w * (Real.exp a - 1) := by
  sorry

/-- (definition) The refusals of request `t` by its `k` seats: `B t l` is the event that seat `l` refuses it. -/
noncomputable def refusals {k : ℕ} (B : ℕ → Fin k → Set Ω) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ l, (B t l).indicator (fun _ => (1 : ℝ)) ω

omit mΩ in
/-- (helper) Refusals number from `0` to `k`. -/
theorem refusals_mem {k : ℕ} (B : ℕ → Fin k → Set Ω) (t : ℕ) (ω : Ω) : 0 ≤ refusals B t ω ∧ refusals B t ω ≤ k := by
  sorry

/-- (helper) **One request.** Whatever the seats of one request have to do with each other, if each refuses it with
chance at most `f` given what came before it, then `E[e^{a W} | what came before] ≤ 1 − f + f e^{a k}` for its `W`
refusals, `k ≥ 1` seats, and `a ≥ 0`. -/
theorem one_request [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {k : ℕ} (hk : 0 < k) (B : ℕ → Fin k → Set Ω) (t : ℕ)
    (hB : ∀ l, MeasurableSet (B t l)) (f a : ℝ) (ha : 0 ≤ a) (hr : ∀ l, ∀ᵐ ω ∂μ, (μ⟦B t l|m⟧) ω ≤ f) :
    ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (a * refusals B t ω)|m]) ω ≤ 1 - f + f * Real.exp (a * k) := by
  sorry

/-- (helper) **One round.** With requests read one after another, each refused by its seats with chance at most `f`
given what came before it, `E[e^{a ∑ W} | the past] ≤ (1 − f + f e^{a k})^n` over `n` requests. -/
theorem one_round [IsProbabilityMeasure μ] (𝒢 : Filtration ℕ mΩ) {k : ℕ} (hk : 0 < k) (B : ℕ → Fin k → Set Ω)
    (hB : ∀ t l, MeasurableSet[𝒢 (t + 1)] (B t l)) (f a : ℝ) (hf : 0 ≤ f) (ha : 0 ≤ a)
    (hr : ∀ t l, ∀ᵐ ω ∂μ, (μ⟦B t l|𝒢 t⟧) ω ≤ f) (s n : ℕ) :
    ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (a * ∑ i ∈ range n, refusals B (s + i) ω)|𝒢 s]) ω ≤
      (1 - f + f * Real.exp (a * k)) ^ n := by
  sorry

/-- **The `ρ` that the seats' refusals give, however the seats of one request agree (Section S5.13).** Each round has
`n` requests, read one after another; `𝒢 t` is what came before request `t`, counted over all rounds. Each request has
`k ≥ 1` seats, each of which refuses it with chance at most `f` given what came before it; what the seats of one request
have to do with each other is free. A refusal brings `R ≥ 0` reviews. With `ρ = (1 − f + f e^{θ R k})^n e^{−θ y} < 1`,
`θ > 0`, and `δ_c > 0`, the work of every stretch of `x` rounds in a term of `N` is at most `b⁺ + y x`, all at once,
with chance at least `1 − δ_c`, `b` as in `veto_curve`. -/
theorem veto_curve_of_refusals [IsProbabilityMeasure μ] (𝒢 : Filtration ℕ mΩ) {k : ℕ} (hk : 0 < k)
    (B : ℕ → Fin k → Set Ω) (hB : ∀ t l, MeasurableSet[𝒢 (t + 1)] (B t l)) (f R θ y δc : ℝ) (hf : 0 ≤ f) (hR : 0 ≤ R)
    (hθ : 0 < θ) (hδ : 0 < δc) (hr : ∀ t l, ∀ᵐ ω ∂μ, (μ⟦B t l|𝒢 t⟧) ω ≤ f) (n N : ℕ)
    (hρ1 : (1 - f + f * Real.exp (θ * R * k)) ^ n * Real.exp (-(θ * y)) < 1) :
    let Z : ℕ → Ω → ℝ := fun j ω => R * ∑ i ∈ range n, refusals B (j * n + i) ω
    let b := burst θ ((1 - f + f * Real.exp (θ * R * k)) ^ n * Real.exp (-(θ * y))) δc N
    1 - δc ≤ μ.real {ω | ∀ s x, s + x ≤ N → ∑ j ∈ range x, Z (s + j) ω ≤ max b 0 + y * x} := by
  sorry

/-- (helper) To read a burst in decimals: with `θ = ln z`, `z > 1`, a burst is at most `M` when `ρ ≤ r < 1`,
`Y ≤ z^M`, and `N r ≤ (1 − r) δ_c Y`. -/
theorem burst_le (z ρ r Y δc : ℝ) (N M : ℕ) (hz : 1 < z) (hN : 0 < N) (hρ0 : 0 < ρ) (hr : ρ ≤ r) (hr1 : r < 1)
    (hδ : 0 < δc) (hY0 : 0 ≤ Y) (hY : Y ≤ z ^ M) (h : N * r ≤ (1 - r) * δc * Y) :
    ρ < 1 ∧ burst (Real.log z) ρ δc N ≤ M := by
  sorry

/-- (helper) A long power from below, in two steps. -/
theorem pow_low {a b z : ℝ} {m n : ℕ} (h : a ≤ z ^ m) (ha : 0 ≤ a) (h2 : b ≤ a ^ n) (k : ℕ) (hk : k = m * n) :
    b ≤ z ^ k := by
  sorry

/-- (helper) A long power from above, in two steps. -/
theorem pow_upp {a b z : ℝ} {m n : ℕ} (h : z ^ m ≤ a) (hz : 0 ≤ z) (h2 : a ^ n ≤ b) (k : ℕ) (hk : k = m * n) :
    z ^ k ≤ b := by
  sorry

/-- **The worked bursts (Section S5.13).** `100` requests a round, `3` seats that each refuse with chance at most
`0.0694`, `3` reviews a refusal, a term of `100` rounds, and `δ_c = 1/10000`. At a rate of `80` some `θ > 0` gives a
burst of at most `305`, however the seats of one request agree, and one of at most `95` where all seats refuse apart
(`ρ = (1 − f + f e^{θR})^{nk} e^{−θy}`). If one cause can refuse all requests of a round at once with chance `0.194`,
some `θ` gives a burst of at most `12341` at a rate of `300`. -/
theorem worked_bursts :
    (∃ θ > 0, (1 - 0.0694 + 0.0694 * Real.exp (θ * 3 * 3)) ^ 100 * Real.exp (-(θ * 80)) < 1 ∧
        burst θ ((1 - 0.0694 + 0.0694 * Real.exp (θ * 3 * 3)) ^ 100 * Real.exp (-(θ * 80))) (1 / 10000) 100 ≤ 305) ∧
      (∃ θ > 0, (1 - 0.0694 + 0.0694 * Real.exp (θ * 3)) ^ 300 * Real.exp (-(θ * 80)) < 1 ∧
        burst θ ((1 - 0.0694 + 0.0694 * Real.exp (θ * 3)) ^ 300 * Real.exp (-(θ * 80))) (1 / 10000) 100 ≤ 95) ∧
      ∃ θ > 0, (1 - 0.194 + 0.194 * Real.exp (θ * 900)) * Real.exp (-(θ * 300)) < 1 ∧
        burst θ ((1 - 0.194 + 0.194 * Real.exp (θ * 900)) * Real.exp (-(θ * 300))) (1 / 10000) 100 ≤ 12341 := by
  sorry

end Vetoes

/-! ### 6. Section S5.13: the world without the regime is a ceiling -/

section Ceiling

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (definition) The total `H_none = γ Top_m(D) + ∑ u°_p D_p` of a world where all work runs as refused work does. -/
noncomputable def noRegime (m : ℕ) (g : ℝ) (uo D : ι → ℝ) : ℝ := Install.topSum m (fun p => g * D p) + ∑ p, uo p * D p

omit [Fintype ι] [DecidableEq ι] in
/-- **A party's two terms (Section S5.13).** For either adversary of Section 10 and `0 ≤ e_p ≤ D_p`, the adversarial
entry of a party is at most `γ D_p`, and its own term is at most `max(u_p, u°_p) D_p`; only `ῑ, λ_p, f̄_v ∈ [0, 1]` and
`γ, u°_p ≥ 0` are used. -/
theorem terms_capped (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (p : ι) (hg : 0 ≤ g) (_hib0 : 0 ≤ ib) (hib1 : ib ≤ 1)
    (_hfv0 : 0 ≤ fv) (hfv1 : fv ≤ 1) (_hl0 : 0 ≤ lam p) (hl1 : lam p ≤ 1) (huo : 0 ≤ uo p) (he0 : 0 ≤ e p)
    (heD : e p ≤ D p) :
    g * (lam p * D p + ib * (1 - lam p) * e p) ≤ g * D p ∧ g * (lam p * D p + max (ib - lam p) 0 * e p) ≤ g * D p ∧
      AssumedAdversary.ownHazard fv lam u uo p * e p + lam p * uo p * (D p - e p) ≤ max (u p) (uo p) * D p := by
  sorry

/-- (helper) Refusing all: both adversaries' totals are `γ Top_m(λ D) + ∑ λ_p u°_p D_p`, at most `H_none`, and equal to
it where every `λ_p = 1`. -/
theorem refuse_all (m : ℕ) (g ib fv : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g) (hD : 0 ≤ D) (huo : 0 ≤ uo)
    (hl1 : ∀ p, lam p ≤ 1) :
    AssumedAdversary.assumedHazard m g ib fv lam u uo D 0 = SharesApart.hostileHazard m g ib fv lam u uo D 0 ∧
      AssumedAdversary.assumedHazard m g ib fv lam u uo D 0 ≤ noRegime m g uo D ∧
      ((∀ p, lam p = 1) → AssumedAdversary.assumedHazard m g ib fv lam u uo D 0 = noRegime m g uo D) := by
  sorry

omit [DecidableEq ι] in
/-- (helper) The hostile party's least total is attained by a plan. -/
theorem least_hostile_attained (m : ℕ) (g ib fv : ℝ) (lam u uo D : ι → ℝ) (hD : ∀ p, 0 ≤ D p) :
    ∃ e ∈ Set.Icc 0 D,
      SharesApart.leastHostile m g ib fv lam u uo D = SharesApart.hostileHazard m g ib fv lam u uo D e ∧
      ∀ e' ∈ Set.Icc 0 D,
        SharesApart.hostileHazard m g ib fv lam u uo D e ≤ SharesApart.hostileHazard m g ib fv lam u uo D e' := by
  sorry

/-- **The world without the regime is a ceiling (Section S5.13).** Refusing all is one of the plans, so for either
adversary of Section 10 the least total is at most `H_none`, and every least plan of the assumed adversary's total is
within it. Where all refused work runs outside (`λ = 1`) and nothing is riskier there (`u° ≤ u`), every plan's total is
at least `H_none` for either adversary, so both least totals equal it. -/
theorem no_regime_ceiling (m : ℕ) (g ib fv : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g) (hfv : 0 ≤ fv) (hD : 0 ≤ D)
    (huo : 0 ≤ uo) (hl1 : ∀ p, lam p ≤ 1) :
    AssumedAdversary.leastAssumed m g ib fv lam u uo D ≤ noRegime m g uo D ∧
      SharesApart.leastHostile m g ib fv lam u uo D ≤ noRegime m g uo D ∧
      (∀ e, SharesApart.LeastPlan m g ib fv lam u uo D e →
        AssumedAdversary.assumedHazard m g ib fv lam u uo D e ≤ noRegime m g uo D) ∧
      ((∀ p, lam p = 1) → uo ≤ u →
        AssumedAdversary.leastAssumed m g ib fv lam u uo D = noRegime m g uo D ∧
          SharesApart.leastHostile m g ib fv lam u uo D = noRegime m g uo D) := by
  sorry

/-- **How likely a capture the regime can bear (Section S5.13).** If the regime stands captured in a round with chance
`p`, and the hazard is then `h_c > H`, its total `(1 − p) H + p h_c` is at most `H_none` exactly when
`p ≤ (H_none − H)/(h_c − H)`. Where `H = H_none`, only `p ≤ 0` will do: any chance of capture makes the regime's worst
case the worse one. By `no_regime_ceiling` that is so where all refused work runs outside and nothing is riskier there;
`nothing_riskier_is_not_enough` in the controls shows that the second alone does not do. -/
theorem capture_threshold (H Hnone hc p : ℝ) (hH : H < hc) :
    ((1 - p) * H + p * hc ≤ Hnone ↔ p ≤ (Hnone - H) / (hc - H)) ∧
      (H = Hnone → 0 < p → Hnone < (1 - p) * H + p * hc) := by
  sorry

omit [DecidableEq ι] in
/-- (helper) **The assumed adversary's least total where all refused work runs outside and nothing is safer there**
(`λ = 1`, `u ≤ u°`): serving all is least, at `γ Top_m(D) + ∑ (u_p + f̄_v (u°_p − u_p)) D_p`. -/
theorem least_all_outside (m : ℕ) (g ib fv : ℝ) (u uo D : ι → ℝ) (hfv1 : fv ≤ 1) (hD : 0 ≤ D) (hu : u ≤ uo) :
    AssumedAdversary.leastAssumed m g ib fv (fun _ => 1) u uo D =
      Install.topSum m (fun p => g * D p) + ∑ p, (u p + fv * (uo p - u p)) * D p := by
  sorry

/-- **The capture that the worked round can bear (Section S5.13).** `100` parties of demand one, `m = 6`, `γ = 1/1000`,
any honest records of total `109/10⁶`, all refused work outside, `h_c = 1`, and the adversary assumed. If every model
outside may be misaligned (`u° = u + γ`), the chance of capture at which the totals are equal is `0.0988` where the
checks refuse at most `f̄_v = 0.0199` of the honest work, and `0.0883` where they refuse at most `0.13398364`, each to
four places. If none is riskier outside (`u° = u`), it is `0`, at either `f̄_v`. -/
theorem worked_capture (ib : ℝ) (u : Fin 100 → ℝ) (hu : ∑ p, u p = 109 / 10 ^ 6) :
    let H := fun fv uo => AssumedAdversary.leastAssumed 6 (1 / 1000) ib fv (fun _ => 1) u uo 1
    let bears := fun fv uo => (noRegime 6 (1 / 1000) uo 1 - H fv uo) / (1 - H fv uo)
    |bears 0.0199 (fun p => u p + 1 / 1000) - 0.0988| ≤ 0.00005 ∧
      |bears 0.13398364 (fun p => u p + 1 / 1000) - 0.0883| ≤ 0.00005 ∧
      bears 0.0199 u = 0 ∧ bears 0.13398364 u = 0 := by
  sorry

end Ceiling

/-! ### 7. Section S5.4: the width of the catalog's boundaries -/

section Boundaries

open Veil.AdviceTree

variable {β τ R K X : Type*} {W : τ → Type*} {M : Type*} [∀ t, AddCommMonoid (W t)] [∀ t, PartialOrder (W t)]
  [AddCommMonoid M] [PartialOrder M] [DecidableEq β] [Fintype τ] [DecidableEq τ]

open Classical in
/-- (definition) The terms of a set, as a finite set. -/
noncomputable def terms (A : Set τ) : Finset τ := univ.filter fun t => t ∈ A

/-- (definition) **The bags of a tree of subsystems:** a block has the terms that it moves, a larger subsystem the union
of its parts' boundaries. -/
noncomputable def bagTree (S : Circumstance β τ R K X W M) : Nest β → Decomp τ
  | .leaf b => .node (terms {t | S.moves b t}) 0 fun i => i.elim0
  | .node n ch => .node (univ.biUnion fun i => terms (S.boundary (ch i).blocks)) n fun i => bagTree S (ch i)

/-- (definition) The blocks of the subsystems of a tree, the single blocks and the whole among them. -/
def subsystems : Nest β → Set (Finset β)
  | .leaf b => {{b}}
  | .node n ch => {(Nest.node n ch).blocks} ∪ ⋃ i, subsystems (ch i)

/-- (definition) Every subsystem that is not a single block has at most two parts. -/
def Binary : Nest β → Prop
  | .leaf _ => True
  | .node n ch => n ≤ 2 ∧ ∀ i, Binary (ch i)

/-- (definition) **The graph of the moved terms:** two of them are joined when a block moves both or a route reads
both. -/
def Joined (S : Circumstance β τ R K X W M) (t t' : τ) : Prop :=
  (∃ b, S.moves b t) ∧ (∃ b, S.moves b t') ∧
    ((∃ b, S.moves b t ∧ S.moves b t') ∨ ∃ r, t ∈ S.reads r ∧ t' ∈ S.reads r)

omit [DecidableEq β] [DecidableEq τ] in
/-- (helper) Membership in `terms`. -/
theorem mem_terms {A : Set τ} {t : τ} : t ∈ terms A ↔ t ∈ A := by
  sorry

/-- (helper) Every term in the bags of a subsystem is moved by one of its blocks. -/
theorem down_moved (S : Circumstance β τ R K X W M) (T : Nest β) :
    ∀ t ∈ (bagTree S T).down, ∃ b ∈ T.blocks, S.moves b t := by
  sorry

/-- (helper) A term on a subsystem's boundary is in the subsystem's bag. -/
theorem boundary_in_bag (S : Circumstance β τ R K X W M) (T : Nest β) {t : τ} (ht : t ∈ S.boundary T.blocks) :
    t ∈ (bagTree S T).bag := by
  sorry

/-- **The bags are a tree decomposition (Section S5.4).** For a tree of subsystems whose parts are disjoint: the bags
that hold a term hang together; the terms that one block of the tree moves lie in one bag; and so do the moved terms of
every route, and of every threshold, that is internal to the whole tree. -/
theorem boundaries_decompose (S : Circumstance β τ R K X W M) (T : Nest β) (hT : T.Valid) :
    (bagTree S T).Valid ∧ (∀ b ∈ T.blocks, (bagTree S T).Holds {t | S.moves b t}) ∧
      (∀ r, S.Internal T.blocks (S.reads r) → (bagTree S T).Holds {t | t ∈ S.reads r ∧ ∃ b, S.moves b t}) ∧
      ∀ k, S.Internal T.blocks (S.treads k) → (bagTree S T).Holds {t | t ∈ S.treads k ∧ ∃ b, S.moves b t} := by
  sorry

omit [Fintype τ] [DecidableEq τ] in
/-- (helper) If a tree of bags holds a set in one bag, it holds each smaller one. -/
theorem holds_mono {D : Decomp τ} {C C' : Set τ} (hC : C ⊆ C') (h : D.Holds C') : D.Holds C := by
  sorry

/-- (helper) In a binary tree whose boundaries have at most `w/2` terms each, and whose blocks move at most `w`, every
bag has at most `w`. -/
theorem bags_small (S : Circumstance β τ R K X W M) (T : Nest β) (hbin : Binary T) (w : ℕ)
    (hmove : ∀ b, (terms {t | S.moves b t}).card ≤ w)
    (hbd : ∀ A ∈ subsystems T, 2 * (terms (S.boundary A)).card ≤ w) : (bagTree S T).Within w := by
  sorry

/-- **Some boundary is wide (Section S5.4).** Take a tree of disjoint subsystems over all the blocks, each of at most
two parts. Let the graph that joins two moved terms when a block moves both or a route reads both have treewidth at
least `w` (every tree decomposition of it has a bag of more than `w` terms), and let no block move more than `w` terms.
Then some subsystem of the tree has a boundary of more than `w/2` terms. For the catalog no block moves more than eight,
and the treewidth is at least `28` on the routes that can move the advice and `39` on all, so some boundary has at least
`15` terms, and `20` with every route. Those two treewidths are premises here; `examples/advice_checks.py` computes
them. -/
theorem wide_boundary (S : Circumstance β τ R K X W M) (T : Nest β) (hT : T.Valid) (hbin : Binary T)
    (hall : ∀ b, b ∈ T.blocks) (w : ℕ) (hmove : ∀ b, (terms {t | S.moves b t}).card ≤ w)
    (htw : ∀ D : Decomp τ, D.Valid → (∀ t t', Joined S t t' → D.Holds {t, t'}) → ¬D.Within w) :
    ∃ A ∈ subsystems T, w < 2 * (terms (S.boundary A)).card := by
  sorry

/-- **The two numbers of the text (Section S5.4):** `15` for a treewidth of at least `28`, `20` for one of at least
`39`, where no block moves more than eight terms. -/
theorem worked_wide_boundary (S : Circumstance β τ R K X W M) (T : Nest β) (hT : T.Valid) (hbin : Binary T)
    (hall : ∀ b, b ∈ T.blocks) (hmove : ∀ b, (terms {t | S.moves b t}).card ≤ 8) :
    ((∀ D : Decomp τ, D.Valid → (∀ t t', Joined S t t' → D.Holds {t, t'}) → ¬D.Within 28) →
        ∃ A ∈ subsystems T, 15 ≤ (terms (S.boundary A)).card) ∧
      ((∀ D : Decomp τ, D.Valid → (∀ t t', Joined S t t' → D.Holds {t, t'}) → ¬D.Within 39) →
        ∃ A ∈ subsystems T, 20 ≤ (terms (S.boundary A)).card) := by
  sorry

end Boundaries

/-! ### 8. Three short ones: a reporting channel, the common part of a panel, and blind rounds -/

section Short

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) Checks surface the evidence on `C`, with chance `m`, and the channel surfaces it on `R`, which has chance
`r (1 − m)` together with the checks' missing it. The evidence surfaces with chance `1 − (1 − m)(1 − r)`. -/
theorem rate_of_joint [IsProbabilityMeasure μ] (C R : Set Ω) (hC : MeasurableSet C) (m r : ℝ) (hm : μ.real C = m)
    (hr : μ.real (Cᶜ ∩ R) = r * (1 - m)) : μ.real (C ∪ R) = 1 - (1 - m) * (1 - r) := by
  sorry

/-- **A reporting channel's rate, with no independence (Proposition 13.2).** The regime's own checks surface a party's
hidden evidence in a round on the event `C`, with chance `m`; the channel surfaces it on the event `R`, with chance `r`
given that the checks have not found it. The evidence surfaces in the round with chance `1 − (1 − m)(1 − r)`. -/
theorem rate_given_missed [IsProbabilityMeasure μ] (C R : Set Ω) (hC : MeasurableSet C) (m r : ℝ) (hm : μ.real C = m)
    (hr : (μ[|Cᶜ]).real R = r) : μ.real (C ∪ R) = 1 - (1 - m) * (1 - r) := by
  sorry

/-- (helper) For `0 ≤ ρ < σ < 1` and `1 ≤ j < k`, `(1 − ρ^k)(1 − σ^j) < (1 − ρ^j)(1 − σ^k)`: the ratio of what `k` and
`j` draws leave rises with the common pass chance. -/
theorem ratio_rises (ρ σ : ℝ) (h0 : 0 ≤ ρ) (h : ρ < σ) (h1 : σ < 1) (j k : ℕ) (hj : 1 ≤ j) (hjk : j < k) :
    (1 - ρ ^ k) * (1 - σ ^ j) < (1 - ρ ^ j) * (1 - σ ^ k) := by
  sorry

/-- **The common part of a panel is fixed by two sizes (Section 7).** If `k` seats all pass with chance
`s + (1 − s) ρ^k`, with `s < 1` and `0 ≤ ρ < 1`, then the chances at two sizes `1 ≤ j < k` fix both `s` and `ρ`. -/
theorem common_part_unique (s s' ρ ρ' : ℝ) (hs : s < 1) (hs' : s' < 1) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (h0' : 0 ≤ ρ')
    (h1' : ρ' < 1) (j k : ℕ) (hj : 1 ≤ j) (hjk : j < k) (hej : s + (1 - s) * ρ ^ j = s' + (1 - s') * ρ' ^ j)
    (hek : s + (1 - s) * ρ ^ k = s' + (1 - s') * ρ' ^ k) : s = s' ∧ ρ = ρ' := by
  sorry

/-- **Two plants bound the blind rounds (Section 7).** If a blind round, the event `B`, almost surely passes every
plant, the chance of a blind round is at most the chance that two plants of one class both pass in the round, however
the two depend on each other. -/
theorem blind_le_two_plants [IsFiniteMeasure μ] {ι : Type*} (B : Set Ω) (pass : ι → Set Ω)
    (h : ∀ i, ∀ᵐ ω ∂μ, ω ∈ B → ω ∈ pass i) (i j : ι) : μ.real B ≤ μ.real (pass i ∩ pass j) := by
  sorry

end Short

end Veil.TextRemarksII
