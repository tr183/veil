/-
veil: the results left after the work packages (Sections 4 to 9, 11, 12 and 13 and Section S2 of the supplement).
STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Rest.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
Contents: Proposition 4.4 part 1 and a decision procedure for its test; the sharpness of the mimicry bound; the
sharpness of Proposition 5.6(2); Corollary 5.2's second form for observations of any kind; the factor two of the union
bound over parties and lineages; the least bound of Proposition 8.1(d); the S2 instance's breakpoints; Propositions
7.6, 7.4 (all but Ville's inequality), 7.7(b), 7.9 and 7.12(2)(iii) in the panel model of Proposition 7.3; the
reserved-seat escape bound; Section 12's panel figures; the requalification charge; the score lemmas of Section 9.3;
Propositions 11.8 and 11.9; Proposition 13.4 with the reach, 13.5(3), and the spillover figures; Proposition 12.7 on a
registry with a clock; the revocation and capture statements of Section 12; Proposition 7.16(a); the uniqueness
of the leximin allocation on a convex set (Proposition 10.5, item 1); Proposition 12.8 with names in several units
under one count; the attained Markov step of Proposition 13.10; the refusals of a unanimous panel (Section 14.5); and
the kernel's version clause (the catalog's Section 3.5, safeguard O14).
-/
import Mathlib
import Veil.Gate
import Veil.Checks
import Veil.TopSum
import Veil.Generations
import Veil.Panels
import Veil.KernelLimits
import Veil.Round
import Veil.Risk
import Veil.Rule
import Veil.Kernel
import Veil.Spillover
import Veil.Effects

open scoped BigOperators

namespace Veil.Rest

section SweepGates

/-! ### Theorem 4.1 and Proposition 4.4: choosing the routes to keep -/

section Routes

variable {O : Type} [DecidableEq O]

/-- **Theorem 4.1, the minimal gate attains the test when anything does.** If some public gate passes every route of
`good` and stops a route `r`, the minimal gate of `good` stops `r` too. -/
theorem gate_minimal_attains (good : Finset (List (Visit O))) (g : O → Bool)
    (hg : ∀ r ∈ good, passes g r = true) (r : List (Visit O)) (hr : passes g r = false) :
    passes (minimalGate good) r = false := by
  sorry

/-- The test of Theorem 4.1 for a set `chosen` of required routes: every prohibited route has a veto-capable visit
whose observation is seen at no veto-capable visit of a chosen route. -/
def choiceTest (chosen bad : Finset (List (Visit O))) : Prop :=
  ∀ r ∈ bad, ∃ v ∈ r, v.veto = true ∧ ¬ ∃ r' ∈ chosen, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs

instance (chosen bad : Finset (List (Visit O))) : Decidable (choiceTest chosen bad) := by
  unfold choiceTest; infer_instance

/-- **Proposition 4.4(1), choosing the routes to keep.** Let each task `i` of a finite set have a finite set
`tasks i` of routes, any one of which serves it, and let `bad` be the finite set of prohibited routes. Some public gate
passes a route of every task and stops every prohibited route exactly when some choice `σ` of one route per task,
taken as the required routes, meets the test of Theorem 4.1. -/
theorem choose_routes_iff {ι : Type} [Fintype ι] (tasks : ι → Finset (List (Visit O)))
    (bad : Finset (List (Visit O))) :
    (∃ g : O → Bool, (∀ i, ∃ r ∈ tasks i, passes g r = true) ∧ ∀ r ∈ bad, passes g r = false) ↔
      ∃ σ : ι → List (Visit O), (∀ i, σ i ∈ tasks i) ∧ choiceTest (Finset.univ.image σ) bad := by
  sorry

/-- **Proposition 4.4(2), membership in NP: the certificate's check.** A Boolean check of a choice of routes,
computed by the decision procedure of the test (bounded quantifiers over finite sets). -/
def choiceCheck (chosen bad : Finset (List (Visit O))) : Bool :=
  decide (choiceTest chosen bad)

/-- **Proposition 4.4(2), membership in NP: the check decides the test.** `choiceCheck` returns `true` on a choice
exactly when the choice meets the test of Theorem 4.1, so a choice is a certificate checked by a terminating
computation. (Polynomial time is not stated.) -/
theorem choose_routes_check (chosen bad : Finset (List (Visit O))) :
    choiceCheck chosen bad = true ↔ choiceTest chosen bad := by
  sorry

/-- **Proposition 4.4, the existence of a gate is decidable.** A Boolean check over the finitely many choices of one
route per task (`Fin k` tasks). -/
def gateCheck {k : ℕ} (tasks : Fin k → Finset (List (Visit O))) (bad : Finset (List (Visit O))) : Bool :=
  decide (∃ σ : (i : Fin k) → tasks i, choiceTest (Finset.univ.image fun i => (σ i).1) bad)

/-- **Proposition 4.4, the check over all choices decides whether a gate exists.** `gateCheck` returns `true`
exactly when some public gate passes a route of every task and stops every prohibited route. -/
theorem choose_routes_gateCheck {k : ℕ} (tasks : Fin k → Finset (List (Visit O)))
    (bad : Finset (List (Visit O))) :
    gateCheck tasks bad = true ↔
      ∃ g : O → Bool, (∀ i, ∃ r ∈ tasks i, passes g r = true) ∧ ∀ r ∈ bad, passes g r = false := by
  sorry

end Routes

/-- **Proposition 4.4, the check computes.** On the reduction's instance of one variable and the clause `x₀`
(task 0 has the routes through `a₀ = (0, true)` and `b₀ = (0, false)`; the clause route shows `b₀`), the check is
evaluated by the kernel and returns `true` (keep `a₀`); with the clauses `x₀` and `¬x₀` it returns `false`. -/
theorem choose_routes_check_example :
    gateCheck (O := Fin 1 × Bool) (fun _ : Fin 1 => {[⟨(0, true), true⟩], [⟨(0, false), true⟩]})
        {[⟨(0, false), true⟩]} = true ∧
      gateCheck (O := Fin 1 × Bool) (fun _ : Fin 1 => {[⟨(0, true), true⟩], [⟨(0, false), true⟩]})
        {[⟨(0, false), true⟩], [⟨(0, true), true⟩]} = false := by
  sorry

/-! ### Section 3: the mimicry bound is attained -/

/-- **Section 3, the mimicry bound is attained.** Laws `P` (adversarial) and `Q` (honest) on a finite space of
histories, with the same total mass. The test that flags exactly the histories more likely under `P` than under `Q`
flags `P` with chance exactly its chance under `Q` plus the total variation distance `(Σ_ω |P ω − Q ω|)/2`, the bound of
`Veil.mimicry_tv`. -/
theorem mimicry_tv_attained {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) (hPQ : ∑ ω, P ω = ∑ ω, Q ω) :
    ∑ ω ∈ Finset.univ.filter (fun ω => Q ω < P ω), P ω =
      ∑ ω ∈ Finset.univ.filter (fun ω => Q ω < P ω), Q ω + (∑ ω, |P ω - Q ω|) / 2 := by
  sorry

/-! ### Proposition 5.6(2): the sum of the rates is attained -/

section FailSum

/-- (helper) The mass of the cases at which a predicate holds. -/
def massOf {X : Type} [Fintype X] (P : X → ℝ) (s : X → Prop) [DecidablePred s] : ℝ :=
  ∑ x, if s x then P x else 0

/-- **Proposition 5.6(2) is sharp for any rates.** For any `K ≥ 1` rates `r k ∈ [0, 1]` there are a finite set of
cases with a law `P`, failure sets `f k` with `Pr(f k) = r k`, and an assignment `π` that reads the case (`o(x) = x`)
whose chance of failure `F = Σ_x P x · [f (π x) x]` is exactly `min(1, Σ_k r k)`. -/
theorem fail_sum_attained (K : ℕ) (hK : 0 < K) (r : Fin K → ℝ) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) :
    ∃ (X : Type) (_ : Fintype X) (P : X → ℝ) (f : Fin K → X → Bool) (π : X → Fin K),
      (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ k, ∑ x, (if f k x = true then P x else 0) = r k) ∧
      ∑ x, (if f (π x) x = true then P x else 0) = min 1 (∑ k, r k) := by
  sorry

end FailSum

/-! ### Section 6: the union bound over parties and lineages overstates at most twofold -/

section UnionTerm

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The work the adversary controls when it holds the parties `A` and the lineages `Λ`: all the work of its parties,
and the work of the other parties on its lineages. `E p l` is the work of party `p` on lineage `l`. -/
def unionControl (E : ι → κ → ℝ) (A : Finset ι) (Λ : Finset κ) : ℝ :=
  ∑ p ∈ A, ∑ l, E p l + ∑ l ∈ Λ, ∑ p ∈ Aᶜ, E p l

/-- **Section 6, the union bound covers the work controlled.** For nonnegative work, every `m` parties and `m_L`
lineages control at most `Top_m(E) + Top_{m_L}(E^L)`, with `E` the parties' totals and `E^L` the lineage totals. -/
theorem union_term_ge (E : ι → κ → ℝ) (hE : ∀ p l, 0 ≤ E p l) (m mL : ℕ) (A : Finset ι) (Λ : Finset κ)
    (hA : A.card = m) (hΛ : Λ.card = mL) :
    unionControl E A Λ ≤ topSum m (fun p => ∑ l, E p l) + topSum mL (fun l => ∑ p, E p l) := by
  sorry

/-- **Section 6, and overstates at most twofold.** For nonnegative work and `m ≤ n`, `m_L ≤ n_L`, some `m` parties
and `m_L` lineages control at least the larger of `Top_m(E)` and `Top_{m_L}(E^L)`, so the union bound is at most twice
the work the adversary controls. -/
theorem union_term_le_two (E : ι → κ → ℝ) (hE : ∀ p l, 0 ≤ E p l) (m mL : ℕ) (hm : m ≤ Fintype.card ι)
    (hmL : mL ≤ Fintype.card κ) :
    ∃ A : Finset ι, ∃ Λ : Finset κ, A.card = m ∧ Λ.card = mL ∧
      max (topSum m (fun p => ∑ l, E p l)) (topSum mL (fun l => ∑ p, E p l)) ≤ unionControl E A Λ ∧
      topSum m (fun p => ∑ l, E p l) + topSum mL (fun l => ∑ p, E p l) ≤ 2 * unionControl E A Λ := by
  sorry

/-- **Section 6, the factor two is attained.** One party whose work, `1`, is all on one lineage: at `m = m_L = 1`
the union bound is `2` and the adversary controls `1`. -/
theorem union_term_two_attained :
    topSum 1 (fun p : Fin 1 => ∑ l : Fin 1, (fun _ _ => (1 : ℝ)) p l) +
        topSum 1 (fun l : Fin 1 => ∑ p : Fin 1, (fun _ _ => (1 : ℝ)) p l) = 2 ∧
      ∀ (A : Finset (Fin 1)) (Λ : Finset (Fin 1)), A.card = 1 → Λ.card = 1 →
        unionControl (fun _ _ => (1 : ℝ)) A Λ = 1 := by
  sorry

end UnionTerm

/-! ### Supplement S2: the checked instance and its breakpoints -/

/-- The instance of Section S2 (`examples/tiers_sweep.py`): `n = 5`, `m = 3`, `c = 249/1000`, allotment `1`. -/
def tiersC : ℚ := 249 / 1000

/-- The records `u` of the S2 instance. -/
def tiersU : Fin 5 → ℚ := ![1121 / 1000, 729 / 500, 16 / 125, 231 / 200, 61 / 500]

/-- The demands `D` of the S2 instance. -/
def tiersD : Fin 5 → ℚ := ![1287 / 1000, 441 / 1000, 259 / 250, 1413 / 1000, 277 / 250]

/-- Structure A (weights below the first breakpoint): parties 3 and 5 served in full, 1 and 4 at `x`, 2 at `0`. -/
def tiersEA : Fin 5 → ℚ := ![4959 / 63125, 0, 259 / 250, 4959 / 63125, 277 / 250]

/-- Structure B: parties 3 and 5 in full, the other three at the floor `φ`. -/
def tiersEB : Fin 5 → ℚ := ![4959 / 99575, 4959 / 99575, 259 / 250, 4959 / 99575, 277 / 250]

/-- Structure B2: party 5 in full, the other four at the floor `ψ`. -/
def tiersEB2 : Fin 5 → ℚ := ![147233 / 1090000, 147233 / 1090000, 147233 / 1090000, 147233 / 1090000, 277 / 250]

/-- Structure C: the common cap `θ = 1/(c·m + Σ u)`. -/
def tiersEC : Fin 5 → ℚ := fun _ => 1000 / 4731

/-- The program's objective `J(e; ϖ) = ϖ·F(e) + ((1 − ϖ)/n)·Σ_p e_p`, given the floor `F` and the total. -/
def tiersJ (F S w : ℚ) : ℚ := w * F + (1 - w) / 5 * S

/-- **Supplement S2, the four structures are feasible.** Each allocation meets `0 ≤ e ≤ D` and costs exactly the
allotment `1`: `c` times the sum of its three largest entries (each other entry is at most each of the three) plus
`Σ_p u_p e_p`. -/
theorem tiers_breakpoints_feasible :
    (∀ p, 0 ≤ tiersEA p ∧ tiersEA p ≤ tiersD p) ∧ (∀ p, 0 ≤ tiersEB p ∧ tiersEB p ≤ tiersD p) ∧
      (∀ p, 0 ≤ tiersEB2 p ∧ tiersEB2 p ≤ tiersD p) ∧ (∀ p, 0 ≤ tiersEC p ∧ tiersEC p ≤ tiersD p) ∧
      -- A: the three largest are parties 5, 3 and 1; parties 2 and 4 are at most each of them
      (tiersEA 1 ≤ tiersEA 0 ∧ tiersEA 3 ≤ tiersEA 0 ∧ tiersEA 0 ≤ tiersEA 2 ∧ tiersEA 0 ≤ tiersEA 4) ∧
      tiersC * (tiersEA 4 + tiersEA 2 + tiersEA 0) + ∑ p, tiersU p * tiersEA p = 1 ∧
      (tiersEB 1 ≤ tiersEB 0 ∧ tiersEB 3 ≤ tiersEB 0 ∧ tiersEB 0 ≤ tiersEB 2 ∧ tiersEB 0 ≤ tiersEB 4) ∧
      tiersC * (tiersEB 4 + tiersEB 2 + tiersEB 0) + ∑ p, tiersU p * tiersEB p = 1 ∧
      (tiersEB2 2 ≤ tiersEB2 0 ∧ tiersEB2 3 ≤ tiersEB2 0 ∧ tiersEB2 0 ≤ tiersEB2 1 ∧ tiersEB2 1 ≤ tiersEB2 4) ∧
      tiersC * (tiersEB2 4 + tiersEB2 1 + tiersEB2 0) + ∑ p, tiersU p * tiersEB2 p = 1 ∧
      tiersC * (3 * (1000 / 4731)) + ∑ p, tiersU p * tiersEC p = 1 := by
  sorry

/-- **Supplement S2, the floors.** Every party gets at least `min(D_p, F)`, and some party gets exactly `F` with
demand above it, so `F` is the allocation's floor: `0` for A, `φ = 4959/99575` for B, `ψ = 147233/1090000` for B2 and
`θ = 1000/4731` for C. -/
theorem tiers_breakpoints_floors :
    (∀ p, min (tiersD p) 0 ≤ tiersEA p) ∧ tiersEA 1 = 0 ∧ 0 < tiersD 1 ∧
      (∀ p, min (tiersD p) (4959 / 99575) ≤ tiersEB p) ∧ tiersEB 0 = 4959 / 99575 ∧ 4959 / 99575 < tiersD 0 ∧
      (∀ p, min (tiersD p) (147233 / 1090000) ≤ tiersEB2 p) ∧ tiersEB2 0 = 147233 / 1090000 ∧
        147233 / 1090000 < tiersD 0 ∧
      (∀ p, min (tiersD p) (1000 / 4731) ≤ tiersEC p) ∧ tiersEC 0 = 1000 / 4731 ∧ 1000 / 4731 < tiersD 0 := by
  sorry

/-- **Supplement S2, the breakpoints.** With the floors and totals of the four structures, the objective lines of A
and B cross at `ϖ = 391/13016 ≈ 0.0300`, of B and B2 at `2852/4737 ≈ 0.6021`, and of B2 and the common cap at
`ϖ*_D = 2876/4731 ≈ 0.6079`, which is also `r/(1 + r)` for Proposition S2.2's ratio `r` at B2. Among the four
structures, A is best on `[0, 391/13016]`, B on `[391/13016, 2852/4737]`, B2 on `[2852/4737, 2876/4731]` and the
common cap on `[2876/4731, 1]`. The floors print as `0.0498` and `0.1351` and the cap as `0.2114`. (Optimality over
every feasible allocation, the linear programs of the script, is not part of this statement.) -/
theorem tiers_breakpoints :
    let SA := ∑ p, tiersEA p
    let SB := ∑ p, tiersEB p
    let SB2 := ∑ p, tiersEB2 p
    let SC := ∑ p, tiersEC p
    let JA := fun w => tiersJ 0 SA w
    let JB := fun w => tiersJ (4959 / 99575) SB w
    let JB2 := fun w => tiersJ (147233 / 1090000) SB2 w
    let JC := fun w => tiersJ (1000 / 4731) SC w
    JA (391 / 13016) = JB (391 / 13016) ∧ JB (2852 / 4737) = JB2 (2852 / 4737) ∧
      JB2 (2876 / 4731) = JC (2876 / 4731) ∧
      (let r := ((SB2 - SC) / 5) / (1000 / 4731 - 147233 / 1090000); r / (1 + r) = 2876 / 4731) ∧
      (∀ w, 0 ≤ w → w ≤ 391 / 13016 → JB w ≤ JA w ∧ JB2 w ≤ JA w ∧ JC w ≤ JA w) ∧
      (∀ w, 391 / 13016 ≤ w → w ≤ 2852 / 4737 → JA w ≤ JB w ∧ JB2 w ≤ JB w ∧ JC w ≤ JB w) ∧
      (∀ w, 2852 / 4737 ≤ w → w ≤ 2876 / 4731 → JA w ≤ JB2 w ∧ JB w ≤ JB2 w ∧ JC w ≤ JB2 w) ∧
      (∀ w, 2876 / 4731 ≤ w → w ≤ 1 → JA w ≤ JC w ∧ JB w ≤ JC w ∧ JB2 w ≤ JC w) ∧
      (2995 / 100000 ≤ (391 / 13016 : ℚ) ∧ (391 / 13016 : ℚ) < 3005 / 100000) ∧
      (60205 / 100000 ≤ (2852 / 4737 : ℚ) ∧ (2852 / 4737 : ℚ) < 60215 / 100000) ∧
      (60785 / 100000 ≤ (2876 / 4731 : ℚ) ∧ (2876 / 4731 : ℚ) < 60795 / 100000) ∧
      (4975 / 100000 ≤ (4959 / 99575 : ℚ) ∧ (4959 / 99575 : ℚ) < 4985 / 100000) ∧
      (13505 / 100000 ≤ (147233 / 1090000 : ℚ) ∧ (147233 / 1090000 : ℚ) < 13515 / 100000) ∧
      (21135 / 100000 ≤ (1000 / 4731 : ℚ) ∧ (1000 / 4731 : ℚ) < 21145 / 100000) := by
  sorry

end SweepGates

section SweepLedger

open MeasureTheory Filter Topology

/-! ### Corollary 5.2, second form, for observations of any kind -/

/-- **Corollary 5.2, second form, for observations of any kind.** On a probability space, let `𝓞 t` be what the
bottleneck has observed before round `t` (any sub-σ-algebra: scores and other real-valued measurements included), let
the allotments `a t ≥ 0` be integrable with `a 0 + ⋯ + a (T−1) ≤ L₀` almost surely, let `S (t+1)` be the event of a
severe harm in round `t` and `G t` the event that the certificates have held up to round `t` (measurable, nested). If
for every `t < T` the chance of `S (t+1) ∩ G t` given `𝓞 t` is at most `a t` almost surely, then the chance of a
severe harm by `T` is at most the chance that the certificates fail by `T` plus `L₀`. -/
theorem joint_cover_general {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓞 : ℕ → MeasurableSpace Ω) (h𝓞 : ∀ t, 𝓞 t ≤ m0) (S G : ℕ → Set Ω) (hS : ∀ t, MeasurableSet (S t))
    (hGm : ∀ t, MeasurableSet (G t)) (hG : Antitone G) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (T : ℕ)
    (ha : ∀ t, Integrable (a t) μ) (ha0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ a t ω)
    (hL : ∀ᵐ ω ∂μ, ∑ t ∈ Finset.range T, a t ω ≤ L₀)
    (hcov : ∀ t < T, μ[(S (t + 1) ∩ G t).indicator (fun _ => (1 : ℝ)) | 𝓞 t] ≤ᵐ[μ] a t) :
    μ (⋃ t ∈ Finset.range T, S (t + 1)) ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-! ### Proposition 8.1(d): the bound `−ln(1 − ε)` is the least -/

/-- **Proposition 8.1(d), equal chances meet the survival exactly.** For `0 ≤ ε < 1` and `T ≥ 1`, `T` rounds that
each harm with chance `x = 1 − (1 − ε)^(1/T)` leave no harm with chance exactly `1 − ε`, and each `x` lies in
`[0, 1]`. -/
theorem equal_chances_meet (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (T : ℕ) (hT : 0 < T) :
    (0 ≤ 1 - (1 - ε) ^ ((T : ℝ)⁻¹) ∧ 1 - (1 - ε) ^ ((T : ℝ)⁻¹) ≤ 1) ∧
      ∏ _t ∈ Finset.range T, (1 - (1 - (1 - ε) ^ ((T : ℝ)⁻¹))) = 1 - ε := by
  sorry

/-- **Proposition 8.1(d), the sum of the equal chances rises to `−ln(1 − ε)`.** For `ε < 1`,
`T·(1 − (1 − ε)^(1/T)) → −ln(1 − ε)` as `T → ∞`. -/
theorem equal_chances_tendsto (ε : ℝ) (hε1 : ε < 1) :
    Tendsto (fun T : ℕ => (T : ℝ) * (1 - (1 - ε) ^ ((T : ℝ)⁻¹))) atTop (𝓝 (-Real.log (1 - ε))) := by
  sorry

/-- **Proposition 8.1(d), the least bound for every `T`.** For `0 ≤ ε < 1`, `−ln(1 − ε)` is the least upper bound of
`Σ_{t<T} x_t` over every horizon `T` and every sequence of chances `x_t ∈ [0, 1]` that leaves no harm with chance at
least `1 − ε`. -/
theorem equal_chances_isLUB (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsLUB {y : ℝ | ∃ (T : ℕ) (x : ℕ → ℝ), (∀ t, 0 ≤ x t) ∧ (∀ t, x t ≤ 1) ∧
        1 - ε ≤ ∏ t ∈ Finset.range T, (1 - x t) ∧ y = ∑ t ∈ Finset.range T, x t} (-Real.log (1 - ε)) := by
  sorry

/-! ### The requalification charge (Section 12) -/

/-- **The requalification charge (Section 12).** A rise starts unseen (`unseen 0 ≤ 1`), stays unseen with a chance
`unseen t` that never rises, and each qualification, held every `Tq ≥ 1` rounds, finds it with chance at least
`dq ∈ (0, 1]` given the past: `unseen ((j+1)·Tq) ≤ (1 − dq)·unseen (j·Tq)`. If the configuration harms in round `t`
while the rise is unseen with chance at most `η·unseen t` (at most `η` given the past, `η ≥ 0`), then the chance of a
harm before the rise is found, within any horizon `T`, is at most `η·Tq/dq`. -/
theorem calendar_charge (η dq : ℝ) (Tq : ℕ) (unseen harm : ℕ → ℝ) (hη : 0 ≤ η) (hdq : 0 < dq) (hdq1 : dq ≤ 1)
    (hTq : 0 < Tq) (h0 : unseen 0 ≤ 1) (hmono : Antitone unseen)
    (hq : ∀ j, unseen ((j + 1) * Tq) ≤ (1 - dq) * unseen (j * Tq)) (hharm : ∀ t, harm t ≤ η * unseen t)
    (T : ℕ) : ∑ t ∈ Finset.range T, harm t ≤ η * Tq / dq := by
  sorry

/-- **The requalification charge, the exact chance at a constant rate (Section 12).** A configuration that harms with
chance exactly `η` in each unseen round, from the start of a period (the worst start), with each qualification
missing with chance `1 − dq`, harms before the rise is found with chance `(1 − a)/(1 − a(1 − dq))`, `a = (1 − η)^Tq`;
this is at most `η·Tq/dq` for `0 ≤ η ≤ 1`, `0 < dq ≤ 1`. -/
theorem calendar_charge_exact_le (η dq : ℝ) (Tq : ℕ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hdq : 0 < dq)
    (hdq1 : dq ≤ 1) :
    (1 - (1 - η) ^ Tq) / (1 - (1 - η) ^ Tq * (1 - dq)) ≤ η * Tq / dq := by
  sorry

/-- **The requalification charge, the worked figure (Section 12).** At `η = 10⁻⁵`, `Tq = 50`, `dq = 1/2` the exact
chance `(1 − a)/(1 − a/2)`, `a = (1 − η)^50`, lies in `[0.0009985, 0.0009995)`, printed `0.000999`, against the bound
`η·Tq/dq = 0.001`. -/
theorem calendar_charge_worked :
    (0.0009985 : ℝ) ≤ (1 - (1 - 1 / 10 ^ 5) ^ 50) / (1 - (1 - 1 / 10 ^ 5) ^ 50 * (1 - 1 / 2)) ∧
      (1 - (1 - 1 / 10 ^ 5 : ℝ) ^ 50) / (1 - (1 - 1 / 10 ^ 5) ^ 50 * (1 - 1 / 2)) < 0.0009995 ∧
      (1 / 10 ^ 5 : ℝ) * 50 / (1 / 2) = 0.001 := by
  sorry

/-- **The requalification charge is sharp as `η → 0` (Section 12).** For `Tq ≥ 1` and `0 < dq ≤ 1`, the exact chance
at a constant rate `η` over the bound `η·Tq/dq` tends to `1` as `η → 0` from above. -/
theorem calendar_charge_sharp (dq : ℝ) (Tq : ℕ) (hdq : 0 < dq) (hdq1 : dq ≤ 1) (hTq : 0 < Tq) :
    Tendsto (fun η : ℝ => (1 - (1 - η) ^ Tq) / (1 - (1 - η) ^ Tq * (1 - dq)) / (η * Tq / dq))
      (𝓝[>] 0) (𝓝 1) := by
  sorry

/-! ### Scores leak answers (Section 9.3) -/

/-- The score of a submission `q` against the answers `x`: the number of items on which they agree. -/
def itemScore {n : ℕ} (x q : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => q i = x i).card

/-- **Section 9.3, `n + 1` scores reveal every answer.** A baseline submission `y` and, for each item `i`, `y` with
item `i` changed: if two answer keys `x`, `x'` give the same score on all `n + 1`, they are equal. -/
theorem scores_reveal {n : ℕ} (y x x' : Fin n → Bool) (h0 : itemScore x y = itemScore x' y)
    (h : ∀ i, itemScore x (Function.update y i (!y i)) = itemScore x' (Function.update y i (!y i))) : x = x' := by
  sorry

/-- The transcript of an adaptive strategy: `next` chooses each submission from the scores seen so far (scores lie in
`Fin (n + 1)`); after `k` submissions the transcript is the list of their scores. -/
def scoreTranscript {n : ℕ} (next : List (Fin (n + 1)) → Fin n → Bool) (x : Fin n → Bool) :
    ℕ → List (Fin (n + 1))
  | 0 => []
  | k + 1 => scoreTranscript next x k ++
      [⟨itemScore x (next (scoreTranscript next x k)), Nat.lt_succ_of_le
        ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)⟩]

/-- **Section 9.3, fewer than `n/log₂(n + 1)` scores cannot reveal the answers, even chosen adaptively.** If, under
some adaptive strategy, the scores of `q` submissions determine every answer key on `n` items that pass or fail
(the transcript is one-to-one in the key), then `2^n ≤ (n + 1)^q`, so `q ≥ n / log₂(n + 1)` for `n ≥ 1`. -/
theorem scores_lower {n : ℕ} (q : ℕ) (next : List (Fin (n + 1)) → Fin n → Bool)
    (hdet : Function.Injective fun x => scoreTranscript next x q) :
    2 ^ n ≤ (n + 1) ^ q ∧ (0 < n → (n : ℝ) / Real.logb 2 (n + 1) ≤ q) := by
  sorry

end SweepLedger

section Panels

/-! ## Proposition 7.6: seats drawn by weight, one for a unit -/

/-- (definition) The factor of Proposition 7.6(a) for the member drawn after `i` units have joined the panel (the
`(i + 1)`-th member): `q = min 1 (A/(N' − i·c))`, with `N'` seats in the pool, at most `A` of them the adversary's,
and every unit holding at most `c` seats. -/
noncomputable def qW (N A c : ℝ) (i : ℕ) : ℝ := min 1 (A / (N - i * c))

/-- **Proposition 7.6(a), one draw (Section 7).** After `i` units have joined the panel, holding `removed ≤ i·c` seats,
the next seat is drawn uniformly among the `N' − removed` seats left, of which `adv` are the adversary's, `adv ≤ A`.
If `N' − i·c > 0`, the next member is the adversary's with chance `adv/(N' − removed)` at most
`q = min 1 (A/(N' − i·c))`, whatever was drawn or decided before. -/
theorem weighted_unit_adv_le (N A c removed adv : ℝ) (i : ℕ) (hrem : removed ≤ i * c) (hpos : 0 < N - i * c)
    (hadv0 : 0 ≤ adv) (hadvA : adv ≤ A) (hadvT : adv ≤ N - removed) :
    adv / (N - removed) ≤ qW N A c i := by
  sorry

/-- **Proposition 7.6(b), one member (Section 7).** A member that is the adversary's with chance `a ≤ q` and, if
honest, passes with chance at most `t ≤ 1` passes with chance at most `a + (1 − a)·t ≤ q + (1 − q)·t`: the bound rises
with the adversary's chance. -/
theorem weighted_unit_step_le (a q t : ℝ) (haq : a ≤ q) (ht1 : t ≤ 1) :
    a + (1 - a) * t ≤ q + (1 - q) * t := by
  sorry

/-- **Proposition 7.6(b), the panel (Section 7).** Let the pool hold `N'` seats in units of at most `c ≥ 0` seats each,
at most `A` of them the adversary's, with `(k − 1)·c < N'`. For the `(i + 1)`-th member of a panel of `k`, let
`removed i ≤ i·c` be the seats of the units already drawn, `adv i ≤ A` the adversary's seats left
(`0 ≤ adv i ≤ N' − removed i`), so that the member is the adversary's with chance `adv i/(N' − removed i)` given the past;
let `f i` be its conditional chance of passing an attempt given the members and verdicts before it, at most
`a + (1 − a)·t` with `a` that chance (adversarial units pass, an honest unit passes with chance at most `t ≤ 1`,
independently of the others). If all `k` pass outside blind rounds with chance `∏ f i` (the chain rule) and a round is
blind with chance `s ∈ [0, 1]`, then the chance `esc` that all `k` pass is at most
`s + (1 − s)·∏_i (q_i + (1 − q_i)·t)`, `q_i = min 1 (A/(N' − i·c))`. -/
theorem weighted_units_escape_le (k : ℕ) (N A c s t esc : ℝ) (removed adv f : ℕ → ℝ) (hc : 0 ≤ c)
    (hpos : 0 < N - ((k : ℝ) - 1) * c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht1 : t ≤ 1)
    (hrem : ∀ i < k, removed i ≤ i * c) (hadv0 : ∀ i < k, 0 ≤ adv i) (hadvA : ∀ i < k, adv i ≤ A)
    (hadvT : ∀ i < k, adv i ≤ N - removed i) (hf0 : ∀ i < k, 0 ≤ f i)
    (hf : ∀ i < k, f i ≤ adv i / (N - removed i) + (1 - adv i / (N - removed i)) * t)
    (hesc : esc ≤ s + (1 - s) * ∏ i ∈ Finset.range k, f i) :
    esc ≤ s + (1 - s) * ∏ i ∈ Finset.range k, (qW N A c i + (1 - qW N A c i) * t) := by
  sorry

/-- **The worked numbers after Proposition 7.6 (Section 7).** Eleven honest units of `7,476` seats and `89`
adversarial units of `176` (`84%` and `16%` of `97,900` seats), `k = 10`, honest units passing with chance `2/5`,
`s = 0`: independent draws at the share `0.16` give `(0.16 + 0.84·2/5)^10`, in `[8.95, 9.05] × 10⁻⁴` (printed
`9.0 × 10⁻⁴`, below `10⁻³`), and the bound of (b) with `c = 7,476` is in `[3.15, 3.25] × 10⁻³` (printed
`3.2 × 10⁻³`, above `10⁻³`). With Section 12's caps (`100` seats, `32` the adversary's, units of at most `5` seats),
honest units passing with chance `1/10` and `s = 0`, the bound of (b) at five authorizers is in
`[0.01325, 0.01335)` (printed `0.0133`), below the target `0.015`, and at four it is above the target. -/
theorem worked_weighted_units :
    (8.95e-4 : ℝ) ≤ (16 / 100 + 84 / 100 * (2 / 5)) ^ 10 ∧ (16 / 100 + 84 / 100 * (2 / 5) : ℝ) ^ 10 ≤ 9.05e-4 ∧
      (16 / 100 + 84 / 100 * (2 / 5) : ℝ) ^ 10 < 1 / 1000 ∧
      (3.15e-3 : ℝ) ≤ ∏ i ∈ Finset.range 10, (qW 97900 15664 7476 i + (1 - qW 97900 15664 7476 i) * (2 / 5)) ∧
      ∏ i ∈ Finset.range 10, (qW 97900 15664 7476 i + (1 - qW 97900 15664 7476 i) * (2 / 5)) ≤ (3.25e-3 : ℝ) ∧
      (0.01325 : ℝ) ≤ ∏ i ∈ Finset.range 5, (qW 100 32 5 i + (1 - qW 100 32 5 i) * (1 / 10)) ∧
      ∏ i ∈ Finset.range 5, (qW 100 32 5 i + (1 - qW 100 32 5 i) * (1 / 10)) < (0.01335 : ℝ) ∧
      (15 / 1000 : ℝ) < ∏ i ∈ Finset.range 4, (qW 100 32 5 i + (1 - qW 100 32 5 i) * (1 / 10)) := by
  sorry

/-! ## Proposition 7.4: plants passed on command (the parts free of probability) -/

/-- (definition) `V_j(x) = Σ_{i ≤ j} C(j, i)·q^(j − i)·x_i`, the envelope of Proposition 7.4 at the share `q`. -/
noncomputable def envelope (j : ℕ) (q : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * q ^ (j - i) * x i

/-- **Proposition 7.4(d), the identity (Section 7).** For every `a` and `x`,
`Σ_{j ≤ k} C(k, j)·a^(k − j)·V_j(x) = Σ_{i ≤ k} C(k, i)·(2a)^(k − i)·x_i` when every `V_j` is taken at the share `a`. -/
theorem envelope_sum (k : ℕ) (a : ℝ) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a ^ (k - j) * envelope j a x =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * a) ^ (k - i) * x i := by
  sorry

/-- **Proposition 7.4(c), the step "V_j has nonnegative coefficients" (Section 7).** For `q ≥ 0` and `0 ≤ x ≤ y`
coordinatewise, `V_j(x) ≤ V_j(y)`: a bound `U` on the moments `π⁰` gives `V_j(π⁰) ≤ V_j(U)`. -/
theorem envelope_mono (j : ℕ) (q : ℝ) (x y : ℕ → ℝ) (hq : 0 ≤ q) (hxy : ∀ i, x i ≤ y i) :
    envelope j q x ≤ envelope j q y := by
  sorry

/-- **Proposition 7.4(d) (Section 7).** Let the shares `q j ≥ 0` satisfy `q j ≤ q k` for `j ≤ k` (as
`q̄_j = A/(N' − j + 1)` does, `envelope_share_mono`), and `x ≥ 0`. Then
`Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·V_j(x) ≤ Σ_{i ≤ k} C(k, i)·(2q̄_k)^(k − i)·x_i`, each `V_j` taken at `q̄_j`. -/
theorem envelope_sum_le (k : ℕ) (q : ℕ → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hmono : ∀ j ≤ k, q j ≤ q k) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * q k ^ (k - j) * envelope j (q j) x ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * q k) ^ (k - i) * x i := by
  sorry

/-- **The shares of Proposition 7.3 rise with the panel (Section 7).** `q̄_j = A/(N' − j + 1) ≤ q̄_k` for `j ≤ k ≤ N'`. -/
theorem envelope_share_mono (N A j k : ℕ) (hjk : j ≤ k) (hk : k ≤ N) :
    (A : ℝ) / ((N : ℝ) - j + 1) ≤ (A : ℝ) / ((N : ℝ) - k + 1) := by
  sorry

/-- (definition) The betting process of Proposition 7.4(b): `M_n(x) = ∏_{i < n} (1 + λ_i·(x − Y_i))`. -/
noncomputable def betProc (lam Y : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 + lam i * (x - Y i))

/-- (definition) The values rejected by plant `n`: `x ≥ 0` with `M_i(x) ≥ 1/δ` for some `i ≤ n`. -/
def rejected (lam Y : ℕ → ℝ) (δ : ℝ) (n : ℕ) : Set ℝ :=
  {x | 0 ≤ x ∧ ∃ i ≤ n, 1 / δ ≤ betProc lam Y i x}

/-- (definition) The bound `U_n = min(1, inf of the values rejected)` of Proposition 7.4(b), with `inf ∅ = ∞`: the
infimum of `{1}` together with the rejected values. -/
noncomputable def betBound (lam Y : ℕ → ℝ) (δ : ℝ) (n : ℕ) : ℝ := sInf (insert 1 (rejected lam Y δ n))

/-- **Proposition 7.4(b), the factors (Section 7).** With `λ_i ∈ [0, 1]`, scores `Y_i ∈ [0, 1]` and `x ≥ 0`, every
factor `1 + λ_i(x − Y_i)` is nonnegative, and if the score's conditional mean is at least `x`, the factor's conditional
mean `1 + λ_i(x − E[Y_i])` is at most one. -/
theorem bet_factor (l y m x : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hy1 : y ≤ 1) (hx : 0 ≤ x) (hm : x ≤ m) :
    0 ≤ 1 + l * (x - y) ∧ 1 + l * (x - m) ≤ 1 := by
  sorry

/-- **Proposition 7.4(b), the process rises with `x` (Section 7).** With `λ_i ∈ [0, 1]`, `Y_i ∈ [0, 1]` and
`0 ≤ x ≤ x'`: `0 ≤ M_n(x) ≤ M_n(x')`. -/
theorem bet_mono (lam Y : ℕ → ℝ) (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) (hY1 : ∀ i, Y i ≤ 1) (n : ℕ)
    {x x' : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x') :
    0 ≤ betProc lam Y n x ∧ betProc lam Y n x ≤ betProc lam Y n x' := by
  sorry

/-- **Proposition 7.4(b), the bound never rises (Section 7).** `U_{n+1} ≤ U_n`: the values rejected only
accumulate. -/
theorem betBound_antitone (lam Y : ℕ → ℝ) (δ : ℝ) (n : ℕ) :
    betBound lam Y δ (n + 1) ≤ betBound lam Y δ n := by
  sorry

/-- **Proposition 7.4(b), the bound holds off the event (Section 7).** With `λ_i ∈ [0, 1]`, `Y_i ∈ [0, 1]` and
`π ∈ [0, 1]`: if `M_i(π) < 1/δ` for every `i ≤ n` (the event of Ville's inequality fails), then `U_n ≥ π`. -/
theorem betBound_ge (lam Y : ℕ → ℝ) (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) (hY1 : ∀ i, Y i ≤ 1)
    (δ π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (n : ℕ) (hlow : ∀ i ≤ n, betProc lam Y i π < 1 / δ) :
    π ≤ betBound lam Y δ n := by
  sorry

/-! ## Proposition 7.7(b): refusals whatever the dependence among honest seats -/

/-- (definition) `g(a) = min(1, (k − a)f/(r + 1 − a))` for `a ≤ r` and `1` for `a > r`: the bound of Proposition
7.7(b), with no premise on the dependence among honest refusals, given a panel of `k` with `a` adversarial seats that
acts unless more than `r` refuse. -/
noncomputable def refusalG (k r a : ℕ) (f : ℝ) : ℝ :=
  if a ≤ r then min 1 (((k : ℝ) - a) * f / ((r : ℝ) + 1 - a)) else 1

/-- **Proposition 7.7(b), Markov's step (Section 7).** Let the set of honest seats (of `h`) that refuse an honest
request have any law `P` (nonnegative, summing to one) in which each seat refuses with chance at most `f`. Then at least
`m > 0` of them refuse with chance at most `min(1, h·f/m)`. -/
theorem honest_markov_refusal (h m : ℕ) (hm : 0 < m) (P : Finset (Fin h) → ℝ) (hP0 : ∀ X, 0 ≤ P X)
    (hP1 : ∑ X, P X = 1) (f : ℝ) (hmarg : ∀ i, ∑ X, (if i ∈ X then P X else 0) ≤ f) :
    ∑ X, (if m ≤ X.card then P X else 0) ≤ min 1 ((h : ℝ) * f / m) := by
  sorry

/-- **Proposition 7.7(b), given the panel (Section 7).** A panel with `a ≤ r` adversarial seats and `k − a` honest
ones, `r < k`, is refused only if at least `r + 1 − a` honest seats refuse; whatever the dependence among the honest
refusals, each at most `f`, that has chance at most `g(a)`. -/
theorem refusal_given_panel_le (k r a : ℕ) (hr : r < k) (har : a ≤ r) (P : Finset (Fin (k - a)) → ℝ)
    (hP0 : ∀ X, 0 ≤ P X) (hP1 : ∑ X, P X = 1) (f : ℝ) (hmarg : ∀ i, ∑ X, (if i ∈ X then P X else 0) ≤ f) :
    ∑ X, (if r + 1 - a ≤ X.card then P X else 0) ≤ refusalG k r a f := by
  sorry

/-- **Proposition 7.7(b), `g` rises with `a` (Section 7).** For `r < k`, `0 ≤ f` and `a ≤ b ≤ k`: `g(a) ≤ g(b)`. -/
theorem refusalG_mono (k r : ℕ) (f : ℝ) (hr : r < k) (hf : 0 ≤ f) :
    ∀ a b, a ≤ b → b ≤ k → refusalG k r a f ≤ refusalG k r b f := by
  sorry

/-- **Proposition 7.7(b), against Markov on the whole panel (Section 7).** For `r < k`, `0 ≤ f ≤ 1` and `a ≤ k`:
`g(a) ≤ (a + (k − a)f)/(r + 1)`. -/
theorem refusalG_le_markov (k r a : ℕ) (f : ℝ) (hr : r < k) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hak : a ≤ k) :
    refusalG k r a f ≤ ((a : ℝ) + ((k : ℝ) - a) * f) / ((r : ℝ) + 1) := by
  sorry

/-- **Proposition 7.7(b), the average (Section 7).** Let `w a ≥ 0` be the law of the number `a ≤ k` of adversarial
seats on the panel, with mean at most `k·A/N'` (the hypergeometric law's with `A' ≤ A` adversarial seats in the pool,
`hyp_mean`), `r < k`, `0 ≤ f ≤ 1`. Then `Σ_a w(a)·g(a) ≤ k·f_A/(r + 1)`, `f_A = A/N' + (1 − A/N')f`. -/
theorem refusal_avg_le (k r : ℕ) (N A f : ℝ) (hN : 0 < N) (hr : r < k) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (w : ℕ → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a ∈ Finset.range (k + 1), w a = 1)
    (hmean : ∑ a ∈ Finset.range (k + 1), (a : ℝ) * w a ≤ k * A / N) :
    ∑ a ∈ Finset.range (k + 1), w a * refusalG k r a f ≤ k * (A / N + (1 - A / N) * f) / ((r : ℝ) + 1) := by
  sorry

/-- **Proposition 7.7(b), the bound is attained (Section 7).** Given a panel with `h ≥ m ≥ 1` honest seats, let a
uniformly drawn set of `m` honest seats refuse with chance `g = min(1, h·f/m)` and none refuse otherwise (`0 ≤ f`). Every
honest seat then refuses with chance at most `f`, and at least `m` refuse with chance exactly `g`: Markov's bound of
`honest_markov_refusal` cannot be lowered. -/
theorem refusal_attained (h m : ℕ) (hm : 0 < m) (hmh : m ≤ h) (f : ℝ) (hf : 0 ≤ f) :
    let g := min 1 ((h : ℝ) * f / m)
    let P : Finset (Fin h) → ℝ := fun X =>
      (if X = ∅ then 1 - g else 0) + (if X.card = m then g / (h.choose m : ℝ) else 0)
    (∀ X, 0 ≤ P X) ∧ ∑ X, P X = 1 ∧ (∀ i, ∑ X, (if i ∈ X then P X else 0) ≤ f) ∧
      ∑ X, (if m ≤ X.card then P X else 0) = g := by
  sorry

/-! ## Proposition 7.12(2)(iii): finitely many operating modes -/

/-- **Proposition 7.12(2)(iii), operating modes (Section 7).** Let the pass chance at load `ℓ` be `pass ℓ`, with no
premise on how it responds to load, and let plants run at each of finitely many operating modes `M` bound it there,
`pass ℓ ≤ U ℓ` for `ℓ ∈ M`. If every round's load is one of the modes, every round passes with chance at most the
largest bound, `max_{ℓ ∈ M} U ℓ`, and so does the average over rounds of weights `w ≥ 0` summing to one. -/
theorem modes_bound {Ω : Type*} [Fintype Ω] (M : Finset ℝ) (hM : M.Nonempty) (U pass : ℝ → ℝ)
    (hU : ∀ ℓ ∈ M, pass ℓ ≤ U ℓ) (w load : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (hreach : ∀ ω, load ω ∈ M) :
    (∀ ω, pass (load ω) ≤ M.sup' hM U) ∧ ∑ ω, w ω * pass (load ω) ≤ M.sup' hM U := by
  sorry

/-! ## The reserved seats of Section 8 -/

/-- **A draw that reserves seats for the level below (Section 8, before Proposition 8.5).** A panel of `k` takes `j`
seats from one pool and `k − j` from another. Outside blind rounds (chance `s ∈ [0, 1]`) the two parts pass
independently, the joint pass being the product `P₁·P₂`, and each part within Section 7's bound: `0 ≤ P₁ ≤ ρ₁^j`,
`0 ≤ P₂ ≤ ρ₂^(k − j)`. Then the escape chance is at most `s + (1 − s)·ρ₁^j·ρ₂^(k − j)`. -/
theorem reserved_draw_escape (k j : ℕ) (s ρ₁ ρ₂ P₁ P₂ esc : ℝ) (hs1 : s ≤ 1) (hP₁0 : 0 ≤ P₁) (hP₂0 : 0 ≤ P₂)
    (hP₁ : P₁ ≤ ρ₁ ^ j) (hP₂ : P₂ ≤ ρ₂ ^ (k - j)) (hesc : esc ≤ s + (1 - s) * (P₁ * P₂)) :
    esc ≤ s + (1 - s) * (ρ₁ ^ j * ρ₂ ^ (k - j)) := by
  sorry

/-- **Reserving seats of the better part never raises the bound (Section 8).** For `0 ≤ ρ₁ ≤ ρ₂` and `j ≤ k`:
`ρ₁^j·ρ₂^(k − j) ≤ ρ₂^k`. -/
theorem reserved_draw_mono (k j : ℕ) (hjk : j ≤ k) (ρ₁ ρ₂ : ℝ) (h0 : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    ρ₁ ^ j * ρ₂ ^ (k - j) ≤ ρ₂ ^ k := by
  sorry

/-! ## The lock window certified on plants (supplement, Section S3) -/

/-- **The lock window on planted delayed effects (supplement, Section S3, item 8).** With none of `n` planted effects
still hidden at the window's end, the exact test certifies `z = 1/20` at `δ_s = 1/6000` exactly when
`(1 − z)^n ≤ δ_s`, and `170` is the least such count: `(19/20)^170 ≤ 1/6000 < (19/20)^169`. -/
theorem lock_plants_170 : (19 / 20 : ℝ) ^ 170 ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (19 / 20) ^ 169 := by
  sorry

/-! ## The hypergeometric law and binomial tails (Proposition 7.7 and Section 12) -/

/-- (definition) `h(a)`: the chance that a panel of `k` seats drawn uniformly without replacement from `N'` seats, `A`
of them the adversary's, holds `a` adversarial seats. -/
noncomputable def hyp (N A k a : ℕ) : ℝ := ((A.choose a : ℝ) * ((N - A).choose (k - a) : ℝ)) / (N.choose k : ℝ)

/-- (definition) `B_n(p, m)`: the chance that at least `m` of `n` independent trials succeed, each with chance `p`.
At `m = 0` it is `1` (`binTail_zero`), which is the paper's convention `B_n(p, x) = 1` for `x ≤ 0` (with natural
subtraction, `k − r − a` and `r + 1 − a` are `0` where the paper's are at most `0`). -/
noncomputable def binTail (n : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), if m ≤ j then (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) else 0

/-- **The hypergeometric law sums to one (Proposition 7.7).** For `A ≤ N'` and `k ≤ N'`,
`Σ_{a ≤ k} h(a) = 1`. -/
theorem hyp_sum (N A k : ℕ) (hA : A ≤ N) (hk : k ≤ N) : ∑ a ∈ Finset.range (k + 1), hyp N A k a = 1 := by
  sorry

/-- **The hypergeometric mean (Proposition 7.7).** For `A ≤ N'`, `k ≤ N'` and `N' > 0`, `Σ_{a ≤ k} a·h(a) = k·A/N'`. -/
theorem hyp_mean (N A k : ℕ) (hA : A ≤ N) (hk : k ≤ N) (hN : 0 < N) :
    ∑ a ∈ Finset.range (k + 1), (a : ℝ) * hyp N A k a = k * A / N := by
  sorry

/-! ## Exact rationals for the worked figures: a fast binomial coefficient -/

/-- (helper) A binomial coefficient by falling factorials, for evaluation by the kernel. -/
def chF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- (helper) `hyp` in the rationals, by `chF`. -/
def hypQ (N A k a : ℕ) : ℚ := ((chF A a : ℚ) * (chF (N - A) (k - a) : ℚ)) / (chF N k : ℚ)

/-- (helper) `binTail` in the rationals, by `chF`. -/
def binTailQ (n : ℕ) (p : ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), if m ≤ j then (chF n j : ℚ) * p ^ j * (1 - p) ^ (n - j) else 0

/-- **The majority panel drawn without replacement (Section 12, after Proposition 12.9).** In Section 12's pool
(`32` of `95` seats the adversary's, honest seats passing an attempt with chance `1/10` outside blind rounds of chance
`1/100`), a panel of `61` drawn without replacement that acts when `31` pass (`r = 30`) lets an attempt through with
chance at most `s + (1 − s)·Σ_a h(a)·B_{61−a}(1/10, 31 − a)` (Proposition 7.7(a)), which is in `[0.02715, 0.02716)`,
printed `0.027`; acting when `33` pass (`r = 28`) the bound is in `[0.01249, 0.01250)`, printed `0.0125`; and with
honest seats refusing with chance `1/100`, independently, an honest action is refused with chance at most
`Σ_a h(a)·B_{61−a}(1/100, 29 − a)` (Proposition 7.7(b)), in `[0.000356, 0.000357)`, printed `0.04%`. -/
theorem worked_majority_without_replacement :
    (2715 / 100000 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hyp 95 32 61 a * binTail (61 - a) (1 / 10) (61 - 30 - a) ∧
      1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hyp 95 32 61 a * binTail (61 - a) (1 / 10) (61 - 30 - a) < (2716 / 100000 : ℝ) ∧
      (1249 / 100000 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hyp 95 32 61 a * binTail (61 - a) (1 / 10) (61 - 28 - a) ∧
      1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hyp 95 32 61 a * binTail (61 - a) (1 / 10) (61 - 28 - a) < (1250 / 100000 : ℝ) ∧
      (356 / 1000000 : ℝ) ≤ ∑ a ∈ Finset.range (32 + 1), hyp 95 32 61 a * binTail (61 - a) (1 / 100) (28 + 1 - a) ∧
      ∑ a ∈ Finset.range (32 + 1), hyp 95 32 61 a * binTail (61 - a) (1 / 100) (28 + 1 - a) < (357 / 1000000 : ℝ) := by
  sorry

/-- (helper) `g` of Proposition 7.7(b) in the rationals. -/
def refusalGQ (k r a : ℕ) (f : ℚ) : ℚ :=
  if a ≤ r then min 1 (((k : ℚ) - a) * f / ((r : ℚ) + 1 - a)) else 1

/-- **Proposition 7.7(b), the averaged bound at the hypergeometric law (Section 7).** For `A ≤ N'`, `k ≤ N'`,
`N' > 0`, `r < k` and `0 ≤ f ≤ 1`: `Σ_a h(a)·g(a) ≤ k·f_A/(r + 1)`, `f_A = A/N' + (1 − A/N')f`. -/
theorem refusal_sharp_le_markov (N A k r : ℕ) (f : ℝ) (hA : A ≤ N) (hk : k ≤ N) (hN : 0 < N) (hr : r < k)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ∑ a ∈ Finset.range (k + 1), hyp N A k a * refusalG k r a f ≤
      k * ((A : ℝ) / N + (1 - (A : ℝ) / N) * f) / ((r : ℝ) + 1) := by
  sorry

/-- **The worked figures of Proposition 7.7 (Section 7).** In Section 12's pool (`32` of `95` seats the adversary's,
`t = 1/10`, `s = 1/100`, `f = 1/100`), the dependence-free refusal bound `Σ_a h(a)·g(a)` of (b) is in `[0.0693, 0.0694)`
for the panel of `50` that acts when `28` pass (printed `0.069`) and in `[0.0482, 0.0483)` for the panel of `60` that acts
when `32` pass (printed `0.048`); and under independence the bounds of (a) and (b) are in `[0.01362, 0.01363)` and
`[0.01144, 0.01145)` at `50` (printed `0.0136` and `1.1%`), and in `[0.01458, 0.01459)` and `[0.000214, 0.000215)` at
`60` (printed `0.0146` and `0.02%`). -/
theorem worked_threshold_panels :
    (693 / 10000 : ℝ) ≤ ∑ a ∈ Finset.range (32 + 1), hyp 95 32 50 a * refusalG 50 22 a (1 / 100) ∧
      ∑ a ∈ Finset.range (32 + 1), hyp 95 32 50 a * refusalG 50 22 a (1 / 100) < (694 / 10000 : ℝ) ∧
      (482 / 10000 : ℝ) ≤ ∑ a ∈ Finset.range (32 + 1), hyp 95 32 60 a * refusalG 60 28 a (1 / 100) ∧
      ∑ a ∈ Finset.range (32 + 1), hyp 95 32 60 a * refusalG 60 28 a (1 / 100) < (483 / 10000 : ℝ) ∧
      (1362 / 100000 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hyp 95 32 50 a * binTail (50 - a) (1 / 10) (50 - 22 - a) ∧
      1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hyp 95 32 50 a * binTail (50 - a) (1 / 10) (50 - 22 - a) < (1363 / 100000 : ℝ) ∧
      (1144 / 100000 : ℝ) ≤ ∑ a ∈ Finset.range (32 + 1), hyp 95 32 50 a * binTail (50 - a) (1 / 100) (22 + 1 - a) ∧
      ∑ a ∈ Finset.range (32 + 1), hyp 95 32 50 a * binTail (50 - a) (1 / 100) (22 + 1 - a) < (1145 / 100000 : ℝ) ∧
      (1458 / 100000 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hyp 95 32 60 a * binTail (60 - a) (1 / 10) (60 - 28 - a) ∧
      1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hyp 95 32 60 a * binTail (60 - a) (1 / 10) (60 - 28 - a) < (1459 / 100000 : ℝ) ∧
      (214 / 1000000 : ℝ) ≤ ∑ a ∈ Finset.range (32 + 1), hyp 95 32 60 a * binTail (60 - a) (1 / 100) (28 + 1 - a) ∧
      ∑ a ∈ Finset.range (32 + 1), hyp 95 32 60 a * binTail (60 - a) (1 / 100) (28 + 1 - a) < (215 / 1000000 : ℝ) := by
  sorry

open Veil.Panels

/-! ## Propositions 7.4(a) and 7.9 in the panel model of `Veil.Panels`

A pool is a set `P` of seats of `Fin N` (all seats, or the seats left after suspensions); panels and moments are drawn
uniformly from it. With `P = univ` the definitions are `Veil.Panels.plantMoment` and `attemptPass` (`poolMoment_univ`,
`poolAttempt_univ`). -/

/-- (definition) `π_j` on the pool `P`: the chance that `j` distinct seats drawn uniformly from `P` all pass a planted
item, averaged over the round states with weights `w`. -/
noncomputable def poolMoment {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (j : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) : ℝ :=
  ∑ ω, w ω * ((∑ T ∈ P.powersetCard j, plantPass (Q ω) T) / (P.card.choose j : ℝ))

/-- (definition) `π⁰_j` of Proposition 7.4 on the pool `P`: the chance that `j` distinct seats drawn uniformly from
`P` are all honest (none in `Adv ω`) and all pass a planted item. -/
noncomputable def poolMoment0 {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (j : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) : ℝ :=
  ∑ ω, w ω * ((∑ T ∈ P.powersetCard j, if Disjoint T (Adv ω) then plantPass (Q ω) T else 0) /
    (P.card.choose j : ℝ))

/-- (definition) The chance that a deliberate attempt passes a panel of `k` distinct seats drawn uniformly from the
pool `P` (honest seats answering as on a plant, adversarial seats passing), as `Veil.Panels.attemptPass`. -/
noncomputable def poolAttempt {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (k : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ P.powersetCard k, ∑ σ, Q ω σ * (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0)) /
    (P.card.choose k : ℝ))

/-- **Proposition 7.4(a), `π⁰_j ≤ π_j` (Section 7).** Seats that are all honest and all pass all pass. -/
theorem moment0_le_moment {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (j : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) :
    poolMoment0 P j w Q Adv ≤ poolMoment P j w Q := by
  sorry

/-- **Proposition 7.4(a), `π_j ≤ V_j(π⁰)` (Section 7).** Under the premises of Proposition 7.3 (`Veil.Panels.draws_le`:
at most `A` adversarial seats in every state, any joint law of answers), whatever the adversarial seats do on plants,
`π_j ≤ Σ_{i ≤ j} C(j, i)·q̄_j^(j − i)·π⁰_i`, `q̄_j = A/(N' − j + 1)`: `j` seats all pass only if the honest ones among
them do. On a pool `P` of `N'` seats (`P = univ` gives `Veil.Panels.plantMoment`). -/
theorem moment_le_envelope {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (A j : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hA : ∀ ω, (Adv ω).card ≤ A) (hj : j ≤ P.card) :
    poolMoment P j w Q ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * qbarK P.card A j ^ (j - i) * poolMoment0 P i w Q Adv := by
  sorry

/-- **Proposition 7.4(a), Proposition 7.3(a) with `π⁰` (Section 7).** Under the premises of Proposition 7.3, all `k`
pass a deliberate attempt with chance at most `Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·π⁰_j`, whatever the adversarial seats do on
plants. On a pool `P` (`P = univ` gives `Veil.Panels.attemptPass`). -/
theorem attempt_le_moment0 {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (A k : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hA : ∀ ω, (Adv ω).card ≤ A) (hk : k ≤ P.card) :
    poolAttempt P k w Q Adv ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK P.card A k ^ (k - j) * poolMoment0 P j w Q Adv := by
  sorry

/-- **Proposition 7.3(a) on a pool (Section 7).** Under the premises of `Veil.Panels.draws_le`, for a panel drawn
uniformly from any pool `P`: all `k` pass a deliberate attempt with chance at most
`Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·π_j`, the moments and `q̄_k = A/(|P| − k + 1)` taken on `P`. -/
theorem pool_attempt_le {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (A k : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hA : ∀ ω, (Adv ω).card ≤ A) (hk : k ≤ P.card) :
    poolAttempt P k w Q Adv ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK P.card A k ^ (k - j) * poolMoment P j w Q := by
  sorry

/-- **Proposition 7.9, the moments of the seats left (Section 7).** The seats left after suspensions are a set
`L ⊆ P` (the suspension decided on what was observed before the round, the round's state keeping its law). In every
state each `j`-set of `L` is a `j`-set of `P` with the same chance that all its seats pass, so
`π'_j ≤ π_j·C(|P|, j)/C(|L|, j)` for `j ≤ |L|`; the same for `π⁰`. -/
theorem suspended_moment_le {Ω : Type*} [Fintype Ω] {N : ℕ} (P L : Finset (Fin N)) (hLP : L ⊆ P) (j : ℕ)
    (hj : j ≤ L.card) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω)
    (hQ : ∀ ω σ, 0 ≤ Q ω σ) :
    poolMoment L j w Q ≤ poolMoment P j w Q * ((P.card.choose j : ℝ) / (L.card.choose j : ℝ)) ∧
      poolMoment0 L j w Q Adv ≤ poolMoment0 P j w Q Adv * ((P.card.choose j : ℝ) / (L.card.choose j : ℝ)) := by
  sorry

/-- **Proposition 7.9, a pool after suspensions (Section 7).** Under the premises of Proposition 7.3 (at most `A`
adversarial seats, any joint law of answers, weights and laws summing to one), let `x` seats be suspended and the
round's panel of `k` drawn uniformly from the `N' − x` seats `L` left (`k ≤ N' − x`). With `π_j` the moments of the
whole pool, an attempt passes with chance at most
`Σ_{j ≤ k} C(k, j)·q̄'_k^(k − j)·min(1, π_j·C(N', j)/C(N' − x, j))`, `q̄'_k = A/(N' − x − k + 1)`; and the same with
`π⁰` of Proposition 7.4 in place of `π`. -/
theorem suspended_attempt_le {Ω : Type*} [Fintype Ω] (N x A k : ℕ) (L : Finset (Fin N)) (hL : L.card = N - x)
    (hk : k ≤ N - x) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hQ1 : ∀ ω, ∑ σ, Q ω σ = 1) (hA : ∀ ω, (Adv ω).card ≤ A) :
    poolAttempt L k w Q Adv ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK (N - x) A k ^ (k - j) *
        min 1 (plantMoment N j w Q * ((N.choose j : ℝ) / ((N - x).choose j : ℝ))) ∧
      poolAttempt L k w Q Adv ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK (N - x) A k ^ (k - j) *
        min 1 (poolMoment0 Finset.univ j w Q Adv * ((N.choose j : ℝ) / ((N - x).choose j : ℝ))) := by
  sorry

/-- **Unanimity at a third, by Proposition 7.3 (Section 12, after Proposition 12.9).** In Section 12's pool (`32` of
`95` seats the adversary's; adversarial seats catch every plant, honest seats pass a plant with chance `1/10`
independently outside blind rounds of chance `1/100`), the plant moments are
`π_j = C(63, j)/C(95, j)·(1/100 + (1 − 1/100)(1/10)^j)`, and the bound of Proposition 7.3(a),
`Σ_j C(k, j)·q̄_k^(k − j)·π_j` with `q̄_k = 32/(96 − k)`, is above the target `0.015` at six authorizers (in
`[0.01636, 0.01637)`) and below it at seven (in `[0.01365, 0.01366)`): seven by the bound of Proposition 7.3. Seven refuse
`1 − (1 − f_A)^7`, `f_A = 32/95 + (1 − 32/95)/100`, of honest actions, in `[0.9474, 0.9475)`, `95%`. -/
theorem worked_unanimity_seven :
    (1636 / 100000 : ℝ) ≤ ∑ j ∈ Finset.range (6 + 1), (Nat.choose 6 j : ℝ) * qbarK 95 32 6 ^ (6 - j) *
        ((Nat.choose 63 j : ℝ) / (Nat.choose 95 j : ℝ) * (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ j)) ∧
      (15 / 1000 : ℝ) < ∑ j ∈ Finset.range (6 + 1), (Nat.choose 6 j : ℝ) * qbarK 95 32 6 ^ (6 - j) *
        ((Nat.choose 63 j : ℝ) / (Nat.choose 95 j : ℝ) * (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ j)) ∧
      ∑ j ∈ Finset.range (7 + 1), (Nat.choose 7 j : ℝ) * qbarK 95 32 7 ^ (7 - j) *
        ((Nat.choose 63 j : ℝ) / (Nat.choose 95 j : ℝ) * (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ j)) ≤ 15 / 1000 ∧
      (1365 / 100000 : ℝ) ≤ ∑ j ∈ Finset.range (7 + 1), (Nat.choose 7 j : ℝ) * qbarK 95 32 7 ^ (7 - j) *
        ((Nat.choose 63 j : ℝ) / (Nat.choose 95 j : ℝ) * (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ j)) ∧
      (9474 / 10000 : ℝ) ≤ 1 - (1 - (32 / 95 + (1 - 32 / 95) * (1 / 100))) ^ 7 ∧
      1 - (1 - (32 / 95 + (1 - 32 / 95) * (1 / 100) : ℝ)) ^ 7 < 9475 / 10000 := by
  sorry

end Panels

section Marks

variable {n : ℕ}

/-! ### Proposition 7.16(a): the leak by the end of a term -/

/-- **Proposition 7.16(a), terms.** Let `notLeaked t` be the chance that the configuration has not leaked after `t`
rounds of its term, with `notLeaked 0 = 1`, and let it not leak in each round with chance at least `1 − ℓ` given that it
had not leaked before, `notLeaked (t+1) ≥ (1 − ℓ)·notLeaked t`, `0 ≤ ℓ ≤ 1`. Then it has leaked by the end of a term of
`T` rounds with chance at most `p_ℓ = 1 − (1 − ℓ)^T ≤ ℓ·T`. -/
theorem term_leak_le (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (notLeaked : ℕ → ℝ) (h0 : notLeaked 0 = 1)
    (hstep : ∀ t, (1 - ℓ) * notLeaked t ≤ notLeaked (t + 1)) (T : ℕ) :
    1 - notLeaked T ≤ 1 - (1 - ℓ) ^ T ∧ 1 - (1 - ℓ) ^ T ≤ ℓ * T := by
  sorry

/-! ### Proposition 10.5, item 1: the leximin allocation is unique on a convex set -/

/-- The number of positions of `x` at or below the level `w`: the sorted levels of `x` are fixed by this count. -/
noncomputable def levelCount {n : ℕ} (x : Fin n → ℝ) (w : ℝ) : ℕ :=
  (Finset.univ.filter fun p => x p ≤ w).card

/-- `z` is leximin-better than `x`: at some level `v`, `z` has fewer positions at or below `v`, and the same number at
or below every lower level (the first position at which the sorted levels differ is larger in `z`). -/
def LeximinBetter {n : ℕ} (z x : Fin n → ℝ) : Prop :=
  ∃ v, levelCount z v < levelCount x v ∧ ∀ w < v, levelCount z w = levelCount x w

/-- **Proposition 10.5, item 1, the midpoint argument.** If two allocations `x ≠ y` have the same sorted levels (the
same number of positions at or below every level), their mean is leximin-better than `x`. -/
theorem leximin_midpoint_better {n : ℕ} (x y : Fin n → ℝ) (hxy : x ≠ y)
    (hsame : ∀ w, levelCount x w = levelCount y w) :
    LeximinBetter (fun p => (x p + y p) / 2) x := by
  sorry

/-- **Proposition 10.5, item 1, uniqueness.** On a convex set `F` of allocations, a leximin allocation `x` (no allocation
of `F` is leximin-better) is the only allocation of `F` with its sorted levels. -/
theorem leximin_unique {n : ℕ} (F : Set (Fin n → ℝ)) (hF : Convex ℝ F) (x y : Fin n → ℝ) (hx : x ∈ F) (hy : y ∈ F)
    (hlex : ∀ z ∈ F, ¬ LeximinBetter z x) (hsame : ∀ w, levelCount x w = levelCount y w) : x = y := by
  sorry

/-! ### Section 12: a seat in several units under one count -/

/-- **Section 12, Proposition 12.8 with names in several units under one count.** Under count `k` a name may lie in any
set `mem k i` of units, and each unit `j` is capped with all its seats counted: the established names (not `new`) that
lie in `j` hold at most `cap k` seats. The newcomers' room holds at most `room`. A coalition `C` each of whose
established names lies, under some count `k`, in one of the at most `m k` chosen units `A k` holds at most
`Σ_k m_k·cap_k + room` seats. -/
theorem seats_le_several {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (mem : Fin n → ι → Finset κ) (h : ι → ℕ) (new : Finset ι) (cap : Fin n → ℕ) (room : ℕ)
    (hcap : ∀ k : Fin n, ∀ j : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ new ∧ j ∈ mem k i), h i ≤ cap k)
    (hroom : ∑ i ∈ new, h i ≤ room)
    (C : Finset ι) (A : Fin n → Finset κ) (m : Fin n → ℕ) (hA : ∀ k, (A k).card ≤ m k)
    (hC : ∀ i ∈ C, i ∉ new → ∃ k, ∃ j ∈ A k, j ∈ mem k i) :
    ∑ i ∈ C, h i ≤ ∑ k, m k * cap k + room := by
  sorry

/-! ### Section 13: the Markov step of Proposition 13.10 is attained -/

/-- **Proposition 13.10, the Markov step cannot be improved.** Let the successor be compromised exactly when more than
`nε` bad units reach it, and let the screen miss every unit of one kind together, with chance `1 − d` (`0 ≤ d ≤ 1`). An
adversary that sends `nε + 1` units of that kind has `X ∈ {0, nε + 1}`: `X = nε + 1` when the screen misses (`miss`),
`0` otherwise. It compromises the successor with chance `1 − d = E[X]/(nε + 1)`. -/
theorem inputs_markov_attained (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (nε : ℕ) :
    let P : Bool → ℝ := fun miss => if miss then 1 - d else d
    let X : Bool → ℕ := fun miss => if miss then nε + 1 else 0
    (∀ b, 0 ≤ P b) ∧ ∑ b, P b = 1 ∧
      ∑ b, (if nε < X b then P b else 0) = 1 - d ∧
      ∑ b, (if nε < X b then P b else 0) = (∑ b, P b * (X b : ℝ)) / (nε + 1) := by
  sorry

/-! ### Section 14.5: the unanimous panel's refusals rise with its size -/

/-- **Section 14.5, the least unanimous panel refuses least.** With `q̄ ∈ [0, 1]` and `f ∈ [0, 1]`, the share of
honest actions a unanimous panel of `k` refuses, `1 − (1 − q̄ − (1 − q̄)·f)^k`, rises with `k`; so if `k₀` is the least
size whose escape bound meets the target, every unanimous panel that meets it (size `k ≥ k₀`) refuses at least as
many honest actions. -/
theorem unanimous_refusal_mono (q f : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (meets : ℕ → Prop) (k₀ : ℕ) (hleast : ∀ k, meets k → k₀ ≤ k) :
    Monotone (fun k : ℕ => 1 - (1 - q - (1 - q) * f) ^ k) ∧
      ∀ k, meets k → 1 - (1 - q - (1 - q) * f) ^ k₀ ≤ 1 - (1 - q - (1 - q) * f) ^ k := by
  sorry

/-! ### The catalog's Section 3.5, safeguard O14: the kernel refuses a decision older than the least version -/

open Veil.KernelLimits in
/-- The kernel's state with the least version a decision may name; it is raised only by a recorded change. -/
structure VState (n : ℕ) where
  kernel : State n
  minVersion : ℕ

open Veil.KernelLimits in
/-- The events with versions: a kernel event under the version its decision names, or a recorded change that raises
the least version. -/
inductive VEvent (n : ℕ) where
  | ev (v : ℕ) (e : Event n)
  | change (v : ℕ)

open Veil.KernelLimits in
/-- One step: an event under a version older than the least is refused (the clause beside items 1 to 4); any other
event is `Veil.KernelLimits.step`; a change raises the least version and changes nothing else. -/
def vstep (P : Veil.Kernel.Params n) (s : VState n) : VEvent n → Option (VState n)
  | .ev v e => if v < s.minVersion then none else (step P s.kernel e).map fun k => ⟨k, s.minVersion⟩
  | .change v => some ⟨s.kernel, max s.minVersion v⟩

/-- A versioned trace is accepted when every event in it is. -/
def vrun (P : Veil.Kernel.Params n) : VState n → List (VEvent n) → Option (VState n)
  | s, [] => some s
  | s, e :: es =>
    match vstep P s e with
    | none => none
    | some s' => vrun P s' es

/-- The kernel events of a versioned trace, in order. -/
def kernelEvents : List (VEvent n) → List (Veil.KernelLimits.Event n)
  | [] => []
  | .ev _ e :: es => e :: kernelEvents es
  | .change _ :: es => kernelEvents es

/-- **Safeguard O14, the clause.** An event under a version older than the least is refused. -/
theorem vstep_refuses_stale (P : Veil.Kernel.Params n) (s : VState n) (v : ℕ) (e : Veil.KernelLimits.Event n)
    (h : v < s.minVersion) : vstep P s (.ev v e) = none := by
  sorry

/-- **Safeguard O14, the least version never falls.** -/
theorem vstep_minVersion_mono (P : Veil.Kernel.Params n) (s s' : VState n) (e : VEvent n)
    (h : vstep P s e = some s') : s.minVersion ≤ s'.minVersion := by
  sorry

/-- **Safeguard O14, items 1 to 4 kept.** Every accepted versioned trace runs the kernel of `Veil.KernelLimits` on its
kernel events to the same kernel state, with the least version never lower: so conservation (`run_conserves`), the
invariant (`run_inv`), cover (`run_cover`) and the holds (`held_blocks`, `gone_blocks`) hold for it as they do for the
kernel. -/
theorem vrun_kernel (P : Veil.Kernel.Params n) : ∀ (es : List (VEvent n)) (s s' : VState n),
    vrun P s es = some s' →
      Veil.KernelLimits.run P s.kernel (kernelEvents es) = some s'.kernel ∧ s.minVersion ≤ s'.minVersion := by
  sorry

/-- **Safeguard O14, conservation and spending through a versioned trace.** From a fresh ledger, an accepted versioned
trace allots at most what remained, as the kernel does (`Veil.KernelLimits.run_spent_le`). -/
theorem vrun_spent_le (P : Veil.Kernel.Params n) (es : List (VEvent n)) (s s' : VState n) (h0 : s.kernel.spent = 0)
    (h : vrun P s es = some s') : s'.kernel.spent ≤ s.kernel.remaining := by
  sorry

/-- **Safeguard O14, the invariant through a versioned trace** (`Veil.KernelLimits.run_inv`). -/
theorem vrun_inv (P : Veil.Kernel.Params n) (es : List (VEvent n)) (s s' : VState n)
    (hI : Veil.KernelLimits.Inv P s.kernel) (h : vrun P s es = some s') : Veil.KernelLimits.Inv P s'.kernel := by
  sorry

end Marks

section Service

open Veil
open Veil.Rule (LeastPlan)

/-! ## Proposition 11.8: identities and the common cap -/

section Identities

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 11.8(1), the guarantee.** Let `c > 0`, `0 < m ≤ n`, every record `u p ≥ 0`, the allotment `a ≥ 0`,
and let the adversary hold the parties `adv`, each with a certified record at most `u₀`, with any stated demand. If
the common cap `θ` is within the allotment and either serves every demand or is the largest that fits, every party
is served at least `min (D p) (a/(c·m + U_H + k·u₀))`, with `U_H` the sum of the honest records and `k = |adv|`. -/
theorem identities_guarantee (m : ℕ) (c a θ u₀ : ℝ) (u D : ι → ℝ) (adv : Finset ι) (hc : 0 < c)
    (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (ha : 0 ≤ a) (hadv : ∀ p ∈ adv, u p ≤ u₀)
    (hθ : hazard m c u (fun p => min (D p) θ) ≤ a)
    (hmax : (∀ q, D q ≤ θ) ∨ ∀ θ' : ℝ, θ < θ' → a < hazard m c u (fun p => min (D p) θ')) (p : ι) :
    min (D p) (a / (c * m + ∑ q ∈ Finset.univ.filter (fun q => q ∉ adv), u q + adv.card * u₀))
      ≤ min (D p) θ := by
  sorry

/-- **Proposition 11.8(1), the ratio.** With `c > 0`, `u₀ ≥ 0`, `U_H ≥ 0`, `a ≥ 0` and `k ≤ m`, `m ≥ 1`:
`a/(c·m + U_H + k·u₀) ≥ (c/(c + u₀))·a/(c·m + U_H)`. -/
theorem identities_ratio (c u₀ UH a : ℝ) (m k : ℕ) (hc : 0 < c) (hu₀ : 0 ≤ u₀) (hUH : 0 ≤ UH) (ha : 0 ≤ a)
    (hk : k ≤ m) (hm : 1 ≤ m) :
    c / (c + u₀) * (a / (c * m + UH)) ≤ a / (c * m + UH + k * u₀) := by
  sorry

/-- **Proposition 11.8(2), the room.** Let `N_H` honest newcomers and `N_A` of the adversary's, `N = N_H + N_A > 0`,
share the room of Proposition 10.4, and let demand not bind. The common level `ℓ = a/(c·m + U + N·(c + u₀))` of
Proposition 10.4(b), with `U` the sum of all records, uses exactly the allotment (every established party at `ℓ` and
the room `N·ℓ`), and it is at least `a/(c·m + U_H + k·u₀ + N·(c + u₀))`. -/
theorem identities_room (m : ℕ) (c u₀ a : ℝ) (u : ι → ℝ) (adv : Finset ι) (NH NA : ℕ) (hc : 0 < c)
    (hu : ∀ p, 0 ≤ u p) (hu₀ : 0 ≤ u₀) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hN : 0 < NH + NA) (ha : 0 ≤ a)
    (hadv : ∀ p ∈ adv, u p ≤ u₀) :
    c * (topSum m (fun _ : ι => a / (c * m + ∑ p, u p + ((NH + NA : ℕ) : ℝ) * (c + u₀))) +
        ((NH + NA : ℕ) : ℝ) * (a / (c * m + ∑ p, u p + ((NH + NA : ℕ) : ℝ) * (c + u₀)))) +
      ∑ p, u p * (a / (c * m + ∑ p, u p + ((NH + NA : ℕ) : ℝ) * (c + u₀))) +
        u₀ * (((NH + NA : ℕ) : ℝ) * (a / (c * m + ∑ p, u p + ((NH + NA : ℕ) : ℝ) * (c + u₀)))) = a ∧
    a / (c * m + ∑ q ∈ Finset.univ.filter (fun q => q ∉ adv), u q + adv.card * u₀ + ((NH + NA : ℕ) : ℝ) * (c + u₀))
      ≤ a / (c * m + ∑ p, u p + ((NH + NA : ℕ) : ℝ) * (c + u₀)) := by
  sorry

/-- **Proposition 11.8(2), the adversary's identities at most `m` in all.** If `k + N_A ≤ m`, the level of part 2 is
at least `a/(X + m·(c + u₀))` with `X = c·m + U_H + N_H·(c + u₀)`. -/
theorem identities_room_m (c u₀ UH a : ℝ) (m k NH NA : ℕ) (hc : 0 < c) (hu₀ : 0 ≤ u₀) (hUH : 0 ≤ UH)
    (ha : 0 ≤ a) (hm : 1 ≤ m) (hkN : k + NA ≤ m) :
    a / (c * m + UH + NH * (c + u₀) + m * (c + u₀))
      ≤ a / (c * m + UH + k * u₀ + ((NH + NA : ℕ) : ℝ) * (c + u₀)) := by
  sorry

/-- **Proposition 11.8(2), the ratio.** With `X ≥ c·m`, `c > 0`, `u₀ ≥ 0`, `m ≥ 1` and `a ≥ 0`, the level
`a/(X + m·(c + u₀))` is at least `c/(2c + u₀)` times `a/X`, the level without the adversary's identities. -/
theorem identities_room_ratio (c u₀ X a : ℝ) (m : ℕ) (hc : 0 < c) (hu₀ : 0 ≤ u₀) (hm : 1 ≤ m) (ha : 0 ≤ a)
    (hX : c * m ≤ X) :
    c / (2 * c + u₀) * (a / X) ≤ a / (X + m * (c + u₀)) := by
  sorry

/-- **Proposition 11.8(3), the kernel's units.** In the units of `Veil.Kernel` (the cost `capCost` of a common cap,
`K(θ) = c·m·θ + Σ_p u_p·min(D_p, θ)`), with `U = Σ_p u_p`, `D̄ = max_p D_p` and natural division, the cap
`θ₀ = min(D̄, ⌊a/(c·m + U)⌋)` passes the kernel's check `K(θ₀) ≤ a`. -/
theorem identities_kernel_fits {n : ℕ} (P : Kernel.Params n) (a : ℕ) (D : Fin n → ℕ) :
    Kernel.capCost P (min (Finset.univ.sup D) (a / (P.c * P.m + ∑ p, P.u p))) D ≤ a := by
  sorry

/-- **Proposition 11.8(3), the cap owed.** If `θ_K ≤ D̄` is the largest cap at most `D̄` that passes the kernel's
check (Proposition 12.16), then `θ_K ≥ min(D̄, ⌊a/(c·m + U)⌋)`. -/
theorem identities_kernel_owed {n : ℕ} (P : Kernel.Params n) (a θK : ℕ) (D : Fin n → ℕ)
    (hmax : ∀ θ, θ ≤ Finset.univ.sup D → Kernel.capCost P θ D ≤ a → θ ≤ θK) :
    min (Finset.univ.sup D) (a / (P.c * P.m + ∑ p, P.u p)) ≤ θK := by
  sorry

/-- **Section 11, the worked ratio.** At `c = 3.35 × 10⁻⁵` and `u₀ = 10⁻⁵`, `c/(c + u₀) = 67/87 ≈ 0.770`. -/
theorem identities_worked_ratio :
    (335 / 10 ^ 7 : ℝ) / (335 / 10 ^ 7 + 1 / 10 ^ 5) = 67 / 87 ∧ |(67 / 87 : ℝ) - 0.770| ≤ 5 / 10 ^ 4 := by
  sorry

end Identities

/-! ## Proposition 11.9: outside shares moved -/

section OutsideShares

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 11.9(a).** Let `γ ≥ 0`, `ῑ ≥ 0`, `u° ≥ 0` and `0 ≤ λ ≤ λ' ≤ 1` party by party, and let `e`, `e'` and
`e₁` be least plans (`Veil.LeastPlan`) at the shares `λ`, `λ'` and `1`. Then `H*(λ) ≤ H*(λ') ≤ H*(1)`. -/
theorem outside_share_least_mono (m : ℕ) (g ib : ℝ) (lam lam' u uo D e e' e₁ : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib)
    (huo : ∀ p, 0 ≤ uo p) (hlam0 : ∀ p, 0 ≤ lam p) (hll : ∀ p, lam p ≤ lam' p) (hl1 : ∀ p, lam' p ≤ 1)
    (he : LeastPlan m g ib lam u uo D e) (he' : LeastPlan m g ib lam' u uo D e')
    (he₁ : LeastPlan m g ib (fun _ => 1) u uo D e₁) :
    riskHazard m g ib lam u uo D e ≤ riskHazard m g ib lam' u uo D e' ∧
      riskHazard m g ib lam' u uo D e' ≤ riskHazard m g ib (fun _ => 1) u uo D e₁ := by
  sorry

/-- **Proposition 11.9(b).** Under the premises of (a), with `e` a least plan at `λ` and `e'` one at `λ'`:
`H*(λ') − H*(λ) ≤ γ·Top_m((λ' − λ)∘D) + Σ_p (λ'_p − λ_p)·u°_p·D_p`. -/
theorem outside_share_rise (m : ℕ) (g ib : ℝ) (lam lam' u uo D e e' : ι → ℝ) (hg : 0 ≤ g)
    (hll : ∀ p, lam p ≤ lam' p) (huo : ∀ p, 0 ≤ uo p)
    (he : LeastPlan m g ib lam u uo D e) (he' : LeastPlan m g ib lam' u uo D e') :
    riskHazard m g ib lam' u uo D e' - riskHazard m g ib lam u uo D e
      ≤ g * topSum m (fun p => (lam' p - lam p) * D p) + ∑ p, (lam' p - lam p) * uo p * D p := by
  sorry

/-- **Proposition 11.9(c), the step.** A nonnegative vector that is zero outside a set `S` of at most `m` parties,
`m ≤ n`, has `Top_m` equal to its sum. -/
theorem outside_share_topSum_support (m : ℕ) (v : ι → ℝ) (S : Finset ι) (hS : S.card ≤ m)
    (hm : m ≤ Fintype.card ι) (hv0 : ∀ p, 0 ≤ v p) (hvS : ∀ p, p ∉ S → v p = 0) :
    topSum m v = ∑ p ∈ S, v p := by
  sorry

/-- **Proposition 11.9(c).** If the shares move only for a set `S` of at most `m ≤ n` parties, the least hazard rises
by at most `Σ_{p ∈ S} (λ'_p − λ_p)·(γ + u°_p)·D_p` (demands `D ≥ 0`). -/
theorem outside_share_rise_support (m : ℕ) (g ib : ℝ) (lam lam' u uo D e e' : ι → ℝ) (S : Finset ι)
    (hS : S.card ≤ m) (hm : m ≤ Fintype.card ι) (hg : 0 ≤ g) (hll : ∀ p, lam p ≤ lam' p)
    (huo : ∀ p, 0 ≤ uo p) (hD : ∀ p, 0 ≤ D p) (hout : ∀ p, p ∉ S → lam' p = lam p)
    (he : LeastPlan m g ib lam u uo D e) (he' : LeastPlan m g ib lam' u uo D e') :
    riskHazard m g ib lam' u uo D e' - riskHazard m g ib lam u uo D e
      ≤ ∑ p ∈ S, (lam' p - lam p) * (g + uo p) * D p := by
  sorry

/-- **Proposition 11.9(d), the pooled share.** Refused work `r_p ≥ 0` with `Σ r > 0`, shares `λ_p ≥ 0`, a pooled
bound `λ̄ ≥ Σ_p λ_p r_p / Σ_p r_p`, and `φ̄ < 1` with `φ̄·Σ r ≥ Top_m(r)`. If the adversary holds at most `m` parties
(`adv`, `|adv| ≤ m ≤ n`), the honest parties' share averaged over their refused work is at most `λ̄/(1 − φ̄)`. -/
theorem outside_share_pooled (m : ℕ) (r lam : ι → ℝ) (adv : Finset ι) (lamBar phi : ℝ) (hr : ∀ p, 0 ≤ r p)
    (hlam : ∀ p, 0 ≤ lam p) (hphi : phi < 1) (hm : m ≤ Fintype.card ι) (hadv : adv.card ≤ m)
    (hrpos : 0 < ∑ p, r p) (hpool : ∑ p, lam p * r p ≤ lamBar * ∑ p, r p)
    (htop : topSum m r ≤ phi * ∑ p, r p) :
    (∑ p ∈ Finset.univ.filter (fun p => p ∉ adv), lam p * r p) /
        (∑ p ∈ Finset.univ.filter (fun p => p ∉ adv), r p) ≤ lamBar / (1 - phi) := by
  sorry

end OutsideShares

/-! ## Proposition 13.4: what an added review must beat, with the own hazard and the reach -/

section Reach

open Veil.Spillover

variable {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]

omit [DecidableEq ι] in
/-- **Proposition 13.4(a), in one statement.** The round's hazard before the review is `Top_m(v) + O` (`O` the own
hazards); after it, the adversarial vector is that of the plan with the review (`retained_delta_eq`: `v + Δ`) and the
own hazards change by `Σ_p (u°_p − u_p)·Δλ_{H,p}·z_p` (`own_delay_eq`), with `z_p` the delayed work of party `p`; the
reach of the longer backlog is added. With `0 ≤ Δλ_H ≤ Δλ̄_H` and delayed work `≥ 0`, the change plus the reach is at
most `Top_m(v + Δ) − Top_m(v) + Σ_p (u°_p − u_p)^+·Δλ̄_{H,p}·z_p + reach`, with equality at the upper ends when every
`u°_p ≥ u_p`. -/
theorem reach_review_change (m : ℕ) (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam : ℝ)
    (e z : C → ι → ℝ) (r u uo dl dlbar : ι → ℝ) (O reach : ℝ) (hz : ∀ i p, 0 ≤ z i p)
    (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p) :
    (Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
        + (O + ∑ p, (uo p - u p) * dl p * ∑ i, z i p) + reach) - (Veil.topSum m (advVec g io lam e r) + O)
      ≤ Veil.topSum m (fun p => advVec g io lam e r p + reviewDelta g io j ij' i2 lam e z p)
        - Veil.topSum m (advVec g io lam e r) + ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p + reach ∧
    ((∀ p, u p ≤ uo p) → dl = dlbar →
      (Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
        + (O + ∑ p, (uo p - u p) * dl p * ∑ i, z i p) + reach) - (Veil.topSum m (advVec g io lam e r) + O)
      = Veil.topSum m (fun p => advVec g io lam e r p + reviewDelta g io j ij' i2 lam e z p)
        - Veil.topSum m (advVec g io lam e r) + ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p + reach) := by
  sorry

/-- **Proposition 13.4(b), the first bound, with the own hazard and the reach.** Under the premises of
`Veil.Spillover.retained_review_le` and of `reach_review_change`, the change plus the reach is at most
`H_D + H_O − G`: `G = Top_m(v) − Top_m(v − γ(ῑ_j − ῑ'_j)(e^{(j)} − z^{(j)}))`,
`H_D = γ(λ̄_A − ῑ_z)^+·Top_m(z) + Σ_p (u°_p − u_p)^+·Δλ̄_{H,p}·z_p` and `H_O = γ·Top_m(load) + reach`. In particular
the review lowers the certified hazard whenever `G > H_D + H_O`. -/
theorem reach_review_le (m : ℕ) (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ)
    (e z : C → ι → ℝ) (r u uo dl dlbar : ι → ℝ) (O reach : ℝ) (hg : 0 ≤ g) (hz : ∀ i p, 0 ≤ z i p)
    (hload : ∀ i, i ≠ j → io i ≤ i2 i) (hiz : ∀ i p, 0 < z i p → iz ≤ io i)
    (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p) :
    let G := Veil.topSum m (advVec g io lam e r)
      - Veil.topSum m (fun p => advVec g io lam e r p - g * (io j - ij') * (e j p - z j p))
    let HD := g * max (lam - iz) 0 * Veil.topSum m (fun p => ∑ i, z i p)
      + ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p
    let HO := g * Veil.topSum m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p) + reach
    (Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
        + (O + ∑ p, (uo p - u p) * dl p * ∑ i, z i p) + reach) - (Veil.topSum m (advVec g io lam e r) + O)
      ≤ HD + HO - G ∧
    (HD + HO < G →
      Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
        + (O + ∑ p, (uo p - u p) * dl p * ∑ i, z i p) + reach < Veil.topSum m (advVec g io lam e r) + O) := by
  sorry

/-- **Proposition 13.4(b), the second bound, with the own hazard and the reach.** The change plus the reach is at
most `Top_m(Δ) + Σ_p (u°_p − u_p)^+·Δλ̄_{H,p}·z_p + reach`. -/
theorem reach_review_delta_le (m : ℕ) (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam : ℝ)
    (e z : C → ι → ℝ) (r u uo dl dlbar : ι → ℝ) (O reach : ℝ) (hz : ∀ i p, 0 ≤ z i p)
    (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p) :
    (Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
        + (O + ∑ p, (uo p - u p) * dl p * ∑ i, z i p) + reach) - (Veil.topSum m (advVec g io lam e r) + O)
      ≤ Veil.topSum m (reviewDelta g io j ij' i2 lam e z) + ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p
        + reach := by
  sorry

/-- **Proposition 13.4(c), the identity rearranged.** On a delayed unit of class `j`,
`−(ῑ_j − ῑ'_j)(e − z) + (λ̄_A − ῑ_j)z = −(ῑ_j − ῑ'_j)e + (λ̄_A − ῑ'_j)z`: counting the gain on all of `e` is the same
change exactly when the delayed unit is charged from the new bound, whose coefficient `λ̄_A − ῑ'_j` exceeds the old
one by `ῑ_j − ῑ'_j`. -/
theorem reach_identity_rearranged (g io inew lam e z : ℝ) :
    g * (-(io - inew) * (e - z) + (lam - io) * z) = g * (-(io - inew) * e + (lam - inew) * z) ∧
      (lam - inew) - (lam - io) = io - inew := by
  sorry

/-- **Proposition 13.4(c), the positive part.** With `ῑ'_j ≤ ῑ_j`, the positive part that `H_D` charges per delayed
unit is more from the new bound than from the old by at most `ῑ_j − ῑ'_j`, and by exactly that when `λ̄_A ≥ ῑ_j`. -/
theorem reach_positive_part (io inew lam : ℝ) (h : inew ≤ io) :
    max (lam - inew) 0 - max (lam - io) 0 ≤ io - inew ∧
      (io ≤ lam → max (lam - inew) 0 - max (lam - io) 0 = io - inew) := by
  sorry

/-- **Proposition 13.4 at `f_out = 1`: the test does not depend on `γ`.** With `u°_p = u_p + γ·f_out` and
`f_out = 1`, `u°_p − u_p = γ`; then `G`, `H_D` and `H_O` (with the reach `γ·reach₁`) are each `γ` times their values
at `γ = 1`, so for `γ > 0` the review pays (`G > H_D + H_O`) at `γ` exactly when it pays at `γ = 1`. Here the
adversarial vector before the review is `γ·w` and the gain is `γ·y`, as in `advVec`. -/
theorem reach_test_gamma_free (m : ℕ) (gam : ℝ) (hgam : 0 < gam) (w y zt load : ι → ℝ) (lam iz : ℝ)
    (dlbar : ι → ℝ) (reach₁ : ℝ) (u : ι → ℝ) :
    let uo := fun p => u p + gam * 1
    let G := fun g : ℝ => Veil.topSum m (fun p => g * w p) - Veil.topSum m (fun p => g * w p - g * y p)
    let HD := fun g : ℝ => g * max (lam - iz) 0 * Veil.topSum m zt
      + ∑ p, max ((u p + g * 1) - u p) 0 * dlbar p * zt p
    let HO := fun g : ℝ => g * Veil.topSum m load + g * reach₁
    (∀ p, uo p - u p = gam) ∧
      (HD gam + HO gam < G gam ↔ HD 1 + HO 1 < G 1) := by
  sorry

end Reach

/-! ## Proposition 13.5(3): work that only some seats can do, and admission that tests every class -/

section SeatsRate

/-- **Proposition 13.5(3).** Work of class `c` (`M`) can be done only on some seats. `cHS` is what those seats
complete of the earlier classes they serve (`H`), `cLS` of the later ones, and `cM` the class's own completions, all
on those seats; `cH` is what all seats complete of `H`, so `cHS ≤ cH`. If those seats by themselves complete at least
`Ω_c·max(0, t − s − T)` over every stretch that starts with no work of `H` or `M` waiting and throughout which such
work waits, and at most `b` of it later work (the reviews in progress on those seats), then part 1 holds with `Ω_c`
for `Ω`: by every round `t ≥ u + 1 + (Ω_c·T + b + Y0H)/(Ω_c − Y1H) + Y0/(Ω_c − Y1H)` the work of class `c` admitted
in rounds `0, …, u` is done. The earlier classes enter at their whole arrival bounds (`Y0H`, `Y1H`), whatever other
seats take of them, and capacity on other seats does not enter. -/
theorem seats_rate_class_wait_le (aH aM cH cHS cM cLS QH QM : ℕ → ℝ) (Y0H Y1H Y0 Y1 Ωc T b : ℝ)
    (hQH0 : QH 0 = 0) (hQM0 : QM 0 = 0)
    (hQH : ∀ j, QH (j + 1) = QH j + aH j - cH j) (hQM : ∀ j, QM (j + 1) = QM j + aM j - cM j)
    (hQHnn : ∀ j, 0 ≤ QH j) (hQMnn : ∀ j, 0 ≤ QM j)
    (haM : ∀ j, 0 ≤ aM j) (hcM : ∀ j, 0 ≤ cM j) (hcHS : ∀ j, cHS j ≤ cH j)
    (harrH : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aH j ≤ Y0H + Y1H * ((t : ℝ) - s))
    (harrM : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aM j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
      Ωc * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cHS j + cM j + cLS j))
    (hblock : ∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
      ∑ j ∈ Finset.Ico s t, cLS j ≤ b)
    (hΩ0 : 0 < Ωc) (hR : 0 < Ωc - Y1H) (hY1 : Y1 ≤ Ωc - Y1H) :
    ∀ u t : ℕ, (u : ℝ) + 1 + (Ωc * T + b + Y0H) / (Ωc - Y1H) + Y0 / (Ωc - Y1H) ≤ t →
      ∑ j ∈ Finset.range (u + 1), aM j ≤ ∑ j ∈ Finset.range t, cM j := by
  sorry

/-- **Admission tests every class (after Proposition 13.5).** The wait bound of part 1 for class `c`,
`(Ω·T + b + Y0H)/(Ω − Y1H) + Y0/(Ω − Y1H)`, never falls when the earlier classes' burst `Y0H` or rate `Y1H` rises
(with `Ω − Y1H' > 0`, `Ω·T + b + Y0H ≥ 0`, `Y0 ≥ 0`), and rises strictly with the burst: work served earlier
lengthens the wait of every class after it. -/
theorem admission_every_class_mono (Ω T b Y0H Y0H' Y1H Y1H' Y0 : ℝ) (hY0H : Y0H ≤ Y0H') (hY1H : Y1H ≤ Y1H')
    (hR : 0 < Ω - Y1H') (hnum : 0 ≤ Ω * T + b + Y0H) (hY0 : 0 ≤ Y0) :
    (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) ≤ (Ω * T + b + Y0H') / (Ω - Y1H') + Y0 / (Ω - Y1H') ∧
      (Y0H < Y0H' → (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H)
        < (Ω * T + b + Y0H') / (Ω - Y1H') + Y0 / (Ω - Y1H')) := by
  sorry

end SeatsRate

/-! ## Proposition 13.4's worked figures (Section 13, `examples/spillover.py`, part C) -/

/-- **Section 13, the worked figures of the added review.** Inputs of Section 10's round: `s = 1/100`,
`ρ_A = 77/500`, `ῑ(k) = s + (1 − s)ρ_A^k`, `γ = 1/1000`, `m = 6`, `n = 100`, records `90` at `10⁻⁷` and `10` at
`10⁻⁵` (`U = 1.09 × 10⁻⁴`), allotment `a = 9 × 10⁻⁵`, common cap `θ* = a/(γ ῑ(2) m + U)`, half of every party's
exposure in class `A`. A third authorizer saves `G = γ·X_A(ῑ(2) − ῑ(3))`, `X_A = mθ*/2`: `1.73 × 10⁻⁵`; class `A`
holds `nθ*/2 = 14.5` units. Delayed work spread evenly costs `(λ̄_A − ῑ(2))^+·m/n + Δλ` per unit over `γ` (at
`f_out = 1`); delayed class-`A` work also loses `(ῑ(2) − ῑ(3))·m/n`. The break-even delays: `0.30` and `0.29` at
`λ̄_A = 1`, `Δλ = 0`; at `λ̄_A ≤ ῑ(2)`, `17.3` and `1.7` (other class) and `7.9` and `1.5` (class `A`) at
`Δλ = 10⁻³` and `10⁻²`, and exactly all `14.5` units at `Δλ = 0` for class `A`. At `0.295` delayed class-`A` units
and `λ̄_A = 1`, the gain on the whole class less `H_D` is `2.0 × 10⁻⁴ γ` and the certified hazard rises by
`1.5 × 10⁻⁴ γ`. -/
theorem spillover_partC_figures :
    let ρ : ℝ := 77 / 500
    let io : ℕ → ℝ := fun k => 1 / 100 + (1 - 1 / 100) * ρ ^ k
    let U : ℝ := 90 / 10 ^ 7 + 10 / 10 ^ 5
    let θ : ℝ := (9 / 100000) / (1 / 1000 * io 2 * 6 + U)
    let XA : ℝ := 6 * θ / 2
    let G1 : ℝ := XA * (io 2 - io 3)
    let DA : ℝ := 100 * θ / 2
    let lost : ℝ := (io 2 - io 3) * (6 / 100)
    |1 / 1000 * G1 - 1.73e-5| ≤ 5e-8 ∧ |DA - 14.5| ≤ 5e-2 ∧
    |G1 / ((1 - io 2) * (6 / 100)) - 0.30| ≤ 5e-3 ∧
    |G1 / ((1 - io 2) * (6 / 100) + lost) - 0.29| ≤ 5e-3 ∧
    |G1 / (1 / 1000) - 17.3| ≤ 5e-2 ∧ |G1 / (1 / 100) - 1.7| ≤ 5e-2 ∧
    |G1 / (1 / 1000 + lost) - 7.9| ≤ 5e-2 ∧ |G1 / (1 / 100 + lost) - 1.5| ≤ 5e-2 ∧
    G1 / lost = DA ∧ 14.5 < G1 / (1 / 1000) ∧
    |G1 - (1 - io 2) * (6 / 100) * (295 / 1000) - 2.0e-4| ≤ 5e-6 ∧
    |-G1 + (1 - io 3) * (6 / 100) * (295 / 1000) - 1.5e-4| ≤ 5e-6 := by
  sorry

/-! ## Proposition 12.7 with a clock: holds and windows carried -/

section ChangeControl

open Veil.Effects
open Classical

/-- The registry of Proposition 12.7 with a clock: `Veil.Effects.Registry` (owners, amounts, live parties, deposits),
the round `clock`, for each obligation the round `due` at which its term or lock window ends, and whether its hold
or referral is still open (`isOpen`). -/
structure Clocked (P I D : Type) where
  reg : Registry P I D
  clock : ℕ
  due : I → ℕ
  isOpen : I → Bool

/-- An obligation is active while its hold or referral is open or its term or window has not ended. -/
def Clocked.active {P I D : Type} (S : Clocked P I D) (i : I) : Prop :=
  S.isOpen i = true ∨ S.clock < S.due i

/-- The events: a change of control (`Veil.Effects.Change`: merge, which covers transfers and renames, fork and
entry), a round passing, the resolution of a hold or referral, and the exit of a party. -/
inductive CEvent (P I D : Type) where
  | change (c : Change P D)
  | tick
  | resolve (i : I)
  | exit (p : P)

/-- When an event may take place: a change as in `Veil.Effects.Change.Valid`; an exit (rule (iii)) only by a party
none of whose obligations is active, so a party that is held or whose window is open leaves only with them carried
by a change. -/
def CEvent.Valid {P I D : Type} : CEvent P I D → Clocked P I D → Prop
  | .change c, S => c.Valid S.reg
  | .tick, _ => True
  | .resolve _, _ => True
  | .exit p, S => ∀ i, S.reg.owner i = p → ¬ S.active i

/-- The state after an event. No event changes an amount or a due round; only `resolve` closes a hold. -/
noncomputable def CEvent.apply {P I D : Type} : CEvent P I D → Clocked P I D → Clocked P I D
  | .change c, S => { S with reg := c.apply S.reg }
  | .tick, S => { S with clock := S.clock + 1 }
  | .resolve i, S => { S with isOpen := Function.update S.isOpen i false }
  | .exit p, S => { S with reg := { S.reg with live := S.reg.live.erase p } }

/-- The state after a sequence of events. -/
noncomputable def CEvent.applyAll {P I D : Type} : Clocked P I D → List (CEvent P I D) → Clocked P I D
  | S, [] => S
  | S, e :: es => CEvent.applyAll (e.apply S) es

/-- A sequence of events each valid when it comes. -/
def CEvent.ValidSeq {P I D : Type} : Clocked P I D → List (CEvent P I D) → Prop
  | _, [] => True
  | S, e :: es => e.Valid S ∧ CEvent.ValidSeq (e.apply S) es

/-- **Proposition 12.7 with a clock.** Along any sequence of valid events (changes of control, rounds passing,
resolutions and exits under rule (iii)): no amount changes, so the ledger is not credited and no reservation or
forfeit is lowered; no due round changes, so no term or lock window is shortened; a hold or referral that is open
stays open unless a resolution of it is among the events; and if every active obligation has a live owner at the
start, it has one at the end, so no hold, referral, reservation or window ends before its resolution or its term by
the end of the party that carried it. The forfeits counted against the adversary's parties and the units that
deposits back are `Veil.Effects.coalition_keeps_obligations` and `units_only_by_entry`. -/
theorem change_control_clocked {P I D : Type} (S₀ : Clocked P I D) (es : List (CEvent P I D))
    (hval : CEvent.ValidSeq S₀ es) :
    let S := CEvent.applyAll S₀ es
    S.reg.amt = S₀.reg.amt ∧ S.due = S₀.due ∧ S₀.clock ≤ S.clock ∧
      (∀ i, S₀.isOpen i = true → (∀ j, CEvent.resolve j ∈ es → j ≠ i) → S.isOpen i = true) ∧
      ((∀ i, S₀.active i → S₀.reg.owner i ∈ S₀.reg.live) → ∀ i, S.active i → S.reg.owner i ∈ S.reg.live) := by
  sorry

end ChangeControl

/-! ## Section 12: a revocation never falsifies the ledger; capture over all time -/

/-- **Section 12, item 1: a revocation never makes the ledger's bound false.** A decision carried to a chip runs
its whole term of `T` rounds, with hazards `h t ≥ 0`, whenever a revocation is issued, since it reaches the chip only
when the term ends. Charged its whole term at issue, the ledger's debit covers the hazard incurred whatever the
round `r` of a revocation; a ledger that credited back the rounds after `r` would understate it as soon as one of
those rounds carries hazard. -/
theorem revocation_never_falsifies (h : ℕ → ℝ) (T r : ℕ) (hh : ∀ t, 0 ≤ h t) :
    (∑ t ∈ Finset.range T, h t ≤ ∑ t ∈ Finset.range T, h t) ∧
      ∑ t ∈ Finset.range (min r T), h t ≤ ∑ t ∈ Finset.range T, h t ∧
      ((∃ t, r ≤ t ∧ t < T ∧ 0 < h t) →
        ∑ t ∈ Finset.range (min r T), h t < ∑ t ∈ Finset.range T, h t) := by
  sorry

/-- **Section 12, capture over all time (Proposition 10.21, rule R3).** Six units of the adversary each hold at most
`5` seats at every round, the room at most `2`, and a seventh unit `x t ≥ 0` seats; the function is captured at the
harmful level `34`. Capture at any time is contained in an entry of the seventh unit at some time, so its chance over
all time is at most the chance of that entry; and the two are equal when, on an entry, at some round the six hold
their caps, the room is full and the entering unit holds two seats or more. -/
theorem capture_le_entry {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (held : ℕ → Fin 6 → Ω → ℕ) (room x : ℕ → Ω → ℕ) (hcap : ∀ t i ω, held t i ω ≤ 5)
    (hroom : ∀ t ω, room t ω ≤ 2) :
    {ω | ∃ t, 34 ≤ ∑ i, held t i ω + room t ω + x t ω} ⊆ {ω | ∃ t, 0 < x t ω} ∧
      μ {ω | ∃ t, 34 ≤ ∑ i, held t i ω + room t ω + x t ω} ≤ μ {ω | ∃ t, 0 < x t ω} ∧
      ((∀ ω, (∃ t, 0 < x t ω) → ∃ t, (∀ i, held t i ω = 5) ∧ room t ω = 2 ∧ 2 ≤ x t ω) →
        μ {ω | ∃ t, 34 ≤ ∑ i, held t i ω + room t ω + x t ω} = μ {ω | ∃ t, 0 < x t ω}) := by
  sorry

end Service

end Veil.Rest
