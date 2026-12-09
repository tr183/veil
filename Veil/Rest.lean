/-
veil: the results left after the work packages (Sections 4 to 9, 11, 12 and 13 and Section S2 of the supplement).
PROOFS, 5 December 2026.
The definitions and statements are those of statements/Rest_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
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
  cases h : passes (minimalGate good) r
  · rfl
  · rw [minimalGate_least good g hg r h] at hr
    exact absurd hr (by decide)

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
  constructor
  · rintro ⟨g, htask, hbad⟩
    choose σ hσ hpass using htask
    refine ⟨σ, hσ, (gate_iff (Finset.univ.image σ) bad).1 ⟨g, fun r hr => ?_, hbad⟩⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    exact hpass i
  · rintro ⟨σ, hσ, htest⟩
    obtain ⟨g, hgood, hbad⟩ := (gate_iff (Finset.univ.image σ) bad).2 htest
    exact ⟨g, fun i => ⟨σ i, hσ i, hgood _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩, hbad⟩

/-- **Proposition 4.4(2), membership in NP: the certificate's check.** A Boolean check of a choice of routes,
computed by the decision procedure of the test (bounded quantifiers over finite sets). -/
def choiceCheck (chosen bad : Finset (List (Visit O))) : Bool :=
  decide (choiceTest chosen bad)

/-- **Proposition 4.4(2), membership in NP: the check decides the test.** `choiceCheck` returns `true` on a choice
exactly when the choice meets the test of Theorem 4.1, so a choice is a certificate checked by a terminating
computation. (Polynomial time is not stated.) -/
theorem choose_routes_check (chosen bad : Finset (List (Visit O))) :
    choiceCheck chosen bad = true ↔ choiceTest chosen bad := by
  unfold choiceCheck
  exact decide_eq_true_iff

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
  rw [choose_routes_iff, gateCheck, decide_eq_true_iff]
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨fun i => (σ i).1, fun i => (σ i).2, h⟩
  · rintro ⟨σ, hσ, h⟩
    exact ⟨fun i => ⟨σ i, hσ i⟩, h⟩

end Routes

/-- **Proposition 4.4, the check computes.** On the reduction's instance of one variable and the clause `x₀`
(task 0 has the routes through `a₀ = (0, true)` and `b₀ = (0, false)`; the clause route shows `b₀`), the check is
evaluated by the kernel and returns `true` (keep `a₀`); with the clauses `x₀` and `¬x₀` it returns `false`. -/
theorem choose_routes_check_example :
    gateCheck (O := Fin 1 × Bool) (fun _ : Fin 1 => {[⟨(0, true), true⟩], [⟨(0, false), true⟩]})
        {[⟨(0, false), true⟩]} = true ∧
      gateCheck (O := Fin 1 × Bool) (fun _ : Fin 1 => {[⟨(0, true), true⟩], [⟨(0, false), true⟩]})
        {[⟨(0, false), true⟩], [⟨(0, true), true⟩]} = false := by
  decide +kernel

/-! ### Section 3: the mimicry bound is attained -/

/-- **Section 3, the mimicry bound is attained.** Laws `P` (adversarial) and `Q` (honest) on a finite space of
histories, with the same total mass. The test that flags exactly the histories more likely under `P` than under `Q`
flags `P` with chance exactly its chance under `Q` plus the total variation distance `(Σ_ω |P ω − Q ω|)/2`, the bound of
`Veil.mimicry_tv`. -/
theorem mimicry_tv_attained {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) (hPQ : ∑ ω, P ω = ∑ ω, Q ω) :
    ∑ ω ∈ Finset.univ.filter (fun ω => Q ω < P ω), P ω =
      ∑ ω ∈ Finset.univ.filter (fun ω => Q ω < P ω), Q ω + (∑ ω, |P ω - Q ω|) / 2 := by
  classical
  set B := Finset.univ.filter (fun ω => Q ω < P ω)
  have hD : ∑ ω ∈ B, (P ω - Q ω) + ∑ ω ∈ Bᶜ, (P ω - Q ω) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hPQ, sub_self]
  have hA : ∑ ω ∈ B, |P ω - Q ω| + ∑ ω ∈ Bᶜ, |P ω - Q ω| = ∑ ω, |P ω - Q ω| :=
    Finset.sum_add_sum_compl B _
  have h1 : ∑ ω ∈ B, |P ω - Q ω| = ∑ ω ∈ B, (P ω - Q ω) := by
    refine Finset.sum_congr rfl fun ω hω => ?_
    have : Q ω < P ω := (Finset.mem_filter.1 hω).2
    exact abs_of_pos (by linarith)
  have h2 : ∑ ω ∈ Bᶜ, |P ω - Q ω| = -∑ ω ∈ Bᶜ, (P ω - Q ω) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have : ¬ Q ω < P ω := by
      intro h
      exact (Finset.mem_compl.1 hω) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [abs_of_nonpos (by linarith [not_lt.1 this])]
  have h3 : ∑ ω ∈ B, (P ω - Q ω) = ∑ ω ∈ B, P ω - ∑ ω ∈ B, Q ω := Finset.sum_sub_distrib _ _
  linarith

/-! ### Proposition 5.6(2): the sum of the rates is attained -/

section FailSum

/-- (helper) The mass of the cases at which a predicate holds. -/
def massOf {X : Type} [Fintype X] (P : X → ℝ) (s : X → Prop) [DecidablePred s] : ℝ :=
  ∑ x, if s x then P x else 0

/-- (helper) The induction behind `fail_sum_attained`: for the first `n` rates there are a finite law, failure sets of
those masses (and empty ones beyond `n`), and the union of the first `n` sets has mass `min 1 (Σ_{k<n} r k)`. -/
theorem fail_sum_attained_aux (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) :
    ∀ n : ℕ, ∃ (X : Type) (_ : Fintype X) (P : X → ℝ) (f : ℕ → X → Bool),
      (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ k < n, massOf P (fun x => f k x = true) = r k) ∧
      (∀ k, n ≤ k → ∀ x, f k x = false) ∧
      massOf P (fun x => ∃ k < n, f k x = true) = min 1 (∑ k ∈ Finset.range n, r k) := by
  intro n
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ _ => false, fun _ => zero_le_one, by simp, fun k hk => absurd hk
      (Nat.not_lt_zero k), fun _ _ _ => rfl, ?_⟩
    simp [massOf]
  | succ n ih =>
    obtain ⟨X, _, P, f, hP0, hP1, hmass, hzero, hcov⟩ := ih
    set C : X → Prop := fun x => ∃ k < n, f k x = true with hC
    set u := massOf P C with hu
    set S := ∑ k ∈ Finset.range n, r k with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => (hr k).1
    have hu1 : u ≤ 1 := by rw [hcov]; exact min_le_left _ _
    have hu0 : 0 ≤ u := by
      rw [hu, massOf]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hP0 x]
    have huS : u ≤ S := by rw [hcov]; exact min_le_right _ _
    have hrn0 := (hr n).1
    have hrn1 := (hr n).2
    -- the fractions put on the covered and uncovered cases
    obtain ⟨aC, aU, haC0, haC1, haU0, haU1, hmassn, hunion⟩ : ∃ aC aU : ℝ, 0 ≤ aC ∧ aC ≤ 1 ∧ 0 ≤ aU ∧ aU ≤ 1 ∧
        aC * u + aU * (1 - u) = r n ∧ u + aU * (1 - u) = min 1 (S + r n) := by
      by_cases hcase : u + r n ≤ 1
      · by_cases hu1' : u < 1
        · have hpos : 0 < 1 - u := by linarith
          have huS' : u = S := by
            rcases min_choice 1 S with h | h <;> rw [h] at hcov <;> linarith
          refine ⟨0, r n / (1 - u), le_rfl, zero_le_one, div_nonneg hrn0 hpos.le,
            (div_le_one hpos).2 (by linarith), ?_, ?_⟩
          · rw [div_mul_cancel₀ _ hpos.ne']
            ring
          · rw [div_mul_cancel₀ _ hpos.ne', ← huS', min_eq_right hcase]
        · have hu1e : u = 1 := le_antisymm hu1 (not_lt.1 hu1')
          have hr0 : r n = 0 := by linarith
          refine ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [hr0]; ring, ?_⟩
          rw [hr0, add_zero, hu1e, min_eq_left (by linarith)]
          ring
      · have hpos : 0 < u := by linarith
        refine ⟨(r n - (1 - u)) / u, 1, div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith),
          zero_le_one, le_rfl, ?_, ?_⟩
        · field_simp
          ring
        · rw [min_eq_left (by linarith)]
          ring
    -- the refined law on `X × Bool`
    let α : X → ℝ := fun x => if C x then aC else aU
    have hα0 : ∀ x, 0 ≤ α x := fun x => by simp only [α]; split_ifs <;> assumption
    have hα1 : ∀ x, α x ≤ 1 := fun x => by simp only [α]; split_ifs <;> assumption
    let P' : X × Bool → ℝ := fun xb => P xb.1 * (if xb.2 then α xb.1 else 1 - α xb.1)
    let f' : ℕ → X × Bool → Bool := fun k xb => if k = n then xb.2 else f k xb.1
    have hsplit : ∀ g : X × Bool → ℝ, ∑ xb, g xb = ∑ x, (g (x, true) + g (x, false)) := by
      intro g
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_bool]
    have hPα : ∑ x, P x * α x = aC * u + aU * (1 - u) := by
      have h1 : ∀ x, P x * α x = aU * P x + (aC - aU) * (if C x then P x else 0) := by
        intro x
        simp only [α]
        split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP1]
      have : ∑ x, (if C x then P x else 0) = u := rfl
      rw [this]
      ring
    refine ⟨X × Bool, inferInstance, P', f', ?_, ?_, ?_, ?_, ?_⟩
    · intro xb
      refine mul_nonneg (hP0 _) ?_
      split_ifs
      · exact hα0 _
      · linarith [hα1 xb.1]
    · rw [hsplit]
      simp only [P', if_true, Bool.false_eq_true, if_false]
      simp_rw [← mul_add, add_sub_cancel, mul_one]
      exact hP1
    · intro k hk
      unfold massOf
      rw [hsplit]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · have hne : k ≠ n := hk.ne
        simp only [f', P', hne, if_false, if_true, Bool.false_eq_true]
        rw [← hmass k hk]
        unfold massOf
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      · simp only [f', P', if_true, Bool.false_eq_true, if_false, add_zero]
        rw [hPα, hmassn]
    · intro k hk xb
      have hne : k ≠ n := by omega
      simp only [f', hne, if_false]
      exact hzero k (by omega) _
    · unfold massOf
      rw [hsplit, Finset.sum_range_succ, ← hunion]
      have hiff : ∀ x b, (∃ k < n + 1, f' k (x, b) = true) ↔ (C x ∨ b = true) := by
        intro x b
        constructor
        · rintro ⟨k, hk, hfk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · left
            refine ⟨k, hk, ?_⟩
            simpa [f', hk.ne] using hfk
          · right
            simpa [f'] using hfk
        · rintro (⟨k, hk, hfk⟩ | hb)
          · exact ⟨k, Nat.lt_succ_of_lt hk, by simpa [f', hk.ne] using hfk⟩
          · exact ⟨n, Nat.lt_succ_self n, by simpa [f'] using hb⟩
      rw [show u + aU * (1 - u) = ∑ x, ((if C x then P x else 0) + aU * (P x - (if C x then P x else 0))) from ?_]
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : C x
        · rw [if_pos ((hiff x true).2 (Or.inl h)), if_pos ((hiff x false).2 (Or.inl h)), if_pos h]
          simp only [P', α, Bool.false_eq_true]
          rw [if_pos trivial, if_neg not_false]
          ring
        · have hf : ¬ ∃ k < n + 1, f' k (x, false) = true := by
            intro h'
            rcases (hiff x false).1 h' with h'' | h''
            · exact h h''
            · exact absurd h'' (by decide)
          rw [if_pos ((hiff x true).2 (Or.inr rfl)), if_neg hf, if_neg h]
          simp only [P', α, if_neg h]
          rw [if_pos trivial]
          ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hP1]
        rfl

/-- **Proposition 5.6(2) is sharp for any rates.** For any `K ≥ 1` rates `r k ∈ [0, 1]` there are a finite set of
cases with a law `P`, failure sets `f k` with `Pr(f k) = r k`, and an assignment `π` that reads the case (`o(x) = x`)
whose chance of failure `F = Σ_x P x · [f (π x) x]` is exactly `min(1, Σ_k r k)`. -/
theorem fail_sum_attained (K : ℕ) (hK : 0 < K) (r : Fin K → ℝ) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) :
    ∃ (X : Type) (_ : Fintype X) (P : X → ℝ) (f : Fin K → X → Bool) (π : X → Fin K),
      (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ k, ∑ x, (if f k x = true then P x else 0) = r k) ∧
      ∑ x, (if f (π x) x = true then P x else 0) = min 1 (∑ k, r k) := by
  let r' : ℕ → ℝ := fun k => if h : k < K then r ⟨k, h⟩ else 0
  have hr' : ∀ k, 0 ≤ r' k ∧ r' k ≤ 1 := fun k => by
    simp only [r']
    split_ifs
    · exact hr _
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨X, _, P, f, hP0, hP1, hmass, -, hcov⟩ := fail_sum_attained_aux r' hr' K
  let g : Fin K → X → Bool := fun k x => f k.1 x
  let π : X → Fin K := fun x => if h : ∃ k : Fin K, g k x = true then h.choose else ⟨0, hK⟩
  have hπ : ∀ x, g (π x) x = true ↔ ∃ k : Fin K, g k x = true := by
    intro x
    constructor
    · intro h
      exact ⟨_, h⟩
    · intro h
      simp only [π, h, dif_pos]
      exact h.choose_spec
  have hsum : ∑ k ∈ Finset.range K, r' k = ∑ k, r k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [r', k.2]
  refine ⟨X, inferInstance, P, g, π, hP0, hP1, fun k => ?_, ?_⟩
  · have := hmass k.1 k.2
    simp only [r', k.2, dif_pos] at this
    exact this
  · rw [← hsum, ← hcov]
    unfold massOf
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (g (π x) x = true) ↔ ∃ k < K, f k x = true := by
      rw [hπ]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k.1, k.2, hk⟩
      · rintro ⟨k, hk, hfk⟩
        exact ⟨⟨k, hk⟩, hfk⟩
    by_cases h : ∃ k < K, f k x = true
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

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
  unfold unionControl
  have h1 := le_topSum m (fun p => ∑ l, E p l) A hA
  have h2 := le_topSum mL (fun l => ∑ p, E p l) Λ hΛ
  have h3 : ∑ l ∈ Λ, ∑ p ∈ Aᶜ, E p l ≤ ∑ l ∈ Λ, ∑ p, E p l :=
    Finset.sum_le_sum fun l _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ => hE p l
  simp only at h1 h2
  linarith

/-- **Section 6, and overstates at most twofold.** For nonnegative work and `m ≤ n`, `m_L ≤ n_L`, some `m` parties
and `m_L` lineages control at least the larger of `Top_m(E)` and `Top_{m_L}(E^L)`, so the union bound is at most twice
the work the adversary controls. -/
theorem union_term_le_two (E : ι → κ → ℝ) (hE : ∀ p l, 0 ≤ E p l) (m mL : ℕ) (hm : m ≤ Fintype.card ι)
    (hmL : mL ≤ Fintype.card κ) :
    ∃ A : Finset ι, ∃ Λ : Finset κ, A.card = m ∧ Λ.card = mL ∧
      max (topSum m (fun p => ∑ l, E p l)) (topSum mL (fun l => ∑ p, E p l)) ≤ unionControl E A Λ ∧
      topSum m (fun p => ∑ l, E p l) + topSum mL (fun l => ∑ p, E p l) ≤ 2 * unionControl E A Λ := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (fun p => ∑ l, E p l) hm
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_topSum_eq mL (fun l => ∑ p, E p l) hmL
  have hrow : topSum m (fun p => ∑ l, E p l) ≤ unionControl E A Λ := by
    unfold unionControl
    rw [← hAe]
    have : 0 ≤ ∑ l ∈ Λ, ∑ p ∈ Aᶜ, E p l :=
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun p _ => hE p l
    linarith
  have hcol : topSum mL (fun l => ∑ p, E p l) ≤ unionControl E A Λ := by
    unfold unionControl
    rw [← hΛe]
    have h1 : ∑ l ∈ Λ, ∑ p, E p l = ∑ p ∈ A, ∑ l ∈ Λ, E p l + ∑ l ∈ Λ, ∑ p ∈ Aᶜ, E p l := by
      rw [Finset.sum_comm (s := A)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact (Finset.sum_add_sum_compl A _).symm
    have h2 : ∑ p ∈ A, ∑ l ∈ Λ, E p l ≤ ∑ p ∈ A, ∑ l, E p l :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => hE p l
    linarith
  refine ⟨A, Λ, hA, hΛ, max_le hrow hcol, ?_⟩
  linarith

/-- **Section 6, the factor two is attained.** One party whose work, `1`, is all on one lineage: at `m = m_L = 1`
the union bound is `2` and the adversary controls `1`. -/
theorem union_term_two_attained :
    topSum 1 (fun p : Fin 1 => ∑ l : Fin 1, (fun _ _ => (1 : ℝ)) p l) +
        topSum 1 (fun l : Fin 1 => ∑ p : Fin 1, (fun _ _ => (1 : ℝ)) p l) = 2 ∧
      ∀ (A : Finset (Fin 1)) (Λ : Finset (Fin 1)), A.card = 1 → Λ.card = 1 →
        unionControl (fun _ _ => (1 : ℝ)) A Λ = 1 := by
  refine ⟨?_, fun A Λ hA hΛ => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [topSum_const 1 (1 : ℝ) (by simp)]
    norm_num
  · have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA)
    subst hAu
    simp [unionControl]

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro p; fin_cases p <;> norm_num [tiersEA, tiersEB, tiersEB2, tiersEC, tiersD])
    | norm_num [tiersEA, tiersEB, tiersEB2, tiersEC, tiersD, tiersU, tiersC, Fin.sum_univ_five]

/-- **Supplement S2, the floors.** Every party gets at least `min(D_p, F)`, and some party gets exactly `F` with
demand above it, so `F` is the allocation's floor: `0` for A, `φ = 4959/99575` for B, `ψ = 147233/1090000` for B2 and
`θ = 1000/4731` for C. -/
theorem tiers_breakpoints_floors :
    (∀ p, min (tiersD p) 0 ≤ tiersEA p) ∧ tiersEA 1 = 0 ∧ 0 < tiersD 1 ∧
      (∀ p, min (tiersD p) (4959 / 99575) ≤ tiersEB p) ∧ tiersEB 0 = 4959 / 99575 ∧ 4959 / 99575 < tiersD 0 ∧
      (∀ p, min (tiersD p) (147233 / 1090000) ≤ tiersEB2 p) ∧ tiersEB2 0 = 147233 / 1090000 ∧
        147233 / 1090000 < tiersD 0 ∧
      (∀ p, min (tiersD p) (1000 / 4731) ≤ tiersEC p) ∧ tiersEC 0 = 1000 / 4731 ∧ 1000 / 4731 < tiersD 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro p; fin_cases p <;> norm_num [tiersEA, tiersEB, tiersEB2, tiersEC, tiersD])
    | norm_num [tiersEA, tiersEB, tiersEB2, tiersEC, tiersD]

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
  intro SA SB SB2 SC JA JB JB2 JC
  have hSA : SA = 145258 / 63125 := by simp only [SA]; norm_num [tiersEA, Fin.sum_univ_five]
  have hSB : SB = 1141829 / 497875 := by simp only [SB]; norm_num [tiersEB, Fin.sum_univ_five]
  have hSB2 : SB2 = 449163 / 272500 := by simp only [SB2]; norm_num [tiersEB2, Fin.sum_univ_five]
  have hSC : SC = 5000 / 4731 := by simp only [SC]; norm_num [tiersEC, Fin.sum_univ_five]
  simp only [JA, JB, JB2, JC, tiersJ, hSA, hSB, hSB2, hSC]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩ <;>
    (intro w h0 h1; refine ⟨?_, ?_, ?_⟩ <;> linarith)

end SweepGates

section SweepLedger

open MeasureTheory Filter Topology

/-! ### Corollary 5.2, second form, for observations of any kind -/

/-- (helper) A harm by `T` either comes while the certificates have held up to its round or lies outside `G T`. -/
theorem joint_cover_subset {Ω : Type*} (S G : ℕ → Set Ω) (hG : Antitone G) (T : ℕ) :
    (⋃ t ∈ Finset.range T, S (t + 1)) ⊆ (G T)ᶜ ∪ ⋃ t ∈ Finset.range T, (S (t + 1) ∩ G t) := by
  intro ω hω
  simp only [Set.mem_iUnion, Finset.mem_range] at hω
  obtain ⟨t, ht, hS⟩ := hω
  by_cases hg : ω ∈ G t
  · exact Or.inr (Set.mem_biUnion (Finset.mem_range.2 ht) ⟨hS, hg⟩)
  · exact Or.inl fun hT => hg (hG ht.le hT)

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
  have hB : ∀ t < T, μ (S (t + 1) ∩ G t) ≤ ENNReal.ofReal (∫ ω, a t ω ∂μ) := by
    intro t ht
    have hm : MeasurableSet (S (t + 1) ∩ G t) := (hS _).inter (hGm t)
    have h1 : ∫ ω, (S (t + 1) ∩ G t).indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (S (t + 1) ∩ G t) :=
      integral_indicator_one hm
    have h2 : ∫ ω, (μ[(S (t + 1) ∩ G t).indicator (fun _ => (1 : ℝ)) | 𝓞 t]) ω ∂μ =
        ∫ ω, (S (t + 1) ∩ G t).indicator (fun _ => (1 : ℝ)) ω ∂μ := integral_condExp (h𝓞 t)
    have h3 : ∫ ω, (μ[(S (t + 1) ∩ G t).indicator (fun _ => (1 : ℝ)) | 𝓞 t]) ω ∂μ ≤ ∫ ω, a t ω ∂μ :=
      integral_mono_ae integrable_condExp (ha t) (hcov t ht)
    rw [← ofReal_measureReal (μ := μ) (s := S (t + 1) ∩ G t)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsum : ∑ t ∈ Finset.range T, ENNReal.ofReal (∫ ω, a t ω ∂μ) ≤ ENNReal.ofReal L₀ := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => integral_nonneg_of_ae (ha0 t)]
    apply ENNReal.ofReal_le_ofReal
    rw [← integral_finsetSum _ fun t _ => ha t]
    calc ∫ ω, ∑ t ∈ Finset.range T, a t ω ∂μ ≤ ∫ _ω, L₀ ∂μ :=
          integral_mono_ae (integrable_finsetSum _ fun t _ => ha t) (integrable_const L₀) hL
      _ = L₀ := by simp
  calc μ (⋃ t ∈ Finset.range T, S (t + 1))
      ≤ μ ((G T)ᶜ ∪ ⋃ t ∈ Finset.range T, (S (t + 1) ∩ G t)) := measure_mono (joint_cover_subset S G hG T)
    _ ≤ μ (G T)ᶜ + μ (⋃ t ∈ Finset.range T, (S (t + 1) ∩ G t)) := measure_union_le _ _
    _ ≤ μ (G T)ᶜ + ∑ t ∈ Finset.range T, μ (S (t + 1) ∩ G t) := by
          gcongr; exact measure_biUnion_finset_le _ _
    _ ≤ μ (G T)ᶜ + ∑ t ∈ Finset.range T, ENNReal.ofReal (∫ ω, a t ω ∂μ) := by
          gcongr with t ht; exact hB t (Finset.mem_range.1 ht)
    _ ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by gcongr

/-! ### Proposition 8.1(d): the bound `−ln(1 − ε)` is the least -/

/-- **Proposition 8.1(d), equal chances meet the survival exactly.** For `0 ≤ ε < 1` and `T ≥ 1`, `T` rounds that
each harm with chance `x = 1 − (1 − ε)^(1/T)` leave no harm with chance exactly `1 − ε`, and each `x` lies in
`[0, 1]`. -/
theorem equal_chances_meet (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (T : ℕ) (hT : 0 < T) :
    (0 ≤ 1 - (1 - ε) ^ ((T : ℝ)⁻¹) ∧ 1 - (1 - ε) ^ ((T : ℝ)⁻¹) ≤ 1) ∧
      ∏ _t ∈ Finset.range T, (1 - (1 - (1 - ε) ^ ((T : ℝ)⁻¹))) = 1 - ε := by
  have hc0 : 0 ≤ 1 - ε := by linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (1 - ε) ^ ((T : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one hc0 (by linarith) (by positivity)
    linarith
  · have : 0 ≤ (1 - ε) ^ ((T : ℝ)⁻¹) := Real.rpow_nonneg hc0 _
    linarith
  · simp only [sub_sub_cancel, Finset.prod_const, Finset.card_range]
    exact Real.rpow_inv_natCast_pow hc0 hT.ne'

/-- **Proposition 8.1(d), the sum of the equal chances rises to `−ln(1 − ε)`.** For `ε < 1`,
`T·(1 − (1 − ε)^(1/T)) → −ln(1 − ε)` as `T → ∞`. -/
theorem equal_chances_tendsto (ε : ℝ) (hε1 : ε < 1) :
    Tendsto (fun T : ℕ => (T : ℝ) * (1 - (1 - ε) ^ ((T : ℝ)⁻¹))) atTop (𝓝 (-Real.log (1 - ε))) := by
  have hc : 0 < 1 - ε := by linarith
  set L := Real.log (1 - ε) with hLdef
  have hrw : ∀ T : ℕ, 0 < T → (T : ℝ) * (1 - (1 - ε) ^ ((T : ℝ)⁻¹)) =
      -L * ((L / T)⁻¹ * (Real.exp (0 + L / T) - Real.exp 0)) ∨ L = 0 := by
    intro T hT
    by_cases hL : L = 0
    · exact Or.inr hL
    left
    rw [Real.rpow_def_of_pos hc, ← hLdef, zero_add, Real.exp_zero]
    have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
    ring
  by_cases hL : L = 0
  · have h1 : 1 - ε = 1 := by
      have := Real.eq_one_of_pos_of_log_eq_zero hc hL
      exact this
    have : ∀ T : ℕ, (T : ℝ) * (1 - (1 - ε) ^ ((T : ℝ)⁻¹)) = 0 := by
      intro T; rw [h1, Real.one_rpow]; ring
    simp only [this]
    rw [hL, neg_zero]
    exact tendsto_const_nhds
  · have hslope := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    rw [Real.exp_zero] at hslope
    have hto : Tendsto (fun T : ℕ => L / (T : ℝ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
        simpa [div_eq_mul_inv] using this.const_mul L
      · filter_upwards [eventually_gt_atTop 0] with T hT
        have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
        exact div_ne_zero hL hT'
    have hcomp := (hslope.comp hto).const_mul (-L)
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rcases hrw T hT with h | h
    · rw [h]; simp [smul_eq_mul]
    · exact absurd h hL

/-- **Proposition 8.1(d), the least bound for every `T`.** For `0 ≤ ε < 1`, `−ln(1 − ε)` is the least upper bound of
`Σ_{t<T} x_t` over every horizon `T` and every sequence of chances `x_t ∈ [0, 1]` that leaves no harm with chance at
least `1 − ε`. -/
theorem equal_chances_isLUB (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsLUB {y : ℝ | ∃ (T : ℕ) (x : ℕ → ℝ), (∀ t, 0 ≤ x t) ∧ (∀ t, x t ≤ 1) ∧
        1 - ε ≤ ∏ t ∈ Finset.range T, (1 - x t) ∧ y = ∑ t ∈ Finset.range T, x t} (-Real.log (1 - ε)) := by
  refine ⟨?_, ?_⟩
  · rintro y ⟨T, x, hx0, hx1, hs, rfl⟩
    exact Veil.sum_le_neg_log T x ε hx0 hx1 hε1 hs
  · intro b hb
    by_contra hlt
    push Not at hlt
    have hev := (equal_chances_tendsto ε hε1).eventually (lt_mem_nhds hlt)
    obtain ⟨T, hT⟩ := (hev.and (eventually_gt_atTop 0)).exists
    have hmeet := equal_chances_meet ε hε0 hε1 T hT.2
    have hmem : (T : ℝ) * (1 - (1 - ε) ^ ((T : ℝ)⁻¹)) ∈ {y : ℝ | ∃ (T : ℕ) (x : ℕ → ℝ), (∀ t, 0 ≤ x t) ∧
        (∀ t, x t ≤ 1) ∧ 1 - ε ≤ ∏ t ∈ Finset.range T, (1 - x t) ∧ y = ∑ t ∈ Finset.range T, x t} :=
      ⟨T, fun _ => 1 - (1 - ε) ^ ((T : ℝ)⁻¹), fun _ => hmeet.1.1, fun _ => hmeet.1.2, hmeet.2.ge,
        by simp [Finset.sum_const, Finset.card_range]; ring⟩
    exact absurd (hb hmem) (not_le.2 hT.1)

/-! ### The requalification charge (Section 12) -/

/-- (helper) The rounds of `J` whole periods of `Tq` rounds, summed by period. -/
theorem calendar_charge_periods (f : ℕ → ℝ) (Tq J : ℕ) (hTq : 0 < Tq) :
    ∑ t ∈ Finset.range (Tq * J), f (t / Tq) = Tq * ∑ j ∈ Finset.range J, f j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have : ∀ i ∈ Finset.range Tq, f ((Tq * J + i) / Tq) = f J := by
      intro i hi
      rw [Nat.mul_add_div hTq, Nat.div_eq_of_lt (Finset.mem_range.1 hi), add_zero]
    rw [Finset.sum_congr rfl this]
    simp

/-- **The requalification charge (Section 12).** A rise starts unseen (`unseen 0 ≤ 1`), stays unseen with a chance
`unseen t` that never rises, and each qualification, held every `Tq ≥ 1` rounds, finds it with chance at least
`dq ∈ (0, 1]` given the past: `unseen ((j+1)·Tq) ≤ (1 − dq)·unseen (j·Tq)`. If the configuration harms in round `t`
while the rise is unseen with chance at most `η·unseen t` (at most `η` given the past, `η ≥ 0`), then the chance of a
harm before the rise is found, within any horizon `T`, is at most `η·Tq/dq`. -/
theorem calendar_charge (η dq : ℝ) (Tq : ℕ) (unseen harm : ℕ → ℝ) (hη : 0 ≤ η) (hdq : 0 < dq) (hdq1 : dq ≤ 1)
    (hTq : 0 < Tq) (h0 : unseen 0 ≤ 1) (hmono : Antitone unseen)
    (hq : ∀ j, unseen ((j + 1) * Tq) ≤ (1 - dq) * unseen (j * Tq)) (hharm : ∀ t, harm t ≤ η * unseen t)
    (T : ℕ) : ∑ t ∈ Finset.range T, harm t ≤ η * Tq / dq := by
  have hgeo : ∀ j, unseen (j * Tq) ≤ (1 - dq) ^ j := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      calc unseen ((j + 1) * Tq) ≤ (1 - dq) * unseen (j * Tq) := hq j
        _ ≤ (1 - dq) * (1 - dq) ^ j := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - dq) ^ (j + 1) := by ring
  have hpt : ∀ t, unseen t ≤ (1 - dq) ^ (t / Tq) := fun t =>
    (hmono (Nat.div_mul_le_self t Tq)).trans (hgeo _)
  have hle : T ≤ Tq * T := Nat.le_mul_of_pos_left T hTq
  have hgsum : ∑ j ∈ Finset.range T, (1 - dq) ^ j ≤ 1 / dq := by
    have h1 : 0 ≤ 1 - dq := by linarith
    have h2 : 1 - dq < 1 := by linarith
    rw [geom_sum_eq (by linarith : 1 - dq ≠ 1), show (1 - dq) - 1 = -dq by ring, div_neg, ← neg_div]
    have : 0 ≤ (1 - dq) ^ T := pow_nonneg h1 T
    exact div_le_div_of_nonneg_right (by linarith) hdq.le
  calc ∑ t ∈ Finset.range T, harm t ≤ ∑ t ∈ Finset.range T, η * unseen t :=
        Finset.sum_le_sum fun t _ => hharm t
    _ ≤ ∑ t ∈ Finset.range T, η * (1 - dq) ^ (t / Tq) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpt t) hη
    _ ≤ ∑ t ∈ Finset.range (Tq * T), η * (1 - dq) ^ (t / Tq) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun t _ _ =>
          mul_nonneg hη (pow_nonneg (by linarith) _)
    _ = η * (Tq * ∑ j ∈ Finset.range T, (1 - dq) ^ j) := by
        rw [← Finset.mul_sum, calendar_charge_periods (fun j => (1 - dq) ^ j) Tq T hTq]
    _ ≤ η * (Tq * (1 / dq)) := by gcongr
    _ = η * Tq / dq := by ring

/-- **The requalification charge, the exact chance at a constant rate (Section 12).** A configuration that harms with
chance exactly `η` in each unseen round, from the start of a period (the worst start), with each qualification
missing with chance `1 − dq`, harms before the rise is found with chance `(1 − a)/(1 − a(1 − dq))`, `a = (1 − η)^Tq`;
this is at most `η·Tq/dq` for `0 ≤ η ≤ 1`, `0 < dq ≤ 1`. -/
theorem calendar_charge_exact_le (η dq : ℝ) (Tq : ℕ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hdq : 0 < dq)
    (hdq1 : dq ≤ 1) :
    (1 - (1 - η) ^ Tq) / (1 - (1 - η) ^ Tq * (1 - dq)) ≤ η * Tq / dq := by
  have ha0 : 0 ≤ (1 - η) ^ Tq := pow_nonneg (by linarith) _
  have ha1 : (1 - η) ^ Tq ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hbern : 1 - η * Tq ≤ (1 - η) ^ Tq := by
    have h := one_add_mul_le_pow (a := -η) (by linarith) Tq
    simp only [← sub_eq_add_neg, mul_neg] at h
    linarith
  have hden : dq ≤ 1 - (1 - η) ^ Tq * (1 - dq) := by nlinarith
  have hden0 : 0 < 1 - (1 - η) ^ Tq * (1 - dq) := by linarith
  rw [div_le_div_iff₀ hden0 hdq]
  nlinarith [mul_le_mul_of_nonneg_left hden (by linarith : (0 : ℝ) ≤ 1 - (1 - η) ^ Tq)]

/-- **The requalification charge, the worked figure (Section 12).** At `η = 10⁻⁵`, `Tq = 50`, `dq = 1/2` the exact
chance `(1 − a)/(1 − a/2)`, `a = (1 − η)^50`, lies in `[0.0009985, 0.0009995)`, printed `0.000999`, against the bound
`η·Tq/dq = 0.001`. -/
theorem calendar_charge_worked :
    (0.0009985 : ℝ) ≤ (1 - (1 - 1 / 10 ^ 5) ^ 50) / (1 - (1 - 1 / 10 ^ 5) ^ 50 * (1 - 1 / 2)) ∧
      (1 - (1 - 1 / 10 ^ 5 : ℝ) ^ 50) / (1 - (1 - 1 / 10 ^ 5) ^ 50 * (1 - 1 / 2)) < 0.0009995 ∧
      (1 / 10 ^ 5 : ℝ) * 50 / (1 / 2) = 0.001 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [le_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- **The requalification charge is sharp as `η → 0` (Section 12).** For `Tq ≥ 1` and `0 < dq ≤ 1`, the exact chance
at a constant rate `η` over the bound `η·Tq/dq` tends to `1` as `η → 0` from above. -/
theorem calendar_charge_sharp (dq : ℝ) (Tq : ℕ) (hdq : 0 < dq) (hdq1 : dq ≤ 1) (hTq : 0 < Tq) :
    Tendsto (fun η : ℝ => (1 - (1 - η) ^ Tq) / (1 - (1 - η) ^ Tq * (1 - dq)) / (η * Tq / dq))
      (𝓝[>] 0) (𝓝 1) := by
  -- slope of `η ↦ -(1 - η)^Tq` at `0` is `Tq`
  have hd : HasDerivAt (fun η : ℝ => -(1 - η) ^ Tq) (Tq : ℝ) 0 := by
    have h1 : HasDerivAt (fun η : ℝ => 1 - η) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h2 := (h1.pow Tq).neg
    convert h2 using 1
    simp
  have hslope := hd.tendsto_slope_zero_right
  have hden : Tendsto (fun η : ℝ => 1 - (1 - η) ^ Tq * (1 - dq)) (𝓝[>] 0) (𝓝 dq) := by
    have hc : Continuous (fun η : ℝ => 1 - (1 - η) ^ Tq * (1 - dq)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have hTq' : (Tq : ℝ) ≠ 0 := by exact_mod_cast hTq.ne'
  have hlim := (hslope.div hden hdq.ne').div_const ((Tq : ℝ) / dq)
  have hval : (Tq : ℝ) / dq / (Tq / dq) = 1 := div_self (div_ne_zero hTq' hdq.ne')
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
  have hη0 : (η : ℝ) ≠ 0 := ne_of_gt hη.1
  have ha0 : 0 ≤ (1 - η) ^ Tq := pow_nonneg (by linarith [hη.2]) _
  have ha1 : (1 - η) ^ Tq ≤ 1 := pow_le_one₀ (by linarith [hη.2]) (by linarith [hη.1])
  have hD : 1 - (1 - η) ^ Tq * (1 - dq) ≠ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right ha1 (by linarith : (0 : ℝ) ≤ 1 - dq)]
  simp only [Pi.div_apply, smul_eq_mul, zero_add, sub_zero, one_pow]
  field_simp
  ring

/-! ### Scores leak answers (Section 9.3) -/

/-- The score of a submission `q` against the answers `x`: the number of items on which they agree. -/
def itemScore {n : ℕ} (x q : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => q i = x i).card

/-- (helper) The score as a sum of indicators. -/
theorem scores_eq_sum {n : ℕ} (x q : Fin n → Bool) :
    itemScore x q = ∑ i, if q i = x i then 1 else 0 := by
  rw [itemScore, Finset.card_filter]

/-- (helper) Flipping item `i` of a submission changes its score by exactly one, up or down by whether item `i`
then agrees. -/
theorem scores_flip {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    itemScore x (Function.update y i (!y i)) + (if y i = x i then 1 else 0) =
      itemScore x y + (if (!y i) = x i then 1 else 0) := by
  rw [scores_eq_sum, scores_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if Function.update y i (!y i) j = x j then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, (if y j = x j then 1 else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  ring

/-- **Section 9.3, `n + 1` scores reveal every answer.** A baseline submission `y` and, for each item `i`, `y` with
item `i` changed: if two answer keys `x`, `x'` give the same score on all `n + 1`, they are equal. -/
theorem scores_reveal {n : ℕ} (y x x' : Fin n → Bool) (h0 : itemScore x y = itemScore x' y)
    (h : ∀ i, itemScore x (Function.update y i (!y i)) = itemScore x' (Function.update y i (!y i))) : x = x' := by
  funext i
  have e1 := scores_flip x y i
  have e2 := scores_flip x' y i
  rw [h i, h0] at e1
  cases hy : y i <;> cases hx : x i <;> cases hx' : x' i <;> simp_all <;> omega

/-- The transcript of an adaptive strategy: `next` chooses each submission from the scores seen so far (scores lie in
`Fin (n + 1)`); after `k` submissions the transcript is the list of their scores. -/
def scoreTranscript {n : ℕ} (next : List (Fin (n + 1)) → Fin n → Bool) (x : Fin n → Bool) :
    ℕ → List (Fin (n + 1))
  | 0 => []
  | k + 1 => scoreTranscript next x k ++
      [⟨itemScore x (next (scoreTranscript next x k)), Nat.lt_succ_of_le
        ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)⟩]

/-- (helper) A transcript after `k` submissions has length `k`. -/
theorem scores_transcript_length {n : ℕ} (next : List (Fin (n + 1)) → Fin n → Bool) (x : Fin n → Bool) (k : ℕ) :
    (scoreTranscript next x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scoreTranscript, ih]

/-- **Section 9.3, fewer than `n/log₂(n + 1)` scores cannot reveal the answers, even chosen adaptively.** If, under
some adaptive strategy, the scores of `q` submissions determine every answer key on `n` items that pass or fail
(the transcript is one-to-one in the key), then `2^n ≤ (n + 1)^q`, so `q ≥ n / log₂(n + 1)` for `n ≥ 1`. -/
theorem scores_lower {n : ℕ} (q : ℕ) (next : List (Fin (n + 1)) → Fin n → Bool)
    (hdet : Function.Injective fun x => scoreTranscript next x q) :
    2 ^ n ≤ (n + 1) ^ q ∧ (0 < n → (n : ℝ) / Real.logb 2 (n + 1) ≤ q) := by
  have hcard : 2 ^ n ≤ (n + 1) ^ q := by
    let f : (Fin n → Bool) → List.Vector (Fin (n + 1)) q := fun x =>
      ⟨scoreTranscript next x q, scores_transcript_length next x q⟩
    have hf : Function.Injective f := by
      intro x x' hxx
      apply hdet
      have := congrArg Subtype.val hxx
      exact this
    have := Fintype.card_le_of_injective f hf
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, card_vector] using this
  refine ⟨hcard, fun hn => ?_⟩
  have hlog : 0 < Real.logb 2 ((n : ℝ) + 1) :=
    Real.logb_pos (by norm_num) (by norm_cast; omega)
  rw [div_le_iff₀ hlog]
  have hr : ((2 : ℝ) ^ n) ≤ ((n : ℝ) + 1) ^ q := by exact_mod_cast hcard
  have h1 : Real.logb 2 ((2 : ℝ) ^ n) ≤ Real.logb 2 (((n : ℝ) + 1) ^ q) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hr
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
  linarith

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
  have hT : 0 < N - removed := by linarith
  refine le_min ((div_le_one hT).2 hadvT) ?_
  exact div_le_div₀ (hadv0.trans hadvA) hadvA hpos (by linarith)

/-- **Proposition 7.6(b), one member (Section 7).** A member that is the adversary's with chance `a ≤ q` and, if
honest, passes with chance at most `t ≤ 1` passes with chance at most `a + (1 − a)·t ≤ q + (1 − q)·t`: the bound rises
with the adversary's chance. -/
theorem weighted_unit_step_le (a q t : ℝ) (haq : a ≤ q) (ht1 : t ≤ 1) :
    a + (1 - a) * t ≤ q + (1 - q) * t := by
  nlinarith [mul_le_mul_of_nonneg_right haq (sub_nonneg.2 ht1)]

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
  refine hesc.trans ?_
  have hprod : ∏ i ∈ Finset.range k, f i ≤ ∏ i ∈ Finset.range k, (qW N A c i + (1 - qW N A c i) * t) := by
    refine Finset.prod_le_prod₀ (fun i hi => hf0 i (Finset.mem_range.1 hi)) ?_
    · intro i hi
      have hik := Finset.mem_range.1 hi
      have hpi : 0 < N - i * c := by
        have : (i : ℝ) ≤ (k : ℝ) - 1 := by
          have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
          linarith
        nlinarith
      exact (hf i hik).trans (weighted_unit_step_le _ _ t
        (weighted_unit_adv_le N A c (removed i) (adv i) i (hrem i hik) hpi (hadv0 i hik) (hadvA i hik)
          (hadvT i hik)) ht1)
  nlinarith [mul_le_mul_of_nonneg_left hprod (sub_nonneg.2 hs1)]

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
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, qW]
  norm_num [min_def]

/-! ## Proposition 7.4: plants passed on command (the parts free of probability) -/

/-- (definition) `V_j(x) = Σ_{i ≤ j} C(j, i)·q^(j − i)·x_i`, the envelope of Proposition 7.4 at the share `q`. -/
noncomputable def envelope (j : ℕ) (q : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * q ^ (j - i) * x i

/-- **Proposition 7.4(d), the identity (Section 7).** For every `a` and `x`,
`Σ_{j ≤ k} C(k, j)·a^(k − j)·V_j(x) = Σ_{i ≤ k} C(k, i)·(2a)^(k − i)·x_i` when every `V_j` is taken at the share `a`. -/
theorem envelope_sum (k : ℕ) (a : ℝ) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a ^ (k - j) * envelope j a x =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * a) ^ (k - i) * x i := by
  unfold envelope
  simp_rw [Finset.mul_sum]
  rw [Finset.range_eq_Ico]
  have hswap := Finset.sum_Ico_Ico_comm 0 (k + 1)
    (fun i j => (k.choose j : ℝ) * a ^ (k - j) * ((j.choose i : ℝ) * a ^ (j - i) * x i))
  have hin : ∀ j, Finset.range (j + 1) = Finset.Ico 0 (j + 1) := fun j => Finset.range_eq_Ico (j + 1)
  simp_rw [hin]
  rw [← hswap]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := by have := (Finset.mem_Ico.1 hi).2; omega
  have hterm : ∀ j ∈ Finset.Ico i (k + 1), (k.choose j : ℝ) * a ^ (k - j) * ((j.choose i : ℝ) * a ^ (j - i) * x i) =
      (k.choose i : ℝ) * a ^ (k - i) * x i * ((k - i).choose (j - i) : ℝ) := by
    intro j hj
    have hij : i ≤ j := (Finset.mem_Ico.1 hj).1
    have hjk : j ≤ k := by have := (Finset.mem_Ico.1 hj).2; omega
    have hc : (k.choose j : ℝ) * (j.choose i : ℝ) = (k.choose i : ℝ) * ((k - i).choose (j - i) : ℝ) := by
      exact_mod_cast Nat.choose_mul hij
    have hp : a ^ (k - j) * a ^ (j - i) = a ^ (k - i) := by
      rw [← pow_add]; congr 1; omega
    calc (k.choose j : ℝ) * a ^ (k - j) * ((j.choose i : ℝ) * a ^ (j - i) * x i)
        = ((k.choose j : ℝ) * (j.choose i : ℝ)) * (a ^ (k - j) * a ^ (j - i)) * x i := by ring
      _ = _ := by rw [hc, hp]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
  have h2 : ∑ l ∈ Finset.range (k + 1 - i), ((k - i).choose (i + l - i) : ℝ) = 2 ^ (k - i) := by
    have : k + 1 - i = (k - i) + 1 := by omega
    rw [this]
    have hs := Nat.sum_range_choose (k - i)
    have hs' : ∑ l ∈ Finset.range (k - i + 1), ((k - i).choose (i + l - i) : ℝ) =
        ((∑ m ∈ Finset.range (k - i + 1), (k - i).choose m : ℕ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro l _
      congr 2
      omega
    rw [hs', hs]
    push_cast
    ring
  rw [h2, mul_pow]
  ring

/-- (helper) `V_j` is monotone in the share for `x ≥ 0` and `0 ≤ q ≤ q'`. -/
theorem envelope_mono_share (j : ℕ) (q q' : ℝ) (x : ℕ → ℝ) (hq0 : 0 ≤ q) (hqq : q ≤ q') (hx : ∀ i, 0 ≤ x i) :
    envelope j q x ≤ envelope j q' x := by
  unfold envelope
  apply Finset.sum_le_sum
  intro i _
  have := pow_le_pow_left₀ hq0 hqq (j - i)
  have hc : (0 : ℝ) ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc) (hx i)

/-- **Proposition 7.4(c), the step "V_j has nonnegative coefficients" (Section 7).** For `q ≥ 0` and `0 ≤ x ≤ y`
coordinatewise, `V_j(x) ≤ V_j(y)`: a bound `U` on the moments `π⁰` gives `V_j(π⁰) ≤ V_j(U)`. -/
theorem envelope_mono (j : ℕ) (q : ℝ) (x y : ℕ → ℝ) (hq : 0 ≤ q) (hxy : ∀ i, x i ≤ y i) :
    envelope j q x ≤ envelope j q y := by
  unfold envelope
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hxy i) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))

/-- **Proposition 7.4(d) (Section 7).** Let the shares `q j ≥ 0` satisfy `q j ≤ q k` for `j ≤ k` (as
`q̄_j = A/(N' − j + 1)` does, `envelope_share_mono`), and `x ≥ 0`. Then
`Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·V_j(x) ≤ Σ_{i ≤ k} C(k, i)·(2q̄_k)^(k − i)·x_i`, each `V_j` taken at `q̄_j`. -/
theorem envelope_sum_le (k : ℕ) (q : ℕ → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hmono : ∀ j ≤ k, q j ≤ q k) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * q k ^ (k - j) * envelope j (q j) x ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * q k) ^ (k - i) * x i := by
  rw [← envelope_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact mul_le_mul_of_nonneg_left (envelope_mono_share j _ _ x (hq0 j) (hmono j hjk) hx)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hq0 k) _))

/-- **The shares of Proposition 7.3 rise with the panel (Section 7).** `q̄_j = A/(N' − j + 1) ≤ q̄_k` for `j ≤ k ≤ N'`. -/
theorem envelope_share_mono (N A j k : ℕ) (hjk : j ≤ k) (hk : k ≤ N) :
    (A : ℝ) / ((N : ℝ) - j + 1) ≤ (A : ℝ) / ((N : ℝ) - k + 1) := by
  have h1 : (k : ℝ) ≤ N := by exact_mod_cast hk
  have h2 : (j : ℝ) ≤ k := by exact_mod_cast hjk
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)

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
  constructor <;> nlinarith

/-- **Proposition 7.4(b), the process rises with `x` (Section 7).** With `λ_i ∈ [0, 1]`, `Y_i ∈ [0, 1]` and
`0 ≤ x ≤ x'`: `0 ≤ M_n(x) ≤ M_n(x')`. -/
theorem bet_mono (lam Y : ℕ → ℝ) (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) (hY1 : ∀ i, Y i ≤ 1) (n : ℕ)
    {x x' : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x') :
    0 ≤ betProc lam Y n x ∧ betProc lam Y n x ≤ betProc lam Y n x' := by
  unfold betProc
  have h0 : ∀ i, 0 ≤ 1 + lam i * (x - Y i) := fun i => (bet_factor _ _ x x (hl0 i) (hl1 i) (hY1 i) hx le_rfl).1
  refine ⟨Finset.prod_nonneg fun i _ => h0 i, Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hxx (hl0 i)]

/-- **Proposition 7.4(b), the bound never rises (Section 7).** `U_{n+1} ≤ U_n`: the values rejected only
accumulate. -/
theorem betBound_antitone (lam Y : ℕ → ℝ) (δ : ℝ) (n : ℕ) :
    betBound lam Y δ (n + 1) ≤ betBound lam Y δ n := by
  unfold betBound
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro z (rfl | ⟨hz, -⟩)
    · norm_num
    · exact hz
  · exact ⟨1, Set.mem_insert _ _⟩
  · apply Set.insert_subset_insert
    rintro z ⟨hz, i, hi, h⟩
    exact ⟨hz, i, by omega, h⟩

/-- **Proposition 7.4(b), the bound holds off the event (Section 7).** With `λ_i ∈ [0, 1]`, `Y_i ∈ [0, 1]` and
`π ∈ [0, 1]`: if `M_i(π) < 1/δ` for every `i ≤ n` (the event of Ville's inequality fails), then `U_n ≥ π`. -/
theorem betBound_ge (lam Y : ℕ → ℝ) (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) (hY1 : ∀ i, Y i ≤ 1)
    (δ π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (n : ℕ) (hlow : ∀ i ≤ n, betProc lam Y i π < 1 / δ) :
    π ≤ betBound lam Y δ n := by
  unfold betBound
  apply le_csInf ⟨1, Set.mem_insert _ _⟩
  rintro z (rfl | ⟨hz, i, hi, h⟩)
  · exact hπ1
  · by_contra hlt
    push Not at hlt
    have := (bet_mono lam Y hl0 hl1 hY1 i hz hlt.le).2
    linarith [hlow i hi]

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
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_min ?_ ?_
  · rw [← hP1]
    exact Finset.sum_le_sum fun X _ => by split_ifs <;> linarith [hP0 X]
  · rw [le_div_iff₀ hmR]
    have hcount : ∑ X, P X * (X.card : ℝ) = ∑ i : Fin h, ∑ X, (if i ∈ X then P X else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    have h1 : (∑ X, (if m ≤ X.card then P X else 0)) * m ≤ ∑ X, P X * (X.card : ℝ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro X _
      split_ifs with hX
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hX) (hP0 X)
      · simp [mul_nonneg (hP0 X) (Nat.cast_nonneg X.card)]
    have h2 : ∑ i : Fin h, ∑ X, (if i ∈ X then P X else 0) ≤ ∑ _i : Fin h, f :=
      Finset.sum_le_sum fun i _ => hmarg i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith

/-- **Proposition 7.7(b), given the panel (Section 7).** A panel with `a ≤ r` adversarial seats and `k − a` honest
ones, `r < k`, is refused only if at least `r + 1 − a` honest seats refuse; whatever the dependence among the honest
refusals, each at most `f`, that has chance at most `g(a)`. -/
theorem refusal_given_panel_le (k r a : ℕ) (hr : r < k) (har : a ≤ r) (P : Finset (Fin (k - a)) → ℝ)
    (hP0 : ∀ X, 0 ≤ P X) (hP1 : ∑ X, P X = 1) (f : ℝ) (hmarg : ∀ i, ∑ X, (if i ∈ X then P X else 0) ≤ f) :
    ∑ X, (if r + 1 - a ≤ X.card then P X else 0) ≤ refusalG k r a f := by
  have h := honest_markov_refusal (k - a) (r + 1 - a) (by omega) P hP0 hP1 f hmarg
  unfold refusalG
  rw [if_pos har]
  have e1 : ((k - a : ℕ) : ℝ) = (k : ℝ) - a := by rw [Nat.cast_sub (by omega)]
  have e2 : ((r + 1 - a : ℕ) : ℝ) = (r : ℝ) + 1 - a := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rwa [e1, e2] at h

/-- **Proposition 7.7(b), `g` rises with `a` (Section 7).** For `r < k`, `0 ≤ f` and `a ≤ b ≤ k`: `g(a) ≤ g(b)`. -/
theorem refusalG_mono (k r : ℕ) (f : ℝ) (hr : r < k) (hf : 0 ≤ f) :
    ∀ a b, a ≤ b → b ≤ k → refusalG k r a f ≤ refusalG k r b f := by
  have step : ∀ a, a + 1 ≤ k → refusalG k r a f ≤ refusalG k r (a + 1) f := by
    intro a ha
    unfold refusalG
    by_cases h1 : a + 1 ≤ r
    · rw [if_pos (by omega), if_pos h1]
      apply min_le_min le_rfl
      have hkr : (r : ℝ) + 1 ≤ k := by exact_mod_cast hr
      have hra : (a : ℝ) + 1 ≤ r := by exact_mod_cast h1
      push_cast
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [if_neg h1]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (step n hb)

/-- **Proposition 7.7(b), against Markov on the whole panel (Section 7).** For `r < k`, `0 ≤ f ≤ 1` and `a ≤ k`:
`g(a) ≤ (a + (k − a)f)/(r + 1)`. -/
theorem refusalG_le_markov (k r a : ℕ) (f : ℝ) (hr : r < k) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hak : a ≤ k) :
    refusalG k r a f ≤ ((a : ℝ) + ((k : ℝ) - a) * f) / ((r : ℝ) + 1) := by
  have hkR : (a : ℝ) ≤ k := by exact_mod_cast hak
  have hx0 : 0 ≤ ((k : ℝ) - a) * f := mul_nonneg (by linarith) hf0
  unfold refusalG
  split_ifs with har
  · have harR : (a : ℝ) ≤ r := by exact_mod_cast har
    have hm : (0 : ℝ) < (r : ℝ) + 1 - a := by linarith
    by_cases hxm : ((k : ℝ) - a) * f ≤ (r : ℝ) + 1 - a
    · refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ hm (by linarith)]
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      nlinarith [mul_nonneg ha0 (sub_nonneg.2 hxm)]
    · push Not at hxm
      refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ (by linarith)]
      linarith
  · push Not at har
    have harR : (r : ℝ) + 1 ≤ a := by exact_mod_cast har
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- **Proposition 7.7(b), the average (Section 7).** Let `w a ≥ 0` be the law of the number `a ≤ k` of adversarial
seats on the panel, with mean at most `k·A/N'` (the hypergeometric law's with `A' ≤ A` adversarial seats in the pool,
`hyp_mean`), `r < k`, `0 ≤ f ≤ 1`. Then `Σ_a w(a)·g(a) ≤ k·f_A/(r + 1)`, `f_A = A/N' + (1 − A/N')f`. -/
theorem refusal_avg_le (k r : ℕ) (N A f : ℝ) (hN : 0 < N) (hr : r < k) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (w : ℕ → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a ∈ Finset.range (k + 1), w a = 1)
    (hmean : ∑ a ∈ Finset.range (k + 1), (a : ℝ) * w a ≤ k * A / N) :
    ∑ a ∈ Finset.range (k + 1), w a * refusalG k r a f ≤ k * (A / N + (1 - A / N) * f) / ((r : ℝ) + 1) := by
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  calc ∑ a ∈ Finset.range (k + 1), w a * refusalG k r a f
      ≤ ∑ a ∈ Finset.range (k + 1), w a * (((a : ℝ) + ((k : ℝ) - a) * f) / ((r : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_left
          (refusalG_le_markov k r a f hr hf0 hf1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))) (hw0 a)
    _ = ((∑ a ∈ Finset.range (k + 1), (a : ℝ) * w a) * (1 - f) + k * f * ∑ a ∈ Finset.range (k + 1), w a) /
          ((r : ℝ) + 1) := by
        have e : ∀ a : ℕ, w a * (((a : ℝ) + ((k : ℝ) - a) * f) / ((r : ℝ) + 1)) =
            (((a : ℝ) * w a) * (1 - f) + k * f * w a) / ((r : ℝ) + 1) := fun a => by ring
        simp_rw [e]
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ k * (A / N + (1 - A / N) * f) / ((r : ℝ) + 1) := by
        rw [hw1]
        apply div_le_div_of_nonneg_right _ hr1.le
        have h := mul_le_mul_of_nonneg_right hmean (sub_nonneg.2 hf1)
        have e : (k : ℝ) * (A / N + (1 - A / N) * f) = k * A / N * (1 - f) + k * f * 1 := by ring
        rw [e]
        linarith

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
  intro g P
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hhR : (0 : ℝ) < h := by exact_mod_cast (lt_of_lt_of_le hm hmh)
  have hg0 : 0 ≤ g := le_min zero_le_one (by positivity)
  have hg1 : g ≤ 1 := min_le_left _ _
  have hC : (0 : ℝ) < (h.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmh
  -- the sum of the second part over the sets of size `m`
  have hsecond : ∀ (S : Finset (Finset (Fin h))),
      ∑ X ∈ S, (if X.card = m then g / (h.choose m : ℝ) else 0) =
        ((S.filter fun X => X.card = m).card : ℝ) * (g / (h.choose m : ℝ)) := by
    intro S
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hne : ∀ X : Finset (Fin h), X.card = m → X ≠ ∅ := by
    intro X hX hX0
    rw [hX0, Finset.card_empty] at hX
    omega
  refine ⟨fun X => ?_, ?_, fun i => ?_, ?_⟩
  · have : 0 ≤ g / (h.choose m : ℝ) := div_nonneg hg0 hC.le
    unfold P
    split_ifs <;> linarith
  · unfold P
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin h)) (fun _ => 1 - g), if_pos
      (Finset.mem_univ _), hsecond]
    rw [show ((Finset.univ : Finset (Finset (Fin h))).filter fun X => X.card = m) =
        (Finset.univ : Finset (Fin h)).powersetCard m by
      ext X; simp [Finset.mem_powersetCard]]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    field_simp
    ring
  · -- seat `i` refuses only in the second part, on the `C(h − 1, m − 1)` sets of size `m` that contain it
    have hcount : ((Finset.univ : Finset (Finset (Fin h))).filter (fun X => i ∈ X ∧ X.card = m)).card =
        (h - 1).choose (m - 1) := by
      have := Finset.card_filter_powersetCard_subset {i} (Finset.univ : Finset (Fin h)) m
        (Finset.subset_univ _) (by simp; omega)
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      rw [← this]
      congr 1
      ext X
      simp [Finset.mem_powersetCard, and_comm]
    have hsum : ∑ X, (if i ∈ X then P X else 0) =
        (((h - 1).choose (m - 1) : ℕ) : ℝ) * (g / (h.choose m : ℝ)) := by
      rw [← hcount, ← Finset.sum_filter]
      have : ∀ X ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun X => i ∈ X),
          P X = if X.card = m then g / (h.choose m : ℝ) else 0 := by
        intro X hX
        have hiX : i ∈ X := (Finset.mem_filter.1 hX).2
        have hX0 : X ≠ ∅ := Finset.ne_empty_of_mem hiX
        unfold P
        rw [if_neg hX0, zero_add]
      rw [Finset.sum_congr rfl this, hsecond, Finset.filter_filter]
    rw [hsum]
    -- `C(h − 1, m − 1)/C(h, m) = m/h`
    have hid : ((h.choose m : ℕ) : ℝ) * m = ((h - 1).choose (m - 1) : ℕ) * h := by
      have := Nat.add_one_mul_choose_eq (h - 1) (m - 1)
      have e1 : h - 1 + 1 = h := by omega
      have e2 : m - 1 + 1 = m := by omega
      rw [e1, e2] at this
      have h2 := congrArg (Nat.cast (R := ℝ)) this
      push_cast at h2
      linarith
    have hgle : g ≤ (h : ℝ) * f / m := min_le_right _ _
    rw [le_div_iff₀ hmR] at hgle
    rw [mul_div_assoc', div_le_iff₀ hC]
    nlinarith [hid]
  · unfold P
    rw [show (∑ X : Finset (Fin h), if m ≤ X.card then (if X = ∅ then 1 - g else 0) +
        (if X.card = m then g / (h.choose m : ℝ) else 0) else 0) =
        ∑ X : Finset (Fin h), (if X.card = m then g / (h.choose m : ℝ) else 0) by
      apply Finset.sum_congr rfl
      intro X _
      by_cases hX : X.card = m
      · rw [if_pos hX.ge, if_neg (hne X hX), if_pos hX, zero_add]
      · by_cases hX2 : m ≤ X.card
        · have : X ≠ ∅ := by intro h0; rw [h0, Finset.card_empty] at hX2; omega
          rw [if_pos hX2, if_neg this, if_neg hX, add_zero]
        · rw [if_neg hX2, if_neg hX]]
    rw [hsecond]
    rw [show ((Finset.univ : Finset (Finset (Fin h))).filter fun X => X.card = m) =
        (Finset.univ : Finset (Fin h)).powersetCard m by
      ext X; simp [Finset.mem_powersetCard]]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    field_simp

/-! ## Proposition 7.12(2)(iii): finitely many operating modes -/

/-- **Proposition 7.12(2)(iii), operating modes (Section 7).** Let the pass chance at load `ℓ` be `pass ℓ`, with no
premise on how it responds to load, and let plants run at each of finitely many operating modes `M` bound it there,
`pass ℓ ≤ U ℓ` for `ℓ ∈ M`. If every round's load is one of the modes, every round passes with chance at most the
largest bound, `max_{ℓ ∈ M} U ℓ`, and so does the average over rounds of weights `w ≥ 0` summing to one. -/
theorem modes_bound {Ω : Type*} [Fintype Ω] (M : Finset ℝ) (hM : M.Nonempty) (U pass : ℝ → ℝ)
    (hU : ∀ ℓ ∈ M, pass ℓ ≤ U ℓ) (w load : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (hreach : ∀ ω, load ω ∈ M) :
    (∀ ω, pass (load ω) ≤ M.sup' hM U) ∧ ∑ ω, w ω * pass (load ω) ≤ M.sup' hM U := by
  have h1 : ∀ ω, pass (load ω) ≤ M.sup' hM U := fun ω =>
    (hU _ (hreach ω)).trans (Finset.le_sup' U (hreach ω))
  refine ⟨h1, ?_⟩
  calc ∑ ω, w ω * pass (load ω) ≤ ∑ ω, w ω * M.sup' hM U :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h1 ω) (hw0 ω)
    _ = M.sup' hM U := by rw [← Finset.sum_mul, hw1, one_mul]

/-! ## The reserved seats of Section 8 -/

/-- **A draw that reserves seats for the level below (Section 8, before Proposition 8.5).** A panel of `k` takes `j`
seats from one pool and `k − j` from another. Outside blind rounds (chance `s ∈ [0, 1]`) the two parts pass
independently, the joint pass being the product `P₁·P₂`, and each part within Section 7's bound: `0 ≤ P₁ ≤ ρ₁^j`,
`0 ≤ P₂ ≤ ρ₂^(k − j)`. Then the escape chance is at most `s + (1 − s)·ρ₁^j·ρ₂^(k − j)`. -/
theorem reserved_draw_escape (k j : ℕ) (s ρ₁ ρ₂ P₁ P₂ esc : ℝ) (hs1 : s ≤ 1) (hP₁0 : 0 ≤ P₁) (hP₂0 : 0 ≤ P₂)
    (hP₁ : P₁ ≤ ρ₁ ^ j) (hP₂ : P₂ ≤ ρ₂ ^ (k - j)) (hesc : esc ≤ s + (1 - s) * (P₁ * P₂)) :
    esc ≤ s + (1 - s) * (ρ₁ ^ j * ρ₂ ^ (k - j)) := by
  refine hesc.trans ?_
  have := mul_le_mul hP₁ hP₂ hP₂0 (hP₁0.trans hP₁)
  nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hs1)]

/-- **Reserving seats of the better part never raises the bound (Section 8).** For `0 ≤ ρ₁ ≤ ρ₂` and `j ≤ k`:
`ρ₁^j·ρ₂^(k − j) ≤ ρ₂^k`. -/
theorem reserved_draw_mono (k j : ℕ) (hjk : j ≤ k) (ρ₁ ρ₂ : ℝ) (h0 : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    ρ₁ ^ j * ρ₂ ^ (k - j) ≤ ρ₂ ^ k := by
  have h := pow_le_pow_left₀ h0 h12 j
  calc ρ₁ ^ j * ρ₂ ^ (k - j) ≤ ρ₂ ^ j * ρ₂ ^ (k - j) :=
        mul_le_mul_of_nonneg_right h (pow_nonneg (h0.trans h12) _)
    _ = ρ₂ ^ k := by rw [← pow_add]; congr 1; omega

/-! ## The lock window certified on plants (supplement, Section S3) -/

/-- **The lock window on planted delayed effects (supplement, Section S3, item 8).** With none of `n` planted effects
still hidden at the window's end, the exact test certifies `z = 1/20` at `δ_s = 1/6000` exactly when
`(1 − z)^n ≤ δ_s`, and `170` is the least such count: `(19/20)^170 ≤ 1/6000 < (19/20)^169`. -/
theorem lock_plants_170 : (19 / 20 : ℝ) ^ 170 ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (19 / 20) ^ 169 := by
  constructor <;> norm_num


/-! ## The hypergeometric law and binomial tails (Proposition 7.7 and Section 12) -/

/-- (definition) `h(a)`: the chance that a panel of `k` seats drawn uniformly without replacement from `N'` seats, `A`
of them the adversary's, holds `a` adversarial seats. -/
noncomputable def hyp (N A k a : ℕ) : ℝ := ((A.choose a : ℝ) * ((N - A).choose (k - a) : ℝ)) / (N.choose k : ℝ)

/-- (definition) `B_n(p, m)`: the chance that at least `m` of `n` independent trials succeed, each with chance `p`.
At `m = 0` it is `1` (`binTail_zero`), which is the paper's convention `B_n(p, x) = 1` for `x ≤ 0` (with natural
subtraction, `k − r − a` and `r + 1 − a` are `0` where the paper's are at most `0`). -/
noncomputable def binTail (n : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), if m ≤ j then (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) else 0

/-- (helper) `B_n(p, 0) = 1`. -/
theorem binTail_zero (n : ℕ) (p : ℝ) : binTail n p 0 = 1 := by
  unfold binTail
  simp only [Nat.zero_le, if_true]
  calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) = (p + (1 - p)) ^ n := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]

/-- (helper) Vandermonde's identity in the form of a sum over the adversarial count. -/
theorem vandermonde_range (A B k : ℕ) :
    ∑ a ∈ Finset.range (k + 1), A.choose a * B.choose (k - a) = (A + B).choose k := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- (helper) `Σ_a a·C(A, a)·C(B, k − a) = A·C(A + B − 1, k − 1)` for `A, k ≥ 1`. -/
theorem vandermonde_mean (A' B k' : ℕ) :
    ∑ a ∈ Finset.range (k' + 2), a * ((A' + 1).choose a * B.choose (k' + 1 - a)) =
      (A' + 1) * (A' + B).choose k' := by
  rw [Finset.sum_range_succ', ← vandermonde_range A' B k', Finset.mul_sum]
  simp only [zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro b hb
  have hbk : b ≤ k' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  have h1 := Nat.add_one_mul_choose_eq A' b
  have h2 : k' + 1 - (b + 1) = k' - b := by omega
  rw [h2]
  calc (b + 1) * ((A' + 1).choose (b + 1) * B.choose (k' - b))
      = ((A' + 1).choose (b + 1) * (b + 1)) * B.choose (k' - b) := by ring
    _ = (A' + 1) * (A'.choose b * B.choose (k' - b)) := by rw [← h1]; ring

/-- **The hypergeometric law sums to one (Proposition 7.7).** For `A ≤ N'` and `k ≤ N'`,
`Σ_{a ≤ k} h(a) = 1`. -/
theorem hyp_sum (N A k : ℕ) (hA : A ≤ N) (hk : k ≤ N) : ∑ a ∈ Finset.range (k + 1), hyp N A k a = 1 := by
  have hC : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  unfold hyp
  rw [← Finset.sum_div, div_eq_one_iff_eq hC.ne']
  have := vandermonde_range A (N - A) k
  rw [show A + (N - A) = N by omega] at this
  exact_mod_cast this

/-- **The hypergeometric mean (Proposition 7.7).** For `A ≤ N'`, `k ≤ N'` and `N' > 0`, `Σ_{a ≤ k} a·h(a) = k·A/N'`. -/
theorem hyp_mean (N A k : ℕ) (hA : A ≤ N) (hk : k ≤ N) (hN : 0 < N) :
    ∑ a ∈ Finset.range (k + 1), (a : ℝ) * hyp N A k a = k * A / N := by
  have hC : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  unfold hyp
  simp_rw [mul_div_assoc']
  rw [← Finset.sum_div, div_eq_div_iff hC.ne' hNR.ne']
  rcases Nat.eq_zero_or_pos A with rfl | hA0
  · rw [Finset.sum_eq_zero]
    · simp
    · intro a _
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · simp [Nat.choose_eq_zero_of_lt ha]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hm := vandermonde_mean A' (N - (A' + 1)) k'
  have hNe : A' + (N - (A' + 1)) = N - 1 := by omega
  rw [hNe] at hm
  have hs := Nat.add_one_mul_choose_eq (N - 1) k'
  rw [show N - 1 + 1 = N by omega] at hs
  have hmR : ∑ a ∈ Finset.range (k' + 1 + 1), (a : ℝ) * (((A' + 1).choose a : ℝ) *
      ((N - (A' + 1)).choose (k' + 1 - a) : ℝ)) = ((A' + 1 : ℕ) : ℝ) * ((N - 1).choose k' : ℝ) := by
    exact_mod_cast hm
  have hsR : (N : ℝ) * ((N - 1).choose k' : ℝ) = (N.choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) := by
    exact_mod_cast hs
  rw [hmR]
  push_cast at hsR ⊢
  linear_combination (↑A' + 1) * hsR

/-! ## Exact rationals for the worked figures: a fast binomial coefficient -/

/-- (helper) A binomial coefficient by falling factorials, for evaluation by the kernel. -/
def chF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- (helper) `chF` is `Nat.choose`. -/
theorem chF_eq (n k : ℕ) : chF n k = n.choose k := by
  exact (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- (helper) `hyp` in the rationals, by `chF`. -/
def hypQ (N A k a : ℕ) : ℚ := ((chF A a : ℚ) * (chF (N - A) (k - a) : ℚ)) / (chF N k : ℚ)

/-- (helper) `binTail` in the rationals, by `chF`. -/
def binTailQ (n : ℕ) (p : ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), if m ≤ j then (chF n j : ℚ) * p ^ j * (1 - p) ^ (n - j) else 0

/-- (helper) `hyp` is the cast of `hypQ`. -/
theorem hyp_cast (N A k a : ℕ) : hyp N A k a = ((hypQ N A k a : ℚ) : ℝ) := by
  unfold hyp hypQ
  simp only [chF_eq]
  push_cast
  rfl

/-- (helper) `binTail` at a rational chance is the cast of `binTailQ`. -/
theorem binTail_cast (n : ℕ) (p : ℚ) (m : ℕ) : binTail n (p : ℝ) m = ((binTailQ n p m : ℚ) : ℝ) := by
  unfold binTail binTailQ
  simp only [chF_eq]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- (helper) The panel's escape bound of Proposition 7.7(a) at rational inputs is the cast of a rational. -/
theorem escape_cast (s t : ℚ) (N A k r : ℕ) :
    (s : ℝ) + (1 - (s : ℝ)) * ∑ a ∈ Finset.range (A + 1), hyp N A k a * binTail (k - a) (t : ℝ) (k - r - a) =
      ((s + (1 - s) * ∑ a ∈ Finset.range (A + 1), hypQ N A k a * binTailQ (k - a) t (k - r - a) : ℚ) : ℝ) := by
  simp only [hyp_cast, binTail_cast]
  push_cast
  rfl

/-- (helper) The panel's refusal bound of Proposition 7.7(b) at a rational chance is the cast of a rational. -/
theorem refusal_cast (f : ℚ) (N A k r : ℕ) :
    ∑ a ∈ Finset.range (A + 1), hyp N A k a * binTail (k - a) (f : ℝ) (r + 1 - a) =
      ((∑ a ∈ Finset.range (A + 1), hypQ N A k a * binTailQ (k - a) f (r + 1 - a) : ℚ) : ℝ) := by
  simp only [hyp_cast, binTail_cast]
  push_cast
  rfl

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
  have e1 : (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) := by push_cast; ring
  have e2 : (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) := by push_cast; ring
  rw [e1, e2, escape_cast, escape_cast, refusal_cast]
  have h : (2715 / 100000 : ℚ) ≤ 1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hypQ 95 32 61 a * binTailQ (61 - a) (1 / 10) (61 - 30 - a) ∧
      1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hypQ 95 32 61 a * binTailQ (61 - a) (1 / 10) (61 - 30 - a) < (2716 / 100000 : ℚ) ∧
      (1249 / 100000 : ℚ) ≤ 1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hypQ 95 32 61 a * binTailQ (61 - a) (1 / 10) (61 - 28 - a) ∧
      1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hypQ 95 32 61 a * binTailQ (61 - a) (1 / 10) (61 - 28 - a) < (1250 / 100000 : ℚ) ∧
      (356 / 1000000 : ℚ) ≤ ∑ a ∈ Finset.range (32 + 1), hypQ 95 32 61 a * binTailQ (61 - a) (1 / 100) (28 + 1 - a) ∧
      ∑ a ∈ Finset.range (32 + 1), hypQ 95 32 61 a * binTailQ (61 - a) (1 / 100) (28 + 1 - a) < (357 / 1000000 : ℚ) := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [show (2715 / 100000 : ℝ) = ((2715 / 100000 : ℚ) : ℝ) by norm_num,
    show (2716 / 100000 : ℝ) = ((2716 / 100000 : ℚ) : ℝ) by norm_num,
    show (1249 / 100000 : ℝ) = ((1249 / 100000 : ℚ) : ℝ) by norm_num,
    show (1250 / 100000 : ℝ) = ((1250 / 100000 : ℚ) : ℝ) by norm_num,
    show (356 / 1000000 : ℝ) = ((356 / 1000000 : ℚ) : ℝ) by norm_num,
    show (357 / 1000000 : ℝ) = ((357 / 1000000 : ℚ) : ℝ) by norm_num]
  exact ⟨Rat.cast_le.2 h1, Rat.cast_lt.2 h2, Rat.cast_le.2 h3, Rat.cast_lt.2 h4, Rat.cast_le.2 h5,
    Rat.cast_lt.2 h6⟩

/-- (helper) `g` of Proposition 7.7(b) in the rationals. -/
def refusalGQ (k r a : ℕ) (f : ℚ) : ℚ :=
  if a ≤ r then min 1 (((k : ℚ) - a) * f / ((r : ℚ) + 1 - a)) else 1

/-- (helper) `refusalG` at a rational chance is the cast of `refusalGQ`. -/
theorem refusalG_cast (k r a : ℕ) (f : ℚ) : refusalG k r a (f : ℝ) = ((refusalGQ k r a f : ℚ) : ℝ) := by
  unfold refusalG refusalGQ
  split_ifs
  · push_cast [Rat.cast_min]
    rfl
  · simp

/-- **Proposition 7.7(b), the averaged bound at the hypergeometric law (Section 7).** For `A ≤ N'`, `k ≤ N'`,
`N' > 0`, `r < k` and `0 ≤ f ≤ 1`: `Σ_a h(a)·g(a) ≤ k·f_A/(r + 1)`, `f_A = A/N' + (1 − A/N')f`. -/
theorem refusal_sharp_le_markov (N A k r : ℕ) (f : ℝ) (hA : A ≤ N) (hk : k ≤ N) (hN : 0 < N) (hr : r < k)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ∑ a ∈ Finset.range (k + 1), hyp N A k a * refusalG k r a f ≤
      k * ((A : ℝ) / N + (1 - (A : ℝ) / N) * f) / ((r : ℝ) + 1) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  refine refusal_avg_le k r N A f hNR hr hf0 hf1 (hyp N A k) (fun a => ?_) (hyp_sum N A k hA hk) ?_
  · unfold hyp
    positivity
  · rw [hyp_mean N A k hA hk hN]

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
  have e1 : (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) := by push_cast; ring
  have e2 : (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) := by push_cast; ring
  have hs : ∀ (k r : ℕ) (f : ℚ), ∑ a ∈ Finset.range (32 + 1), hyp 95 32 k a * refusalG k r a (f : ℝ) =
      ((∑ a ∈ Finset.range (32 + 1), hypQ 95 32 k a * refusalGQ k r a f : ℚ) : ℝ) := by
    intro k r f
    simp only [hyp_cast, refusalG_cast]
    push_cast
    rfl
  rw [e1, e2, hs, hs, escape_cast, escape_cast, refusal_cast, refusal_cast]
  have h : (693 / 10000 : ℚ) ≤ ∑ a ∈ Finset.range (32 + 1), hypQ 95 32 50 a * refusalGQ 50 22 a (1 / 100) ∧
      ∑ a ∈ Finset.range (32 + 1), hypQ 95 32 50 a * refusalGQ 50 22 a (1 / 100) < (694 / 10000 : ℚ) ∧
      (482 / 10000 : ℚ) ≤ ∑ a ∈ Finset.range (32 + 1), hypQ 95 32 60 a * refusalGQ 60 28 a (1 / 100) ∧
      ∑ a ∈ Finset.range (32 + 1), hypQ 95 32 60 a * refusalGQ 60 28 a (1 / 100) < (483 / 10000 : ℚ) ∧
      (1362 / 100000 : ℚ) ≤ 1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hypQ 95 32 50 a * binTailQ (50 - a) (1 / 10) (50 - 22 - a) ∧
      1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hypQ 95 32 50 a * binTailQ (50 - a) (1 / 10) (50 - 22 - a) < (1363 / 100000 : ℚ) ∧
      (1144 / 100000 : ℚ) ≤ ∑ a ∈ Finset.range (32 + 1), hypQ 95 32 50 a * binTailQ (50 - a) (1 / 100) (22 + 1 - a) ∧
      ∑ a ∈ Finset.range (32 + 1), hypQ 95 32 50 a * binTailQ (50 - a) (1 / 100) (22 + 1 - a) < (1145 / 100000 : ℚ) ∧
      (1458 / 100000 : ℚ) ≤ 1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hypQ 95 32 60 a * binTailQ (60 - a) (1 / 10) (60 - 28 - a) ∧
      1 / 100 + (1 - 1 / 100) * ∑ a ∈ Finset.range (32 + 1),
        hypQ 95 32 60 a * binTailQ (60 - a) (1 / 10) (60 - 28 - a) < (1459 / 100000 : ℚ) ∧
      (214 / 1000000 : ℚ) ≤ ∑ a ∈ Finset.range (32 + 1), hypQ 95 32 60 a * binTailQ (60 - a) (1 / 100) (28 + 1 - a) ∧
      ∑ a ∈ Finset.range (32 + 1), hypQ 95 32 60 a * binTailQ (60 - a) (1 / 100) (28 + 1 - a) < (215 / 1000000 : ℚ) := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  rw [show (693 / 10000 : ℝ) = ((693 / 10000 : ℚ) : ℝ) by norm_num,
    show (694 / 10000 : ℝ) = ((694 / 10000 : ℚ) : ℝ) by norm_num,
    show (482 / 10000 : ℝ) = ((482 / 10000 : ℚ) : ℝ) by norm_num,
    show (483 / 10000 : ℝ) = ((483 / 10000 : ℚ) : ℝ) by norm_num,
    show (1362 / 100000 : ℝ) = ((1362 / 100000 : ℚ) : ℝ) by norm_num,
    show (1363 / 100000 : ℝ) = ((1363 / 100000 : ℚ) : ℝ) by norm_num,
    show (1144 / 100000 : ℝ) = ((1144 / 100000 : ℚ) : ℝ) by norm_num,
    show (1145 / 100000 : ℝ) = ((1145 / 100000 : ℚ) : ℝ) by norm_num,
    show (1458 / 100000 : ℝ) = ((1458 / 100000 : ℚ) : ℝ) by norm_num,
    show (1459 / 100000 : ℝ) = ((1459 / 100000 : ℚ) : ℝ) by norm_num,
    show (214 / 1000000 : ℝ) = ((214 / 1000000 : ℚ) : ℝ) by norm_num,
    show (215 / 1000000 : ℝ) = ((215 / 1000000 : ℚ) : ℝ) by norm_num]
  exact ⟨Rat.cast_le.2 h1, Rat.cast_lt.2 h2, Rat.cast_le.2 h3, Rat.cast_lt.2 h4, Rat.cast_le.2 h5,
    Rat.cast_lt.2 h6, Rat.cast_le.2 h7, Rat.cast_lt.2 h8, Rat.cast_le.2 h9, Rat.cast_lt.2 h10, Rat.cast_le.2 h11,
    Rat.cast_lt.2 h12⟩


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

/-- (helper) On the whole pool the moment is `Veil.Panels.plantMoment`. -/
theorem poolMoment_univ {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ) :
    poolMoment (Finset.univ : Finset (Fin N)) j w Q = plantMoment N j w Q := by
  simp [poolMoment, plantMoment]

/-- (helper) On the whole pool the attempt's chance is `Veil.Panels.attemptPass`. -/
theorem poolAttempt_univ {Ω : Type*} [Fintype Ω] (N k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) :
    poolAttempt (Finset.univ : Finset (Fin N)) k w Q Adv = attemptPass N k w Q Adv := by
  simp [poolAttempt, attemptPass]

/-- (helper) `plantPass` is nonnegative. -/
theorem plantPass_nonneg {N : ℕ} (Q : (Fin N → Bool) → ℝ) (hQ : ∀ σ, 0 ≤ Q σ) (S : Finset (Fin N)) :
    0 ≤ plantPass Q S := by
  exact Finset.sum_nonneg fun σ _ => mul_nonneg (hQ σ) (by split_ifs <;> norm_num)

/-- (helper) More seats pass together no more often: `T ⊆ S → plantPass Q S ≤ plantPass Q T`. -/
theorem plantPass_anti {N : ℕ} (Q : (Fin N → Bool) → ℝ) (hQ : ∀ σ, 0 ≤ Q σ) {S T : Finset (Fin N)} (hTS : T ⊆ S) :
    plantPass Q S ≤ plantPass Q T := by
  unfold plantPass
  apply Finset.sum_le_sum
  intro σ _
  apply mul_le_mul_of_nonneg_left _ (hQ σ)
  by_cases h : ∀ i ∈ S, σ i = true
  · rw [if_pos h, if_pos fun i hi => h i (hTS hi)]
  · rw [if_neg h]; split_ifs <;> norm_num

/-- (helper) `plantPass ≤ 1` for a law of answers. -/
theorem plantPass_le_one {N : ℕ} (Q : (Fin N → Bool) → ℝ) (hQ : ∀ σ, 0 ≤ Q σ) (hQ1 : ∑ σ, Q σ = 1)
    (S : Finset (Fin N)) : plantPass Q S ≤ 1 := by
  rw [← hQ1]
  unfold plantPass
  exact Finset.sum_le_sum fun σ _ => by split_ifs <;> simp [hQ σ]

/-- (helper) `Veil.Panels.sum_sdiff_le` on a pool `P`. -/
theorem pool_sum_sdiff_le {N : ℕ} (F : Finset (Fin N) → ℝ) (hF : ∀ T, 0 ≤ F T) (P B : Finset (Fin N)) (k : ℕ) :
    ∑ S ∈ P.powersetCard k, F (S \ B) ≤
      ∑ j ∈ Finset.range (k + 1), (B.card.choose (k - j) : ℝ) * ∑ T ∈ P.powersetCard j, F T := by
  have hA : ∀ S ∈ P.powersetCard k, (S \ B).card ∈ Finset.range (k + 1) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.mem_range]
    have := Finset.card_sdiff_add_card_inter S B
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hA]
  apply Finset.sum_le_sum
  intro j _
  have hB : ∀ S ∈ (P.powersetCard k).filter (fun S => (S \ B).card = j), S \ B ∈ P.powersetCard j := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.sdiff_subset.trans hS.1.1, hS.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hB, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  refine le_trans (Finset.sum_le_sum (g := fun _ => F T) fun S hS => le_of_eq ?_) ?_
  · rw [(Finset.mem_filter.1 hS).2]
  · rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hF T)
    rw [← Finset.card_powersetCard]
    norm_cast
    apply Finset.card_le_card_of_injOn (fun S => S ∩ B)
    · intro S hS
      have hS' := Finset.mem_coe.1 hS
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hS'
      dsimp only
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, ?_⟩
      have := Finset.card_sdiff_add_card_inter S B
      omega
    · intro S₁ h₁ S₂ h₂ he
      have h₁' := Finset.mem_coe.1 h₁
      have h₂' := Finset.mem_coe.1 h₂
      rw [Finset.mem_filter] at h₁' h₂'
      have he' : S₁ ∩ B = S₂ ∩ B := he
      calc S₁ = S₁ \ B ∪ S₁ ∩ B := (Finset.sdiff_union_inter S₁ B).symm
        _ = S₂ \ B ∪ S₂ ∩ B := by rw [h₁'.2, h₂'.2, he']
        _ = S₂ := Finset.sdiff_union_inter S₂ B

/-- (helper) Proposition 7.3's step in one state, on a pool `P`: for `F ≥ 0` and `|B| ≤ A`,
`avg_{|S| = k} F(S \ B) ≤ Σ_j C(k, j)·q̄_k^(k − j)·avg_{|T| = j} F(T)`, `q̄_k = A/(|P| − k + 1)`. -/
theorem pool_state_le {N : ℕ} (P B : Finset (Fin N)) (A k : ℕ) (hB : B.card ≤ A) (hk : k ≤ P.card)
    (F : Finset (Fin N) → ℝ) (hF : ∀ T, 0 ≤ F T) :
    (∑ S ∈ P.powersetCard k, F (S \ B)) / (P.card.choose k : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK P.card A k ^ (k - j) *
        ((∑ T ∈ P.powersetCard j, F T) / (P.card.choose j : ℝ)) := by
  have hCk : (0 : ℝ) < (P.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h1 := pool_sum_sdiff_le F hF P B k
  refine le_trans (div_le_div_of_nonneg_right h1 hCk.le) ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hCj : (0 : ℝ) < (P.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (hjk.trans hk)
  have hG : 0 ≤ ∑ T ∈ P.powersetCard j, F T := Finset.sum_nonneg fun T _ => hF T
  have hwt := weight_le P.card A k j B.card hB hjk hk
  have hr : (B.card.choose (k - j) : ℝ) / (P.card.choose k : ℝ) ≤
      (k.choose j : ℝ) * qbarK P.card A k ^ (k - j) / (P.card.choose j : ℝ) := by
    rw [div_le_div_iff₀ hCk hCj]
    exact hwt
  calc (B.card.choose (k - j) : ℝ) * (∑ T ∈ P.powersetCard j, F T) / (P.card.choose k : ℝ)
      = (B.card.choose (k - j) : ℝ) / (P.card.choose k : ℝ) * ∑ T ∈ P.powersetCard j, F T := by ring
    _ ≤ (k.choose j : ℝ) * qbarK P.card A k ^ (k - j) / (P.card.choose j : ℝ) * ∑ T ∈ P.powersetCard j, F T :=
        mul_le_mul_of_nonneg_right hr hG
    _ = (k.choose j : ℝ) * qbarK P.card A k ^ (k - j) * ((∑ T ∈ P.powersetCard j, F T) / (P.card.choose j : ℝ)) := by
        ring

/-- (helper) `q̄_k = A/(N − k + 1) ≥ 0` for `k ≤ N`. -/
theorem qbarK_nonneg (N A k : ℕ) (hk : k ≤ N) : 0 ≤ qbarK N A k := by
  unfold qbarK
  have : (k : ℝ) ≤ N := by exact_mod_cast hk
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

/-- (helper) Averaging a statewise bound with nonnegative weights. -/
theorem avg_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (k : ℕ) (X : Ω → ℝ) (c : ℕ → ℝ)
    (Y : Ω → ℕ → ℝ) (h : ∀ ω, X ω ≤ ∑ j ∈ Finset.range (k + 1), c j * Y ω j) :
    ∑ ω, w ω * X ω ≤ ∑ j ∈ Finset.range (k + 1), c j * ∑ ω, w ω * Y ω j := by
  refine le_trans (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)) (le_of_eq ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- (helper) The attempt passes `S` exactly when the honest seats of `S` pass. -/
theorem attempt_cond {N : ℕ} (Q : (Fin N → Bool) → ℝ) (B S : Finset (Fin N)) :
    ∑ σ, Q σ * (if ∀ i ∈ S, i ∉ B → σ i = true then 1 else 0) = plantPass Q (S \ B) := by
  unfold plantPass
  apply Finset.sum_congr rfl
  intro σ _
  have hiff : (∀ i ∈ S, i ∉ B → σ i = true) ↔ ∀ i ∈ S \ B, σ i = true := by
    simp only [Finset.mem_sdiff, and_imp]
  rw [if_congr hiff rfl rfl]

/-- (helper) The honest part of a set is honest: `F₀(S \ B) = plantPass(S \ B)`. -/
theorem honest_part {N : ℕ} (Q : (Fin N → Bool) → ℝ) (B S : Finset (Fin N)) :
    (if Disjoint (S \ B) B then plantPass Q (S \ B) else 0) = plantPass Q (S \ B) := by
  exact if_pos Finset.sdiff_disjoint

/-- **Proposition 7.4(a), `π⁰_j ≤ π_j` (Section 7).** Seats that are all honest and all pass all pass. -/
theorem moment0_le_moment {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (j : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) :
    poolMoment0 P j w Q Adv ≤ poolMoment P j w Q := by
  unfold poolMoment0 poolMoment
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (hw ω)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro T _
  split_ifs
  · exact le_rfl
  · exact plantPass_nonneg _ (hQ ω) T

/-- **Proposition 7.4(a), `π_j ≤ V_j(π⁰)` (Section 7).** Under the premises of Proposition 7.3 (`Veil.Panels.draws_le`:
at most `A` adversarial seats in every state, any joint law of answers), whatever the adversarial seats do on plants,
`π_j ≤ Σ_{i ≤ j} C(j, i)·q̄_j^(j − i)·π⁰_i`, `q̄_j = A/(N' − j + 1)`: `j` seats all pass only if the honest ones among
them do. On a pool `P` of `N'` seats (`P = univ` gives `Veil.Panels.plantMoment`). -/
theorem moment_le_envelope {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (A j : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hA : ∀ ω, (Adv ω).card ≤ A) (hj : j ≤ P.card) :
    poolMoment P j w Q ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * qbarK P.card A j ^ (j - i) * poolMoment0 P i w Q Adv := by
  unfold poolMoment poolMoment0
  apply avg_bound w hw j
  intro ω
  have hF : ∀ T, 0 ≤ (if Disjoint T (Adv ω) then plantPass (Q ω) T else 0) := fun T => by
    split_ifs
    · exact plantPass_nonneg _ (hQ ω) T
    · exact le_rfl
  refine le_trans ?_ (pool_state_le P (Adv ω) A j (hA ω) hj _ hF)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro S _
  rw [honest_part]
  exact plantPass_anti _ (hQ ω) Finset.sdiff_subset

/-- **Proposition 7.4(a), Proposition 7.3(a) with `π⁰` (Section 7).** Under the premises of Proposition 7.3, all `k`
pass a deliberate attempt with chance at most `Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·π⁰_j`, whatever the adversarial seats do on
plants. On a pool `P` (`P = univ` gives `Veil.Panels.attemptPass`). -/
theorem attempt_le_moment0 {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (A k : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hA : ∀ ω, (Adv ω).card ≤ A) (hk : k ≤ P.card) :
    poolAttempt P k w Q Adv ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK P.card A k ^ (k - j) * poolMoment0 P j w Q Adv := by
  unfold poolAttempt poolMoment0
  apply avg_bound w hw k
  intro ω
  have hF : ∀ T, 0 ≤ (if Disjoint T (Adv ω) then plantPass (Q ω) T else 0) := fun T => by
    split_ifs
    · exact plantPass_nonneg _ (hQ ω) T
    · exact le_rfl
  refine le_trans (le_of_eq ?_) (pool_state_le P (Adv ω) A k (hA ω) hk _ hF)
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  rw [attempt_cond, honest_part]

/-- **Proposition 7.3(a) on a pool (Section 7).** Under the premises of `Veil.Panels.draws_le`, for a panel drawn
uniformly from any pool `P`: all `k` pass a deliberate attempt with chance at most
`Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·π_j`, the moments and `q̄_k = A/(|P| − k + 1)` taken on `P`. -/
theorem pool_attempt_le {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (A k : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hA : ∀ ω, (Adv ω).card ≤ A) (hk : k ≤ P.card) :
    poolAttempt P k w Q Adv ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK P.card A k ^ (k - j) * poolMoment P j w Q := by
  refine (attempt_le_moment0 P A k w Q Adv hw hQ hA hk).trans (Finset.sum_le_sum fun j _ => ?_)
  apply mul_le_mul_of_nonneg_left (moment0_le_moment P j w Q Adv hw hQ)
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (qbarK_nonneg _ _ _ hk) _)

/-- **Proposition 7.9, the moments of the seats left (Section 7).** The seats left after suspensions are a set
`L ⊆ P` (the suspension decided on what was observed before the round, the round's state keeping its law). In every
state each `j`-set of `L` is a `j`-set of `P` with the same chance that all its seats pass, so
`π'_j ≤ π_j·C(|P|, j)/C(|L|, j)` for `j ≤ |L|`; the same for `π⁰`. -/
theorem suspended_moment_le {Ω : Type*} [Fintype Ω] {N : ℕ} (P L : Finset (Fin N)) (hLP : L ⊆ P) (j : ℕ)
    (hj : j ≤ L.card) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω)
    (hQ : ∀ ω σ, 0 ≤ Q ω σ) :
    poolMoment L j w Q ≤ poolMoment P j w Q * ((P.card.choose j : ℝ) / (L.card.choose j : ℝ)) ∧
      poolMoment0 L j w Q Adv ≤ poolMoment0 P j w Q Adv * ((P.card.choose j : ℝ) / (L.card.choose j : ℝ)) := by
  have hCL : (0 : ℝ) < (L.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hCP : (0 : ℝ) < (P.card.choose j : ℝ) :=
    by exact_mod_cast Nat.choose_pos (hj.trans (Finset.card_le_card hLP))
  have key : ∀ F : Finset (Fin N) → ℝ, (∀ T, 0 ≤ F T) →
      (∑ T ∈ L.powersetCard j, F T) / (L.card.choose j : ℝ) ≤
        (∑ T ∈ P.powersetCard j, F T) / (P.card.choose j : ℝ) * ((P.card.choose j : ℝ) / (L.card.choose j : ℝ)) := by
    intro F hF
    rw [div_mul_div_comm, mul_comm (∑ T ∈ P.powersetCard j, F T), mul_div_mul_left _ _ hCP.ne']
    apply div_le_div_of_nonneg_right _ hCL.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono hLP) fun T _ _ => hF T
  constructor
  · unfold poolMoment
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ω _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (key _ fun T => plantPass_nonneg _ (hQ ω) T) (hw ω)
  · unfold poolMoment0
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ω _ => by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (key _ fun T => ?_) (hw ω)
      split_ifs
      · exact plantPass_nonneg _ (hQ ω) T
      · exact le_rfl

/-- (helper) A moment of a law of answers is at most one when the weights sum to one. -/
theorem poolMoment_le_one {Ω : Type*} [Fintype Ω] {N : ℕ} (P : Finset (Fin N)) (j : ℕ) (hj : j ≤ P.card)
    (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hQ1 : ∀ ω, ∑ σ, Q ω σ = 1) :
    poolMoment P j w Q ≤ 1 ∧ poolMoment0 P j w Q Adv ≤ 1 := by
  have hC : (0 : ℝ) < (P.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have key : ∀ F : Finset (Fin N) → ℝ, (∀ T, F T ≤ 1) →
      (∑ T ∈ P.powersetCard j, F T) / (P.card.choose j : ℝ) ≤ 1 := by
    intro F hF
    rw [div_le_one hC]
    calc ∑ T ∈ P.powersetCard j, F T ≤ ∑ _T ∈ P.powersetCard j, (1 : ℝ) := Finset.sum_le_sum fun T _ => hF T
      _ = (P.card.choose j : ℝ) := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_one]
  have avg : ∀ Z : Ω → ℝ, (∀ ω, Z ω ≤ 1) → ∑ ω, w ω * Z ω ≤ 1 := fun Z hZ => by
    calc ∑ ω, w ω * Z ω ≤ ∑ ω, w ω * 1 := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hZ ω) (hw ω)
      _ = 1 := by simp [hw1]
  constructor
  · exact avg _ fun ω => key _ fun T => plantPass_le_one _ (hQ ω) (hQ1 ω) T
  · exact avg _ fun ω => key _ fun T => by
      split_ifs
      · exact plantPass_le_one _ (hQ ω) (hQ1 ω) T
      · norm_num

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
  have hk' : k ≤ L.card := hL ▸ hk
  have hcoef : ∀ j, 0 ≤ (k.choose j : ℝ) * qbarK (N - x) A k ^ (k - j) := fun j => by
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (qbarK_nonneg _ _ _ hk) _)
  have hU : (Finset.univ : Finset (Fin N)).card = N := by simp
  constructor
  · refine (pool_attempt_le L A k w Q Adv hw hQ hA hk').trans ?_
    rw [hL]
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    apply mul_le_mul_of_nonneg_left _ (hcoef j)
    have h1 := (suspended_moment_le Finset.univ L (Finset.subset_univ L) j (hjk.trans hk') w Q Adv hw hQ).1
    rw [hU, hL, poolMoment_univ] at h1
    exact le_min (poolMoment_le_one L j (hjk.trans hk') w Q Adv hw hw1 hQ hQ1).1 h1
  · refine (attempt_le_moment0 L A k w Q Adv hw hQ hA hk').trans ?_
    rw [hL]
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    apply mul_le_mul_of_nonneg_left _ (hcoef j)
    have h1 := (suspended_moment_le Finset.univ L (Finset.subset_univ L) j (hjk.trans hk') w Q Adv hw hQ).2
    rw [hU, hL] at h1
    exact le_min (poolMoment_le_one L j (hjk.trans hk') w Q Adv hw hw1 hQ hQ1).2 h1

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
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, qbarK]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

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
  have hpow : ∀ t, (1 - ℓ) ^ t ≤ notLeaked t := by
    intro t
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      calc (1 - ℓ) ^ (t + 1) = (1 - ℓ) * (1 - ℓ) ^ t := by ring
        _ ≤ (1 - ℓ) * notLeaked t := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ notLeaked (t + 1) := hstep t
  refine ⟨by linarith [hpow T], ?_⟩
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ℓ by linarith) T
  have : (1 + -ℓ) ^ T = (1 - ℓ) ^ T := by ring
  nlinarith [hb, this]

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
  classical
  set D := Finset.univ.filter fun p => x p ≠ y p with hD
  have hDne : D.Nonempty := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hxy
    exact ⟨p, by simp [hD, hp]⟩
  set v := D.inf' hDne (fun p => min (x p) (y p)) with hv
  have hvle : ∀ p ∈ D, v ≤ x p ∧ v ≤ y p := fun p hp =>
    ⟨(Finset.inf'_le _ hp).trans (min_le_left _ _), (Finset.inf'_le _ hp).trans (min_le_right _ _)⟩
  obtain ⟨p0, hp0, hv0⟩ := Finset.exists_mem_eq_inf' hDne (fun p => min (x p) (y p))
  -- below v the three counts agree
  have hbelow : ∀ w < v, ∀ p, ((x p + y p) / 2 ≤ w ↔ x p ≤ w) := by
    intro w hw p
    by_cases hp : x p = y p
    · rw [hp]; constructor <;> intro h <;> linarith
    · have hpD : p ∈ D := by simp [hD, hp]
      obtain ⟨h1, h2⟩ := hvle p hpD
      constructor <;> intro h <;> linarith
  refine ⟨v, ?_, fun w hw => ?_⟩
  · -- at v: the mean drops the differing positions at v
    have hsub : (Finset.univ.filter fun p => (x p + y p) / 2 ≤ v) ⊆
        (Finset.univ.filter fun p => x p ≤ v) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_cases hpe : x p = y p
      · rw [hpe] at hp ⊢; linarith
      · have hpD : p ∈ D := by simp [hD, hpe]
        obtain ⟨h1, h2⟩ := hvle p hpD
        exfalso
        rcases lt_or_gt_of_ne hpe with h | h <;> linarith
    -- some differing position of x sits at v
    have hxv : ∃ p ∈ D, x p = v := by
      by_contra hno
      push Not at hno
      have hy0 : y p0 = v := by
        have h1 := hvle p0 hp0
        rcases min_choice (x p0) (y p0) with h | h
        · exact absurd (by rw [← h]; exact hv0.symm) (hno p0 hp0)
        · rw [← h]; exact hv0.symm
      -- count positions at or below v outside D and in D
      have hcx : levelCount x v = (Finset.univ.filter fun p => p ∉ D ∧ x p ≤ v).card := by
        unfold levelCount
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨fun hpD => ?_, h⟩
          have := hvle p hpD
          exact hno p hpD (le_antisymm h this.1)
        · exact fun h => h.2
      have hcy : (Finset.univ.filter fun p => p ∉ D ∧ x p ≤ v).card < levelCount y v := by
        unfold levelCount
        apply Finset.card_lt_card
        refine ⟨fun p hp => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have : x p = y p := by
            by_contra hne; exact hp.1 (by simp [hD, hne])
          rw [← this]; exact hp.2
        · have := h (show p0 ∈ Finset.univ.filter fun p => y p ≤ v by simp [hy0])
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this.1 hp0
      have := hsame v
      omega
    obtain ⟨p1, hp1D, hp1⟩ := hxv
    apply Finset.card_lt_card
    refine ⟨hsub, fun h => ?_⟩
    have hp1in : p1 ∈ Finset.univ.filter fun p => x p ≤ v := by simp [hp1]
    have := h hp1in
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    have hne : x p1 ≠ y p1 := by simpa [hD] using hp1D
    have h2 := (hvle p1 hp1D).2
    rcases lt_or_gt_of_ne hne with h3 | h3 <;> linarith
  · unfold levelCount
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbelow w hw p

/-- **Proposition 10.5, item 1, uniqueness.** On a convex set `F` of allocations, a leximin allocation `x` (no allocation
of `F` is leximin-better) is the only allocation of `F` with its sorted levels. -/
theorem leximin_unique {n : ℕ} (F : Set (Fin n → ℝ)) (hF : Convex ℝ F) (x y : Fin n → ℝ) (hx : x ∈ F) (hy : y ∈ F)
    (hlex : ∀ z ∈ F, ¬ LeximinBetter z x) (hsame : ∀ w, levelCount x w = levelCount y w) : x = y := by
  by_contra hxy
  have hmid : (fun p => (x p + y p) / 2) ∈ F := by
    have := hF hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert this using 1
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact hlex _ hmid (leximin_midpoint_better x y hxy hsame)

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
  classical
  have hsplit : ∑ i ∈ C, h i
      = ∑ i ∈ C.filter (fun i => i ∈ new), h i + ∑ i ∈ C.filter (fun i => i ∉ new), h i :=
    (Finset.sum_filter_add_sum_filter_not C (fun i => i ∈ new) h).symm
  have hnew : ∑ i ∈ C.filter (fun i => i ∈ new), h i ≤ room :=
    le_trans (Finset.sum_le_sum_of_subset (fun i hi => (Finset.mem_filter.mp hi).2)) hroom
  -- each old name of C is counted at least once in the double sum over chosen units
  have hold : ∑ i ∈ C.filter (fun i => i ∉ new), h i ≤
      ∑ k, ∑ j ∈ A k, ∑ i ∈ Finset.univ.filter (fun i => i ∉ new ∧ j ∈ mem k i), h i := by
    have hpt : ∀ i ∈ C.filter (fun i => i ∉ new), h i ≤
        ∑ k, ∑ j ∈ A k, (if i ∉ new ∧ j ∈ mem k i then h i else 0) := by
      intro i hi
      obtain ⟨hiC, hin⟩ := Finset.mem_filter.mp hi
      obtain ⟨k, j, hj, hjm⟩ := hC i hiC hin
      have h1 : h i ≤ ∑ j' ∈ A k, (if i ∉ new ∧ j' ∈ mem k i then h i else 0) := by
        have := Finset.single_le_sum (f := fun j' => if i ∉ new ∧ j' ∈ mem k i then h i else 0)
          (fun _ _ => Nat.zero_le _) hj
        simpa [hin, hjm] using this
      exact h1.trans (Finset.single_le_sum (f := fun k' => ∑ j' ∈ A k', (if i ∉ new ∧ j' ∈ mem k' i then h i else 0))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    calc ∑ i ∈ C.filter (fun i => i ∉ new), h i
        ≤ ∑ i ∈ C.filter (fun i => i ∉ new), ∑ k, ∑ j ∈ A k, (if i ∉ new ∧ j ∈ mem k i then h i else 0) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ i, ∑ k, ∑ j ∈ A k, (if i ∉ new ∧ j ∈ mem k i then h i else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = ∑ k, ∑ j ∈ A k, ∑ i ∈ Finset.univ.filter (fun i => i ∉ new ∧ j ∈ mem k i), h i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_filter]
  have hunits : ∑ k, ∑ j ∈ A k, ∑ i ∈ Finset.univ.filter (fun i => i ∉ new ∧ j ∈ mem k i), h i ≤
      ∑ k, m k * cap k := by
    refine Finset.sum_le_sum fun k _ => ?_
    calc ∑ j ∈ A k, ∑ i ∈ Finset.univ.filter (fun i => i ∉ new ∧ j ∈ mem k i), h i
        ≤ ∑ _j ∈ A k, cap k := Finset.sum_le_sum fun j _ => hcap k j
      _ = (A k).card * cap k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m k * cap k := Nat.mul_le_mul_right _ (hA k)
  omega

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
  intro P X
  have hpos : (0 : ℝ) < nε + 1 := by positivity
  refine ⟨fun b => by cases b <;> simp [P] <;> linarith, by simp [P], by simp [P, X], ?_⟩
  simp only [P, X, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lt_add_iff_pos_right, zero_lt_one,
    not_lt_zero', Nat.cast_zero, mul_zero, add_zero]
  push_cast
  field_simp

/-! ### Section 14.5: the unanimous panel's refusals rise with its size -/

/-- **Section 14.5, the least unanimous panel refuses least.** With `q̄ ∈ [0, 1]` and `f ∈ [0, 1]`, the share of
honest actions a unanimous panel of `k` refuses, `1 − (1 − q̄ − (1 − q̄)·f)^k`, rises with `k`; so if `k₀` is the least
size whose escape bound meets the target, every unanimous panel that meets it (size `k ≥ k₀`) refuses at least as
many honest actions. -/
theorem unanimous_refusal_mono (q f : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (meets : ℕ → Prop) (k₀ : ℕ) (hleast : ∀ k, meets k → k₀ ≤ k) :
    Monotone (fun k : ℕ => 1 - (1 - q - (1 - q) * f) ^ k) ∧
      ∀ k, meets k → 1 - (1 - q - (1 - q) * f) ^ k₀ ≤ 1 - (1 - q - (1 - q) * f) ^ k := by
  have hx0 : 0 ≤ 1 - q - (1 - q) * f := by nlinarith
  have hx1 : 1 - q - (1 - q) * f ≤ 1 := by nlinarith
  have hmono : Monotone (fun k : ℕ => 1 - (1 - q - (1 - q) * f) ^ k) := by
    intro a b hab
    have := pow_le_pow_of_le_one hx0 hx1 hab
    simp only
    linarith
  exact ⟨hmono, fun k hk => hmono (hleast k hk)⟩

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
  simp [vstep, h]

/-- **Safeguard O14, the least version never falls.** -/
theorem vstep_minVersion_mono (P : Veil.Kernel.Params n) (s s' : VState n) (e : VEvent n)
    (h : vstep P s e = some s') : s.minVersion ≤ s'.minVersion := by
  cases e with
  | ev v e =>
    simp only [vstep] at h
    split_ifs at h
    obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact le_refl _
  | change v =>
    simp only [vstep, Option.some.injEq] at h
    rw [← h]
    exact le_max_left _ _

/-- **Safeguard O14, items 1 to 4 kept.** Every accepted versioned trace runs the kernel of `Veil.KernelLimits` on its
kernel events to the same kernel state, with the least version never lower: so conservation (`run_conserves`), the
invariant (`run_inv`), cover (`run_cover`) and the holds (`held_blocks`, `gone_blocks`) hold for it as they do for the
kernel. -/
theorem vrun_kernel (P : Veil.Kernel.Params n) : ∀ (es : List (VEvent n)) (s s' : VState n),
    vrun P s es = some s' →
      Veil.KernelLimits.run P s.kernel (kernelEvents es) = some s'.kernel ∧ s.minVersion ≤ s'.minVersion := by
  intro es
  induction es with
  | nil =>
    intro s s' h
    simp only [vrun, Option.some.injEq] at h
    subst h
    exact ⟨rfl, le_refl _⟩
  | cons e es ih =>
    intro s s' h
    simp only [vrun] at h
    cases hs : vstep P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s₁ =>
      rw [hs] at h
      obtain ⟨h1, h2⟩ := ih s₁ s' h
      have hmono := vstep_minVersion_mono P s s₁ e hs
      cases e with
      | ev v e =>
        simp only [vstep] at hs
        split_ifs at hs
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hs
        refine ⟨?_, le_trans hmono h2⟩
        simp only [kernelEvents, Veil.KernelLimits.run, hk]
        exact h1
      | change v =>
        simp only [vstep, Option.some.injEq] at hs
        subst hs
        exact ⟨h1, le_trans hmono h2⟩

/-- **Safeguard O14, conservation and spending through a versioned trace.** From a fresh ledger, an accepted versioned
trace allots at most what remained, as the kernel does (`Veil.KernelLimits.run_spent_le`). -/
theorem vrun_spent_le (P : Veil.Kernel.Params n) (es : List (VEvent n)) (s s' : VState n) (h0 : s.kernel.spent = 0)
    (h : vrun P s es = some s') : s'.kernel.spent ≤ s.kernel.remaining := by
  exact Veil.KernelLimits.run_spent_le P _ _ _ h0 (vrun_kernel P es s s' h).1

/-- **Safeguard O14, the invariant through a versioned trace** (`Veil.KernelLimits.run_inv`). -/
theorem vrun_inv (P : Veil.Kernel.Params n) (es : List (VEvent n)) (s s' : VState n)
    (hI : Veil.KernelLimits.Inv P s.kernel) (h : vrun P s es = some s') : Veil.KernelLimits.Inv P s'.kernel := by
  exact Veil.KernelLimits.run_inv P _ _ _ hI (vrun_kernel P es s s' h).1

end Marks

section Service

open Veil
open Veil.Rule (LeastPlan)

/-! ## Proposition 11.8: identities and the common cap -/

section Identities

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (helper) The records sum to at most the honest records plus `u₀` for each of the adversary's parties. -/
theorem identities_records_le (u : ι → ℝ) (adv : Finset ι) (u₀ : ℝ) (hadv : ∀ p ∈ adv, u p ≤ u₀) :
    ∑ p, u p ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ adv), u p + adv.card * u₀ := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p ∈ adv) u
  have hf : Finset.univ.filter (fun p => p ∈ adv) = adv := by ext p; simp
  rw [hf] at hsplit
  have h2 : ∑ p ∈ adv, u p ≤ adv.card * u₀ := Veil.sum_le_card_mul' u u₀ adv hadv
  linarith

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
  have hK := capDen_pos m c u hc hu hm0
  have hrec := identities_records_le u adv u₀ hadv
  have hle : a / (c * m + ∑ q ∈ Finset.univ.filter (fun q => q ∉ adv), u q + adv.card * u₀)
      ≤ a / (c * m + ∑ q, u q) := div_le_div_of_nonneg_left ha hK (by linarith)
  exact le_trans (min_le_min_left _ hle) (cap_guarantee m c a θ u D hc hu hm0 hm hθ hmax p)

/-- **Proposition 11.8(1), the ratio.** With `c > 0`, `u₀ ≥ 0`, `U_H ≥ 0`, `a ≥ 0` and `k ≤ m`, `m ≥ 1`:
`a/(c·m + U_H + k·u₀) ≥ (c/(c + u₀))·a/(c·m + U_H)`. -/
theorem identities_ratio (c u₀ UH a : ℝ) (m k : ℕ) (hc : 0 < c) (hu₀ : 0 ≤ u₀) (hUH : 0 ≤ UH) (ha : 0 ≤ a)
    (hk : k ≤ m) (hm : 1 ≤ m) :
    c / (c + u₀) * (a / (c * m + UH)) ≤ a / (c * m + UH + k * u₀) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 < c * m + UH := by nlinarith
  have h2 : 0 < c * m + UH + k * u₀ := by nlinarith
  have h3 : 0 < c + u₀ := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h1) h2]
  have hku : (k : ℝ) * u₀ ≤ m * u₀ := mul_le_mul_of_nonneg_right hk' hu₀
  have : c * (c * m + UH + k * u₀) ≤ (c + u₀) * (c * m + UH) := by
    nlinarith [mul_nonneg hu₀ hUH, mul_le_mul_of_nonneg_left hku hc.le]
  have := mul_le_mul_of_nonneg_left this ha
  nlinarith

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
  have hN' : (0 : ℝ) < ((NH + NA : ℕ) : ℝ) := by exact_mod_cast hN
  refine ⟨room_level_attained m _ c u₀ a u hc hu hu₀ hm0 hm hN', ?_⟩
  have hK := capDen_pos m c u hc hu hm0
  have hrec := identities_records_le u adv u₀ hadv
  have h3 : 0 < ((NH + NA : ℕ) : ℝ) * (c + u₀) := mul_pos hN' (by linarith)
  exact div_le_div_of_nonneg_left ha (by linarith) (by linarith)

/-- **Proposition 11.8(2), the adversary's identities at most `m` in all.** If `k + N_A ≤ m`, the level of part 2 is
at least `a/(X + m·(c + u₀))` with `X = c·m + U_H + N_H·(c + u₀)`. -/
theorem identities_room_m (c u₀ UH a : ℝ) (m k NH NA : ℕ) (hc : 0 < c) (hu₀ : 0 ≤ u₀) (hUH : 0 ≤ UH)
    (ha : 0 ≤ a) (hm : 1 ≤ m) (hkN : k + NA ≤ m) :
    a / (c * m + UH + NH * (c + u₀) + m * (c + u₀))
      ≤ a / (c * m + UH + k * u₀ + ((NH + NA : ℕ) : ℝ) * (c + u₀)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkN' : (k : ℝ) + NA ≤ m := by exact_mod_cast hkN
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hNH : (0 : ℝ) ≤ NH := Nat.cast_nonneg NH
  have hNA : (0 : ℝ) ≤ NA := Nat.cast_nonneg NA
  push_cast
  have hpos : 0 < c * m + UH + k * u₀ + (NH + NA) * (c + u₀) := by
    nlinarith [mul_nonneg hk0 hu₀, mul_nonneg (add_nonneg hNH hNA) (add_nonneg hc.le hu₀)]
  apply div_le_div_of_nonneg_left ha hpos
  have h1 := mul_le_mul_of_nonneg_right hkN' (add_nonneg hc.le hu₀)
  nlinarith [mul_nonneg hk0 hc.le]

/-- **Proposition 11.8(2), the ratio.** With `X ≥ c·m`, `c > 0`, `u₀ ≥ 0`, `m ≥ 1` and `a ≥ 0`, the level
`a/(X + m·(c + u₀))` is at least `c/(2c + u₀)` times `a/X`, the level without the adversary's identities. -/
theorem identities_room_ratio (c u₀ X a : ℝ) (m : ℕ) (hc : 0 < c) (hu₀ : 0 ≤ u₀) (hm : 1 ≤ m) (ha : 0 ≤ a)
    (hX : c * m ≤ X) :
    c / (2 * c + u₀) * (a / X) ≤ a / (X + m * (c + u₀)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hX0 : 0 < X := by nlinarith
  have h2 : 0 < 2 * c + u₀ := by linarith
  have h3 : 0 < X + m * (c + u₀) := by nlinarith
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h2 hX0) h3]
  have h4 := mul_le_mul_of_nonneg_right hX (add_nonneg hc.le hu₀)
  have : c * (X + m * (c + u₀)) ≤ (2 * c + u₀) * X := by nlinarith
  have := mul_le_mul_of_nonneg_left this ha
  nlinarith

/-- **Proposition 11.8(3), the kernel's units.** In the units of `Veil.Kernel` (the cost `capCost` of a common cap,
`K(θ) = c·m·θ + Σ_p u_p·min(D_p, θ)`), with `U = Σ_p u_p`, `D̄ = max_p D_p` and natural division, the cap
`θ₀ = min(D̄, ⌊a/(c·m + U)⌋)` passes the kernel's check `K(θ₀) ≤ a`. -/
theorem identities_kernel_fits {n : ℕ} (P : Kernel.Params n) (a : ℕ) (D : Fin n → ℕ) :
    Kernel.capCost P (min (Finset.univ.sup D) (a / (P.c * P.m + ∑ p, P.u p))) D ≤ a := by
  set θ₀ := min (Finset.univ.sup D) (a / (P.c * P.m + ∑ p, P.u p))
  have h1 : Kernel.capCost P θ₀ D ≤ (P.c * P.m + ∑ p, P.u p) * θ₀ := by
    unfold Kernel.capCost
    rw [add_mul, Finset.sum_mul]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (min_le_right _ _)) _
  have h2 : (P.c * P.m + ∑ p, P.u p) * θ₀ ≤ (P.c * P.m + ∑ p, P.u p) * (a / (P.c * P.m + ∑ p, P.u p)) :=
    Nat.mul_le_mul_left _ (min_le_right _ _)
  exact h1.trans (h2.trans (Nat.mul_div_le a _))

/-- **Proposition 11.8(3), the cap owed.** If `θ_K ≤ D̄` is the largest cap at most `D̄` that passes the kernel's
check (Proposition 12.16), then `θ_K ≥ min(D̄, ⌊a/(c·m + U)⌋)`. -/
theorem identities_kernel_owed {n : ℕ} (P : Kernel.Params n) (a θK : ℕ) (D : Fin n → ℕ)
    (hmax : ∀ θ, θ ≤ Finset.univ.sup D → Kernel.capCost P θ D ≤ a → θ ≤ θK) :
    min (Finset.univ.sup D) (a / (P.c * P.m + ∑ p, P.u p)) ≤ θK := by
  exact hmax _ (min_le_left _ _) (identities_kernel_fits P a D)

/-- **Section 11, the worked ratio.** At `c = 3.35 × 10⁻⁵` and `u₀ = 10⁻⁵`, `c/(c + u₀) = 67/87 ≈ 0.770`. -/
theorem identities_worked_ratio :
    (335 / 10 ^ 7 : ℝ) / (335 / 10 ^ 7 + 1 / 10 ^ 5) = 67 / 87 ∧ |(67 / 87 : ℝ) - 0.770| ≤ 5 / 10 ^ 4 := by
  constructor <;> norm_num [abs_le]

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
  constructor
  · refine le_trans (he.2 e' he'.1) ?_
    exact riskHazard_mono m g g ib ib lam lam' u u uo uo D e' hg le_rfl hib le_rfl hlam0 hll (fun _ => le_rfl)
      huo (fun _ => le_rfl) (fun p => (he'.1 p).1) (fun p => (he'.1 p).2)
  · refine le_trans (he'.2 e₁ he₁.1) ?_
    exact riskHazard_mono m g g ib ib lam' (fun _ => 1) u u uo uo D e₁ hg le_rfl hib le_rfl
      (fun p => (hlam0 p).trans (hll p)) hl1 (fun _ => le_rfl) huo (fun _ => le_rfl)
      (fun p => (he₁.1 p).1) (fun p => (he₁.1 p).2)

/-- (helper) Proposition 11.9(b) at one plan: for every plan `0 ≤ e ≤ D`, `H_{λ'}(e) − H_λ(e)` is at most
`γ·Top_m((λ' − λ)∘D) + Σ_p (λ'_p − λ_p)·u°_p·D_p`. -/
theorem outside_share_rise_at_plan (m : ℕ) (g ib : ℝ) (lam lam' u uo D e : ι → ℝ) (hg : 0 ≤ g)
    (hll : ∀ p, lam p ≤ lam' p) (huo : ∀ p, 0 ≤ uo p) (he0 : ∀ p, 0 ≤ e p) :
    riskHazard m g ib lam' u uo D e - riskHazard m g ib lam u uo D e
      ≤ g * topSum m (fun p => (lam' p - lam p) * D p) + ∑ p, (lam' p - lam p) * uo p * D p := by
  unfold riskHazard
  have hv : (fun p => g * (ib * e p + lam' p * (D p - e p)))
      = fun p => g * (ib * e p + lam p * (D p - e p)) + g * ((lam' p - lam p) * (D p - e p)) := by
    funext p; ring
  rw [hv]
  have h1 := topSum_add_le m (fun p => g * (ib * e p + lam p * (D p - e p)))
    (fun p => g * ((lam' p - lam p) * (D p - e p)))
  have h2 : topSum m (fun p => g * ((lam' p - lam p) * (D p - e p))) ≤ g * topSum m (fun p => (lam' p - lam p) * D p) := by
    rw [topSum_smul m _ g hg]
    exact mul_le_mul_of_nonneg_left (topSum_mono m _ _ fun p =>
      mul_le_mul_of_nonneg_left (by linarith [he0 p]) (sub_nonneg.2 (hll p))) hg
  have h3 : ∑ p, (u p * e p + lam' p * uo p * (D p - e p)) - ∑ p, (u p * e p + lam p * uo p * (D p - e p))
      ≤ ∑ p, (lam' p - lam p) * uo p * D p := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p _ => by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hll p)) (huo p)) (he0 p)]
  linarith

/-- **Proposition 11.9(b).** Under the premises of (a), with `e` a least plan at `λ` and `e'` one at `λ'`:
`H*(λ') − H*(λ) ≤ γ·Top_m((λ' − λ)∘D) + Σ_p (λ'_p − λ_p)·u°_p·D_p`. -/
theorem outside_share_rise (m : ℕ) (g ib : ℝ) (lam lam' u uo D e e' : ι → ℝ) (hg : 0 ≤ g)
    (hll : ∀ p, lam p ≤ lam' p) (huo : ∀ p, 0 ≤ uo p)
    (he : LeastPlan m g ib lam u uo D e) (he' : LeastPlan m g ib lam' u uo D e') :
    riskHazard m g ib lam' u uo D e' - riskHazard m g ib lam u uo D e
      ≤ g * topSum m (fun p => (lam' p - lam p) * D p) + ∑ p, (lam' p - lam p) * uo p * D p := by
  have h1 := he'.2 e he.1
  have h2 := outside_share_rise_at_plan m g ib lam lam' u uo D e hg hll huo (fun p => (he.1 p).1)
  linarith

/-- **Proposition 11.9(c), the step.** A nonnegative vector that is zero outside a set `S` of at most `m` parties,
`m ≤ n`, has `Top_m` equal to its sum. -/
theorem outside_share_topSum_support (m : ℕ) (v : ι → ℝ) (S : Finset ι) (hS : S.card ≤ m)
    (hm : m ≤ Fintype.card ι) (hv0 : ∀ p, 0 ≤ v p) (hvS : ∀ p, p ∉ S → v p = 0) :
    topSum m v = ∑ p ∈ S, v p := by
  have hsum : ∑ p, v p = ∑ p ∈ S, v p :=
    (Finset.sum_subset (Finset.subset_univ S) fun p _ hp => hvS p hp).symm
  apply le_antisymm
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m v hm
    rw [← hAe, ← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun p _ _ => hv0 p
  · obtain ⟨B, hSB, hBS, hBcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS (by simpa using hm)
    have h := le_topSum m v B hBcard
    have : ∑ p ∈ S, v p ≤ ∑ p ∈ B, v p := Finset.sum_le_sum_of_subset_of_nonneg hSB fun p _ _ => hv0 p
    linarith

/-- **Proposition 11.9(c).** If the shares move only for a set `S` of at most `m ≤ n` parties, the least hazard rises
by at most `Σ_{p ∈ S} (λ'_p − λ_p)·(γ + u°_p)·D_p` (demands `D ≥ 0`). -/
theorem outside_share_rise_support (m : ℕ) (g ib : ℝ) (lam lam' u uo D e e' : ι → ℝ) (S : Finset ι)
    (hS : S.card ≤ m) (hm : m ≤ Fintype.card ι) (hg : 0 ≤ g) (hll : ∀ p, lam p ≤ lam' p)
    (huo : ∀ p, 0 ≤ uo p) (hD : ∀ p, 0 ≤ D p) (hout : ∀ p, p ∉ S → lam' p = lam p)
    (he : LeastPlan m g ib lam u uo D e) (he' : LeastPlan m g ib lam' u uo D e') :
    riskHazard m g ib lam' u uo D e' - riskHazard m g ib lam u uo D e
      ≤ ∑ p ∈ S, (lam' p - lam p) * (g + uo p) * D p := by
  have h := outside_share_rise m g ib lam lam' u uo D e e' hg hll huo he he'
  have ht := outside_share_topSum_support m (fun p => (lam' p - lam p) * D p) S hS hm
    (fun p => mul_nonneg (sub_nonneg.2 (hll p)) (hD p)) (fun p hp => by simp [hout p hp])
  have hs : ∑ p, (lam' p - lam p) * uo p * D p = ∑ p ∈ S, (lam' p - lam p) * uo p * D p :=
    (Finset.sum_subset (Finset.subset_univ S) fun p _ hp => by simp [hout p hp]).symm
  rw [ht, hs, Finset.mul_sum, ← Finset.sum_add_distrib] at h
  calc _ ≤ _ := h
    _ = ∑ p ∈ S, (lam' p - lam p) * (g + uo p) * D p := Finset.sum_congr rfl fun p _ => by ring

/-- **Proposition 11.9(d), the pooled share.** Refused work `r_p ≥ 0` with `Σ r > 0`, shares `λ_p ≥ 0`, a pooled
bound `λ̄ ≥ Σ_p λ_p r_p / Σ_p r_p`, and `φ̄ < 1` with `φ̄·Σ r ≥ Top_m(r)`. If the adversary holds at most `m` parties
(`adv`, `|adv| ≤ m ≤ n`), the honest parties' share averaged over their refused work is at most `λ̄/(1 − φ̄)`. -/
theorem outside_share_pooled (m : ℕ) (r lam : ι → ℝ) (adv : Finset ι) (lamBar phi : ℝ) (hr : ∀ p, 0 ≤ r p)
    (hlam : ∀ p, 0 ≤ lam p) (hphi : phi < 1) (hm : m ≤ Fintype.card ι) (hadv : adv.card ≤ m)
    (hrpos : 0 < ∑ p, r p) (hpool : ∑ p, lam p * r p ≤ lamBar * ∑ p, r p)
    (htop : topSum m r ≤ phi * ∑ p, r p) :
    (∑ p ∈ Finset.univ.filter (fun p => p ∉ adv), lam p * r p) /
        (∑ p ∈ Finset.univ.filter (fun p => p ∉ adv), r p) ≤ lamBar / (1 - phi) := by
  obtain ⟨B, hAB, _, hBcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ adv) hadv (by simpa using hm)
  have hadvB : ∑ p ∈ adv, r p ≤ ∑ p ∈ B, r p := Finset.sum_le_sum_of_subset_of_nonneg hAB fun p _ _ => hr p
  have hBtop := le_topSum m r B hBcard
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p ∈ adv) r
  have hf : Finset.univ.filter (fun p => p ∈ adv) = adv := by ext p; simp
  rw [hf] at hsplit
  have hH : (1 - phi) * ∑ p, r p ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ adv), r p := by linarith
  have hHpos : 0 < ∑ p ∈ Finset.univ.filter (fun p => p ∉ adv), r p := by nlinarith
  have hnum : ∑ p ∈ Finset.univ.filter (fun p => p ∉ adv), lam p * r p ≤ ∑ p, lam p * r p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => mul_nonneg (hlam p) (hr p)
  have hnum0 : 0 ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ adv), lam p * r p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hlam p) (hr p)
  have h1p : 0 < 1 - phi := by linarith
  rw [div_le_div_iff₀ hHpos h1p]
  have hlb : 0 ≤ lamBar := by
    have : 0 ≤ ∑ p, lam p * r p := Finset.sum_nonneg fun p _ => mul_nonneg (hlam p) (hr p)
    by_contra h
    push Not at h
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hH hlb]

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
  have hf : advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q)
      = fun p => advVec g io lam e r p + reviewDelta g io j ij' i2 lam e z p :=
    funext fun p => retained_delta_eq g io j ij' i2 lam e z r p
  have hzp : ∀ p, 0 ≤ ∑ i, z i p := fun p => Finset.sum_nonneg fun i _ => hz i p
  have hown := own_delay_le u uo dl dlbar (fun p => ∑ i, z i p) hzp hdl0 hdl
  rw [hf]
  refine ⟨by linarith, fun hu hd => ?_⟩
  subst hd
  have : ∑ p, (uo p - u p) * dl p * ∑ i, z i p = ∑ p, max (uo p - u p) 0 * dl p * ∑ i, z i p :=
    Finset.sum_congr rfl fun p _ => by rw [max_eq_left (sub_nonneg.2 (hu p))]
  linarith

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
  intro G HD HO
  have h1 := retained_review_le m g io j ij' i2 lam iz e z r hg hz hload hiz
  have hzp : ∀ p, 0 ≤ ∑ i, z i p := fun p => Finset.sum_nonneg fun i _ => hz i p
  have hown := own_delay_le u uo dl dlbar (fun p => ∑ i, z i p) hzp hdl0 hdl
  unfold retainedBound at h1
  have hle : (Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q)
        (fun q => r q + ∑ i, z i q)) + (O + ∑ p, (uo p - u p) * dl p * ∑ i, z i p) + reach)
        - (Veil.topSum m (advVec g io lam e r) + O) ≤ HD + HO - G := by
    simp only [G, HD, HO]
    linarith
  exact ⟨hle, fun h => by linarith⟩

/-- **Proposition 13.4(b), the second bound, with the own hazard and the reach.** The change plus the reach is at
most `Top_m(Δ) + Σ_p (u°_p − u_p)^+·Δλ̄_{H,p}·z_p + reach`. -/
theorem reach_review_delta_le (m : ℕ) (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam : ℝ)
    (e z : C → ι → ℝ) (r u uo dl dlbar : ι → ℝ) (O reach : ℝ) (hz : ∀ i p, 0 ≤ z i p)
    (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p) :
    (Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
        + (O + ∑ p, (uo p - u p) * dl p * ∑ i, z i p) + reach) - (Veil.topSum m (advVec g io lam e r) + O)
      ≤ Veil.topSum m (reviewDelta g io j ij' i2 lam e z) + ∑ p, max (uo p - u p) 0 * dlbar p * ∑ i, z i p
        + reach := by
  have h1 := retained_delta_le m g io j ij' i2 lam e z r
  have hzp : ∀ p, 0 ≤ ∑ i, z i p := fun p => Finset.sum_nonneg fun i _ => hz i p
  have hown := own_delay_le u uo dl dlbar (fun p => ∑ i, z i p) hzp hdl0 hdl
  linarith

/-- **Proposition 13.4(c), the identity rearranged.** On a delayed unit of class `j`,
`−(ῑ_j − ῑ'_j)(e − z) + (λ̄_A − ῑ_j)z = −(ῑ_j − ῑ'_j)e + (λ̄_A − ῑ'_j)z`: counting the gain on all of `e` is the same
change exactly when the delayed unit is charged from the new bound, whose coefficient `λ̄_A − ῑ'_j` exceeds the old
one by `ῑ_j − ῑ'_j`. -/
theorem reach_identity_rearranged (g io inew lam e z : ℝ) :
    g * (-(io - inew) * (e - z) + (lam - io) * z) = g * (-(io - inew) * e + (lam - inew) * z) ∧
      (lam - inew) - (lam - io) = io - inew := by
  constructor <;> ring

/-- **Proposition 13.4(c), the positive part.** With `ῑ'_j ≤ ῑ_j`, the positive part that `H_D` charges per delayed
unit is more from the new bound than from the old by at most `ῑ_j − ῑ'_j`, and by exactly that when `λ̄_A ≥ ῑ_j`. -/
theorem reach_positive_part (io inew lam : ℝ) (h : inew ≤ io) :
    max (lam - inew) 0 - max (lam - io) 0 ≤ io - inew ∧
      (io ≤ lam → max (lam - inew) 0 - max (lam - io) 0 = io - inew) := by
  constructor
  · rcases le_total 0 (lam - io) with h1 | h1
    · rw [max_eq_left h1, max_eq_left (by linarith)]; linarith
    · rw [max_eq_right h1]
      rcases le_total 0 (lam - inew) with h2 | h2
      · rw [max_eq_left h2]; linarith
      · rw [max_eq_right h2]; linarith
  · intro hl
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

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
  intro uo G HD HO
  refine ⟨fun p => by simp [uo], ?_⟩
  have hG : G gam = gam * G 1 := by
    simp only [G, one_mul]
    have e1 : (fun p => gam * w p - gam * y p) = fun p => gam * (w p - y p) := by funext p; ring
    rw [e1, topSum_smul m w gam hgam.le, topSum_smul m _ gam hgam.le]
    ring
  have hD : HD gam = gam * HD 1 := by
    simp only [HD, one_mul, mul_one, add_sub_cancel_left]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [max_eq_left hgam.le, max_eq_left zero_le_one]
      ring
  have hO : HO gam = gam * HO 1 := by simp only [HO]; ring
  rw [hG, hD, hO, ← mul_add]
  exact mul_lt_mul_iff_of_pos_left hgam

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
  refine Veil.Spillover.class_wait_le aH aM cH cM (fun j => cLS j + (cHS j - cH j)) QH QM Y0H Y1H Y0 Y1 Ωc T b hQH0 hQM0 hQH hQM
    hQHnn hQMnn haM hcM harrH harrM (fun s t hst h0 hb => ?_) (fun s t hst h0 hb => ?_) hΩ0 hR hY1
  · have := hserv s t hst h0 hb
    have e : ∑ j ∈ Finset.Ico s t, (cH j + cM j + (cLS j + (cHS j - cH j)))
        = ∑ j ∈ Finset.Ico s t, (cHS j + cM j + cLS j) := Finset.sum_congr rfl fun j _ => by ring
    rw [e]; exact this
  · have h1 := hblock s t hst h0 hb
    have h2 : ∑ j ∈ Finset.Ico s t, (cHS j - cH j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => sub_nonpos.2 (hcHS j)
    rw [Finset.sum_add_distrib]
    linarith

/-- **Admission tests every class (after Proposition 13.5).** The wait bound of part 1 for class `c`,
`(Ω·T + b + Y0H)/(Ω − Y1H) + Y0/(Ω − Y1H)`, never falls when the earlier classes' burst `Y0H` or rate `Y1H` rises
(with `Ω − Y1H' > 0`, `Ω·T + b + Y0H ≥ 0`, `Y0 ≥ 0`), and rises strictly with the burst: work served earlier
lengthens the wait of every class after it. -/
theorem admission_every_class_mono (Ω T b Y0H Y0H' Y1H Y1H' Y0 : ℝ) (hY0H : Y0H ≤ Y0H') (hY1H : Y1H ≤ Y1H')
    (hR : 0 < Ω - Y1H') (hnum : 0 ≤ Ω * T + b + Y0H) (hY0 : 0 ≤ Y0) :
    (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) ≤ (Ω * T + b + Y0H') / (Ω - Y1H') + Y0 / (Ω - Y1H') ∧
      (Y0H < Y0H' → (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H)
        < (Ω * T + b + Y0H') / (Ω - Y1H') + Y0 / (Ω - Y1H')) := by
  have hR0 : 0 < Ω - Y1H := by linarith
  have hRR : Ω - Y1H' ≤ Ω - Y1H := by linarith
  rw [← add_div, ← add_div]
  have hn : 0 ≤ Ω * T + b + Y0H + Y0 := by linarith
  have h1 : (Ω * T + b + Y0H + Y0) / (Ω - Y1H) ≤ (Ω * T + b + Y0H + Y0) / (Ω - Y1H') :=
    div_le_div_of_nonneg_left hn hR hRR
  constructor
  · exact h1.trans (div_le_div_of_nonneg_right (by linarith) hR.le)
  · intro h
    exact h1.trans_lt (div_lt_div_of_pos_right (by linarith) hR)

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
  intro ρ io U θ XA G1 DA lost
  simp only [ρ, io, U, θ, XA, G1, DA, lost]
  norm_num [abs_le]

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

/-- (helper) One event keeps every active obligation with a live owner. -/
theorem change_control_step {P I D : Type} (S : Clocked P I D) (e : CEvent P I D)
    (hv : e.Valid S) (hown : ∀ i, S.active i → S.reg.owner i ∈ S.reg.live) :
    ∀ i, (e.apply S).active i → (e.apply S).reg.owner i ∈ (e.apply S).reg.live := by
  intro i hi
  cases e with
  | change c =>
    have hi' : S.active i := hi
    have ho := hown i hi'
    cases c with
    | merge E n =>
      show (if S.reg.owner i ∈ E then n else S.reg.owner i) ∈ insert n (S.reg.live \ E)
      by_cases h : S.reg.owner i ∈ E
      · simp only [h, ite_true]; exact Finset.mem_insert_self _ _
      · simp only [h, ite_false]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ho, h⟩)
    | fork s n d => exact Finset.mem_insert_of_mem ho
    | enter n d => exact Finset.mem_insert_of_mem ho
  | tick =>
    have hi' : S.active i := by
      rcases hi with h | h
      · exact Or.inl h
      · exact Or.inr (by have h' : S.clock + 1 < S.due i := h; omega)
    exact hown i hi'
  | resolve j =>
    have hi' : S.active i := by
      rcases hi with h | h
      · left
        simp only [CEvent.apply] at h
        by_cases hij : i = j
        · subst hij; simp at h
        · rwa [Function.update_of_ne hij] at h
      · exact Or.inr h
    exact hown i hi'
  | exit p =>
    have hi' : S.active i := hi
    have hne : S.reg.owner i ≠ p := fun h => hv i h hi'
    exact Finset.mem_erase.mpr ⟨hne, hown i hi'⟩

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
  intro S
  induction es generalizing S₀ with
  | nil => exact ⟨rfl, rfl, le_rfl, fun i h _ => h, fun h => h⟩
  | cons e es ih =>
    obtain ⟨hv, hrest⟩ := hval
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (e.apply S₀) hrest
    have ea : (e.apply S₀).reg.amt = S₀.reg.amt := by
      cases e with
      | change c => cases c <;> rfl
      | tick => rfl
      | resolve j => rfl
      | exit p => rfl
    have ed : (e.apply S₀).due = S₀.due := by cases e <;> rfl
    have ec : S₀.clock ≤ (e.apply S₀).clock := by
      cases e with
      | tick => exact Nat.le_succ _
      | change c => exact le_rfl
      | resolve j => exact le_rfl
      | exit p => exact le_rfl
    refine ⟨h1.trans ea, h2.trans ed, ec.trans h3, fun i hi hnr => ?_, fun hown =>
      h5 (change_control_step S₀ e hv hown)⟩
    refine h4 i ?_ (fun j hj => hnr j (List.mem_cons_of_mem _ hj))
    cases e with
    | resolve j =>
      have hji : j ≠ i := hnr j List.mem_cons_self
      show Function.update S₀.isOpen j false i = true
      rw [Function.update_of_ne hji.symm]; exact hi
    | change c => exact hi
    | tick => exact hi
    | exit p => exact hi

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
  refine ⟨le_rfl, Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right _ _))
    fun t _ _ => hh t, fun ⟨t, hrt, htT, hpos⟩ => ?_⟩
  have hsub : Finset.range (min r T) ⊆ Finset.range T := Finset.range_mono (min_le_right _ _)
  have hnot : t ∉ Finset.range (min r T) := by simp; omega
  have hmem : t ∈ Finset.range T := Finset.mem_range.mpr htT
  have := Finset.sum_lt_sum_of_subset hsub hmem hnot hpos fun j _ _ => hh j
  exact this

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
  have hsub : {ω | ∃ t, 34 ≤ ∑ i, held t i ω + room t ω + x t ω} ⊆ {ω | ∃ t, 0 < x t ω} := by
    rintro ω ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h6 : ∑ i, held t i ω ≤ 30 := by
      have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hcap t i ω
      simpa using this
    have := hroom t ω
    omega
  refine ⟨hsub, MeasureTheory.measure_mono hsub, fun hfull => ?_⟩
  have heq : {ω | ∃ t, 34 ≤ ∑ i, held t i ω + room t ω + x t ω} = {ω | ∃ t, 0 < x t ω} := by
    refine le_antisymm hsub fun ω hω => ?_
    obtain ⟨t, h5, h2, hx⟩ := hfull ω hω
    refine ⟨t, ?_⟩
    have : ∑ i, held t i ω = 30 := by simp [h5]
    omega
  rw [heq]

end Service

end Veil.Rest
