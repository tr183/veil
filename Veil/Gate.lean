/-
veil: what a gate can enforce (V0). PROOFS, 4 December 2026.
The statements are those of statements/Gate_Statements.lean, word for word.
Model: a route is the list of visits an attempt makes before its effect. At each visit the gate sees an observation,
and a refusal there stops the effect only if the visit is veto-capable. A public gate is a function of the
observation; a randomized public gate is a finite mixture of public gates. Re-derived, in this model, from the gate
theorem and the bypass bound of an outside AI-built package (ChatGPT, "Governing AI at Enforceable Bottlenecks",
4 December 2026).
-/
import Mathlib

open scoped BigOperators

namespace Veil

noncomputable section

/-- A visit: what the gate observes there, and whether a refusal there can still stop the effect. -/
structure Visit (O : Type) where
  obs : O
  veto : Bool
  deriving DecidableEq

variable {O : Type}

/-- A route passes the public gate `g` when every veto-capable visit on it is permitted. A route with no veto-capable
visit passes every gate. -/
def passes (g : O → Bool) (r : List (Visit O)) : Bool :=
  r.all fun v => !v.veto || g v.obs

/-- A route is vetoable when some visit on it is veto-capable. -/
def vetoable (r : List (Visit O)) : Bool :=
  r.any fun v => v.veto

/-- The minimal gate for the family `good`: it permits exactly the observations seen at veto-capable visits of
routes in `good`. -/
def minimalGate [DecidableEq O] (good : Finset (List (Visit O))) (o : O) : Bool :=
  decide (∃ r ∈ good, ∃ v ∈ r, v.veto = true ∧ v.obs = o)

/-- The chance that the randomized public gate which uses gate `gs i` with weight `μ i` passes route `r`. -/
def passProb {ι : Type} [Fintype ι] (μ : ι → ℝ) (gs : ι → O → Bool) (r : List (Visit O)) : ℝ :=
  ∑ i, μ i * (if passes (gs i) r then 1 else 0)

/-- The mass that a randomized public gate lets through, when each route `r` of `routes` carries mass `w r`. -/
def massPassed {ι : Type} [Fintype ι] (routes : Finset (List (Visit O))) (w : List (Visit O) → ℝ) (μ : ι → ℝ)
    (gs : ι → O → Bool) : ℝ :=
  ∑ r ∈ routes, w r * passProb μ gs r

/-- Helper: a route passes `g` exactly when every veto-capable visit on it is permitted. -/
theorem passes_iff (g : O → Bool) (r : List (Visit O)) :
    passes g r = true ↔ ∀ v ∈ r, v.veto = true → g v.obs = true := by
  unfold passes
  rw [List.all_eq_true]
  constructor
  · intro h v hv hveto
    have := h v hv
    simpa [hveto] using this
  · intro h v hv
    cases hveto : v.veto
    · simp
    · simp [h v hv hveto]

/-- Helper: a route fails `g` exactly when some veto-capable visit on it is refused. -/
theorem passes_eq_false_iff (g : O → Bool) (r : List (Visit O)) :
    passes g r = false ↔ ∃ v ∈ r, v.veto = true ∧ g v.obs = false := by
  constructor
  · intro h
    by_contra hne
    have hp : passes g r = true := (passes_iff g r).2 fun v hv hveto => by
      cases hg : g v.obs
      · exact absurd ⟨v, hv, hveto, hg⟩ hne
      · rfl
    rw [h] at hp
    exact Bool.false_ne_true hp
  · rintro ⟨v, hv, hveto, hg⟩
    cases h : passes g r
    · rfl
    · have := (passes_iff g r).1 h v hv hveto
      rw [hg] at this
      exact absurd this Bool.false_ne_true

/-- Helper: what the minimal gate permits. -/
theorem minimalGate_eq_true [DecidableEq O] (good : Finset (List (Visit O))) (o : O) :
    minimalGate good o = true ↔ ∃ r ∈ good, ∃ v ∈ r, v.veto = true ∧ v.obs = o := by
  simp only [minimalGate, decide_eq_true_eq]

/-- Helper: a mixture with nonnegative weights passes a route with nonnegative chance. -/
theorem passProb_nonneg {ι : Type} [Fintype ι] (μ : ι → ℝ) (gs : ι → O → Bool) (hμ0 : ∀ i, 0 ≤ μ i)
    (r : List (Visit O)) : 0 ≤ passProb μ gs r :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hμ0 i) (by split_ifs <;> norm_num)

/-- Helper: a route with no veto-capable visit passes every gate. -/
theorem passes_of_not_vetoable (g : O → Bool) (r : List (Visit O)) (hr : vetoable r = false) :
    passes g r = true := by
  rw [passes_iff]
  intro v hv hveto
  have hvet : vetoable r = true := by
    unfold vetoable
    rw [List.any_eq_true]
    exact ⟨v, hv, hveto⟩
  rw [hr] at hvet
  exact absurd hvet Bool.false_ne_true

/-- Helper: such a route passes a mixture with chance equal to the total weight. -/
theorem passProb_of_not_vetoable {ι : Type} [Fintype ι] (μ : ι → ℝ) (gs : ι → O → Bool) (r : List (Visit O))
    (hr : vetoable r = false) : passProb μ gs r = ∑ i, μ i := by
  unfold passProb
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_left (passes_of_not_vetoable (gs i) r hr), mul_one]

/-- Helper: the mass let through on the two routes `[⟨o, true⟩]` and `[]`. -/
theorem massPassed_pair [DecidableEq O] {ι : Type} [Fintype ι] (o : O) (w : List (Visit O) → ℝ) (μ : ι → ℝ)
    (gs : ι → O → Bool) :
    massPassed ({[⟨o, true⟩], []} : Finset (List (Visit O))) w μ gs =
      w [⟨o, true⟩] * passProb μ gs [⟨o, true⟩] + w [] * passProb μ gs [] := by
  unfold massPassed
  exact Finset.sum_pair (List.cons_ne_nil _ _)

/-- **V0(a), what a public gate can enforce.** Some public gate passes every route of `good` and stops every route
of `bad` exactly when every route of `bad` has a veto-capable visit whose observation is seen at no veto-capable
visit of any route of `good`. -/
theorem gate_iff (good bad : Finset (List (Visit O))) :
    (∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ (∀ r ∈ bad, passes g r = false)) ↔
      ∀ r ∈ bad, ∃ v ∈ r, v.veto = true ∧ ¬ ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs := by
  classical
  constructor
  · rintro ⟨g, hgood, hbad⟩ r hr
    obtain ⟨v, hv, hveto, hg⟩ := (passes_eq_false_iff g r).1 (hbad r hr)
    refine ⟨v, hv, hveto, ?_⟩
    rintro ⟨r', hr', v', hv', hveto', hobs⟩
    have hp := (passes_iff g r').1 (hgood r' hr') v' hv' hveto'
    rw [hobs, hg] at hp
    exact Bool.false_ne_true hp
  · intro h
    refine ⟨minimalGate good, fun r hr => (passes_iff _ r).2 fun v hv hveto =>
      (minimalGate_eq_true good v.obs).2 ⟨r, hr, v, hv, hveto, rfl⟩, fun r hr => ?_⟩
    obtain ⟨v, hv, hveto, hnot⟩ := h r hr
    refine (passes_eq_false_iff _ r).2 ⟨v, hv, hveto, ?_⟩
    cases hm : minimalGate good v.obs
    · rfl
    · exact absurd ((minimalGate_eq_true good v.obs).1 hm) hnot

/-- **V0(a), mimicry.** A route each of whose veto-capable visits shows an observation that some route of `good`
shows at a veto-capable visit passes every public gate that passes all of `good`. -/
theorem mimic_passes (good : Finset (List (Visit O))) (g : O → Bool) (hg : ∀ r ∈ good, passes g r = true)
    (r : List (Visit O))
    (hmimic : ∀ v ∈ r, v.veto = true → ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs) :
    passes g r = true := by
  rw [passes_iff]
  intro v hv hveto
  obtain ⟨r', hr', v', hv', hveto', hobs⟩ := hmimic v hv hveto
  have hp := (passes_iff g r').1 (hg r' hr') v' hv' hveto'
  rwa [hobs] at hp

/-- **V0(a), the minimal gate serves.** The minimal gate passes every route of `good`. -/
theorem minimalGate_serves [DecidableEq O] (good : Finset (List (Visit O))) :
    ∀ r ∈ good, passes (minimalGate good) r = true := by
  intro r hr
  exact (passes_iff _ r).2 fun v hv hveto => (minimalGate_eq_true good v.obs).2 ⟨r, hr, v, hv, hveto, rfl⟩

/-- **V0(a), the minimal gate passes the fewest routes.** Every route that the minimal gate passes is passed by every
public gate that passes all routes of `good`. -/
theorem minimalGate_least [DecidableEq O] (good : Finset (List (Visit O))) (g : O → Bool)
    (hg : ∀ r ∈ good, passes g r = true) (r : List (Visit O)) (hr : passes (minimalGate good) r = true) :
    passes g r = true := by
  refine mimic_passes good g hg r fun v hv hveto => ?_
  exact (minimalGate_eq_true good v.obs).1 ((passes_iff _ r).1 hr v hv hveto)

/-- **V0(a), the least mass under full service.** For any masses `w ≥ 0` on `routes`, the minimal gate lets through
no more mass than any randomized public gate each of whose gates passes every route of `good`. -/
theorem minimalGate_least_mass [DecidableEq O] {ι : Type} [Fintype ι] (good routes : Finset (List (Visit O)))
    (w : List (Visit O) → ℝ) (hw : ∀ r ∈ routes, 0 ≤ w r) (μ : ι → ℝ) (gs : ι → O → Bool)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (hserve : ∀ i, ∀ r ∈ good, passes (gs i) r = true) :
    massPassed routes w (fun _ : Unit => (1 : ℝ)) (fun _ => minimalGate good) ≤ massPassed routes w μ gs := by
  unfold massPassed
  refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (hw r hr)
  have hL : passProb (fun _ : Unit => (1 : ℝ)) (fun _ => minimalGate good) r =
      if passes (minimalGate good) r then 1 else 0 := by
    simp [passProb]
  rw [hL]
  by_cases hm : passes (minimalGate good) r = true
  · rw [ite_eq_left hm, ← hμ1]
    unfold passProb
    refine Finset.sum_le_sum fun i _ => ?_
    exact le_of_eq (by rw [ite_eq_left (minimalGate_least good (gs i) (hserve i) r hm), mul_one])
  · rw [ite_eq_right hm]
    exact passProb_nonneg μ gs hμ0 r

/-- **V0(b), harm rides with service.** Let each route `r` of `routes` carry useful mass
`wU r` and harmful mass `wH r`, and let the harmful mass be at least `c` times the useful mass on every vetoable
route. Then every randomized public gate lets through at least the harmful mass on the routes with no veto-capable
visit, plus `c` times the useful mass it serves on vetoable routes. -/
theorem aliasing_bound {ι : Type} [Fintype ι] (routes : Finset (List (Visit O))) (wU wH : List (Visit O) → ℝ)
    (c : ℝ) (μ : ι → ℝ) (gs : ι → O → Bool) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (hratio : ∀ r ∈ routes, vetoable r = true → c * wU r ≤ wH r) :
    (∑ r ∈ routes.filter (fun r => vetoable r = false), wH r) +
        c * (massPassed routes wU μ gs - ∑ r ∈ routes.filter (fun r => vetoable r = false), wU r) ≤
      massPassed routes wH μ gs := by
  have hsplit : ∀ w : List (Visit O) → ℝ, massPassed routes w μ gs =
      ∑ r ∈ routes.filter (fun r => vetoable r = false), w r +
        ∑ r ∈ routes.filter (fun r => ¬ vetoable r = false), w r * passProb μ gs r := by
    intro w
    unfold massPassed
    rw [← Finset.sum_filter_add_sum_filter_not routes (fun r => vetoable r = false)]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [passProb_of_not_vetoable μ gs r (Finset.mem_filter.mp hr).2, hμ1, mul_one]
  have hV : c * ∑ r ∈ routes.filter (fun r => ¬ vetoable r = false), wU r * passProb μ gs r ≤
      ∑ r ∈ routes.filter (fun r => ¬ vetoable r = false), wH r * passProb μ gs r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hr
    have hvet : vetoable r = true := by
      cases h : vetoable r
      · exact absurd h hnot
      · rfl
    have hp := passProb_nonneg μ gs hμ0 r
    have hle := mul_le_mul_of_nonneg_right (hratio r hmem hvet) hp
    calc c * (wU r * passProb μ gs r) = c * wU r * passProb μ gs r := by ring
      _ ≤ wH r * passProb μ gs r := hle
  have key : c * (massPassed routes wU μ gs - ∑ r ∈ routes.filter (fun r => vetoable r = false), wU r) =
      c * ∑ r ∈ routes.filter (fun r => ¬ vetoable r = false), wU r * passProb μ gs r := by
    rw [hsplit wU]; ring
  rw [key, hsplit wH]
  linarith

/-- **V0(b), the shared observation.** One route, a single veto-capable visit with observation `o`, carries useful
mass `α > 0` and harmful mass `γ' ≥ 0`; the empty route (an attempt that meets no veto) carries harmful mass `β`.
Let `s ∈ [0, α]`. Every randomized public gate that serves useful mass at least `s` lets through harmful mass at least
`β + γ's/α`; and the mixture that opens everywhere with weight `s/α` and closes everywhere otherwise serves exactly
`s` and lets through exactly `β + γ's/α`. -/
theorem shared_observation_frontier [DecidableEq O] (o : O) (α γ' β s : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ')
    (hs0 : 0 ≤ s) (hs : s ≤ α) :
    let routes : Finset (List (Visit O)) := {[⟨o, true⟩], []}
    let wU : List (Visit O) → ℝ := fun r => if r = [] then 0 else α
    let wH : List (Visit O) → ℝ := fun r => if r = [] then β else γ'
    (∀ (ι : Type) [Fintype ι] (μ : ι → ℝ) (gs : ι → O → Bool), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
        s ≤ massPassed routes wU μ gs → β + γ' * s / α ≤ massPassed routes wH μ gs) ∧
      (0 ≤ s / α ∧ s / α ≤ 1 ∧
        massPassed routes wU (fun b : Bool => if b then s / α else 1 - s / α) (fun b _ => b) = s ∧
        massPassed routes wH (fun b : Bool => if b then s / α else 1 - s / α) (fun b _ => b) =
          β + γ' * s / α) := by
  intro routes wU wH
  have hwU1 : wU [⟨o, true⟩] = α := ite_eq_right (List.cons_ne_nil _ _)
  have hwU0 : wU [] = 0 := ite_eq_left rfl
  have hwH1 : wH [⟨o, true⟩] = γ' := ite_eq_right (List.cons_ne_nil _ _)
  have hwH0 : wH [] = β := ite_eq_left rfl
  have hmass : ∀ (w : List (Visit O) → ℝ) {ι : Type} [Fintype ι] (μ : ι → ℝ) (gs : ι → O → Bool),
      massPassed routes w μ gs = w [⟨o, true⟩] * passProb μ gs [⟨o, true⟩] + w [] * passProb μ gs [] := by
    intro w ι _ μ gs
    exact massPassed_pair o w μ gs
  have hp1 : passProb (fun b : Bool => if b then s / α else 1 - s / α) (fun b (_ : O) => b) [⟨o, true⟩] = s / α := by
    simp [passProb, passes]
  have hp0 : passProb (fun b : Bool => if b then s / α else 1 - s / α) (fun b (_ : O) => b) ([] : List (Visit O)) = 1 := by
    rw [passProb_of_not_vetoable _ _ [] rfl, Fintype.sum_bool]
    simp
  refine ⟨?_, div_nonneg hs0 hα.le, ?_, ?_, ?_⟩
  · intro ι _ μ gs hμ0 hμ1 hserve
    rw [hmass, hwU1, hwU0, passProb_of_not_vetoable μ gs [] rfl, hμ1] at hserve
    rw [hmass, hwH1, hwH0, passProb_of_not_vetoable μ gs [] rfl, hμ1]
    have hPs : s / α ≤ passProb μ gs [⟨o, true⟩] := by
      rw [div_le_iff₀ hα]
      linarith
    have hγs : γ' * s / α ≤ γ' * passProb μ gs [⟨o, true⟩] := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hPs hγ
    linarith
  · rw [div_le_iff₀ hα]
    linarith
  · rw [hmass, hwU1, hwU0, hp1, hp0]
    field_simp
    ring
  · rw [hmass, hwH1, hwH0, hp1, hp0]
    ring

end

end Veil
