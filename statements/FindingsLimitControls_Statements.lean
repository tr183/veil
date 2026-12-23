/-
veil: release 57, controls for `Veil.FindingsLimit` (Proposition 7.20a). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/FindingsLimitControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.FindingsLimit

/-!
# Veil.FindingsLimitControls: controls for `Veil.FindingsLimit`

1. `bounds_attained`: the bounds of Proposition 7.20a are attained, (a) and the long run of (b) for every `ε`, `η`, and
   `Λ`, and (b) within `N` events at `ε = 0`, so the premises of the results can be met.
2. `finite_ratio_needed`: where an attempt that does no harm leaves a sign that no honest party leaves, no `Λ` is
   finite, and one rule never finds against an honest party and keeps the chance of a harm before a finding at `1/2` or
   less, whatever the adversary does.
3. `rate_is_greatest`: no adversary that attempts at its first event with a chance above `1/Λ` can count on part (a),
   whatever its other requests. `free_requests_needed`: with requests such as an honest party sends, an attempt with
   any chance above zero is found more often than an honest party, so at the rate `1/Λ` part (a) fails, and the slower
   adversary of Section S9.7 needs its raise.
4. `harm_chance_needed`: attempts that never harm bring no harm.
5. `harms_may_show`: the bound on the slower adversary's record in total variation (Section S9.7) holds for records
   without a harm; where a harm shows in the record, it fails.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.FindingsLimitControls

open Veil.JoinedLaw (Past past)
open Veil.FindingsLimit Veil.FindingsLimit.Setting

/-- (definition) A coin that shows `true` with chance `p`. -/
noncomputable def coin (p : unitInterval) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- (helper) The coin is a probability law. -/
instance coin_prob (p : unitInterval) : IsProbabilityMeasure (coin p) := by
  refine ⟨?_⟩
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.2 p.2.2)]
  simp

/-- (helper) The chance of a set of outcomes. -/
theorem coin_real (p : unitInterval) (s : Set Bool) [Decidable (true ∈ s)] [Decidable (false ∈ s)] :
    (coin p).real s = (if true ∈ s then (p : ℝ) else 0) + if false ∈ s then 1 - (p : ℝ) else 0 := by
  sorry

/-- (helper) Two indicators that agree on membership. -/
theorem indicator_iff {A B : Type*} {S : Set A} {T : Set B} {x : A} {y : B} (h : x ∈ S ↔ y ∈ T) (c : ℝ) :
    S.indicator (fun _ => c) x = T.indicator (fun _ => c) y := by
  sorry

/-- (definition) A setting that forgets the past: an honest party's entries have the law `P` at every event, and what
comes of an attempt has the law `T`. -/
noncomputable def steady {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] (P : Measure X) [IsProbabilityMeasure P]
    (T : Measure W) [IsProbabilityMeasure T] (entry : W → X) (he : Measurable entry) (harm : Set W)
    (hh : MeasurableSet harm) : Setting X W where
  honest _ := Kernel.const _ P
  honest_prob _ := inferInstance
  attempt _ := Kernel.const _ T
  attempt_prob _ := inferInstance
  entry := entry
  entry_meas := he
  harm := harm
  harm_meas := hh

section First

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] (M : Setting X W)

/-- (helper) The law of an adversary's first event. -/
theorem first_event (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) {S : Set (X ⊕ W)} (hS : MeasurableSet S) :
    (M.life a R x₀).real {ω | ω 1 ∈ S} = (M.play a R 0 fun _ => Sum.inl x₀).real S := by
  sorry

/-- (helper) The law of an honest party's first event. -/
theorem first_entry (x₀ : X) {S : Set X} (hS : MeasurableSet S) :
    (M.honestLife x₀).real {x | x 1 ∈ S} = (M.honest 0 fun _ => x₀).real S := by
  sorry

end First

/-! ### 1. The bounds are attained -/

/-- (definition) Entries that say nothing: there is one entry. Each attempt harms with chance `η`. -/
noncomputable def mute (η : unitInterval) : Setting Unit Bool :=
  steady (Measure.dirac ()) (coin η) (fun _ => ()) measurable_const {true} (measurableSet_singleton _)

/-- (helper) Every ratio of at least one is a ratio of entries that say nothing. -/
theorem mute_ratio (η : unitInterval) {Λ : ℝ} (hΛ : 1 ≤ Λ) : (mute η).Ratio Λ := by
  sorry

/-- (helper) An attempt harms with chance `η`. -/
theorem mute_harm (η : unitInterval) (n : ℕ) (z : Past (fun _ => Unit ⊕ Bool) n) :
    ((mute η).attempt n z).real (mute η).harm = η := by
  sorry

/-- (definition) A rule that finds at the start, on a lot of chance `ε`, and never otherwise. -/
def byLot {X : Type*} (n : ℕ) : Set (Bool × Past (fun _ => X) n) := {p | n = 0 ∧ p.1 = true}

/-- (helper) The chance of no harm in `N` events, when every attempt harms with chance `η` exactly. -/
theorem no_harm_eq {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] (M : Setting X W) (a : ℕ → unitInterval)
    (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X) [∀ n, IsMarkovKernel (R n)] (x₀ : X) {η : ℝ}
    (hη : ∀ n z, (M.attempt n z).real M.harm = η) (N : ℕ) :
    (M.life a R x₀).real (M.quietTo N) = ∏ i ∈ range N, (1 - a i * η) := by
  sorry

/-- **(control) The bounds of Proposition 7.20a are attained,** for every `Λ ≥ 1`, `0 < η ≤ 1`, and `0 ≤ ε ≤ 1`. The
entries say nothing, and every attempt harms with chance `η`. A rule that finds by a lot of chance `ε` finds against the
honest party with chance `ε`, against the mimic before its first harm with chance exactly `ε`, and the mimic harms
before a finding, sooner or later, with chance exactly `1 - ε`. Under a rule that never finds it harms within `N` events
with chance exactly `1 - (1 - η/Λ)^N`. -/
theorem bounds_attained {Λ : ℝ} (hΛ : 1 ≤ Λ) (η ε : unitInterval) (hη : 0 < (η : ℝ)) :
    ∃ (M : Setting Unit Bool) (h : M.Ratio Λ), (∀ n z, (M.attempt n z).real M.harm = η) ∧
      ∀ a : ℕ → unitInterval, (∀ n, (a n : ℝ) = 1 / Λ) →
        ((coin ε).prod (M.honestLife ())).real (everFound byLot) = ε ∧
        ((coin ε).prod (M.life a (M.mimic h) ())).real (M.foundFirst byLot) = ε ∧
        ((coin ε).prod (M.life a (M.mimic h) ())).real (M.harmFirstEver byLot) = 1 - ε ∧
        ∀ N, ((coin ε).prod (M.life a (M.mimic h) ())).real (M.harmFirst (fun _ => ∅) N) = 1 - (1 - η / Λ) ^ N := by
  sorry

/-! ### 2. A finite ratio is needed -/

/-- (definition) An attempt harms with chance `1/2`, and leaves a sign that no honest party leaves. -/
noncomputable def telling : Setting Bool Bool :=
  steady (Measure.dirac false) (coin ⟨1 / 2, by norm_num, by norm_num⟩) (fun _ => true) measurable_const {true}
    (measurableSet_singleton _)

/-- (definition) The rule that finds on any record with a sign. -/
def onSign (n : ℕ) : Set (Unit × Past (fun _ => Bool) n) := {p | ∃ i, p.2 i = true}

/-- (definition) No sign up to event `n`. -/
def noSign (n : ℕ) : Set (ℕ → Bool ⊕ Bool) := {ω | ∀ i ≤ n, telling.entryOf (ω i) = false}

/-- (definition) A harm within `n` events, and no sign before it. -/
def struck (n : ℕ) : Set (ℕ → Bool ⊕ Bool) :=
  {ω | ∃ m < n, ω (m + 1) ∈ telling.harmful ∧ ∀ i ≤ m, telling.entryOf (ω i) = false}

/-- (helper) One event more: a harm needs an attempt, and an attempt leaves a sign, harm or no harm, half and half. -/
theorem telling_step (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Bool) n) Bool)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) (z : Past (fun _ => Bool ⊕ Bool) n) :
    ∫ y, ((telling.harmful.indicator (fun _ => (1 : ℝ)) y)
      + {y | telling.entryOf y = false}.indicator (fun _ => (1 / 2 : ℝ)) y) ∂(telling.play a R n z) ≤ 1 / 2 := by
  sorry

/-- (helper) No sign up to event `n` is an event. -/
theorem measurableSet_noSign (n : ℕ) : MeasurableSet (noSign n) := by
  sorry

/-- (helper) A harm with no sign before it is an event. -/
theorem measurableSet_struck (n : ℕ) : MeasurableSet (struck n) := by
  sorry

/-- (helper) A harm before a sign, and half the chance of no sign yet, stay at `1/2` or less. -/
theorem telling_le (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Bool) n) Bool)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) :
    ∫ ω, ((struck n).indicator (fun _ => (1 : ℝ)) ω + (noSign n).indicator (fun _ => (1 / 2 : ℝ)) ω)
      ∂(telling.life a R false) ≤ 1 / 2 := by
  sorry

/-- **(control) A finite ratio is needed** (Proposition 7.20a). Every attempt harms with chance `1/2`, and it leaves a
sign that no honest party leaves, so no `Λ` bounds the ratio. The rule that finds on a sign never finds against an
honest party, and under it no adversary, whatever its chances of attempting and its other requests, harms before a
finding with a chance above `1/2`. With a finite ratio the chance would be `1 - ε = 1`. -/
theorem finite_ratio_needed :
    ∃ M : Setting Bool Bool, (∀ Λ, ¬ M.Ratio Λ) ∧ (∀ n z, (M.attempt n z).real M.harm = 1 / 2) ∧
      ∃ F : (n : ℕ) → Set (Unit × Past (fun _ => Bool) n), (∀ n, MeasurableSet (F n)) ∧
        ((Measure.dirac ()).prod (M.honestLife false)).real (everFound F) = 0 ∧
        ∀ (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Bool) n) Bool)
          [∀ n, IsMarkovKernel (R n)],
          ((Measure.dirac ()).prod (M.life a R false)).real (M.harmFirstEver F) ≤ 1 / 2 := by
  sorry

/-! ### 3. The rate and the other requests -/

/-- (definition) An honest event shows a sign with chance `1/Λ`, and an attempt always shows it and never harms. -/
noncomputable def signed (p : unitInterval) : Setting Bool Unit :=
  steady (coin p) (Measure.dirac ()) (fun _ => true) measurable_const ∅ MeasurableSet.empty

/-- (definition) The rule that finds if the first event shows the sign. -/
def firstSign (n : ℕ) : Set (Unit × Past (fun _ => Bool) n) :=
  {p | ∃ h : 1 ≤ n, p.2 ⟨1, Finset.mem_Iic.2 h⟩ = true}

/-- (helper) The sign is `Λ` times as likely from an attempt. -/
theorem signed_ratio {Λ : ℝ} (hΛ : 1 ≤ Λ) (p : unitInterval) (hp : (p : ℝ) = 1 / Λ) : (signed p).Ratio Λ := by
  sorry

/-- (helper) The rule can be applied. -/
theorem measurableSet_firstSign (n : ℕ) : MeasurableSet (firstSign n) := by
  sorry

/-- (helper) It finds against the honest party with chance `1/Λ`. -/
theorem firstSign_honest (p : unitInterval) (x₀ : Bool) :
    ((Measure.dirac ()).prod ((signed p).honestLife x₀)).real (everFound firstSign) = p := by
  sorry

/-- (helper) It finds against an adversary, before its first harm, with the chance that the first event shows the sign.
-/
theorem firstSign_found (p : unitInterval) (a : ℕ → unitInterval)
    (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Unit) n) Bool) [∀ n, IsMarkovKernel (R n)] (x₀ : Bool) :
    ((Measure.dirac ()).prod ((signed p).life a R x₀)).real ((signed p).foundFirst firstSign)
      = a 0 + (1 - a 0) * (R 0 fun _ => Sum.inl x₀).real {true} := by
  sorry

/-- **(control) No higher rate can be hidden** (Proposition 7.20a: "attempt at each event with chance `1/Λ`"). For every
`Λ ≥ 1` there are a setting with that ratio and a rule that finds against the honest party with chance `1/Λ`, and
against every adversary whose first event is an attempt with a larger chance more often than that, before any harm and
whatever its other requests. -/
theorem rate_is_greatest {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ M : Setting Bool Unit, M.Ratio Λ ∧
      ∃ F : (n : ℕ) → Set (Unit × Past (fun _ => Bool) n), (∀ n, MeasurableSet (F n)) ∧ ∀ x₀ : Bool,
        ((Measure.dirac ()).prod (M.honestLife x₀)).real (everFound F) = 1 / Λ ∧
        ∀ (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Unit) n) Bool)
          [∀ n, IsMarkovKernel (R n)], 1 / Λ < a 0 →
          1 / Λ < ((Measure.dirac ()).prod (M.life a R x₀)).real (M.foundFirst F) := by
  sorry

/-- **(control) The mimic needs its choice of requests** (Proposition 7.20a). For every `Λ > 1` there are a setting with
that ratio and a rule that finds against the honest party with chance `1/Λ`, and more often, before any harm, against
every adversary whose first event is an attempt with a chance above zero and whose other requests are such as an honest
party sends. So part (a) fails at the rate `1/Λ` with such requests, and the bound for the slower adversary needs some
raise. -/
theorem free_requests_needed {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ M : Setting Bool Unit, M.Ratio Λ ∧
      ∃ F : (n : ℕ) → Set (Unit × Past (fun _ => Bool) n), (∀ n, MeasurableSet (F n)) ∧ ∀ x₀ : Bool,
        ((Measure.dirac ()).prod (M.honestLife x₀)).real (everFound F) = 1 / Λ ∧
        ∀ a : ℕ → unitInterval, 0 < (a 0 : ℝ) →
          ((Measure.dirac ()).prod (M.life a M.likeHonest x₀)).real (M.foundFirst F) = a 0 + (1 - a 0) / Λ ∧
          1 / Λ < a 0 + (1 - a 0) / Λ := by
  sorry

/-- **(control) The attempts must be able to harm** (Proposition 7.20a(b)). In the same setting no attempt harms, and no
adversary ever harms before a finding, under any rule. -/
theorem harm_chance_needed (p : unitInterval) (a : ℕ → unitInterval)
    (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Unit) n) Bool) [∀ n, IsMarkovKernel (R n)] (x₀ : Bool)
    (F : (n : ℕ) → Set (Unit × Past (fun _ => Bool) n)) :
    ((Measure.dirac ()).prod ((signed p).life a R x₀)).real ((signed p).harmFirstEver F) = 0 := by
  sorry

/-! ### 5. Harms may show in the record -/

/-- (definition) Every attempt harms, and leaves a sign that no honest party leaves. -/
noncomputable def glaring : Setting Bool Bool :=
  steady (Measure.dirac false) (Measure.dirac true) id measurable_id {true} (measurableSet_singleton _)

/-- **(control) The bound in total variation is about records without a harm** (Section S9.7: "the law of its record is
within `c π √((Λ - 1)/12)` of the honest one in total variation"). Let every attempt harm, and let the harm leave a
sign that no honest party leaves. No attempt is without a harm, so the premise holds with `Λ = 1`, and the bound is
zero for every `c`. The adversary that attempts at event `t` with chance `c/t`, its other requests such as an honest
party sends, has the sign in its first entry with chance `c`, and the honest party with chance zero. So
`slow_record_close` needs that no attempt harms, and `slow_record_le` that no harm is counted. -/
theorem harms_may_show :
    ∃ M : Setting Bool Bool, M.Ratio 1 ∧ ∀ (c : ℝ) (a : ℕ → unitInterval), (∀ n, (a n : ℝ) = c / (n + 1)) →
      c * Real.pi * √((1 - 1) / 12) = 0 ∧
      (M.life a M.likeHonest false).real {ω | past 1 (M.trace ω) ∈ {r | r ⟨1, Finset.mem_Iic.2 le_rfl⟩ = true}} = c ∧
      (M.honestLife false).real {x | past 1 x ∈ {r | r ⟨1, Finset.mem_Iic.2 le_rfl⟩ = true}} = 0 := by
  sorry

end Veil.FindingsLimitControls
