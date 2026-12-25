/-
veil: release 57, what no rule for findings can do (Proposition 7.20a). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/FindingsLimit.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.JoinedLaw

/-!
# Veil.FindingsLimit: what no rule for findings can do

Proposition 7.20a of version 5, and the weaker adversary of Section S5.7. Entries, outcomes of attempts, and the lots
of a rule live in measurable spaces of any kind, countable or not. A life has no end, and its law is the one that the
Ionescu-Tulcea theorem gives. Events are numbered from `1`, and event `n + 1` follows a past of `n` events.

1. Paths. 2. One event, in relative entropy: Gibbs' inequality in the place of densities over a whole record, so no
   space has to be standard.
3. `Setting`, `Setting.Ratio` (the premise), `Setting.play` and `Setting.life` (an adversary), `Setting.mimic` (its
   other requests, the text's `R`), and a rule for findings (`everFound`, `foundFirst`, `harmFirst`).
4. Proposition 7.20a. `mimic_event`: one event of the mimic; `mimic_record_le`: any record without a harm is at most as
   likely as for the honest party. `mimic_found_le`: part (a). `mimic_harms_within`, `mimic_harms_ever`: part (b).
   `two_chances`: the text after it.
5. The adversary of Section S5.7, which attempts at event `t` with chance `c/t` and otherwise sends requests such as an
   honest party sends. `slow_entropy`: one event in relative entropy; `slow_record_le`, `slow_record_close`: its record;
   `slow_found_le`, `slow_harms_ever`: (a) and the long run of (b), with `ε` raised by `c π √((Λ - 1)/12)`;
   `slow_raise_small`: a raise as small as it likes.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.FindingsLimit

open Veil.JoinedLaw (Past past)

/-! ### 1. Paths of events -/

section Paths

variable {E : Type*} [MeasurableSpace E]

/-- (definition) A path whose coordinates up to `n` are the past `p.1`, and whose later ones are all `p.2`. -/
def nextPath (n : ℕ) (p : Past (fun _ => E) n × E) : ℕ → E := fun i =>
  if h : i ≤ n then p.1 ⟨i, Finset.mem_Iic.2 h⟩ else p.2

/-- (helper) Joining the next coordinate to the past is measurable. -/
theorem measurable_nextPath (n : ℕ) : Measurable (nextPath (E := E) n) := by
  sorry

/-- (definition) The function `f` of a path depends on the coordinates up to `n` alone. -/
def UpTo {β : Type*} (n : ℕ) (f : (ℕ → E) → β) : Prop := ∀ x y : ℕ → E, (∀ i ≤ n, x i = y i) → f x = f y

omit [MeasurableSpace E] in
/-- (helper) The coordinates up to `n` are the past's. -/
theorem nextPath_le (n : ℕ) (x : ℕ → E) (u : E) (i : ℕ) (hi : i ≤ n) : nextPath n (past n x, u) i = x i := by
  sorry

omit [MeasurableSpace E] in
/-- (helper) Coordinate `n + 1` is the new one. -/
theorem nextPath_self (n : ℕ) (p : Past (fun _ => E) n × E) : nextPath n p (n + 1) = p.2 := by
  sorry

omit [MeasurableSpace E] in
/-- (helper) The past and the next coordinate give the path back, up to `n + 1`. -/
theorem nextPath_eq (n : ℕ) (x : ℕ → E) (i : ℕ) (hi : i ≤ n + 1) : nextPath n (past n x, x (n + 1)) i = x i := by
  sorry

variable (κ : (n : ℕ) → Kernel (Past (fun _ => E) n) E) [∀ n, IsMarkovKernel (κ n)]

/-- (helper) The mean of a function of the coordinates up to `n + 1`: draw the past, and then the next one. -/
theorem integral_next (z₀ : Past (fun _ => E) 0) (n : ℕ) (f : (ℕ → E) → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hn : UpTo (n + 1) f) :
    ∫ x, f x ∂(Kernel.traj (X := fun _ => E) κ 0 z₀) = ∫ x, ∫ u, f (nextPath n (past n x, u)) ∂(κ n (past n x))
      ∂(Kernel.traj (X := fun _ => E) κ 0 z₀) := by
  sorry

/-- (helper) A function of the start alone is known. -/
theorem integral_start (z₀ : Past (fun _ => E) 0) (e₀ : E) (h0 : ∀ i, z₀ i = e₀) (f : (ℕ → E) → ℝ) (hf : Measurable f)
    (hn : UpTo 0 f) : ∫ x, f x ∂(Kernel.traj (X := fun _ => E) κ 0 z₀) = f fun _ => e₀ := by
  sorry

end Paths

/-! ### 2. One event, in relative entropy -/

section Gibbs

variable {X : Type*} [MeasurableSpace X]

/-- (helper) An elementary inequality: `m v ≤ m² - 2 m + e^v` for `m ≥ 0`. -/
theorem young (m v : ℝ) (hm : 0 ≤ m) : m * v ≤ m ^ 2 - 2 * m + Real.exp v := by
  sorry

/-- (helper) One event, seen through a payoff `G` on its entry. If `Q` has at most `Λ` times the chances of `P`, the
mixture of `Q`, with weight `a`, and `P` has a relative entropy from `P` of at most `a² (Λ - 1)`, and by Gibbs'
inequality the mean of `G` under it is at most `log E_P[e^G] + a² (Λ - 1)`. -/
theorem gibbs_step (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {Λ a L : ℝ}
    (hQ : ∀ s, MeasurableSet s → Q.real s ≤ Λ * P.real s) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (G : X → ℝ)
    (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hGL : ∀ x, G x ≤ L) :
    a * ∫ x, G x ∂Q + (1 - a) * ∫ x, G x ∂P ≤ Real.log (∫ x, Real.exp (G x) ∂P) + a ^ 2 * (Λ - 1) := by
  sorry

/-- (helper) The relative entropy itself, for the law `E` of an entry given no harm: `Q` with weight `a (1 - h)` and
`P` with weight `1 - a`, made a law. -/
theorem mixture_entropy_le (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {Λ a h : ℝ}
    (hQ : ∀ s, MeasurableSet s → Q.real s ≤ Λ * P.real s) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hah : a * h < 1) (E : Measure X) [IsProbabilityMeasure E]
    (hE : ∀ s, MeasurableSet s → E.real s = (a * (1 - h) * Q.real s + (1 - a) * P.real s) / (1 - a * h)) :
    InformationTheory.klDiv E P ≤ ENNReal.ofReal ((Λ - 1) * a ^ 2) := by
  sorry

end Gibbs

/-! ### 3. The adversary, the honest party, and a rule for findings -/

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

/-- **What the adversary faces.** `X` is the space of entries, and a record is a list of entries, the first of which,
entry `0`, is there at the start. `honest n r` is the law of an honest party's entry at event `n + 1`, given that its
record is `r`. The adversary knows its whole past: for each event, the entry of a request (`Sum.inl x`), or what came
of an attempt (`Sum.inr w`). `W` is the space of what may come of an attempt: `entry w` is the entry it leaves, `harm`
holds the `w` that are a harm, and `w` may hold more that the record does not show. `attempt n z` is the law of what
comes of an attempt at event `n + 1`, given the past `z`. Both spaces are measurable spaces of any kind. -/
structure Setting (X W : Type*) [MeasurableSpace X] [MeasurableSpace W] where
  honest : (n : ℕ) → Kernel (Past (fun _ => X) n) X
  honest_prob : ∀ n, IsMarkovKernel (honest n)
  attempt : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) W
  attempt_prob : ∀ n, IsMarkovKernel (attempt n)
  entry : W → X
  entry_meas : Measurable entry
  harm : Set W
  harm_meas : MeasurableSet harm

attribute [instance] Setting.honest_prob Setting.attempt_prob

section Setting

variable (M : Setting X W)

/-- (definition) The entry that an event leaves. -/
def Setting.entryOf : X ⊕ W → X := Sum.elim id M.entry

/-- (definition) The events that are a harm. -/
def Setting.harmful : Set (X ⊕ W) := Sum.inr '' M.harm

/-- (definition) The record that a past leaves: its entries. -/
def Setting.record {n : ℕ} (z : Past (fun _ => X ⊕ W) n) : Past (fun _ => X) n := fun i => M.entryOf (z i)

/-- (helper) The entry of an event is measurable. -/
theorem Setting.measurable_entryOf : Measurable M.entryOf := by
  sorry

/-- (helper) A harm is an event. -/
theorem Setting.measurableSet_harmful : MeasurableSet M.harmful := by
  sorry

/-- (helper) The record is measurable in the past. -/
theorem Setting.measurable_record (n : ℕ) : Measurable (M.record (n := n)) := by
  sorry

open Classical in
/-- (definition) **`Q`: the law of the entry of an attempt that does no harm,** given the past `z`. Where every
attempt harms for certain it is taken to be the honest party's law, as in the text. -/
noncomputable def Setting.quietLaw (n : ℕ) : Kernel (Past (fun _ => X ⊕ W) n) X where
  toFun z := if M.attempt n z M.harmᶜ = 0 then M.honest n (M.record z)
    else ((M.attempt n z)[|M.harmᶜ]).map M.entry
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : ∀ z, (if M.attempt n z M.harmᶜ = 0 then M.honest n (M.record z)
        else ((M.attempt n z)[|M.harmᶜ]).map M.entry) s
        = if M.attempt n z M.harmᶜ = 0 then M.honest n (M.record z) s
          else (M.attempt n z M.harmᶜ)⁻¹ * M.attempt n z (M.harmᶜ ∩ M.entry ⁻¹' s) := by
      intro z
      split_ifs
      · rfl
      · rw [Measure.map_apply M.entry_meas hs, cond_apply M.harm_meas.compl]
    simp_rw [h]
    have hm := Kernel.measurable_coe (M.attempt n) M.harm_meas.compl
    exact Measurable.ite (hm (measurableSet_singleton 0))
      ((Kernel.measurable_coe _ hs).comp (M.measurable_record n))
      (hm.inv.mul (Kernel.measurable_coe _ (M.harm_meas.compl.inter (M.entry_meas hs))))

/-- (helper) `Q` is a probability law. -/
instance Setting.quietLaw_markov (n : ℕ) : IsMarkovKernel (M.quietLaw n) := by
  refine ⟨fun z => ?_⟩
  simp only [quietLaw, Kernel.coe_mk]
  split_ifs with h
  · infer_instance
  · have := cond_isProbabilityMeasure (μ := M.attempt n z) h
    exact (Measure.isProbabilityMeasure_map_iff M.entry_meas.aemeasurable).2 this

/-- (definition) **The premise of Proposition 7.20a.** Given any past, each entry (each measurable set of entries) is
at most `Λ` times as likely from an attempt that does no harm as from an honest party with that record. -/
def Setting.Ratio (Λ : ℝ) : Prop :=
  ∀ n z s, MeasurableSet s → (M.quietLaw n z).real s ≤ Λ * (M.honest n (M.record z)).real s

/-- (definition) **One event of an adversary,** given the past `z`: with chance `a n` it attempts, and otherwise it
sends a request whose entry has the law `R n z`. Event `n + 1` follows a past of `n` events. -/
noncomputable def Setting.play (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X) (n : ℕ) :
    Kernel (Past (fun _ => X ⊕ W) n) (X ⊕ W) where
  toFun z := ENNReal.ofReal (a n) • (M.attempt n z).map Sum.inr
    + ENNReal.ofReal (1 - a n) • (R n z).map Sum.inl
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_inr hs, Measure.map_apply measurable_inl hs]
    exact ((Kernel.measurable_coe _ (measurable_inr hs)).const_mul _).add
      ((Kernel.measurable_coe _ (measurable_inl hs)).const_mul _)

/-- (helper) Some event happens. -/
instance Setting.play_markov (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) : IsMarkovKernel (M.play a R n) := by
  refine ⟨fun z => ⟨?_⟩⟩
  simp only [play, Kernel.coe_mk, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_inr MeasurableSet.univ, Measure.map_apply measurable_inl MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (a n).2.1 (sub_nonneg.2 (a n).2.2)]
  simp

/-- (definition) The law of the honest party's record, over an unbounded life that starts from the entry `x₀`. -/
noncomputable def Setting.honestLife (x₀ : X) : Measure (ℕ → X) :=
  Kernel.traj (X := fun _ => X) M.honest 0 (fun _ => x₀)

/-- (definition) The law of an adversary's life without end, from the entry `x₀`. What happens after a finding is
never counted below, so a finding may end it. -/
noncomputable def Setting.life (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) : Measure (ℕ → X ⊕ W) :=
  Kernel.traj (X := fun _ => X ⊕ W) (M.play a R) 0 (fun _ => Sum.inl x₀)

/-- (helper) It is a probability law. -/
instance Setting.honestLife_prob (x₀ : X) : IsProbabilityMeasure (M.honestLife x₀) := by
  unfold honestLife; infer_instance

/-- (helper) It is a probability law. -/
instance Setting.life_prob (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) : IsProbabilityMeasure (M.life a R x₀) := by unfold life; infer_instance

/-- (helper) A ratio of two laws is at least one somewhere. -/
theorem Setting.one_le_ratio {Λ : ℝ} (h : M.Ratio Λ) (n : ℕ) (z : Past (fun _ => X ⊕ W) n) : 1 ≤ Λ := by
  sorry

/-- (definition) **The mimic's other requests.** Their entries have the law `R = (Λ P - Q)/(Λ - 1)`, with `P` the
honest party's law on this record and `Q` that of an attempt that does no harm. At `Λ = 1` every event is an attempt,
and `R`, then never used, is taken to be `P`. The law depends on the past alone, and on no rule for findings. -/
noncomputable def Setting.mimic {Λ : ℝ} (h : M.Ratio Λ) (n : ℕ) : Kernel (Past (fun _ => X ⊕ W) n) X where
  toFun z := if Λ = 1 then M.honest n (M.record z)
    else ENNReal.ofReal (1 / (Λ - 1)) • (ENNReal.ofReal Λ • M.honest n (M.record z) - M.quietLaw n z)
  measurable' := by
    split_ifs with h1
    · exact (M.honest n).measurable.comp (M.measurable_record n)
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hle : ∀ z, M.quietLaw n z ≤ ENNReal.ofReal Λ • M.honest n (M.record z) := by
      intro z
      have h0 := (zero_le_one).trans (M.one_le_ratio h n z)
      refine Measure.le_iff.2 fun t ht => ?_
      have := h n z t ht
      rw [_root_.smul_apply, smul_eq_mul, ← ofReal_measureReal, ← ofReal_measureReal,
        ← ENNReal.ofReal_mul h0]
      exact ENNReal.ofReal_le_ofReal this
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.sub_apply hs (hle _)]
    exact ((((Kernel.measurable_coe _ hs).comp (M.measurable_record n)).const_mul _).sub
      (Kernel.measurable_coe _ hs)).const_mul _

/-- (helper) `Q + (Λ - 1) R = Λ P`. -/
theorem Setting.mimic_add {Λ : ℝ} (h : M.Ratio Λ) (n : ℕ) (z : Past (fun _ => X ⊕ W) n) :
    M.quietLaw n z + ENNReal.ofReal (Λ - 1) • M.mimic h n z = ENNReal.ofReal Λ • M.honest n (M.record z) := by
  sorry

/-- (helper) `R` is a probability law, since `Q ≤ Λ P`. -/
instance Setting.mimic_markov {Λ : ℝ} (h : M.Ratio Λ) (n : ℕ) : IsMarkovKernel (M.mimic h n) := by
  refine ⟨fun z => ?_⟩
  by_cases h2 : Λ = 1
  · simp only [mimic, Kernel.coe_mk, h2, ite_true]
    infer_instance
  · have h3 : 0 < Λ - 1 := sub_pos.2 (lt_of_le_of_ne (M.one_le_ratio h n z) (Ne.symm h2))
    have h4 := congrArg (fun μ : Measure X => μ Set.univ) (M.mimic_add h n z)
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, measure_univ,
      mul_one] at h4
    refine ⟨?_⟩
    have h5 : ENNReal.ofReal Λ = 1 + ENNReal.ofReal (Λ - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h3.le]; congr 1; ring
    rw [h5] at h4
    have h6 := (ENNReal.add_right_inj ENNReal.one_ne_top).1 h4
    have h7 : ENNReal.ofReal (Λ - 1) ≠ 0 := by simpa using h3
    calc M.mimic h n z Set.univ = (ENNReal.ofReal (Λ - 1))⁻¹ * (ENNReal.ofReal (Λ - 1) * M.mimic h n z Set.univ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h7 ENNReal.ofReal_ne_top, one_mul]
      _ = 1 := by rw [h6, ENNReal.inv_mul_cancel h7 ENNReal.ofReal_ne_top]

/-- (helper) A mean over one event of an adversary. -/
theorem Setting.integral_play (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) (z : Past (fun _ => X ⊕ W) n) (f : X ⊕ W → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) :
    ∫ y, f y ∂(M.play a R n z)
      = a n * ∫ w, f (Sum.inr w) ∂(M.attempt n z) + (1 - a n) * ∫ x, f (Sum.inl x) ∂(R n z) := by
  sorry

/-- (helper) What an attempt brings when it does no harm, against the law `Q`. -/
theorem Setting.quiet_integral_le (n : ℕ) (z : Past (fun _ => X ⊕ W) n) (G : X → ℝ) (hG : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) :
    ∫ w, M.harmᶜ.indicator (fun w => G (M.entry w)) w ∂(M.attempt n z) ≤ ∫ x, G x ∂(M.quietLaw n z) := by
  sorry

/-- (helper) The mean of a payoff on the entry of an event that does no harm. -/
theorem Setting.play_quiet_le (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) (z : Past (fun _ => X ⊕ W) n) (G : X → ℝ) (hG : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) {L : ℝ} (hGL : ∀ x, G x ≤ L) :
    ∫ y, M.harmfulᶜ.indicator (fun y => G (M.entryOf y)) y ∂(M.play a R n z)
      ≤ a n * ∫ x, G x ∂(M.quietLaw n z) + (1 - a n) * ∫ x, G x ∂(R n z) := by
  sorry

/-- (definition) The record of a whole life. -/
def Setting.trace (ω : ℕ → X ⊕ W) : ℕ → X := fun i => M.entryOf (ω i)

/-- (helper) It is measurable. -/
theorem Setting.measurable_trace : Measurable M.trace := by
  sorry

/-- (definition) **The rule ever finds against the honest party.** A rule for findings is a set `F n` for each `n`:
with the lot `c`, drawn once at the start and hidden from the party, it finds on the record `r` of `n` events when
`(c, r) ∈ F n`. It may find at any time and on any record, and a rule that draws a fresh lot at each event is one of
these. -/
def Setting.everFound {C : Type*} (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) : Set (C × (ℕ → X)) :=
  {p | ∃ n, (p.1, past n p.2) ∈ F n}

/-- (definition) **The rule finds against the adversary before its first harm:** on a record none of whose events is a
harm. -/
def Setting.foundFirst {C : Type*} (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) : Set (C × (ℕ → X ⊕ W)) :=
  {p | ∃ n, (p.1, past n (M.trace p.2)) ∈ F n ∧ ∀ i ≤ n, p.2 i ∉ M.harmful}

/-- (definition) **The adversary harms before a finding, within `N` events:** event `n + 1 ≤ N` is a harm, and the
rule has found on no record up to event `n`. -/
def Setting.harmFirst {C : Type*} (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) (N : ℕ) : Set (C × (ℕ → X ⊕ W)) :=
  {p | ∃ n < N, p.2 (n + 1) ∈ M.harmful ∧ ∀ i ≤ n, (p.1, past i (M.trace p.2)) ∉ F i}

/-- (definition) The adversary harms before a finding, sooner or later. -/
def Setting.harmFirstEver {C : Type*} (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) : Set (C × (ℕ → X ⊕ W)) :=
  {p | ∃ n, p.2 (n + 1) ∈ M.harmful ∧ ∀ i ≤ n, (p.1, past i (M.trace p.2)) ∉ F i}

/-- (definition) No harm up to event `n`, or a finding before any harm. -/
def Setting.live (F : (n : ℕ) → Set (Past (fun _ => X) n)) (n : ℕ) : Set (ℕ → X ⊕ W) :=
  {ω | (∀ i ≤ n, ω i ∉ M.harmful) ∨ ∃ i ≤ n, past i (M.trace ω) ∈ F i ∧ ∀ j ≤ i, ω j ∉ M.harmful}

omit [MeasurableSpace X] [MeasurableSpace W] in
/-- (helper) Paths that agree up to `n` have the same past. -/
theorem Setting.past_congr {E : Type*} {n : ℕ} {x y : ℕ → E} (h : ∀ i ≤ n, x i = y i) :
    past (E := fun _ => E) n x = past n y := by
  sorry

/-- (definition) No harm up to event `n`. -/
def Setting.quietTo (n : ℕ) : Set (ℕ → X ⊕ W) := {ω | ∀ i ≤ n, ω i ∉ M.harmful}

/-- (helper) It is an event. -/
theorem Setting.measurableSet_quietTo (n : ℕ) : MeasurableSet (M.quietTo n) := by
  sorry

/-- (helper) It is an event. -/
theorem Setting.measurableSet_live {F : (n : ℕ) → Set (Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) (n : ℕ) :
    MeasurableSet (M.live F n) := by
  sorry

/-- (helper) The record of a past and one more event. -/
theorem Setting.trace_nextPath (n : ℕ) (ω : ℕ → X ⊕ W) (y : X ⊕ W) :
    M.trace (nextPath n (past n ω, y)) = nextPath n (past n (M.trace ω), M.entryOf y) := by
  sorry

/-- (helper) What is live after one more event was live before it, and the event did no harm unless a finding came
first. -/
theorem Setting.live_nextPath (F : (n : ℕ) → Set (Past (fun _ => X) n)) (n : ℕ) (ω : ℕ → X ⊕ W) (y : X ⊕ W)
    (h : nextPath n (past n ω, y) ∈ M.live F (n + 1)) :
    ((∀ i ≤ n, ω i ∉ M.harmful) ∧ y ∉ M.harmful) ∨
      ∃ i ≤ n, past i (M.trace ω) ∈ F i ∧ ∀ j ≤ i, ω j ∉ M.harmful := by
  sorry

/-- (helper) The induction over events. Let each event, harms apart, raise the log-mean of a payoff on the entry by at
most `k n`. Then so does a whole life, by at most the sum, for a payoff that is settled at its greatest value `L` once
the rule has found. -/
theorem Setting.stopped_step (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) (k : ℕ → ℝ) (hk : ∀ n, 0 ≤ k n) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ n z (G : X → ℝ), Measurable G → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ L) →
      ∫ y, M.harmfulᶜ.indicator (fun y => G (M.entryOf y)) y ∂(M.play a R n z)
        ≤ Real.log (∫ x, Real.exp (G x) ∂(M.honest n (M.record z))) + k n)
    {F : (n : ℕ) → Set (Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) (n : ℕ) :
    ∀ g : (ℕ → X) → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ L) → UpTo n g →
      (∀ x, (∃ i ≤ n, past i x ∈ F i) → g x = L) →
      ∫ ω, (M.live F n).indicator (fun ω => g (M.trace ω)) ω ∂(M.life a R x₀)
        ≤ Real.log (∫ x, Real.exp (g x) ∂(M.honestLife x₀)) + ∑ i ∈ range n, k i := by
  sorry

omit [MeasurableSpace X] [MeasurableSpace W] in
/-- (helper) Hoeffding's lemma for the indicator of an event. -/
theorem Setting.hoeffding_log {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω}
    (hS : MeasurableSet S) (l : ℝ) :
    Real.log (∫ x, Real.exp (l * S.indicator (fun _ => (1 : ℝ)) x) ∂μ) ≤ l * μ.real S + l ^ 2 / 8 := by
  sorry

omit [MeasurableSpace X] [MeasurableSpace W] in
/-- (helper) The best scale in `l r ≤ l p + l²/8 + K` gives `r ≤ p + √(K/2)`, the constant of Pinsker's inequality. -/
theorem Setting.best_scale {r p K : ℝ} (hK : 0 ≤ K) (h : ∀ l : ℝ, 0 < l → l * r ≤ l * p + l ^ 2 / 8 + K) :
    r ≤ p + √(K / 2) := by
  sorry

/-- (definition) The strategy `(a, R)` hides, but for a relative entropy of at most `k n` at event `n + 1`: for every
payoff `G ≥ 0` on the entry, its mean over an event that does no harm is at most `log E_P[e^G] + k n`, with `P` the
honest party's law on this record. -/
def Setting.Hides (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X) (k : ℕ → ℝ) : Prop :=
  ∀ n z (G : X → ℝ) (L : ℝ), Measurable G → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ L) →
    ∫ y, M.harmfulᶜ.indicator (fun y => G (M.entryOf y)) y ∂(M.play a R n z)
      ≤ Real.log (∫ x, Real.exp (G x) ∂(M.honest n (M.record z))) + k n

/-- (helper) A finding by event `n` and before the first harm, for a rule without lots. -/
theorem Setting.found_by_le (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) {k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) (h : M.Hides a R k)
    {F : (n : ℕ) → Set (Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) (n : ℕ) :
    (M.life a R x₀).real {ω | ∃ i ≤ n, past i (M.trace ω) ∈ F i ∧ ∀ j ≤ i, ω j ∉ M.harmful}
      ≤ (M.honestLife x₀).real {x | ∃ i ≤ n, past i x ∈ F i} + √((∑ i ∈ range n, k i) / 2) := by
  sorry

variable {C : Type*} [MeasurableSpace C]

/-- (helper) It is an event. -/
theorem Setting.measurableSet_foundFirst {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) :
    MeasurableSet (M.foundFirst F) := by
  sorry

omit [MeasurableSpace W] in
/-- (helper) It is an event. -/
theorem Setting.measurableSet_everFound {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) :
    MeasurableSet (everFound F) := by
  sorry

/-- (helper) A finding before the first harm, ever, for a rule with lots. -/
theorem Setting.found_ever_le (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) {k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) (h : M.Hides a R k) {K : ℝ}
    (hK : ∀ n, ∑ i ∈ range n, k i ≤ K) (γ : Measure C) [IsProbabilityMeasure γ]
    {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) :
    (γ.prod (M.life a R x₀)).real (M.foundFirst F)
      ≤ (γ.prod (M.honestLife x₀)).real (everFound F) + √(K / 2) := by
  sorry

/-- (helper) No harm up to event `n + 1`: none up to `n`, and none then. -/
theorem Setting.nextPath_quietTo (n : ℕ) (ω : ℕ → X ⊕ W) (y : X ⊕ W) :
    nextPath n (past n ω, y) ∈ M.quietTo (n + 1) ↔ ω ∈ M.quietTo n ∧ y ∈ M.harmfulᶜ := by
  sorry

/-- (helper) The chance that an event does no harm. -/
theorem Setting.play_harmless (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) (z : Past (fun _ => X ⊕ W) n) :
    ∫ y, M.harmfulᶜ.indicator (fun _ => (1 : ℝ)) y ∂(M.play a R n z) = 1 - a n * (M.attempt n z).real M.harm := by
  sorry

/-- (helper) The chance of no harm up to event `n + 1`. -/
theorem Setting.no_harm_step (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) (n : ℕ) :
    (M.life a R x₀).real (M.quietTo (n + 1)) = ∫ ω, (M.quietTo n).indicator
      (fun ω => 1 - a n * (M.attempt n (past n ω)).real M.harm) ω ∂(M.life a R x₀) := by
  sorry

/-- (helper) If each attempt harms with chance at least `η`, given the past, `N` events bring no harm with chance at
most `∏ (1 - a n η)`. -/
theorem Setting.no_harm_le (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) {η : ℝ} (hη1 : ∀ n z, η ≤ (M.attempt n z).real M.harm) (N : ℕ) :
    (M.life a R x₀).real (M.quietTo N) ≤ ∏ i ∈ range N, (1 - a i * η) := by
  sorry

/-- (helper) The start is no harm. -/
theorem Setting.start_harmless (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) : (M.life a R x₀).real {ω | ω 0 ∈ M.harmful} = 0 := by
  sorry

/-- (helper) Within `N` events the adversary harms before a finding, or is found before it harms, or does no harm. -/
theorem Setting.three_ways (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) (N : ℕ) :
    1 ≤ (γ.prod (M.life a R x₀)).real (M.harmFirst F N) + (γ.prod (M.life a R x₀)).real (M.foundFirst F)
      + (M.life a R x₀).real (M.quietTo N) := by
  sorry

/-- (helper) A harm within `N` events is a harm sooner or later. -/
theorem Setting.harmFirst_le_ever (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) (N : ℕ) :
    (γ.prod (M.life a R x₀)).real (M.harmFirst F N) ≤ (γ.prod (M.life a R x₀)).real (M.harmFirstEver F) := by
  sorry

end Setting

open Setting (everFound harmful)

/-! ### 4. The mimic (Proposition 7.20a) -/

section Setting

variable (M : Setting X W)

/-- (helper) The mimic's event, harms apart, leaves an entry of the honest party's law or less. -/
theorem Setting.mimic_hides {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = 1 / Λ) :
    M.Hides a (M.mimic h) fun _ => 0 := by
  sorry

/-- (helper) The chance that an event does no harm and leaves an entry in `s`. -/
theorem Setting.play_quiet_eq (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) (z : Past (fun _ => X ⊕ W) n) {s : Set X} (hs : MeasurableSet s) :
    (M.play a R n z).real {y | y ∉ M.harmful ∧ M.entryOf y ∈ s}
      = a n * ((1 - (M.attempt n z).real M.harm) * (M.quietLaw n z).real s) + (1 - a n) * (R n z).real s := by
  sorry

end Setting

/-- **One event of the mimic (the proof of Proposition 7.20a).** Given any past, let `P` be the law of the honest
party's next entry with that record, `Q` that of an attempt that does no harm, and `h` the chance that an attempt
harms. Then the event does no harm and leaves an entry in `s` with chance exactly `P(s) - h Q(s)/Λ`, at most `P(s)`. -/
theorem mimic_event (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = 1 / Λ)
    (n : ℕ) (z : Past (fun _ => X ⊕ W) n) {s : Set X} (hs : MeasurableSet s) :
    (M.play a (M.mimic h) n z).real {y | y ∉ M.harmful ∧ M.entryOf y ∈ s}
      = (M.honest n (M.record z)).real s - (M.attempt n z).real M.harm * (M.quietLaw n z).real s / Λ := by
  sorry

/-- (helper) Any record without a harm, for an adversary that hides up to a relative entropy. -/
theorem record_by_le (M : Setting X W) (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) {k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) (h : M.Hides a R k) (n : ℕ)
    {S : Set (Past (fun _ => X) n)} (hS : MeasurableSet S) :
    (M.life a R x₀).real {ω | (∀ i ≤ n, ω i ∉ M.harmful) ∧ past n (M.trace ω) ∈ S}
      ≤ (M.honestLife x₀).real {x | past n x ∈ S} + √((∑ i ∈ range n, k i) / 2) := by
  sorry

/-- **The mimic's record (the proof of Proposition 7.20a).** For every set `S` of records of `n` events, the mimic has
done no harm and has a record in `S` with chance at most that of the honest party to have a record in `S`. -/
theorem mimic_record_le (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = 1 / Λ)
    (x₀ : X) (n : ℕ) {S : Set (Past (fun _ => X) n)} (hS : MeasurableSet S) :
    (M.life a (M.mimic h) x₀).real {ω | (∀ i ≤ n, ω i ∉ M.harmful) ∧ past n (M.trace ω) ∈ S}
      ≤ (M.honestLife x₀).real {x | past n x ∈ S} := by
  sorry

variable {C : Type*} [MeasurableSpace C]

/-- **Proposition 7.20a(a).** Let each entry be at most `Λ` times as likely from an attempt that does no harm, given
any past, as from an honest party with that record. Let the rule `F`, which may draw lots (`γ`) and may find at any
time on any record, find against the honest party with chance at most `ε`, ever. Then it finds against the mimic,
which attempts at each event with chance `1/Λ`, before its first harm with chance at most `ε`. The mimic is one and
the same for every rule. Entries, outcomes, and lots may be of any kind. -/
theorem mimic_found_le (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = 1 / Λ)
    (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ] {F : (n : ℕ) → Set (C × Past (fun _ => X) n)}
    (hF : ∀ n, MeasurableSet (F n)) {ε : ℝ} (hε : (γ.prod (M.honestLife x₀)).real (everFound F) ≤ ε) :
    (γ.prod (M.life a (M.mimic h) x₀)).real (M.foundFirst F) ≤ ε := by
  sorry

/-- **Proposition 7.20a(b), within `N` events.** Let moreover each attempt harm with chance at least `η`, given the
past. Then the mimic harms before a finding, within `N` events, with chance at least `1 - ε - (1 - η/Λ)^N`. -/
theorem mimic_harms_within (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval)
    (ha : ∀ n, (a n : ℝ) = 1 / Λ) (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) {ε η : ℝ}
    (hε : (γ.prod (M.honestLife x₀)).real (everFound F) ≤ ε) (hη : ∀ n z, η ≤ (M.attempt n z).real M.harm) (N : ℕ) :
    1 - ε - (1 - η / Λ) ^ N ≤ (γ.prod (M.life a (M.mimic h) x₀)).real (M.harmFirst F N) := by
  sorry

/-- **Proposition 7.20a(b), in the long run.** With `η > 0` the mimic harms before a finding, sooner or later, with
chance at least `1 - ε`. -/
theorem mimic_harms_ever (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval)
    (ha : ∀ n, (a n : ℝ) = 1 / Λ) (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) {ε η : ℝ}
    (hε : (γ.prod (M.honestLife x₀)).real (everFound F) ≤ ε) (hη0 : 0 < η)
    (hη : ∀ n z, η ≤ (M.attempt n z).real M.harm) :
    1 - ε ≤ (γ.prod (M.life a (M.mimic h) x₀)).real (M.harmFirstEver F) := by
  sorry

/-- **Two chances that no rule keeps both small (after Proposition 7.20a).** Where evidence has a finite ratio, the
chance that an honest party is ever found against and the chance that the mimic harms before a finding add up to at
least one, under every rule for findings. -/
theorem two_chances (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = 1 / Λ)
    (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ] {F : (n : ℕ) → Set (C × Past (fun _ => X) n)}
    (hF : ∀ n, MeasurableSet (F n)) {η : ℝ} (hη0 : 0 < η) (hη : ∀ n z, η ≤ (M.attempt n z).real M.harm) :
    1 ≤ (γ.prod (M.honestLife x₀)).real (everFound F)
      + (γ.prod (M.life a (M.mimic h) x₀)).real (M.harmFirstEver F) := by
  sorry

/-! ### 5. An adversary whose other requests are such as an honest party sends (Section S5.7) -/

section Setting

variable (M : Setting X W)

/-- (definition) **Requests such as an honest party sends:** given the past, the entry has the law of the honest
party's next entry. -/
def Setting.likeHonest (n : ℕ) : Kernel (Past (fun _ => X ⊕ W) n) X := (M.honest n).comap M.record
    (M.measurable_record n)

/-- (helper) Such a request leaves some entry. -/
instance Setting.likeHonest_markov (n : ℕ) : IsMarkovKernel (M.likeHonest n) := by unfold likeHonest; infer_instance

/-- (helper) An adversary whose other requests are such as an honest party sends, and which attempts at event `n + 1`
with chance `a n`, strays from the honest law by a relative entropy of at most `(a n)² (Λ - 1)`. -/
theorem Setting.likeHonest_hides {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) :
    M.Hides a M.likeHonest fun n => (a n : ℝ) ^ 2 * (Λ - 1) := by
  sorry

end Setting

/-- **One event of the slower adversary (Section S5.7).** Let the adversary's other requests be such as an honest
party sends, and let it attempt with chance `a`. Given the past and no harm, the relative entropy of the entry of its
event from the honest party's is at most `(Λ - 1) a²`: at event `t`, with `a = c/t`, `(Λ - 1) c²/t²`. An event that
harms for certain has no such law, and is left out. -/
theorem slow_entropy (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (n : ℕ)
    (z : Past (fun _ => X ⊕ W) n) (hz : (a n : ℝ) * (M.attempt n z).real M.harm < 1) :
    InformationTheory.klDiv (((M.play a M.likeHonest n z)[|M.harmfulᶜ]).map M.entryOf) (M.honest n (M.record z))
      ≤ ENNReal.ofReal ((Λ - 1) * (a n : ℝ) ^ 2) := by
  sorry

/-- (helper) The sum of `(c/t)² (Λ - 1)` over the events is at most `c² (π²/6) (Λ - 1)`. -/
theorem slow_sum {c : ℝ} (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = c / (n + 1)) {Λ : ℝ} (hΛ : 1 ≤ Λ) (n : ℕ) :
    ∑ i ∈ range n, (a i : ℝ) ^ 2 * (Λ - 1) ≤ c ^ 2 * (Real.pi ^ 2 / 6) * (Λ - 1) := by
  sorry

/-- (helper) Pinsker's inequality on that sum gives `c π √((Λ - 1)/12)`. -/
theorem slow_raise {c Λ : ℝ} (hc : 0 ≤ c) :
    √(c ^ 2 * (Real.pi ^ 2 / 6) * (Λ - 1) / 2) = c * Real.pi * √((Λ - 1) / 12) := by
  sorry

/-- **The slower adversary's record (Section S5.7).** Let the adversary's other requests be such as an honest party
sends, and let it attempt at event `t` with chance `c/t`. For every set `S` of records of `n` events, it has done no
harm and has a record in `S` with chance at most that of the honest party, plus `c π √((Λ - 1)/12)`. -/
theorem slow_record_le (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) {c : ℝ} (hc : 0 ≤ c) (a : ℕ → unitInterval)
    (ha : ∀ n, (a n : ℝ) = c / (n + 1)) (x₀ : X) (n : ℕ) {S : Set (Past (fun _ => X) n)} (hS : MeasurableSet S) :
    (M.life a M.likeHonest x₀).real {ω | (∀ i ≤ n, ω i ∉ M.harmful) ∧ past n (M.trace ω) ∈ S}
      ≤ (M.honestLife x₀).real {x | past n x ∈ S} + c * Real.pi * √((Λ - 1) / 12) := by
  sorry

/-- **The slower adversary's record, in total variation (Section S5.7).** If no attempt harms, the law of its record
is within `c π √((Λ - 1)/12)` of the honest party's, on every set of records of `n` events and for every `n`. -/
theorem slow_record_close (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (hno : M.harm = ∅) {c : ℝ} (hc : 0 ≤ c)
    (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = c / (n + 1)) (x₀ : X) (n : ℕ) {S : Set (Past (fun _ => X) n)}
    (hS : MeasurableSet S) :
    |(M.life a M.likeHonest x₀).real {ω | past n (M.trace ω) ∈ S} - (M.honestLife x₀).real {x | past n x ∈ S}|
      ≤ c * Real.pi * √((Λ - 1) / 12) := by
  sorry

/-- **Proposition 7.20a(a) for an adversary whose other requests can only be such as an honest party sends** (Section
S5.7). It attempts at event `t` with chance `c/t` (`a n` is the chance at event `n + 1`), and every rule finds against
it before its first harm with chance at most `ε + c π √((Λ - 1)/12)`. -/
theorem slow_found_le (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) {c : ℝ} (hc : 0 ≤ c) (a : ℕ → unitInterval)
    (ha : ∀ n, (a n : ℝ) = c / (n + 1)) (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) {ε : ℝ}
    (hε : (γ.prod (M.honestLife x₀)).real (everFound F) ≤ ε) :
    (γ.prod (M.life a M.likeHonest x₀)).real (M.foundFirst F) ≤ ε + c * Real.pi * √((Λ - 1) / 12) := by
  sorry

/-- **Proposition 7.20a(b), the long run, for that adversary** (Section S5.7). For `c > 0` the chances `c/t` have an
infinite sum, and it harms before a finding, sooner or later, with chance at least `1 - (ε + c π √((Λ - 1)/12))`. -/
theorem slow_harms_ever (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) {c : ℝ} (hc : 0 < c) (a : ℕ → unitInterval)
    (ha : ∀ n, (a n : ℝ) = c / (n + 1)) (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) {ε η : ℝ}
    (hε : (γ.prod (M.honestLife x₀)).real (everFound F) ≤ ε) (hη0 : 0 < η)
    (hη : ∀ n z, η ≤ (M.attempt n z).real M.harm) :
    1 - (ε + c * Real.pi * √((Λ - 1) / 12)) ≤ (γ.prod (M.life a M.likeHonest x₀)).real (M.harmFirstEver F) := by
  sorry

/-- **As small as it likes** (after Proposition 7.20a). For every `Λ` and every `δ > 0` some `c` in `(0, 1]` keeps the
raise `c π √((Λ - 1)/12)` at or below `δ`. -/
theorem slow_raise_small (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * Real.pi * √((Λ - 1) / 12) ≤ δ := by
  sorry

end Veil.FindingsLimit
