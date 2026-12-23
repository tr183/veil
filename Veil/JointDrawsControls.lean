/-
veil: release 57, negative controls for `Veil.JointDraws` (from independent or successive events to the products that
Sections 7, 8, 11, and 13 use). PROOFS, 23 December 2026.
The statements are those of statements/JointDrawsControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.JointDraws

/-!
# Veil.JointDrawsControls: what the premises of the products are for

1. Two authorizers that err together: each passes with chance `1/2`, both with chance `1/2`, not `1/4`
   (`same_error_breaks_product`). So the independence that Proposition 7.1 asks for outside blind rounds is needed.
2. Rounds that harm by one cause: every round harms with chance `1/2`, a sum without end, and no harm ever comes with
   chance `1/2` (`one_cause_harms`). So `p t` in Proposition 11.13 is the chance given no harm before.
3. Honest authorizers that pass every attempt and no plant: the bound of Proposition 7.2 is zero and the attempt passes
   (`plants_need_alike`).
4. A draw that sees the verdicts: each seat passes with chance `1/2` and is drawn with chance `1/2`, and the seat drawn
   always passes (`draw_needs_independence`).
5. An excuse that comes exactly when a finding does sets every finding aside, though its chance is that of a finding
   (`excuse_needs_independence`).
6. The premises can be met: a panel of `k` independent seats for every `k` and pass chance (`mixed_panel_met`), and a
   bad party removed with a constant chance (`excused_met`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.JointDraws

namespace Veil.JointDrawsControls

/-- (definition) A fair coin's chance. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- (helper) A fair coin shows either side with chance `1/2`. -/
theorem half_side (b : Bool) : (BlindRace.coin half).real {b} = 1 / 2 := by
  cases b
  · rw [measureReal_def, BlindRace.coin_false, ENNReal.toReal_ofReal (by norm_num [half])]; norm_num [half]
  · rw [measureReal_def, BlindRace.coin_true, ENNReal.toReal_ofReal (by norm_num [half])]; norm_num [half]

/-- **Authorizers that err together.** On one fair coin two authorizers each pass with chance `1/2`, and both with
chance `1/2`, above the product `1/4`; they are not independent. -/
theorem same_error_breaks_product : ∃ A : Fin 2 → Set Bool,
    (∀ i, (BlindRace.coin half).real (A i) = 1 / 2) ∧ (BlindRace.coin half).real (⋂ i, A i) = 1 / 2 ∧
      ∏ i, (BlindRace.coin half).real (A i) = 1 / 4 ∧ ¬ iIndepSet A (BlindRace.coin half) := by
  have h1 : ∀ _i : Fin 2, (BlindRace.coin half).real {true} = 1 / 2 := fun _ => half_side true
  have h2 : (BlindRace.coin half).real (⋂ _i : Fin 2, {true}) = 1 / 2 := by
    rw [Set.iInter_const]; exact half_side true
  have h3 : ∏ _i : Fin 2, (BlindRace.coin half).real {true} = 1 / 4 := by
    rw [prod_congr rfl fun i _ => h1 i]; norm_num
  refine ⟨fun _ => {true}, h1, h2, h3, fun h => ?_⟩
  have h4 := all_eq _ h
  rw [h2, h3] at h4
  norm_num at h4

/-- **Rounds that harm by one cause.** On one fair coin every round harms with chance `1/2`, so the rounds' own chances
have no finite sum, and yet no harm comes in the first `T` rounds with chance at least `1/2`, whatever `T` is. -/
theorem one_cause_harms : ∃ H : ℕ → Set Bool, (∀ t, (BlindRace.coin half).real (H t) = 1 / 2) ∧
    (¬ Summable fun t => (BlindRace.coin half).real (H t)) ∧
      ∀ T, 1 / 2 ≤ (BlindRace.coin half).real (noneBefore H T) := by
  refine ⟨fun _ => {true}, fun _ => half_side true, fun h => ?_, fun T => ?_⟩
  · simp only [half_side true] at h
    have h1 := h.tendsto_atTop_zero
    have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    norm_num at h2
  · rw [← half_side false]
    refine measureReal_mono fun ω hω t _ h => ?_
    rw [Set.mem_singleton_iff] at hω h
    rw [hω] at h
    exact Bool.noConfusion h

/-- **Plants that honest authorizers catch and attempts that they pass.** Without the premise that honest authorizers
pass an attempt and a plant alike, every other premise of `plants_certify_events` holds, no seat is the adversary's, the
bound is zero, and the attempt passes for certain. -/
theorem plants_need_alike : ∃ (V A Pl : Fin 1 → Set Bool) (π : ℕ → ℝ),
    IndepGiven ⊥ A (BlindRace.coin half) ∧ IndepGiven ⊥ Pl (BlindRace.coin half) ∧
      (∀ i, ∀ᵐ ω ∂BlindRace.coin half, ((BlindRace.coin half)⟦V i|⊥⟧) ω ≤ 0) ∧
      (∀ S : Finset (Fin 1), (BlindRace.coin half).real (⋂ i ∈ S, Pl i) = π #S) ∧
      ∑ j ∈ range (Fintype.card (Fin 1) + 1),
        ((Fintype.card (Fin 1)).choose j : ℝ) * 0 ^ (Fintype.card (Fin 1) - j) * π j = 0 ∧
      (BlindRace.coin half).real (⋂ i, A i) = 1 := by
  have h0 : (BlindRace.coin half)⟦(∅ : Set Bool)|⊥⟧ = fun _ => (0 : ℝ) := by
    rw [Set.indicator_empty]; exact condExp_const bot_le 0
  have h1 : (BlindRace.coin half)⟦(Set.univ : Set Bool)|⊥⟧ = fun _ => (1 : ℝ) := cond_sure bot_le
  have hS : ∀ S : Finset (Fin 1), S = ∅ ∨ S = {0} := by decide
  refine ⟨fun _ => ∅, fun _ => Set.univ, fun _ => ∅, fun j => if j = 0 then 1 else 0, fun S => ?_, fun S => ?_,
    fun i => ?_, fun S => ?_, by simp, by rw [Set.iInter_univ]; exact probReal_univ⟩
  · simp only [Set.iInter_univ, h1, prod_const_one]
    exact EventuallyEq.rfl
  · rcases hS S with rfl | rfl
    · simp only [notMem_empty, Set.iInter_of_empty, Set.iInter_univ, h1, prod_empty]
      exact EventuallyEq.rfl
    · simp only [mem_singleton, Set.iInter_iInter_eq_left, h0, prod_singleton]
      exact EventuallyEq.rfl
  · rw [h0]; exact Eventually.of_forall fun _ => le_rfl
  · rcases hS S with rfl | rfl
    · simp only [notMem_empty, Set.iInter_of_empty, Set.iInter_univ, card_empty, ite_true]
      exact probReal_univ
    · simp

/-- **A draw that sees the verdicts.** Of two seats one passes, a fair coin deciding which. A draw that takes each seat
with chance `1/2`, but always the one that passes, lets the attempt through for certain; the average over the two seats
is `1/2`. -/
theorem draw_needs_independence : ∃ (D : Bool → Finset Bool) (E : Finset Bool → Set Bool),
    (∀ S ∈ (univ : Finset Bool).powersetCard 1,
      (BlindRace.coin half).real {ω | D ω = S} = 1 / ((Fintype.card Bool).choose 1 : ℝ)) ∧
    (BlindRace.coin half).real {ω | ω ∈ E (D ω)} = 1 ∧
      (∑ S ∈ (univ : Finset Bool).powersetCard 1, (BlindRace.coin half).real (E S)) /
        ((Fintype.card Bool).choose 1 : ℝ) = 1 / 2 := by
  have h1 : ∀ b : Bool, ({ω | ({ω} : Finset Bool) = {b}} : Set Bool) = {b} := fun b => by
    ext ω; simp
  have h2 : ∀ b : Bool, ({ω | ∀ u ∈ ({b} : Finset Bool), ω = u} : Set Bool) = {b} := fun b => by
    ext ω; simp
  refine ⟨fun ω => {ω}, fun S => {ω | ∀ u ∈ S, ω = u}, fun S hS => ?_, ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hS).2
    rw [h1 b, half_side b]; simp
  · have h3 : {ω : Bool | ω ∈ {ω' : Bool | ∀ u ∈ ({ω} : Finset Bool), ω' = u}} = Set.univ :=
      Set.eq_univ_of_forall fun ω => by simp
    rw [h3]; exact probReal_univ
  · rw [powersetCard_one, sum_map]
    simp only [Function.Embedding.coeFn_mk, h2, half_side]
    simp

/-- **An excuse that knows of the finding.** On one fair coin a finding comes with chance `1/2` and an excuse with
chance `1/2`, always together: no finding survives, though the text's `(1 − πx) κx`, for an excuse independent of the
finding, would be `1/4`. -/
theorem excuse_needs_independence : ∃ X Z : Set Bool, (BlindRace.coin half).real X = 1 / 2 ∧
    (BlindRace.coin half).real Z = 1 / 2 ∧ (BlindRace.coin half).real (X \ Z) = 0 ∧
      (1 - (BlindRace.coin half).real Z) * (BlindRace.coin half).real X = 1 / 4 := by
  refine ⟨{true}, {true}, half_side true, half_side true, by simp, ?_⟩
  rw [half_side true]; norm_num

/-- **Independent seats, for every number of them.** `k` seats that each pass with chance `p`, independently, with no
blind round and no adversarial seat, meet every premise of `MixedPanel`. -/
theorem mixed_panel_met (k : ℕ) (p : unitInterval) :
    MixedPanel (LedgerSpace.coins p) ∅ (fun _ : Fin k => ∅) (fun i => {ω | ω i = true}) 0 0 p := by
  have hm : ∀ i : Fin k, MeasurableSet {ω : ℕ → Bool | ω i = true} := fun i =>
    measurable_pi_apply (X := fun _ : ℕ => Bool) (i : ℕ) (measurableSet_singleton true)
  have h1 : (LedgerSpace.coins p)[|(∅ : Set (ℕ → Bool))ᶜ] = LedgerSpace.coins p := by
    rw [Set.compl_empty, cond_univ]
  have h2 : ∀ i : Fin k, (LedgerSpace.coins p).real {ω | ω i = true} = p := fun i => by
    have h3 := integral_cond (μ := LedgerSpace.coins p) ((BlindRace.past Bool).le i) _ (hm i)
    rw [← h3, integral_congr_ae (LedgerSpace.coins_exact p i)]
    simp
  have h3 : iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) => ω i) (LedgerSpace.coins p) :=
    iIndepFun_infinitePi (P := fun _ => BlindRace.coin p) (X := fun _ b => b) fun _ => measurable_id
  refine ⟨MeasurableSet.empty, hm, fun _ => MeasurableSet.empty, by simp, fun i => Set.empty_subset _, ?_,
    fun i => by simp, fun i => Set.empty_subset _, fun i => ?_⟩
  · rw [h1, iIndepSet_iff_meas_biInter hm]
    intro S
    have h4 := (h3.precomp (g := fun i : Fin k => (i : ℕ)) Fin.val_injective).measure_inter_preimage_eq_mul S
      (sets := fun _ => {true}) fun i _ => measurableSet_singleton _
    exact h4
  · rw [h1, Set.compl_empty, Set.inter_univ, probReal_univ, mul_one]
    exact h2 i

/-- **A bad party removed with a constant chance.** Findings on its declines that come with chance `p` a round, whatever
came before, with no other cause and no excuse, meet every premise of `Excused`. -/
theorem excused_met (p : unitInterval) :
    Excused (LedgerSpace.coins p) (BlindRace.past Bool) (fun _ => ∅) (fun t => {ω | ω t = true}) (fun _ => ∅)
      0 p 0 := by
  have h0 : ∀ t, (LedgerSpace.coins p)⟦(∅ : Set (ℕ → Bool))|BlindRace.past Bool t⟧ = fun _ => (0 : ℝ) := fun t => by
    rw [Set.indicator_empty]; exact condExp_const ((BlindRace.past Bool).le t) 0
  have he : ∀ t, MeasurableSet[BlindRace.past Bool (t + 1)] (∅ : Set (ℕ → Bool)) := fun t =>
    @MeasurableSet.empty _ (BlindRace.past Bool (t + 1))
  refine ⟨he, LedgerSpace.coins_known, he,
    fun _ => Set.empty_disjoint _, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [h0 t]; exact Eventually.of_forall fun _ _ => rfl
  · exact (LedgerSpace.coins_exact p t).mono fun ω h _ => h
  · rw [Set.inter_empty, h0 t]; exact Eventually.of_forall fun _ _ => by simp

end Veil.JointDrawsControls
