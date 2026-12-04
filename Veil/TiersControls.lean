/-
veil: negative controls for `Veil.Tiers`. PROOFS, 4 December 2026.
The statements are those of statements/TiersControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Tiers

open scoped BigOperators

namespace Veil.TiersControls

open Veil Veil.Tiers

/-- (helper) `1` is the largest value of `(0, 1)`. -/
theorem ctl_mth : IsMth 1 (![0, 1] : Fin 2 → ℝ) 1 := by
  refine show _ ∧ _ from ⟨?_, ?_⟩
  · have h : (Finset.univ.filter (fun p : Fin 2 => (1 : ℝ) < (![0, 1] : Fin 2 → ℝ) p)) = ∅ := by
      ext p
      fin_cases p <;> simp
    rw [h]
    simp
  · exact Finset.card_pos.mpr ⟨1, by simp⟩

/-- **Control for `three_tiers`: the common level is not always the `m`-th largest exposure.** A first reading of
Proposition C.1 is "a common level `ℓ ≥ φ` (the `m`-th largest exposure)". Three parties, `m = 2`, `c = 1`, no records,
demands `(1, 1, 10)`, allotment `3`, `ϖ = 1/2`: the allocation `(1, 1, 2)` is optimal (it has the largest floor, `2`,
and the largest total, `4`), and its second largest exposure is `1`, below the floor `2`. So no `m`-th largest exposure
is at least the floor, and `three_tiers` must take `ℓ = max φ v`. -/
theorem mth_below_floor :
    ¬ ∀ (c a ϖ α φ : ℝ) (u D e : Fin 3 → ℝ), 0 < c → (∀ p, 0 ≤ u p) → (∀ p, 0 ≤ D p) → 0 ≤ ϖ → ϖ < 1 →
      α = (1 - ϖ) / 3 → a < hazard 2 c u D → (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) → hazard 2 c u e ≤ a →
      IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ →
      (∀ e' : Fin 3 → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard 2 c u e' ≤ a →
        ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p) →
      ∃ v : ℝ, IsMth 2 e v ∧ φ ≤ v := by
  intro h
  have hb : (3 : ℝ) < hazard 2 1 (fun _ => 0) (![1, 1, 10] : Fin 3 → ℝ) := by
    have h1 := le_topSum 2 (![1, 1, 10] : Fin 3 → ℝ) {0, 2} (by decide)
    rw [Finset.sum_pair (by decide)] at h1
    unfold hazard
    simp at h1 ⊢
    linarith
  have hhe : hazard 2 1 (fun _ => 0) (![1, 1, 2] : Fin 3 → ℝ) ≤ 3 := by
    have h1 := topSum_le_lp 2 (![1, 1, 2] : Fin 3 → ℝ) 1 (by simp)
    unfold hazard
    simp [Fin.sum_univ_three] at h1 ⊢
    linarith
  have hφ : IsGreatest {ψ : ℝ | ∀ p, min ((![1, 1, 10] : Fin 3 → ℝ) p) ψ ≤ (![1, 1, 2] : Fin 3 → ℝ) p} 2 := by
    constructor
    · intro p
      fin_cases p <;> simp
    · intro ψ hψ
      have h2 := hψ 2
      simp at h2
      rcases h2 with h2 | h2
      · linarith
      · exact h2
  obtain ⟨v, hv, hφv⟩ := h 1 3 (1 / 2) (1 / 6) 2 (fun _ => 0) ![1, 1, 10] ![1, 1, 2] one_pos (fun _ => le_rfl)
    (by intro p; fin_cases p <;> simp) (by norm_num) (by norm_num) (by norm_num) hb
    (by intro p; fin_cases p <;> simp) (by intro p; fin_cases p <;> norm_num) hhe hφ (by
      intro e' h0 hD hhaz ψ hψ
      have a02 := le_topSum 2 e' {0, 2} (by decide)
      have a12 := le_topSum 2 e' {1, 2} (by decide)
      rw [Finset.sum_pair (by decide)] at a02 a12
      unfold hazard at hhaz
      have d0 := hD 0
      have d1 := hD 1
      have l0 := hψ 0
      have l1 := hψ 1
      have l2 := hψ 2
      have p0 := h0 0
      have p1 := h0 1
      simp at hhaz d0 d1 l0 l1 l2
      simp only [Fin.sum_univ_three]
      simp
      rcases l2 with l2 | l2
      · linarith
      · rcases l0 with l0 | l0
        · rcases l1 with l1 | l1
          · linarith
          · linarith
        · linarith)
  have hsub : Finset.univ.filter (fun p : Fin 3 => v ≤ (![1, 1, 2] : Fin 3 → ℝ) p) ⊆ {2} := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    fin_cases q
    · simp at hq'
      linarith
    · simp at hq'
      linarith
    · simp
  have hcard := Finset.card_le_card hsub
  have h2 := hv.2
  rw [Finset.card_singleton] at hcard
  omega

/-- **Control for `hazard_raise_top`: the party must hold at least the `m`-th largest exposure.** Exposures `(0, 1)`,
`m = 1`, `c = 1`, no records: raising party `0` by `1/2` leaves `Top_1 = 1`, so the hazard does not rise by
`(c + u p)·δ = 1/2`. -/
theorem raise_top_needs_level :
    ¬ ∀ (e : Fin 2 → ℝ) (v δ : ℝ) (p : Fin 2), IsMth 1 e v → 0 ≤ δ →
      hazard 1 1 (fun _ => 0) (Function.update e p (e p + δ)) = hazard 1 1 (fun _ => 0) e + (1 + 0) * δ := by
  intro h
  have h1 := h ![0, 1] 1 (1 / 2) 0 ctl_mth (by norm_num)
  have hup := topSum_le_lp 1 (Function.update (![0, 1] : Fin 2 → ℝ) 0 ((![0, 1] : Fin 2 → ℝ) 0 + 1 / 2)) 1
    (by simp)
  have hlo := le_topSum 1 (![0, 1] : Fin 2 → ℝ) {1} (by simp)
  unfold hazard at h1
  simp [Fin.sum_univ_two] at h1 hup hlo
  rw [max_eq_right (by norm_num : (2 : ℝ)⁻¹ - 1 ≤ 0)] at hup
  linarith

/-- **Control for `hazard_raise_below`: the raise must stop at the common level.** Exposures `(0, 1)`, `m = 1`,
`c = 1`, no records, `v = 1`: raising party `0` by `2` takes it past `v`, and `Top_1` rises from `1` to `2`, so the
hazard does not rise by `u p·δ = 0` only. -/
theorem raise_below_needs_cap :
    ¬ ∀ (e : Fin 2 → ℝ) (v δ : ℝ) (p : Fin 2), IsMth 1 e v → e p < v → 0 ≤ δ →
      hazard 1 1 (fun _ => 0) (Function.update e p (e p + δ)) = hazard 1 1 (fun _ => 0) e + 0 * δ := by
  intro h
  have h1 := h ![0, 1] 1 2 0 ctl_mth (by norm_num) (by norm_num)
  have hup := topSum_le_lp 1 (![0, 1] : Fin 2 → ℝ) 1 (by simp)
  have hlo := le_topSum 1 (Function.update (![0, 1] : Fin 2 → ℝ) 0 ((![0, 1] : Fin 2 → ℝ) 0 + 2)) {0} (by simp)
  unfold hazard at h1
  simp [Fin.sum_univ_two] at h1 hup hlo
  linarith

end Veil.TiersControls
