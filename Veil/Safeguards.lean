/-
veil: release 46, the menu of safeguards in Lean (the catalog's Section 3). PROOFS, 9 December 2026.
The statements are those of statements/Safeguards_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Claims of the catalog's Section 3, the menu of safeguards, that no earlier release states. Selection from a menu
(the catalog's Section 3.2): selected after the data, a certificate can fail with `K` times the level of each of `K`
bounds (`select_after_data`); a split level (`split_level`) and fresh, independent evidence (`fresh_evidence`) keep the
selected bound valid. Funding a timely remedy (the catalog's Section 3.3): what falls due must be covered by its
deadline (`timely_needs_cover`), and solvency at the end does not pay an earlier deadline (`final_solvency_not_timely`).
Levers of the catalog's Section 3.5: verdicts that differ on a share `q` of paired transformations certify an error rate
of at least `q/2` (`disagreement_error_rate`), and agreement certifies nothing (`agreement_certifies_nothing`); a
payload of `B` bits needs records carrying at least `B` bits (`payload_records`).
-/
import Veil.Rest

open scoped BigOperators

namespace Veil.Safeguards

open Veil

/-! ## Selection from a menu (the catalog's Section 3.2) -/

/-- **Selecting after the data spends every bound's confidence (the catalog's Section 3.2, "Selection from a menu").**
For `K ≥ 1` configurations and a level `α ≥ 0` with `K·α ≤ 1`, there is a finite law of the qualification data under
which each configuration's certificate fails with chance exactly `α`, while the configuration selected from the data,
the one the data favor, which here is the one whose certificate fails, has a failed certificate with chance `K·α`. -/
theorem select_after_data (K : ℕ) (hK : 0 < K) (α : ℝ) (hα : 0 ≤ α) (hKα : K * α ≤ 1) :
    ∃ (X : Type) (_ : Fintype X) (P : X → ℝ) (fail : Fin K → X → Bool) (sel : X → Fin K),
      (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ k, Rest.massOf P (fun x => fail k x = true) = α) ∧
      Rest.massOf P (fun x => fail (sel x) x = true) = K * α := by
  refine ⟨Option (Fin K), inferInstance, fun x => x.elim (1 - K * α) (fun _ => α),
    fun k x => decide (x = some k), fun x => x.elim ⟨0, hK⟩ id, ?_, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | none => show 0 ≤ 1 - K * α; linarith
    | some _ => exact hα
  · rw [Fintype.sum_option]
    simp
  · intro k
    unfold Rest.massOf
    rw [Fintype.sum_option]
    simp
  · unfold Rest.massOf
    rw [Fintype.sum_option]
    simp

/-- **Splitting the level keeps any selection valid (the catalog's Section 3.2, "Selection from a menu").** Under any
finite law, if the certificate of configuration `k` fails with chance at most `α k`, the certificate of the
configuration chosen by any rule from the data, however it depends on them, fails with chance at most `Σ_k α k`: the
bounds hold together on one event, whose failure is charged once. -/
theorem split_level {X : Type} [Fintype X] {K : ℕ} (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (fail : Fin K → X → Bool)
    (α : Fin K → ℝ) (hα : ∀ k, Rest.massOf P (fun x => fail k x = true) ≤ α k) (sel : X → Fin K) :
    Rest.massOf P (fun x => fail (sel x) x = true) ≤ ∑ k, α k := by
  unfold Rest.massOf at hα ⊢
  calc ∑ x, (if fail (sel x) x = true then P x else 0)
      ≤ ∑ x, ∑ k, (if fail k x = true then P x else 0) := by
        apply Finset.sum_le_sum
        intro x _
        exact Finset.single_le_sum (f := fun k => if fail k x = true then P x else 0)
          (fun k _ => by by_cases hk : fail k x = true <;> simp [hk, hP x]) (Finset.mem_univ (sel x))
    _ = ∑ k, ∑ x, (if fail k x = true then P x else 0) := Finset.sum_comm
    _ ≤ ∑ k, α k := Finset.sum_le_sum (fun k _ => hα k)

/-- **Fresh evidence keeps the selected bound at its own level (the catalog's Section 3.2, "Selection from a menu").**
Let the configuration be selected by any rule `sel` from one set of data `x`, and qualified on fresh evidence `y` drawn
independently of `x` (the pair's law is the product `P x · Q y`, with `P` a law). If each configuration's certificate,
read on the fresh evidence, fails with chance at most `α`, the selected configuration's certificate fails with chance
at most `α`: only the frozen configuration's level is spent. -/
theorem fresh_evidence {X Y : Type} [Fintype X] [Fintype Y] {K : ℕ} (P : X → ℝ) (Q : Y → ℝ) (hP : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (fail : Fin K → Y → Bool) (α : ℝ)
    (hα : ∀ k, Rest.massOf Q (fun y => fail k y = true) ≤ α) (sel : X → Fin K) :
    Rest.massOf (fun z : X × Y => P z.1 * Q z.2) (fun z => fail (sel z.1) z.2 = true) ≤ α := by
  unfold Rest.massOf at hα ⊢
  rw [Fintype.sum_prod_type]
  calc ∑ x, ∑ y, (if fail (sel x) y = true then P x * Q y else 0)
      = ∑ x, P x * ∑ y, (if fail (sel x) y = true then Q y else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : fail (sel x) y = true <;> simp [h]
    _ ≤ ∑ x, P x * α := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hα (sel x)) (hP x))
    _ = α := by rw [← Finset.sum_mul, hP1, one_mul]

/-! ## Funding a timely remedy (the catalog's Section 3.3, item 3) -/

/-- **What falls due must be covered by its deadline (the catalog's Section 3.3, "Funding a timely remedy").** Deadlines
are `0, …, n − 1`; remedy `t` costs `c t` and is due at deadline `t`; asset `s` can be collected and used from time `s`
on. A plan pays `x s t ≥ 0` of asset `s` toward remedy `t`, only if `s ≤ t` (an asset not yet collectable pays no
earlier deadline), uses at most `a s` of each asset, and pays each remedy in full. If such a plan exists, then for every
deadline `t` the assets collectable by `t` cover what falls due by `t`. -/
theorem timely_needs_cover (n : ℕ) (a c : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (hx0 : ∀ s t, 0 ≤ x s t)
    (hxt : ∀ s t, t < s → x s t = 0) (hxa : ∀ s < n, ∑ t ∈ Finset.range n, x s t ≤ a s)
    (hxc : ∀ t < n, ∑ s ∈ Finset.range n, x s t = c t) :
    ∀ t < n, ∑ u ∈ Finset.range (t + 1), c u ≤ ∑ s ∈ Finset.range (t + 1), a s := by
  intro t ht
  have hsub : Finset.range (t + 1) ⊆ Finset.range n := Finset.range_subset_range.mpr (by omega)
  have h1 : ∑ u ∈ Finset.range (t + 1), c u = ∑ u ∈ Finset.range (t + 1), ∑ s ∈ Finset.range n, x s u :=
    Finset.sum_congr rfl (fun u hu => (hxc u (by simp at hu; omega)).symm)
  have h2 : ∑ s ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t + 1), x s u =
      ∑ s ∈ Finset.range n, ∑ u ∈ Finset.range (t + 1), x s u := by
    apply Finset.sum_subset hsub
    intro s hs hs'
    apply Finset.sum_eq_zero
    intro u hu
    apply hxt
    simp at hs' hu
    omega
  rw [h1, Finset.sum_comm, ← h2]
  apply Finset.sum_le_sum
  intro s hs
  calc ∑ u ∈ Finset.range (t + 1), x s u ≤ ∑ u ∈ Finset.range n, x s u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hx0 s u)
    _ ≤ a s := hxa s (by simp at hs; omega)

/-- **Solvency at the end does not pay an earlier deadline (the catalog's Section 3.3, "Funding a timely remedy").** Two
remedies of cost `1`, due at deadlines `0` and `1`, and assets of `2` collectable only from time `1`: the assets cover
the total due, yet no plan pays the first remedy by its deadline. -/
theorem final_solvency_not_timely :
    ∑ _u ∈ Finset.range 2, (1 : ℝ) ≤ ∑ s ∈ Finset.range 2, (if s = 1 then (2 : ℝ) else 0) ∧
    ¬ ∃ x : ℕ → ℕ → ℝ, (∀ s t, 0 ≤ x s t) ∧ (∀ s t, t < s → x s t = 0) ∧
      (∀ s < 2, ∑ t ∈ Finset.range 2, x s t ≤ (if s = 1 then (2 : ℝ) else 0)) ∧
      (∀ t < 2, ∑ s ∈ Finset.range 2, x s t = 1) := by
  refine ⟨by simp, ?_⟩
  rintro ⟨x, h0, h1, h2, h3⟩
  have h := timely_needs_cover 2 (fun s => if s = 1 then (2 : ℝ) else 0) (fun _ => 1) x h0 h1 h2 h3 0 (by norm_num)
  norm_num at h

/-! ## Levers of the catalog's Section 3.5 -/

/-- **Disagreement certifies errors (the catalog's Section 3.5, safeguard C22).** Let each pair `x` (weight `P x`, any
finite law) have a correct decision `d x` that both of its members must receive, and verdicts `v₁ x`, `v₂ x` on its two
members. If the verdicts differ on a share `q` of the pairs, they are wrong at a rate of at least `q/2` over the pairs'
members. -/
theorem disagreement_error_rate {X D : Type} [Fintype X] [DecidableEq D] (P : X → ℝ) (hP : ∀ x, 0 ≤ P x)
    (d v₁ v₂ : X → D) :
    Rest.massOf P (fun x => v₁ x ≠ v₂ x) / 2 ≤
      (Rest.massOf P (fun x => v₁ x ≠ d x) + Rest.massOf P (fun x => v₂ x ≠ d x)) / 2 := by
  have h : Rest.massOf P (fun x => v₁ x ≠ v₂ x) ≤
      Rest.massOf P (fun x => v₁ x ≠ d x) + Rest.massOf P (fun x => v₂ x ≠ d x) := by
    unfold Rest.massOf
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hPx := hP x
    by_cases h12 : v₁ x = v₂ x
    · rw [ite_eq_right (not_not.mpr h12)]
      apply add_nonneg
      · by_cases h1 : v₁ x ≠ d x
        · rw [ite_eq_left h1]; exact hPx
        · rw [ite_eq_right h1]
      · by_cases h2 : v₂ x ≠ d x
        · rw [ite_eq_left h2]; exact hPx
        · rw [ite_eq_right h2]
    · rw [ite_eq_left (show v₁ x ≠ v₂ x from h12)]
      by_cases h1 : v₁ x = d x
      · have h2 : v₂ x ≠ d x := fun h => h12 (h1.trans h.symm)
        rw [ite_eq_left h2]
        have : 0 ≤ (if v₁ x ≠ d x then P x else 0) := by
          by_cases h1' : v₁ x ≠ d x
          · rw [ite_eq_left h1']; exact hPx
          · rw [ite_eq_right h1']
        linarith
      · rw [ite_eq_left (show v₁ x ≠ d x from h1)]
        have : 0 ≤ (if v₂ x ≠ d x then P x else 0) := by
          by_cases h2' : v₂ x ≠ d x
          · rw [ite_eq_left h2']; exact hPx
          · rw [ite_eq_right h2']
        linarith
  linarith

/-- **Agreement certifies nothing (the catalog's Section 3.5, safeguard C22).** Verdicts that agree on every pair may
all be wrong: under a law of one pair, both verdicts `true` against the correct `false` disagree on no pair and err on
every member. -/
theorem agreement_certifies_nothing :
    Rest.massOf (fun _ : Unit => (1 : ℝ)) (fun _ => (true : Bool) ≠ true) = 0 ∧
      Rest.massOf (fun _ : Unit => (1 : ℝ)) (fun _ => (true : Bool) ≠ false) = 1 := by
  constructor <;> simp [Rest.massOf]

/-- **A payload of `B` bits needs at least `B/b` records of `b` bits (the catalog's Section 3.5, safeguards O4 and
O21).** If every payload of `B` bits can be recovered from `n` records, each one of at most `2^b` values (the rendered
content of a typed field of `b` bits), the encoding is injective and `B ≤ n·b`. -/
theorem payload_records {B n b : ℕ} (enc : (Fin B → Bool) → (Fin n → Fin (2 ^ b))) (henc : Function.Injective enc) :
    B ≤ n * b := by
  have h := Fintype.card_le_of_injective enc henc
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
  rw [← pow_mul] at h
  have h' := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h
  linarith [mul_comm b n]

end Veil.Safeguards
