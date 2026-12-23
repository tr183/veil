/- veil: release 57, controls for Veil.GreedyBudget. PROOFS, 23 December 2026.
The statements are those of statements/GreedyBudgetControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`. -/
import Mathlib
import Veil.GreedyBudget

/-!
# Veil.GreedyBudgetControls: what the greedy guarantees of Proposition 10.29(c) need, and their figures

1. Each part of the rule is needed: `greedy_alone_has_no_constant` (one cheap safeguard keeps out one worth any
   multiple of it) and `single_alone_has_no_constant`.
2. Each premise is needed: `monotone_needed` (safeguards that are substitutes in every context, one of which can raise
   the bound: every greedy run and every single safeguard remove `2` of a bound of `n` that others remove in full) and
   `complements_defeat_every_run` (two doors and a decoy: complements, and every run removes `ε` where two doors
   remove `1`, though the run goes on for as long as anything fits).
3. `worked_shares`: `(1 − 1/e)/2` is `0.316` and `1 − 1/e` is `0.632`, to three places. -/

open Finset

namespace Veil.GreedyBudgetControls

open Veil.GreedyBudget

/-- (helper) At unit costs the cost of a set is the number of its safeguards. -/
theorem unit_cost {ι : Type*} (A : Finset ι) : cost (fun _ => (1 : ℝ)) A = A.card := by
  simp [cost]

/-! ## 1. Each part of the rule is needed -/

/-- **Greedy alone has no constant.** Safeguard `true` costs `1` and is worth `2`; `false` costs `N` and is worth `N`;
worths add, and the budget is `N > 2`. Every greedy run takes `true`, after which `false` does not fit, and ends at
`2`, while `false` alone is worth `N`. So the best single safeguard has to be compared. -/
theorem greedy_alone_has_no_constant (N : ℝ) (hN : 2 < N) (f : Finset Bool → ℝ)
    (hf : f = fun S => ∑ x ∈ S, if x then 2 else N) (c : Bool → ℝ) (hc : c = fun x => if x then 1 else N) :
    Submodular f ∧ (∀ A B, A ⊆ B → f A ≤ f B) ∧ f ∅ = 0 ∧ (∀ x, 0 < c x) ∧
      (∀ G, Run f c N ∅ G → f G = 2) ∧ c false ≤ N ∧ f {false} = N := by
  have hv : ∀ x : Bool, (0 : ℝ) ≤ if x then 2 else N := fun x => by cases x <;> simp; linarith
  subst hf hc
  refine ⟨fun A B => (sum_union_inter).le, fun A B h => sum_le_sum_of_subset_of_nonneg h fun x _ _ => hv x, by simp,
    fun x => by cases x <;> simp; linarith, fun G hG => ?_, by simp, by simp⟩
  have hfirst : ∀ G, Run (fun S : Finset Bool => ∑ x ∈ S, if x then 2 else N) (fun x => if x then 1 else N) N
      {true} G → G = {true} := fun G h => by
    cases h with
    | stop _ => rfl
    | take x hx hfit _ _ =>
      cases x with
      | true => simp at hx
      | false => simp [cost] at hfit; linarith
  cases hG with
  | stop h =>
    have := h true (by simp) (by simp [cost]; linarith)
    simp [gain] at this
    linarith
  | take x _ _ hbest hrun =>
    cases x with
    | true =>
      rw [insert_empty_eq] at hrun
      rw [hfirst G hrun]; simp
    | false =>
      have h1 := hbest true (by simp) (by simp [cost]; linarith)
      have hN0 : N ≠ 0 := by linarith
      simp [gain, div_self hN0] at h1

/-- **The best single safeguard alone has no constant.** Of `n` safeguards, each worth `1` at a cost of `1`, a budget
of `n` buys all, worth `n`, and each alone is worth `1`. -/
theorem single_alone_has_no_constant (n : ℕ) (f : Finset (Fin n) → ℝ) (hf : f = fun S => (S.card : ℝ)) :
    Submodular f ∧ (∀ A B, A ⊆ B → f A ≤ f B) ∧ f ∅ = 0 ∧ cost (fun _ => 1) (univ : Finset (Fin n)) ≤ n ∧
      f univ = n ∧ ∀ x, f {x} = 1 := by
  subst hf
  refine ⟨fun A B => ?_, fun A B h => by simpa using card_le_card h, by simp, by rw [unit_cost]; simp, by simp,
    fun x => by simp⟩
  have := card_union_add_card_inter A B
  show ((A ∪ B).card : ℝ) + (A ∩ B).card ≤ A.card + B.card
  exact_mod_cast this.le

/-! ## 2. Each premise is needed -/

/-- (definition) The bound of the next control: with `n` safeguards that each take `1` off a bound of `n`, and one more,
`none`, that takes `2` off and undoes what the others do. -/
noncomputable def undoing (n : ℕ) (I : Finset (Option (Fin n))) : ℝ := n - if none ∈ I then 2 else (I.card : ℝ)

/-- **That no safeguard raises the bound is a premise (Proposition 10.29(c)).** In `undoing n`, `n ≥ 7`, every two
safeguards are substitutes, whatever else is installed, and every cost is `1`. But with the `n` others installed
`none` raises the bound. Every greedy run removes `2`, and no single safeguard removes more, while the `n` others are
within the budget `n` and remove all of the bound, `n`; and `2` is less than `(1 − 1/e)/2` of `n`. -/
theorem monotone_needed (n : ℕ) (hn : 7 ≤ n) :
    Substitutes (undoing n) ∧ (∀ I, 0 ≤ undoing n I) ∧
      (∀ G, Run (removed (undoing n)) (fun _ => 1) n ∅ G → removed (undoing n) G = 2) ∧
      (∀ x, removed (undoing n) {x} ≤ 2) ∧
      (∃ O : Finset (Option (Fin n)), cost (fun _ => 1) O ≤ n ∧ removed (undoing n) O = n ∧
        undoing n O < undoing n (insert none O)) ∧ 2 < (1 - Real.exp (-1)) / 2 * n := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hrem : ∀ I, removed (undoing n) I = if none ∈ I then 2 else (I.card : ℝ) := fun I => by
    simp [removed, undoing]
  have hcard : ∀ I : Finset (Option (Fin n)), none ∉ I → (I.card : ℝ) ≤ n := fun I hI => by
    have h1 : I ⊆ univ.erase none := fun x hx => mem_erase.mpr ⟨fun h => hI (h ▸ hx), mem_univ x⟩
    have h2 := card_le_card h1
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, Fintype.card_fin] at h2
    exact_mod_cast h2
  refine ⟨fun I x y hx hy hxy => ?_, fun I => ?_, fun G hG => ?_, fun x => ?_, ?_, ?_⟩
  · have hx' : x ∉ insert y I := by simp [hx, hxy]
    unfold undoing
    rw [card_insert_of_notMem hx', card_insert_of_notMem hx, card_insert_of_notMem hy]
    by_cases h1 : none ∈ I
    · simp [h1]
    · have hI : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
      by_cases h2 : x = none
      · subst h2
        have h3 : (none : Option (Fin n)) ≠ y := hxy
        simp [h1, h3]; linarith
      · by_cases h3 : y = none
        · subst h3
          have h4 : (none : Option (Fin n)) ≠ x := fun h => h2 h.symm
          simp [h1, h4]
        · have h4 : (none : Option (Fin n)) ≠ x := fun h => h2 h.symm
          have h5 : (none : Option (Fin n)) ≠ y := fun h => h3 h.symm
          simp [h1, h4, h5]; linarith
  · unfold undoing
    split_ifs with h
    · linarith
    · linarith [hcard I h]
  · have hmem : none ∈ G := by
      have hfit : cost (fun _ : Option (Fin n) => (1 : ℝ)) ∅ + 1 ≤ n := by simp [cost]; linarith
      cases hG with
      | stop h =>
        have h1 := h none (by simp) hfit
        unfold gain at h1; rw [hrem, hrem] at h1; norm_num at h1
      | take x _ _ hbest hrun =>
        refine run_subset hrun ?_
        by_cases h1 : x = none
        · subst h1; exact mem_insert_self _ _
        · exfalso
          have h2 := hbest none (by simp) hfit
          have h3 : (none : Option (Fin n)) ≠ x := fun h => h1 h.symm
          unfold gain at h2; rw [hrem, hrem, hrem] at h2
          simp [h3] at h2
    rw [hrem]; simp [hmem]
  · rw [hrem]; split_ifs <;> simp
  · refine ⟨univ.erase none, ?_, ?_, ?_⟩
    · rw [unit_cost, card_erase_of_mem (mem_univ _)]; simp
    · rw [hrem]; simp [card_erase_of_mem]
    · unfold undoing; simp [card_erase_of_mem]; linarith
  · have h1 : Real.exp (-1) ≤ 2 / 5 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      exact le_trans (by norm_num) Real.exp_one_gt_d9.le
    nlinarith

/-- **With complements every greedy run can fail (Proposition 10.29(c)).** Safeguards `0` and `1` close one door each
of two, and remove `1` only together; `2` removes `ε`, any value above `0`; every cost is `1` and the budget is `2`.
No safeguard raises the bound. Every greedy run takes `2` first and can then not close both doors, so it removes `ε`,
and no single safeguard removes more, where the two doors remove `1`. Here the run goes on for as long as anything
fits; in the paper's example of two doors it stops because neither gains anything alone. -/
theorem complements_defeat_every_run (ε : ℝ) (hε : 0 < ε) (f : Finset (Fin 3) → ℝ)
    (hf : f = fun S => (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) + if 2 ∈ S then ε else 0) :
    (∀ A B, A ⊆ B → f A ≤ f B) ∧ f ∅ = 0 ∧ (∀ G, Run f (fun _ => 1) 2 ∅ G → f G = ε) ∧ (∀ x, f {x} ≤ ε) ∧
      cost (fun _ => 1) ({0, 1} : Finset (Fin 3)) ≤ 2 ∧ f {0, 1} = 1 := by
  subst hf
  refine ⟨fun A B h => ?_, by simp, fun G hG => ?_, fun x => ?_, by rw [unit_cost]; simp, by simp⟩
  · refine add_le_add ?_ ?_
    · by_cases h1 : 0 ∈ A ∧ 1 ∈ A
      · simp [h1, h h1.1, h h1.2]
      · simp only [h1, ite_false]; split_ifs <;> norm_num
    · by_cases h1 : 2 ∈ A
      · simp [h1, h h1]
      · simp only [h1, ite_false]; split_ifs <;> linarith
  · have hcost := run_affordable hG (by simp [cost])
    have h2 : 2 ∈ G := by
      have hfit : cost (fun _ : Fin 3 => (1 : ℝ)) ∅ + 1 ≤ 2 := by simp [cost]
      cases hG with
      | stop h =>
        have h1 := h 2 (by simp) hfit
        simp [gain] at h1; linarith
      | take x _ _ hbest hrun =>
        refine run_subset hrun ?_
        by_cases h1 : x = 2
        · subst h1; exact mem_insert_self _ _
        · exfalso
          have h3 := hbest 2 (by simp) hfit
          have h4 : (2 : Fin 3) ≠ x := fun h => h1 h.symm
          fin_cases x <;> simp [gain] at h3 h4 <;> linarith
    have h3 : ¬(0 ∈ G ∧ 1 ∈ G) := fun h => by
      have h4 : ({0, 1, 2} : Finset (Fin 3)) ⊆ G := by
        intro x hx; fin_cases x <;> simp [h.1, h.2, h2]
      have h5 := card_le_card h4
      rw [unit_cost] at hcost
      have h6 : G.card ≤ 2 := by exact_mod_cast hcost
      simp at h5; omega
    simp [h2, h3]
  · fin_cases x <;> simp [hε.le]

/-! ## 3. Figures -/

/-- **The two shares in figures (Proposition 10.29(c)).** `(1 − 1/e)/2` lies between `0.316` and `0.3161`, and `1 − 1/e`
between `0.632` and `0.6322`. -/
theorem worked_shares : 0.316 < (1 - Real.exp (-1)) / 2 ∧ (1 - Real.exp (-1)) / 2 < 0.3161 ∧
    0.632 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 0.6322 := by
  have h1 : Real.exp (-1) < 0.368 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : 0.3678 < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Veil.GreedyBudgetControls
