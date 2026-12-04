/-
veil: negative controls for `Veil.Rule`. PROOFS, 4 December 2026.
The statements are those of statements/RuleControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
The supplements, marked so, prove what the read found stated more weakly than the paper says, or a premise found
redundant; `repair_passes_from_eleven` proves the text's full claim that the worked repair test holds exactly when
`T ≥ 11`, which `Veil.Rule.repair_numbers` states only at 10 and 11.
-/
import Veil.Rule

open scoped BigOperators ENNReal NNReal

namespace Veil.RuleControls

open Veil Veil.Rule

noncomputable section

/-- **`exclude_strict` needs `0 ≤ g`.** With `g = −1`, `ib = 1`, `lam = 0`, `u = 1/100`, `uo = 0`, unit demand and
`e = 1`, the other premises hold and withdrawing raises the worst-case total hazard. -/
theorem exclude_strict_needs_hg :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) * 0 < 1 / 100 ∧ (0 : ℝ) < 1 ∧
      ¬ riskHazard 1 (-1) 1 (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1 / 100) (fun _ => 0) (fun _ => 1)
          (Function.update (fun _ => 1) 0 0) <
        riskHazard 1 (-1) 1 (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1 / 100) (fun _ => 0) (fun _ => 1) (fun _ => 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [riskHazard_fin1, riskHazard_fin1]
  simp
  norm_num

/-- **`exclude_strict` needs `lam q ≤ ib`.** With `g = 1`, `ib = 0`, `lam = 1`, `u = 1/100`, `uo = 0`, unit demand and
`e = 1`, the other premises hold and withdrawing raises the worst-case total hazard. -/
theorem exclude_strict_needs_hlam :
    (0 : ℝ) ≤ 1 ∧ (1 : ℝ) * 0 < 1 / 100 ∧ (0 : ℝ) < 1 ∧
      ¬ riskHazard 1 1 0 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1 / 100) (fun _ => 0) (fun _ => 1)
          (Function.update (fun _ => 1) 0 0) <
        riskHazard 1 1 0 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1 / 100) (fun _ => 0) (fun _ => 1) (fun _ => 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [riskHazard_fin1, riskHazard_fin1]
  simp
  norm_num

/-- **`least_refuses` needs the strict own-hazard premise.** In the equality case of `tie_at_equality` the weak
premises hold and serving in full is a least plan. -/
theorem least_refuses_needs_strict :
    LeastPlan 1 (1 / 10) (1 / 5) (fun _ : Fin 1 => (1 / 5 : ℝ)) (fun _ => 1 / 100) (fun _ => 1 / 20) (fun _ => 1)
        (fun _ => 1) ∧
      (1 / 5 : ℝ) ≤ 1 / 5 ∧ (1 / 5 : ℝ) * (1 / 20) ≤ 1 / 100 ∧ (fun _ : Fin 1 => (1 : ℝ)) 0 ≠ 0 := by
  refine ⟨⟨fun p => ⟨by norm_num, le_rfl⟩, fun e' _ => ?_⟩, le_rfl, by norm_num, by norm_num⟩
  have h := (tie_at_equality).1
  unfold tieHazard at h
  rw [h, h]

/-- **`least_exists` (and `selection_exists`) need `D ≥ 0`.** With a negative demand there is no plan in the box. -/
theorem least_exists_needs_hD :
    ¬ ∃ e : Fin 1 → ℝ, LeastPlan 1 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => -1) e := by
  rintro ⟨e, he, _⟩
  have := he 0
  linarith [this.1, this.2]

/-- The one-outcome process (every round has outcome `0`). -/
def oneProcess : Process (Fin 1) where
  law := fun _ _ => 1
  nonneg := fun _ _ => zero_le_one
  total := fun _ => by simp

/-- **`expected_spend_bound` needs cover.** A harm in every round, allotment `0`, `G` always holding: the chance of a
harm in one round is `1`, above the chance that `G` fails plus the expected spending, `0`. -/
theorem expected_spend_bound_needs_hcover :
    ¬ harmWithin oneProcess (fun _ _ => true) 1 [] ≤
        failWithin oneProcess (fun _ => true) 1 [] + spendWhile oneProcess (fun _ _ => true) (fun _ => true) (fun _ => 0) 1 [] := by
  simp [harmWithin, failWithin, spendWhile, oneProcess]

/-- **`expected_spend_le_remaining` needs spend.** No harm, allotment `1/2`, allowance `0`: cover holds and the
expected spending over one round, `1/2`, exceeds what remains, `0`. -/
theorem expected_spend_le_remaining_needs_hspend :
    (∀ h, harmNext oneProcess (fun _ _ => false) h ≤ (fun _ => (1 / 2 : ℝ)) h) ∧
      ¬ spendWhile oneProcess (fun _ _ => false) (fun _ => true) (fun _ => 1 / 2) 1 [] ≤ remaining 0 (fun _ : List (Fin 1) => (1 / 2 : ℝ)) [] := by
  refine ⟨fun h => ?_, ?_⟩
  · simp [harmNext, oneProcess]
  · simp [spendWhile, remaining, oneProcess]

/-- **`expected_spend_le_remaining` needs cover.** No harm, allotment `−1`, allowance `−1`: spend holds at every
history (what remains is `−1` plus the rounds behind) and the expected spending over no rounds, `0`, exceeds `−1`. -/
theorem expected_spend_le_remaining_needs_hcover :
    (∀ h, Reach oneProcess h → (fun _ => true) h = true → (fun _ => (-1 : ℝ)) h ≤ remaining (-1) (fun _ => -1) h) ∧
      ¬ spendWhile oneProcess (fun _ _ => false) (fun _ => true) (fun _ => -1) 0 [] ≤ remaining (-1) (fun _ : List (Fin 1) => (-1 : ℝ)) [] := by
  have hrem : ∀ h : List (Fin 1), remaining (-1) (fun _ : List (Fin 1) => (-1 : ℝ)) h = -1 + h.length := by
    intro h
    induction h with
    | nil => simp [remaining]
    | cons x t ih =>
      rw [remaining, ih]
      push_cast [List.length_cons]
      ring
  refine ⟨fun h _ _ => ?_, ?_⟩
  · rw [hrem]
    have : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
    linarith
  · simp [spendWhile, remaining]

/-- **`chosen_level_within_largest` needs the choice in the grid.** Failure sets empty at levels `≤ 0` and everything
above (nested); the grid `{0}` with largest member `0`; a choice of `1`, outside the grid, fails everywhere. -/
theorem chosen_level_needs_hch :
    ¬ {ω : Unit | ω ∈ (fun a : ℚ => if a ≤ 0 then (∅ : Set Unit) else Set.univ) ((fun _ => (1 : ℚ)) ω)} ⊆
        (fun a : ℚ => if a ≤ 0 then (∅ : Set Unit) else Set.univ) 0 := by
  intro h
  have := h (Set.mem_univ ())
  simp at this

/-- **`least_hazard_mono` needs `0 ≤ ib`.** One party, unit demand, `ib = ib' = −1`, potency `1` then `2`, nothing
else: serving is least in both rounds, at `−1` and `−2`; the least falls although every input rose or stayed. -/
theorem least_hazard_mono_needs_hib :
    LeastPlan 1 1 (-1) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) ∧
      LeastPlan 1 2 (-1) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) ∧
      ¬ riskHazard 1 1 (-1) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) ≤
        riskHazard 1 2 (-1) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) := by
  have hr : ∀ g : ℝ, ∀ e : Fin 1 → ℝ,
      riskHazard 1 g (-1) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) (fun _ => 0) (fun _ => 1) e = -(g * e 0) := by
    intro g e
    rw [riskHazard_fin1]
    ring
  refine ⟨⟨fun p => ⟨by norm_num, le_rfl⟩, fun e' he' => ?_⟩, ⟨fun p => ⟨by norm_num, le_rfl⟩, fun e' he' => ?_⟩, ?_⟩
  · rw [hr, hr]
    linarith [(he' 0).2]
  · rw [hr, hr]
    linarith [(he' 0).2]
  · rw [hr, hr]
    norm_num

/-- **`level_commit_cost` needs `x ≠ 0`.** At `d = 1`, `x = 0` (Lean's `log 0 = 0`) the two sides differ. -/
theorem level_commit_cost_needs_hx :
    (1 * Real.log (6 / (0 * 1)) + 0 * 1) - (1 * Real.log (6 / 1) + 1) ≠ 1 * (0 - 1 - Real.log 0) := by
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  simp
  linarith

/-- **Supplement: `level_commit_cost` without `0 < d` and with `x ≠ 0` only.** The premise `hd` is redundant. -/
theorem level_commit_cost_weak (d x : ℝ) (hx : x ≠ 0) :
    (d * Real.log (6 / (x * d)) + x * d) - (d * Real.log (6 / d) + d) = d * (x - 1 - Real.log x) := by
  rcases eq_or_ne d 0 with hd | hd
  · subst hd
    simp
  · have h6 : (6 : ℝ) ≠ 0 := by norm_num
    rw [Real.log_div h6 (mul_ne_zero hx hd), Real.log_mul hx hd, Real.log_div h6 hd]
    ring

/-- **`coupled_minimax` needs `l1 ≤ i1`.** With `(i1, l1, i2, l2) = (1, 2, 0, 3)` the other premises hold and at
the share `1` the worst case `1` is below the claimed least `3/2`. -/
theorem coupled_minimax_needs_h1 :
    (0 : ℝ) ≤ 3 ∧ (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 3 ∧ (0 : ℝ) < (1 - 0) + (3 - 2) ∧
      ¬ ((1 : ℝ) * 3 - 0 * 2) / ((1 - 0) + (3 - 2)) ≤ max (1 * 1 + 2 * (1 - 1)) (0 * 1 + 3 * (1 - 1)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- **`coupled_minimax` needs `i2 ≤ i1`.** With `(i1, l1, i2, l2) = (0, 0, 1, 2)` the other premises hold and the
claimed share `(l2 − l1)/Δ = 2` is outside `[0, 1]`. -/
theorem coupled_minimax_needs_hi :
    (0 : ℝ) ≤ 0 ∧ (1 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℝ) < (0 - 1) + (2 - 0) ∧
      ¬ ((2 : ℝ) - 0) / ((0 - 1) + (2 - 0)) ≤ 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- The control's hazards: two rounds, two plans; round one `2` or `3`, round two `0` or `2`. -/
def bigHaz (t : Fin 2) (a : Bool) : ℝ := if t = 0 then (if a then 3 else 2) else (if a then 2 else 0)

/-- **`roundwise_least_chance` needs `h ≤ 1`.** With hazards above one, each round's least plan has the larger
`1 − ∏ (1 − h)`. -/
theorem roundwise_least_chance_needs_h1 :
    (∀ t a, bigHaz t false ≤ bigHaz t a) ∧
      ¬ 1 - ∏ t, (1 - bigHaz t false) ≤ 1 - ∏ t, (1 - bigHaz t true) := by
  refine ⟨fun t a => ?_, ?_⟩
  · fin_cases t <;> cases a <;> simp [bigHaz] <;> norm_num
  · rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp [bigHaz]
    norm_num

/-- **Supplement: `roundwise_least_chance` without `0 ≤ h`.** The premise `h0` is redundant. -/
theorem roundwise_least_chance_weak {A : Type} (T : ℕ) (h : Fin T → A → ℝ) (gr f : Fin T → A)
    (h1 : ∀ t a, h t a ≤ 1) (hgr : ∀ t a, h t (gr t) ≤ h t a) :
    1 - ∏ t, (1 - h t (gr t)) ≤ 1 - ∏ t, (1 - h t (f t)) := by
  have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun t => 1 - h t (f t)) (g := fun t => 1 - h t (gr t))
    (fun t _ => by linarith [h1 t (f t)]) (fun t _ => by linarith [hgr t (f t)])
  linarith

/-- **`repair_pass_iff` needs `0 < q`.** At `q = 0` the test passes whatever the repair costs. -/
theorem repair_pass_iff_needs_hq :
    ¬ ((1 + 1) * (0 : ℝ) + (((1 : ℕ) : ℝ) - 1) * (0 * 0) ≤ ((1 : ℕ) : ℝ) * 0 ↔ (1 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * (1 - 0)) := by
  norm_num

/-- **`repair_total_le` needs `0 ≤ ρ`.** With `ρ = −1/2`, one round sums to `1`, above `1/(1 − ρ) = 2/3`. -/
theorem repair_total_le_needs_hρ0 :
    ¬ ∑ t ∈ Finset.range 1, (1 + 0) * (1 : ℝ) * (-1 / 2) ^ t ≤ (1 + 0) * 1 / (1 - (-1 / 2)) := by
  norm_num

/-- **`repair_total_le` needs `ρ < 1`.** With `ρ = 1` the bound reads `1/0 = 0`. -/
theorem repair_total_le_needs_hρ1 :
    ¬ ∑ t ∈ Finset.range 1, (1 + 0) * (1 : ℝ) * 1 ^ t ≤ (1 + 0) * 1 / (1 - 1) := by
  norm_num

/-- **Supplement: the worked repair passes for every report of 11 rounds or more, and for no shorter one.** With
`q = 6/100000`, `c = 1/10` and `ρ = 99/100`, the test of `repair_pass_iff` holds exactly when `T ≥ 11`. -/
theorem repair_passes_from_eleven (T : ℕ) :
    (1 + 1 / 10) * (6 / 100000 : ℝ) + ((T : ℝ) - 1) * ((6 / 100000) * (99 / 100)) ≤ (T : ℝ) * (6 / 100000) ↔
      11 ≤ T := by
  rw [repair_pass_iff (6 / 100000) (1 / 10) (99 / 100) T (by norm_num)]
  constructor
  · intro h
    have h' : (11 : ℝ) ≤ T := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (11 : ℝ) ≤ T := by exact_mod_cast h
    linarith

end

end Veil.RuleControls
