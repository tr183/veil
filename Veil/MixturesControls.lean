/-
veil: negative controls for `Veil.Mixtures`. PROOFS, 4 December 2026.
The statements are those of statements/MixturesControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control states, as a negation, that a nearby claim is false: a premise of the matching statement dropped, or its
conclusion strengthened or changed to a form a reader might expect. Each is a true statement (a counterexample exists,
named in its docstring) and must be provable; the nearby claim itself must not be.
-/
import Veil.Mixtures

open scoped BigOperators

namespace Veil.MixturesControls

open Veil Veil.Mixtures

/-- (helper) A sum over `Fin 2 → Bool`, written out. -/
theorem sum_fin2 (F : (Fin 2 → Bool) → ℝ) :
    ∑ ω, F ω = ∑ b0 : Bool, ∑ b1 : Bool, F ![b0, b1] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  rw [sum_cons]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Fintype.sum_unique]
  congr 3

/-- **Control for `escape_mixture_le`: the blind round is common to the panel.** The bound cannot be replaced by
`s^k + (1 − s)·ρ^k`, as if each check were blind on its own: two states of chance `1/2`, pass chances `1` and `0`,
`ρ = 0`, `k = 2` give `1/2 > 1/4`. -/
theorem escape_needs_common_blind :
    ¬ ∀ (w θ : Fin 2 → ℝ) (ρ : ℝ) (k : ℕ), (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) →
      ∑ ω, w ω * θ ω ^ k ≤
        (∑ ω, if ρ < θ ω then w ω else 0) ^ k + (1 - ∑ ω, if ρ < θ ω then w ω else 0) * ρ ^ k := by
  intro h
  have := h ![1 / 2, 1 / 2] ![1, 0] 0 2 (fun ω => by fin_cases ω <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) (fun ω => by fin_cases ω <;> norm_num)
    (fun ω => by fin_cases ω <;> norm_num)
  simp [Fin.sum_univ_two] at this
  norm_num at this

/-- **Control for `escape_mixture_attained`: `ρ < 1` is needed.** At `ρ = 1` and `s = 1/2` the two-point law has no
mass above `ρ`. -/
theorem attained_needs_rho_lt_one :
    ¬ ∀ s ρ : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ ρ → ρ ≤ 1 →
      (∑ b : Bool, if ρ < (if b then (1 : ℝ) else ρ) then (if b then s else 1 - s) else 0) = s := by
  intro h
  have := h (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) le_rfl
  simp [Fintype.sum_bool] at this

/-- **Control for `moment_antitone`: chances at most `1` are needed.** One state of weight `1` and "chance" `2`:
`2^2 = 4 > 2 = 2^1`. -/
theorem moment_needs_le_one :
    ¬ ∀ (w θ : Fin 1 → ℝ) (j k : ℕ), j ≤ k → (∀ ω, 0 ≤ w ω) → (∀ ω, 0 ≤ θ ω) →
      ∑ ω, w ω * θ ω ^ k ≤ ∑ ω, w ω * θ ω ^ j := by
  intro h
  have := h (fun _ => 1) (fun _ => 2) 1 2 (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
  simp at this
  norm_num at this

/-- **Control for `honest_refusal_jensen`: the inequality runs one way.** A common state can lower the honest refusal
below its value under independence, never raise it, so the reverse fails: two states of chance `1/2` with refusal
chances `0` and `1`, `k = 2`: the refusal is `1/2`, below `1 − (1/2)^2 = 3/4`. -/
theorem jensen_one_way :
    ¬ ∀ (w χ : Fin 2 → ℝ) (k : ℕ), (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ χ ω) → (∀ ω, χ ω ≤ 1) →
      1 - (1 - ∑ ω, w ω * χ ω) ^ k ≤ 1 - ∑ ω, w ω * (1 - χ ω) ^ k := by
  intro h
  have := h ![1 / 2, 1 / 2] ![0, 1] 2 (fun ω => by fin_cases ω <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) (fun ω => by fin_cases ω <;> norm_num)
    (fun ω => by fin_cases ω <;> norm_num)
  simp [Fin.sum_univ_two] at this
  norm_num at this

/-- **Control for `refusal_union`: the independent form needs independence.** Two authorizers that each refuse with
chance `1/2`, never together (two outcomes of chance `1/2`), give some refusal with chance `1`, above
`1 − (1 − 1/2)^2 = 3/4`; only `k·f = 1` holds without independence. -/
theorem union_not_independent_form :
    ¬ ∀ (P : Fin 2 → ℝ) (R : Fin 2 → Fin 2 → Bool) (f : ℝ), (∀ ω, 0 ≤ P ω) →
      (∀ i, ∑ ω, (if R i ω = true then P ω else 0) ≤ f) →
      ∑ ω, (if ∃ i, R i ω = true then P ω else 0) ≤ 1 - (1 - f) ^ 2 := by
  intro h
  have := h ![1 / 2, 1 / 2] (fun i ω => decide (i = ω)) (1 / 2) (fun ω => by fin_cases ω <;> norm_num)
    (fun i => by fin_cases i <;> simp [Fin.sum_univ_two])
  simp [Fin.sum_univ_two] at this
  norm_num at this

/-- **Control for `frechet_all_miss`: dependent checks can miss together above the product.** Two checks that each
miss with chance `1/2`, always together, miss together with chance `1/2 > 1/4`. -/
theorem frechet_beats_product :
    ¬ ∀ (μ : Fin 2 → ℝ) (P : (Fin 2 → Bool) → ℝ), (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      (∀ i, ∑ ω, (if ω i = true then P ω else 0) = μ i) →
      ∑ ω, (if ∀ j, ω j = true then P ω else 0) ≤ ∏ i, μ i := by
  intro h
  have := h ![1 / 2, 1 / 2] (fun ω => if ω 0 = ω 1 then 1 / 2 else 0)
    (fun ω => by split_ifs <;> norm_num)
    (by rw [sum_fin2]; simp [Fintype.sum_bool])
    (fun i => by rw [sum_fin2]; fin_cases i <;> simp [Fintype.sum_bool])
  rw [sum_fin2] at this
  simp [Fintype.sum_bool, Fin.forall_fin_succ, Fin.prod_univ_two] at this
  norm_num at this

/-- **Control for `three_pass_range`: pairs do not force the independent triple.** The law with chance `1/4` on all
three passing and `1/4` on each single one passing has singles `1/2` and pairs `1/4`, and its triple `1/4` is above
the independent value `1/8`. -/
theorem pairs_do_not_fix_triple :
    ¬ ∀ P : (Fin 3 → Bool) → ℝ, (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      (∀ i, ∑ ω, (if ω i = true then P ω else 0) = 1 / 2) →
      (∀ i j, i ≠ j → ∑ ω, (if ω i = true ∧ ω j = true then P ω else 0) = 1 / 4) →
      ∑ ω, (if ∀ i, ω i = true then P ω else 0) ≤ 1 / 8 := by
  intro h
  obtain ⟨P, hP0, hP1, hm, hp, ht⟩ := three_pass_range.1 (1 / 4) (by norm_num) (by norm_num)
  have := h P hP0 hP1 hm hp
  rw [ht] at this
  norm_num at this

/-- **Control for `unbiased_estimate`: the plug-in `(y/n)^j` is biased.** A pool of two, both drawn (`n = 2`),
`j = 2`, and passes fixed at "the first passes, the second does not": `(1/2)^2 = 1/4`, while two drawn authorizers
never both pass. -/
theorem plug_in_is_biased :
    ¬ ∀ Q : (Fin 2 → Bool) → ℝ,
      ∑ A ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2, ∑ ω, Q ω *
          (((A.filter (fun i => ω i = true)).card : ℝ) / 2) ^ 2 / ((2 : ℕ).choose 2) =
        ∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2, ∑ ω, Q ω *
          (if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) / ((2 : ℕ).choose 2) := by
  intro h
  have h1 := h (fun ω => if ω = ![true, false] then 1 else 0)
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
  have hc : ((Finset.univ : Finset (Fin 2)).filter fun i => ![true, false] i = true).card = 1 := by decide
  have hn : ¬ ∀ i ∈ (Finset.univ : Finset (Fin 2)), ![true, false] i = true := by decide
  simp only [hpc, Finset.sum_singleton, ite_mul, one_mul, zero_mul, ite_div, zero_div,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, hc, hn, if_false] at h1
  norm_num at h1

/-- **Control for `record_law_moments`: the signs alternate.** Without `(−1)^i`: one state, pass chance `1/2`, `n = 1`,
`x = 0` give `1/2` on the left and `1 + 1/2` on the right. -/
theorem record_law_needs_signs :
    ¬ ∀ (w θ : Fin 1 → ℝ) (n x : ℕ),
      ∑ ω, w ω * ((n.choose x : ℝ) * θ ω ^ x * (1 - θ ω) ^ (n - x)) =
        (n.choose x : ℝ) * ∑ i ∈ Finset.range (n - x + 1),
          ((n - x).choose i : ℝ) * ∑ ω, w ω * θ ω ^ (x + i) := by
  intro h
  have := h (fun _ => 1) (fun _ => 1 / 2) 1 0
  simp [Finset.sum_range_succ] at this
  norm_num at this

/-- **Control for `records_same_law`: moments up to order `n` are needed, not up to `n − 1`.** One plant (`n = 1`),
one authorizer: pass chance `0` and pass chance `1` agree in moment `0` and give the record "one pass" chances `0` and
`1`. -/
theorem records_need_all_moments :
    ¬ ∀ (w θ w' θ' : Fin 1 → ℝ) (n : ℕ), (∀ k < n, ∑ ω, w ω * θ ω ^ k = ∑ ω, w' ω * θ' ω ^ k) →
      ∀ (N : ℕ) (r : Fin N → ℕ),
      ∏ a, ∑ ω, w ω * ((n.choose (r a) : ℝ) * θ ω ^ r a * (1 - θ ω) ^ (n - r a)) =
        ∏ a, ∑ ω, w' ω * ((n.choose (r a) : ℝ) * θ' ω ^ r a * (1 - θ' ω) ^ (n - r a)) := by
  intro h
  have := h (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) 1
    (fun k hk => by interval_cases k; simp) 1 (fun _ => 1)
  simp at this

/-- **Control for `moments_not_tail`: `n + 2` points are needed.** On `n + 1 = 2` points, laws with equal moments of
orders `0` and `1` put the same mass above every line (the moment equations have one solution when the points differ,
and the mass is a function of the law when they coincide); shown at `n = 1`, `ρ = 1/2`. -/
theorem moments_tail_needs_two_extra_points :
    ¬ ∃ θ w w' : Fin 2 → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ w' i) ∧
      ∑ i, w i = 1 ∧ (∀ k ≤ 1, ∑ i, w i * θ i ^ k = ∑ i, w' i * θ i ^ k) ∧
      (∑ i, if (1 / 2 : ℝ) < θ i then w i else 0) ≠ ∑ i, if (1 / 2 : ℝ) < θ i then w' i else 0 := by
  rintro ⟨θ, w, w', hθ, hw, hw', hsum, hmom, hne⟩
  have h0 := hmom 0 (by norm_num)
  have h1 := hmom 1 (by norm_num)
  simp only [Fin.sum_univ_two, pow_zero, mul_one, pow_one] at h0 h1 hne
  have hprod : (w 0 - w' 0) * (θ 0 - θ 1) = 0 := by linear_combination h1 - θ 1 * h0
  by_cases a0 : (1 / 2 : ℝ) < θ 0 <;> by_cases a1 : (1 / 2 : ℝ) < θ 1 <;>
    simp only [a0, a1, if_true, if_false, ite_true, ite_false, add_zero, zero_add] at hne
  · exact hne h0
  · rcases mul_eq_zero.1 hprod with h | h
    · exact hne (by linarith)
    · linarith
  · rcases mul_eq_zero.1 hprod with h | h
    · exact hne (by linarith)
    · linarith
  · exact hne rfl

/-- **Control for `worked_authorizers`: a target at the floor is never reached.** At the target `s = 1/100` no `k`
reaches it, so "within the target exactly when `k ≥ 3`" fails (at `k = 3`). -/
theorem worked_target_at_floor :
    ¬ ∀ k : ℕ, (1 / 100 : ℝ) + (1 - 1 / 100) * (77 / 500) ^ k ≤ 1 / 100 ↔ 3 ≤ k := by
  intro h
  have := (h 3).2 le_rfl
  norm_num at this

/-- **Control for `worked_refusal`: the reported `0.1941` is the independent form, not the union bound.**
`3·f_A = 0.2082` is not `0.1941` to four decimals. -/
theorem refusal_not_union_value :
    ¬ |3 * (694 / 10000 : ℝ) - 1941 / 10000| ≤ 1 / (2 * 10 ^ 4) := by
  rw [abs_le]
  norm_num

/-- **Control for `plants_for_one_percent`: the level is `δ/6`.** At `δ_s = δ = 1/1000`, 865 plants already suffice,
so "exactly when `n ≥ 866`" fails at `n = 865`. -/
theorem plants_need_level_sixth :
    ¬ ∀ n : ℕ, 0 < n → (1 - (1 / 1000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 100 ↔ 866 ≤ n) := by
  intro h
  have h1 : 1 - (1 / 1000 : ℝ) ^ ((1 : ℝ) / (865 : ℕ)) ≤ 1 / 100 := by
    rw [plants_log_iff 1000 (by norm_num) 865 (by norm_num) _ (by norm_num)]
    have l2 := Real.log_two_lt_d9
    norm_num at l2
    have hl : Real.log 1000 ≤ 10 * Real.log 2 := by
      rw [← Real.log_rpow (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
    obtain ⟨ha1, -⟩ := neg_log_one_sub (1 / 100) (by norm_num) (by norm_num)
    norm_num at ha1 ⊢
    nlinarith
  have := (h 865 (by norm_num)).1 h1
  norm_num at this

/-- **Control for `plants_for_one_in_a_million`: the count is not the rough `ln(1/δ_s)/p`.** The approximation
`ln(6000)·10⁶ ≈ 8,699,515` overstates the least count: `8,699,514` plants already suffice, so "exactly when
`n ≥ 8,699,515`" fails at `n = 8,699,514`. -/
theorem plants_million_not_rough :
    ¬ ∀ n : ℕ, 0 < n → (1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 10 ^ 6 ↔ 8699515 ≤ n) := by
  intro h
  have h1 := (plants_for_one_in_a_million 8699514 (by norm_num)).2 (by norm_num)
  have := (h 8699514 (by norm_num)).1 (by exact_mod_cast h1)
  norm_num at this

end Veil.MixturesControls
