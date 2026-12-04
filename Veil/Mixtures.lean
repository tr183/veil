/-
veil: what checks certify when they are not independent (Section 7). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Mixtures_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Section 7 bounds the escape chance by `s + (1 − s)·ρ_A^k` and the honest refusal chance by `1 − (1 − f_A)^k`, and then
argues that neither form is a special assumption about how checks fail together; it states what plants can and cannot
estimate. This file states those claims and the numbers of the section's worked example. Laws are finite: a finite type
`Ω` of states with weights `w ω ≥ 0` (chances; where needed they sum to one); `θ ω` is the chance that an authorizer
passes an attempt (or a plant) in state `ω`, and the authorizers of a panel pass independently given the state, so all
`k` pass with chance `Σ_ω w ω·θ ω^k`. Chances are real numbers; no probability theory is formalized.
-/
import Mathlib

open scoped BigOperators

namespace Veil.Mixtures

/-- **The blind round is the worst case for a given tail (Section 7).** Authorizers pass an attempt independently
given the state, each with chance `θ ω ∈ [0, 1]`, under a law `w` on the states. Let `s` be the chance that
`θ ω > ρ`. All `k` pass with chance at most `s + (1 − s)·ρ^k`: so the form of the escape bound needs only that the
pass chance exceeds `ρ` with chance at most `s`, not that blind rounds are a separate event. -/
theorem escape_mixture_le {Ω : Type*} [Fintype Ω] (w θ : Ω → ℝ) (ρ : ℝ) (k : ℕ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hθ0 : ∀ ω, 0 ≤ θ ω) (hθ1 : ∀ ω, θ ω ≤ 1) :
    ∑ ω, w ω * θ ω ^ k ≤
      (∑ ω, if ρ < θ ω then w ω else 0) + (1 - ∑ ω, if ρ < θ ω then w ω else 0) * ρ ^ k := by
  have key : ∀ ω, w ω * θ ω ^ k ≤
      (if ρ < θ ω then w ω else 0) + (if ρ < θ ω then 0 else w ω) * ρ ^ k := by
    intro ω
    by_cases h : ρ < θ ω
    · rw [if_pos h, if_pos h, zero_mul, add_zero]
      exact mul_le_of_le_one_right (hw0 ω) (pow_le_one₀ (hθ0 ω) (hθ1 ω))
    · rw [if_neg h, if_neg h, zero_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hθ0 ω) (le_of_not_gt h) k) (hw0 ω)
  have hsplit : ∑ ω, (if ρ < θ ω then (0 : ℝ) else w ω) + ∑ ω, (if ρ < θ ω then w ω else 0) = ∑ ω, w ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  calc ∑ ω, w ω * θ ω ^ k
      ≤ ∑ ω, ((if ρ < θ ω then w ω else 0) + (if ρ < θ ω then 0 else w ω) * ρ ^ k) :=
        Finset.sum_le_sum fun ω _ => key ω
    _ = (∑ ω, if ρ < θ ω then w ω else 0) + (∑ ω, if ρ < θ ω then (0 : ℝ) else w ω) * ρ ^ k := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = _ := by
        rw [show (∑ ω, if ρ < θ ω then (0 : ℝ) else w ω) = 1 - ∑ ω, if ρ < θ ω then w ω else 0 by linarith]

/-- **The two-point law attains it (Section 7).** For `s ∈ [0, 1]` and `ρ ∈ [0, 1)`, the law that puts weight `s` on
the pass chance `1` (a blind round) and `1 − s` on `ρ` is a law of pass chances in `[0, 1]`, its chance of a pass
chance above `ρ` is `s`, and all `k` pass with chance exactly `s + (1 − s)·ρ^k`. -/
theorem escape_mixture_attained (s ρ : ℝ) (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ b : Bool, 0 ≤ (if b then s else 1 - s)) ∧ (∑ b : Bool, (if b then s else 1 - s)) = 1 ∧
      (∀ b : Bool, 0 ≤ (if b then (1 : ℝ) else ρ) ∧ (if b then (1 : ℝ) else ρ) ≤ 1) ∧
      (∑ b : Bool, if ρ < (if b then (1 : ℝ) else ρ) then (if b then s else 1 - s) else 0) = s ∧
      ∑ b : Bool, (if b then s else 1 - s) * (if b then (1 : ℝ) else ρ) ^ k = s + (1 - s) * ρ ^ k := by
  refine ⟨fun b => ?_, ?_, fun b => ?_, ?_, ?_⟩
  · cases b <;> simp [hs0] <;> linarith
  · simp [Fintype.sum_bool]
  · cases b <;> simp [hρ0, hρ1.le]
  · simp [Fintype.sum_bool, hρ1]
  · simp [Fintype.sum_bool]

/-- **Pairs bound every larger panel (Section 7).** For pass chances in `[0, 1]` and `j ≤ k`, the chance that all `k`
pass is at most the chance that all `j` pass: `Σ w·θ^k ≤ Σ w·θ^j`. With `j = 2`: the rate at which pairs of
authorizers both pass indistinguishable plants bounds the escape chance for every `k ≥ 2`. -/
theorem moment_antitone {Ω : Type*} [Fintype Ω] (w θ : Ω → ℝ) (j k : ℕ) (hjk : j ≤ k)
    (hw0 : ∀ ω, 0 ≤ w ω) (hθ0 : ∀ ω, 0 ≤ θ ω) (hθ1 : ∀ ω, θ ω ≤ 1) :
    ∑ ω, w ω * θ ω ^ k ≤ ∑ ω, w ω * θ ω ^ j := by
  exact Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hθ0 ω) (hθ1 ω) hjk) (hw0 ω)

/-- **The honest refusal under a common state (Section 7, Jensen's inequality).** Each of `k` honest authorizers
refuses an honest action with chance `χ ω ∈ [0, 1]` given the state, independently given the state, under a law `w`;
`f = Σ_ω w ω·χ ω` is the mean refusal chance. The action is refused with chance `1 − Σ_ω w ω·(1 − χ ω)^k`, at most
`1 − (1 − f)^k`, the value under independence. -/
theorem honest_refusal_jensen {Ω : Type*} [Fintype Ω] (w χ : Ω → ℝ) (k : ℕ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hχ0 : ∀ ω, 0 ≤ χ ω) (hχ1 : ∀ ω, χ ω ≤ 1) :
    1 - ∑ ω, w ω * (1 - χ ω) ^ k ≤ 1 - (1 - ∑ ω, w ω * χ ω) ^ k := by
  have h1 : 1 - ∑ ω, w ω * χ ω = ∑ ω, w ω * (1 - χ ω) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
  rw [h1]
  have := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w (fun ω => 1 - χ ω) (fun ω _ => hw0 ω) hw1
    (fun ω _ => sub_nonneg.2 (hχ1 ω)) k
  linarith

/-- **`k·f` needs no independence (Section 7, the union bound).** Outcomes `ω` of a finite space have chances
`P ω ≥ 0`; `R i ω` says that authorizer `i` refuses. If each of the `k` authorizers refuses with chance at most `f`,
some authorizer refuses with chance at most `k·f`, whatever the dependence between them. -/
theorem refusal_union {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (k : ℕ) (R : Fin k → Ω → Bool) (f : ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hf : ∀ i, ∑ ω, (if R i ω = true then P ω else 0) ≤ f) :
    ∑ ω, (if ∃ i, R i ω = true then P ω else 0) ≤ k * f := by
  have hnn : ∀ i ω, 0 ≤ (if R i ω = true then P ω else 0) := fun i ω => by
    split_ifs
    · exact hP ω
    · exact le_refl 0
  have h1 : ∀ ω, (if ∃ i, R i ω = true then P ω else 0) ≤ ∑ i, (if R i ω = true then P ω else 0) := by
    intro ω
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      calc P ω = (if R i ω = true then P ω else 0) := by rw [if_pos hi]
        _ ≤ ∑ i, (if R i ω = true then P ω else 0) :=
          Finset.single_le_sum (f := fun i => if R i ω = true then P ω else 0) (fun j _ => hnn j ω)
            (Finset.mem_univ i)
    · exact Finset.sum_nonneg fun i _ => hnn i ω
  calc ∑ ω, (if ∃ i, R i ω = true then P ω else 0) ≤ ∑ ω, ∑ i, (if R i ω = true then P ω else 0) :=
        Finset.sum_le_sum fun ω _ => h1 ω
    _ = ∑ i, ∑ ω, (if R i ω = true then P ω else 0) := Finset.sum_comm
    _ ≤ ∑ _i : Fin k, f := Finset.sum_le_sum fun i _ => hf i
    _ = k * f := by simp

/-- (helper) On `Fin k → Bool`, "every coordinate is `true`" picks out one outcome. -/
theorem sum_all_true {k : ℕ} (F : (Fin k → Bool) → ℝ) :
    ∑ ω, (if ∀ j, ω j = true then F ω else 0) = F (fun _ => true) := by
  have hall : ∀ ω : Fin k → Bool, (∀ j, ω j = true) ↔ (fun _ => true) = ω := fun ω => by
    constructor
    · intro h
      funext j
      exact (h j).symm
    · rintro rfl j
      rfl
  simp only [hall]
  simp

/-- (helper) The marginal of a product law on `Fin k → Bool`: the outcomes with coordinate `i` true carry
`g i true` times the product of the other coordinates' totals. -/
theorem prod_marginal {k : ℕ} (g : Fin k → Bool → ℝ) (hg : ∀ j, g j true + g j false = 1) (i : Fin k) :
    ∑ ω : Fin k → Bool, (if ω i = true then ∏ j, g j (ω j) else 0) = g i true := by
  classical
  let h : Fin k → Bool → ℝ := fun j b => if j = i then (if b = true then g j b else 0) else g j b
  have hpt : ∀ ω : Fin k → Bool, (if ω i = true then ∏ j, g j (ω j) else 0) = ∏ j, h j (ω j) := by
    intro ω
    by_cases hω : ω i = true
    · rw [if_pos hω]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · simp only [h]
        rw [if_pos hj, hj, if_pos hω]
      · simp only [h]
        rw [if_neg hj]
    · rw [if_neg hω]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, hω])
  have hcol : ∀ j, ∑ b, h j b = if j = i then g i true else 1 := by
    intro j
    by_cases hj : j = i
    · rw [if_pos hj, Fintype.sum_bool]
      simp only [h, if_pos hj]
      simp [hj]
    · rw [if_neg hj, Fintype.sum_bool]
      simp only [h, if_neg hj]
      exact hg j
  rw [Finset.sum_congr rfl fun ω _ => hpt ω, ← Fintype.prod_sum, Finset.prod_congr rfl fun j _ => hcol j,
    Finset.prod_ite_eq']
  simp

/-- (helper) A product law on `Fin k → Bool` sums to one when each coordinate's weights do. -/
theorem prod_total {k : ℕ} (g : Fin k → Bool → ℝ) (hg : ∀ j, g j true + g j false = 1) :
    ∑ ω : Fin k → Bool, ∏ j, g j (ω j) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [Fintype.sum_bool, hg]

/-- **Under arbitrary dependence the checks can all miss as often as the best one (Section 7, Fréchet–Hoeffding).**
For `k > 0` checks with miss chances `μ i ∈ [0, 1]`, some joint law of the misses (a law on `Fin k → Bool`, `true`
for a miss) has exactly these miss chances and has all `k` miss together with chance equal to the least of them; and
under every joint law all miss together with chance at most each `μ i`. -/
theorem frechet_all_miss (k : ℕ) (hk : 0 < k) (μ : Fin k → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∀ i, μ i ≤ 1) :
    (∃ P : (Fin k → Bool) → ℝ, (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1 ∧
      (∀ i, ∑ ω, (if ω i = true then P ω else 0) = μ i) ∧
      ∃ i, ∑ ω, (if ∀ j, ω j = true then P ω else 0) = μ i) ∧
    ∀ P : (Fin k → Bool) → ℝ, (∀ ω, 0 ≤ P ω) → (∀ i, ∑ ω, (if ω i = true then P ω else 0) = μ i) →
      ∀ i, ∑ ω, (if ∀ j, ω j = true then P ω else 0) ≤ μ i := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ μ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hmin : ∀ i, μ i0 ≤ μ i := fun i => hi0 i (Finset.mem_univ i)
    have hm1 : μ i0 ≤ 1 := hμ1 i0
    let p : Fin k → ℝ := fun i => (μ i - μ i0) / (1 - μ i0)
    have hp0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (sub_nonneg.2 (hmin i)) (sub_nonneg.2 hm1)
    have hpm : ∀ i, (1 - μ i0) * p i = μ i - μ i0 := by
      intro i
      rcases eq_or_lt_of_le hm1 with h | h
      · have : μ i = 1 := le_antisymm (hμ1 i) (h ▸ hmin i)
        simp [p, h, this]
      · have hne : (1 - μ i0) ≠ 0 := by linarith
        simp only [p]
        field_simp
    have hp1 : ∀ i, p i ≤ 1 := by
      intro i
      rcases eq_or_lt_of_le hm1 with h | h
      · simp [p, h]
      · rw [div_le_one (by linarith)]
        linarith [hμ1 i]
    let g : Fin k → Bool → ℝ := fun i b => if b = true then p i else 1 - p i
    have hg : ∀ j, g j true + g j false = 1 := fun j => by simp [g]
    have hg0 : ∀ j b, 0 ≤ g j b := fun j b => by
      cases b
      · simp only [g, Bool.false_eq_true, if_false]
        linarith [hp1 j]
      · simp only [g, if_true]
        exact hp0 j
    let P : (Fin k → Bool) → ℝ := fun ω => (1 - μ i0) * ∏ j, g j (ω j) + (if ∀ j, ω j = true then μ i0 else 0)
    refine ⟨P, fun ω => ?_, ?_, fun i => ?_, i0, ?_⟩
    · refine add_nonneg (mul_nonneg (sub_nonneg.2 hm1) (Finset.prod_nonneg fun j _ => hg0 j (ω j))) ?_
      split_ifs
      · exact hμ0 i0
      · exact le_refl 0
    · simp only [P, Finset.sum_add_distrib, ← Finset.mul_sum, prod_total g hg]
      rw [sum_all_true]
      ring
    · have hsplit : ∀ ω : Fin k → Bool, (if ω i = true then P ω else 0) =
          (1 - μ i0) * (if ω i = true then ∏ j, g j (ω j) else 0) + (if ∀ j, ω j = true then μ i0 else 0) := by
        intro ω
        by_cases hω : ω i = true
        · simp [P, hω]
        · have hn : ¬ ∀ j, ω j = true := fun h' => hω (h' i)
          simp [P, hω, hn]
      rw [Finset.sum_congr rfl fun ω _ => hsplit ω, Finset.sum_add_distrib, ← Finset.mul_sum,
        prod_marginal g hg i, sum_all_true]
      have hgt : g i true = p i := by simp [g]
      rw [hgt]
      linarith [hpm i]
    · rw [sum_all_true P]
      have h0 : ∏ j, g j true = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, p])
      simp only [P, h0, mul_zero, zero_add]
      simp
  · intro P hP0 hmarg i
    rw [← hmarg i]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : ∀ j, ω j = true
    · rw [if_pos h, if_pos (h i)]
    · rw [if_neg h]
      split_ifs
      · exact hP0 ω
      · exact le_refl 0

/-- (helper) A sum over `Fin (n + 1) → Bool` splits on the first coordinate. -/
theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ ω, F ω = ∑ b : Bool, ∑ f : Fin n → Bool, F (Matrix.vecCons b f) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

/-- (helper) A sum over `Fin 3 → Bool`, written out. -/
theorem sum_fin3 (F : (Fin 3 → Bool) → ℝ) :
    ∑ ω, F ω = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, F ![b0, b1, b2] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  rw [sum_cons]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [sum_cons]
  refine Finset.sum_congr rfl fun b2 _ => ?_
  rw [Fintype.sum_unique]
  congr 3

/-- **Pairs do not fix the joint pass (Section 7, "Classes").** Three authorizers that each pass with chance `1/2`,
and each two together with chance `1/4`, may all pass together with any chance from `0` to `1/4`: for every
`t ∈ [0, 1/4]` some joint law on `Fin 3 → Bool` has these single and pair chances and the triple chance `t`; and
under every such law the triple chance lies in `[0, 1/4]`. -/
theorem three_pass_range :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → ∃ P : (Fin 3 → Bool) → ℝ, (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1 ∧
      (∀ i, ∑ ω, (if ω i = true then P ω else 0) = 1 / 2) ∧
      (∀ i j, i ≠ j → ∑ ω, (if ω i = true ∧ ω j = true then P ω else 0) = 1 / 4) ∧
      ∑ ω, (if ∀ i, ω i = true then P ω else 0) = t) ∧
    ∀ P : (Fin 3 → Bool) → ℝ, (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      (∀ i, ∑ ω, (if ω i = true then P ω else 0) = 1 / 2) →
      (∀ i j, i ≠ j → ∑ ω, (if ω i = true ∧ ω j = true then P ω else 0) = 1 / 4) →
      0 ≤ ∑ ω, (if ∀ i, ω i = true then P ω else 0) ∧ ∑ ω, (if ∀ i, ω i = true then P ω else 0) ≤ 1 / 4 := by
  refine ⟨fun t ht0 ht1 => ?_, fun P hP0 _ _ hpair => ⟨?_, ?_⟩⟩
  · refine ⟨fun ω => if (ω 0 ^^ ω 1 ^^ ω 2) = true then t else 1 / 4 - t, fun ω => ?_, ?_, fun i => ?_,
      fun i j hij => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact ht0
      · linarith
    · rw [sum_fin3]
      simp [Fintype.sum_bool]
      ring
    · rw [sum_fin3]
      fin_cases i <;> simp [Fintype.sum_bool] <;> ring
    · rw [sum_fin3]
      fin_cases i <;> fin_cases j <;> simp [Fintype.sum_bool] at hij ⊢ <;> ring
    · rw [sum_fin3]
      simp [Fintype.sum_bool, Fin.forall_fin_succ]
  · exact Finset.sum_nonneg fun ω _ => by
      split_ifs
      · exact hP0 ω
      · exact le_refl 0
  · rw [← hpair 0 1 (by decide)]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : ∀ i, ω i = true
    · rw [if_pos h, if_pos ⟨h 0, h 1⟩]
    · rw [if_neg h]
      split_ifs
      · exact hP0 ω
      · exact le_refl 0

/-- (helper) The sets of size `n` that contain a given set `S` of size `j ≤ n`, among `N` elements, number
`C(N − j, n − j)`. -/
theorem card_supersets {N n : ℕ} (S : Finset (Fin N)) (hjn : S.card ≤ n) :
    (((Finset.univ : Finset (Fin N)).powersetCard n).filter fun A => S ⊆ A).card =
      (N - S.card).choose (n - S.card) := by
  classical
  have hc : ((Finset.univ : Finset (Fin N)) \ S).card = N - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  rw [← hc, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun A => A \ S) (fun B => B ∪ S) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hA.2, hA.1.2]
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
    have hdisj : Disjoint B S := by
      rw [Finset.disjoint_left]
      intro a ha haS
      exact (Finset.mem_sdiff.1 (hB.1 ha)).2 haS
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdisj, hB.2]
    omega
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA
    exact Finset.sdiff_union_of_subset hA.2
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hB
    have hdisj : Disjoint B S := by
      rw [Finset.disjoint_left]
      intro a ha haS
      exact (Finset.mem_sdiff.1 (hB.1 ha)).2 haS
    exact Finset.union_sdiff_cancel_right hdisj

/-- (helper) Double counting: summed over the sets `A` of size `n`, the number of `j`-subsets of `A ∩ T` is
`C(|T|, j)·C(N − j, n − j)`. -/
theorem sum_choose_inter {N n j : ℕ} (hjn : j ≤ n) (T : Finset (Fin N)) :
    ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n, (A ∩ T).card.choose j =
      T.card.choose j * (N - j).choose (n - j) := by
  classical
  have h1 : ∀ A : Finset (Fin N), (A ∩ T).card.choose j =
      ∑ S ∈ T.powersetCard j, if S ⊆ A then 1 else 0 := by
    intro A
    rw [← Finset.card_powersetCard, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
    tauto
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ S ∈ T.powersetCard j,
      (∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n, if S ⊆ A then 1 else 0) = (N - j).choose (n - j) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.sum_boole, Nat.cast_id, card_supersets S (by rw [hS.2]; exact hjn), hS.2]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- **An unbiased estimate of a joint pass from one plant (Section 7).** A pool of `N` authorizers; on a plant their
passes have any joint law `Q` on `Fin N → Bool` (no independence assumed). `n ≤ N` of them are drawn uniformly, a set
`A` of `n`, independently of the passes, and `y` of the drawn pass. The mean of `C(y, j)/C(n, j)` (`j ≤ n`) equals
the chance that `j` authorizers drawn uniformly from the pool all pass. -/
theorem unbiased_estimate (N n j : ℕ) (hjn : j ≤ n) (hnN : n ≤ N) (Q : (Fin N → Bool) → ℝ) :
    ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n, ∑ ω, Q ω *
        (((A.filter (fun i => ω i = true)).card.choose j : ℝ) / (n.choose j)) / (N.choose n) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, ∑ ω, Q ω *
        (if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) / (N.choose j) := by
  classical
  have hNn : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hnN).ne'
  have hnj : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjn).ne'
  have hNj : (N.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hjn.trans hnN)).ne'
  have hid : (N.choose n : ℝ) * n.choose j = N.choose j * (N - j).choose (n - j) := by
    exact_mod_cast Nat.choose_mul (n := N) hjn
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin N)).powersetCard j)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  set T := (Finset.univ : Finset (Fin N)).filter fun i => ω i = true with hT
  have hA : ∀ A : Finset (Fin N), A.filter (fun i => ω i = true) = A ∩ T := by
    intro A
    ext i
    simp [hT]
  have hS : ∀ S : Finset (Fin N), (∀ i ∈ S, ω i = true) ↔ S ⊆ T := by
    intro S
    simp [hT, Finset.subset_iff]
  have hcount : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
      (if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) = T.card.choose j := by
    simp only [hS]
    rw [Finset.sum_boole]
    congr 1
    rw [← Finset.card_powersetCard]
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Finset.subset_univ S, h.2⟩, h.1⟩⟩
  have hsum : ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      (((A.filter (fun i => ω i = true)).card.choose j : ℕ) : ℝ) = T.card.choose j * (N - j).choose (n - j) := by
    simp only [hA]
    exact_mod_cast sum_choose_inter hjn T
  calc ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n, Q ω *
        (((A.filter (fun i => ω i = true)).card.choose j : ℝ) / (n.choose j)) / (N.choose n)
      = Q ω * (∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          (((A.filter (fun i => ω i = true)).card.choose j : ℕ) : ℝ)) / ((n.choose j) * (N.choose n)) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun A _ => ?_
        ring
    _ = Q ω * (T.card.choose j) / (N.choose j) := by
        rw [hsum, div_eq_div_iff (mul_ne_zero hnj hNn) hNj]
        have hid' : (n.choose j : ℝ) * N.choose n = N.choose j * (N - j).choose (n - j) := by
          rw [mul_comm]
          exact hid
        rw [hid']
        ring
    _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, Q ω *
          (if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) / (N.choose j) := by
        rw [← Finset.sum_div, ← Finset.mul_sum, hcount]

/-- (helper) `(1 − θ)^m = Σ_{i ≤ m} C(m, i)·(−1)^i·θ^i`. -/
theorem one_sub_pow (θ : ℝ) (m : ℕ) :
    (1 - θ) ^ m = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (-1) ^ i * θ ^ i := by
  rw [show (1 - θ) = -θ + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, neg_pow]
  ring

/-- **A test's record is linear in the moments (Section 7, "Why moments and seats").** An authorizer whose pass chance
`θ` has the law `w` on a finite set of states sees `n` plants and passes `x` of them with chance
`Σ_ω w ω·C(n, x)·θ ω^x·(1 − θ ω)^(n − x)`, which is `C(n, x)·Σ_{i ≤ n − x} C(n − x, i)·(−1)^i·M_{x + i}`, where
`M_k = Σ_ω w ω·θ ω^k` is the `k`-th moment. (For `x > n` both sides are `0`.) -/
theorem record_law_moments {Ω : Type*} [Fintype Ω] (w θ : Ω → ℝ) (n x : ℕ) :
    ∑ ω, w ω * ((n.choose x : ℝ) * θ ω ^ x * (1 - θ ω) ^ (n - x)) =
      (n.choose x : ℝ) * ∑ i ∈ Finset.range (n - x + 1),
        ((n - x).choose i : ℝ) * (-1) ^ i * ∑ ω, w ω * θ ω ^ (x + i) := by
  calc ∑ ω, w ω * ((n.choose x : ℝ) * θ ω ^ x * (1 - θ ω) ^ (n - x))
      = ∑ ω, ∑ i ∈ Finset.range (n - x + 1),
          (n.choose x : ℝ) * (((n - x).choose i : ℝ) * (-1) ^ i * (w ω * θ ω ^ (x + i))) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [one_sub_pow, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i ∈ Finset.range (n - x + 1), ∑ ω,
          (n.choose x : ℝ) * (((n - x).choose i : ℝ) * (-1) ^ i * (w ω * θ ω ^ (x + i))) := Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- **Equal moments, equal records, whatever the number of authorizers (Section 7).** Two laws `(w, θ)` and
`(w', θ')` of pass chances with equal moments of orders `0` to `n`. If `N` authorizers' pass chances are drawn
independently from the law, and each sees `n` plants, every record `r` (authorizer `a` passing `r a` plants) has the
same chance under both laws. -/
theorem records_same_law {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (w θ : Ω → ℝ) (w' θ' : Ω' → ℝ) (n : ℕ)
    (hmom : ∀ k ≤ n, ∑ ω, w ω * θ ω ^ k = ∑ ω, w' ω * θ' ω ^ k) (N : ℕ) (r : Fin N → ℕ) :
    ∏ a, ∑ ω, w ω * ((n.choose (r a) : ℝ) * θ ω ^ r a * (1 - θ ω) ^ (n - r a)) =
      ∏ a, ∑ ω, w' ω * ((n.choose (r a) : ℝ) * θ' ω ^ r a * (1 - θ' ω) ^ (n - r a)) := by
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [record_law_moments, record_law_moments]
  by_cases hx : r a ≤ n
  · congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hmom (r a + i) (by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- (helper) `max x 0 − max (−x) 0 = x`. -/
theorem pos_sub_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

/-- **Moments do not fix the share above a line (Section 7).** For every `n` and every line `ρ ∈ [0, 1)`, two laws of
pass chances in `[0, 1]` on `n + 2` points, with weights summing to one and equal moments of orders `0` to `n` (so
every record of `n` plants per authorizer has the same law under both), put different mass above `ρ`. So no test of
`n` plants per authorizer, however many authorizers, certifies the share of authorizers whose pass chance exceeds
`ρ`. -/
theorem moments_not_tail (n : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ θ w w' : Fin (n + 2) → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ w' i) ∧
      ∑ i, w i = 1 ∧ (∀ k ≤ n, ∑ i, w i * θ i ^ k = ∑ i, w' i * θ i ^ k) ∧
      (∑ i, if ρ < θ i then w i else 0) ≠ ∑ i, if ρ < θ i then w' i else 0 := by
  classical
  set θ : Fin (n + 2) → ℝ := fun i => ρ + (1 - ρ) * ((i : ℕ) : ℝ) / (n + 1) with hθ
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hρ' : 0 < 1 - ρ := by linarith
  have hθ0 : θ 0 = ρ := by simp [hθ]
  have hθgt : ∀ i : Fin (n + 1), ρ < θ i.succ := by
    intro i
    simp only [hθ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have : 0 < (1 - ρ) * (((i : ℕ) : ℝ) + 1) / (n + 1) := div_pos (mul_pos hρ' (by positivity)) hn1
    linarith
  have hθrange : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1 := by
    intro i
    have hlt := i.is_lt
    have hi : ((i : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : (i : ℕ) ≤ n + 1)
    have h0 : 0 ≤ (1 - ρ) * ((i : ℕ) : ℝ) / (n + 1) := div_nonneg (mul_nonneg hρ'.le (Nat.cast_nonneg _)) hn1.le
    have h1 : (1 - ρ) * ((i : ℕ) : ℝ) / (n + 1) ≤ 1 - ρ := by
      rw [div_le_iff₀ hn1]
      exact mul_le_mul_of_nonneg_left hi hρ'.le
    simp only [hθ]
    exact ⟨by linarith, by linarith⟩
  -- the moment matrix of orders `0, …, n`, padded with a zero row, has a nonzero kernel vector `v`
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun k i => if (k : ℕ) ≤ n then θ i ^ (k : ℕ) else 0
  have hdet : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (Fin.last (n + 1)) fun i => by simp [M]
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hmomv : ∀ k ≤ n, ∑ i, v i * θ i ^ k = 0 := by
    intro k hk
    have := congrFun hMv ⟨k, by omega⟩
    simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply, Fin.val_mk] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hk, mul_comm]
  -- `v 0 ≠ 0`: otherwise the Vandermonde matrix of the other `n + 1` points would have a nonzero kernel vector
  have hv00 : v 0 ≠ 0 := by
    intro h0
    let θ' : Fin (n + 1) → ℝ := fun i => θ i.succ
    have hinj : Function.Injective θ' := by
      intro a b hab
      have hab' : (1 - ρ) * (((a : ℕ) : ℝ) + 1) / (n + 1) = (1 - ρ) * (((b : ℕ) : ℝ) + 1) / (n + 1) := by
        simp only [θ', hθ, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hab
        linarith
      rw [div_left_inj' hn1.ne'] at hab'
      have h3 := mul_left_cancel₀ hρ'.ne' hab'
      have h4 : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by linarith
      exact Fin.ext (by exact_mod_cast h4)
    have hdetV : (Matrix.vandermonde θ').transpose.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact Matrix.det_vandermonde_ne_zero_iff.2 hinj
    have hu : (Matrix.vandermonde θ').transpose.mulVec (fun i => v i.succ) = 0 := by
      funext k
      have h := hmomv (k : ℕ) (Nat.lt_succ_iff.1 k.is_lt)
      rw [Fin.sum_univ_succ, h0, zero_mul, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, Pi.zero_apply, θ']
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hu0 : (fun i : Fin (n + 1) => v i.succ) = 0 := by
      by_contra hne
      exact hdetV (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, hu⟩)
    apply hv0
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simpa using h0
    · simpa using congrFun hu0 j
  -- the positive and negative parts of `v`, normalized
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ i, max (v i) 0 := ⟨_, rfl⟩
  have hsum0 : ∑ i, v i = 0 := by
    have := hmomv 0 (Nat.zero_le n)
    simpa using this
  have hSneg : ∑ i, max (-v i) 0 = S := by
    have : ∑ i, (max (v i) 0 - max (-v i) 0) = 0 := by
      simp only [pos_sub_neg]
      exact hsum0
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hSpos : 0 < S := by
    rcases lt_or_gt_of_ne hv00 with h | h
    · rw [← hSneg]
      calc (0 : ℝ) < max (-v 0) 0 := lt_max_of_lt_left (by linarith)
        _ ≤ ∑ i, max (-v i) 0 :=
          Finset.single_le_sum (f := fun i => max (-v i) 0) (fun i _ => le_max_right _ _) (Finset.mem_univ 0)
    · rw [hSdef]
      calc (0 : ℝ) < max (v 0) 0 := lt_max_of_lt_left h
        _ ≤ ∑ i, max (v i) 0 :=
          Finset.single_le_sum (f := fun i => max (v i) 0) (fun i _ => le_max_right _ _) (Finset.mem_univ 0)
  have hsplit : ∀ u : Fin (n + 2) → ℝ, (∑ i, if ρ < θ i then u i else 0) = ∑ i, u i - u 0 := by
    intro u
    simp only [Fin.sum_univ_succ, hθ0, lt_self_iff_false, hθgt]
    simp
  refine ⟨θ, fun i => max (v i) 0 / S, fun i => max (-v i) 0 / S, hθrange,
    fun i => div_nonneg (le_max_right _ _) hSpos.le, fun i => div_nonneg (le_max_right _ _) hSpos.le, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, ← hSdef, div_self hSpos.ne']
  · intro k hk
    have h := hmomv k hk
    have hd : ∀ i, max (v i) 0 / S * θ i ^ k - max (-v i) 0 / S * θ i ^ k = v i * θ i ^ k / S := by
      intro i
      rw [show v i * θ i ^ k / S = (max (v i) 0 - max (-v i) 0) * θ i ^ k / S by rw [pos_sub_neg]]
      ring
    have : ∑ i, max (v i) 0 / S * θ i ^ k - ∑ i, max (-v i) 0 / S * θ i ^ k = 0 := by
      rw [← Finset.sum_sub_distrib]
      simp only [hd]
      rw [← Finset.sum_div, h, zero_div]
    linarith
  · intro heq
    simp only [hsplit] at heq
    rw [← Finset.sum_div, ← Finset.sum_div, hSneg, ← hSdef] at heq
    have h5 : max (v 0) 0 / S = max (-v 0) 0 / S := by linarith
    rw [div_left_inj' hSpos.ne'] at h5
    have := pos_sub_neg (v 0)
    exact hv00 (by linarith)

/-- **The worked example of Section 7 (after Proposition 7.1).** With `s = 1/100`, `q = 6/100` and `d = 9/10`, one
authorizer passes with chance at most `ρ_A = q + (1 − q)·(1 − d) = 77/500`; the escape bound `s + (1 − s)·ρ_A^k` is
within the target `15/1000` exactly when `k ≥ 3`; and to six decimals it is `0.013616` at `k = 3` and `0.033479` at
`k = 2`. -/
theorem worked_authorizers :
    (6 / 100 : ℝ) + (1 - 6 / 100) * (1 - 9 / 10) = 77 / 500 ∧
      (∀ k : ℕ, (1 / 100 : ℝ) + (1 - 1 / 100) * (77 / 500) ^ k ≤ 15 / 1000 ↔ 3 ≤ k) ∧
      |(1 / 100 : ℝ) + (1 - 1 / 100) * (77 / 500) ^ 3 - 13616 / 10 ^ 6| ≤ 1 / (2 * 10 ^ 6) ∧
      |(1 / 100 : ℝ) + (1 - 1 / 100) * (77 / 500) ^ 2 - 33479 / 10 ^ 6| ≤ 1 / (2 * 10 ^ 6) := by
  refine ⟨by norm_num, fun k => ⟨fun h => ?_, fun hk => ?_⟩, ?_, ?_⟩
  · by_contra hk
    push_neg at hk
    interval_cases k <;> norm_num at h
  · have hp : (77 / 500 : ℝ) ^ k ≤ (77 / 500) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hp' : (77 / 500 : ℝ) ^ k ≤ 456533 / 125000000 := hp.trans (by norm_num)
    linarith
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

/-- **The worked example's honest refusals (Section 7, after Proposition 7.1).** With `f = 1/100` and `q = 6/100`,
`f_A = q + (1 − q)·f = 0.0694`; three authorizers refuse an honest action with chance `1 − (1 − f)^3`, which is `0.0297`
to four decimals, when only honest ones refuse, and with chance `1 − (1 − f_A)^3`, which is `0.1941` to four decimals,
when the adversarial ones refuse every honest action. -/
theorem worked_refusal :
    (6 / 100 : ℝ) + (1 - 6 / 100) * (1 / 100) = 694 / 10000 ∧
      |1 - (1 - (1 / 100 : ℝ)) ^ 3 - 297 / 10000| ≤ 1 / (2 * 10 ^ 4) ∧
      |1 - (1 - (694 / 10000 : ℝ)) ^ 3 - 1941 / 10000| ≤ 1 / (2 * 10 ^ 4) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

/-- (helper) The plant bound in logarithms: for `D > 0`, `n > 0` and `x < 1`, `1 − (1/D)^(1/n) ≤ x` exactly when
`log D ≤ n·(−log(1 − x))`. -/
theorem plants_log_iff (D : ℝ) (hD : 0 < D) (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x < 1) :
    1 - (1 / D) ^ ((1 : ℝ) / n) ≤ x ↔ Real.log D ≤ n * (-Real.log (1 - x)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / D)]
  have e1 : (1 - Real.exp (Real.log (1 / D) * (1 / n)) ≤ x) ↔
      1 - x ≤ Real.exp (Real.log (1 / D) * (1 / n)) := by
    constructor <;> intro h <;> linarith
  rw [e1, ← Real.log_le_iff_le_exp (show (0 : ℝ) < 1 - x by linarith),
    show Real.log (1 / D) = -Real.log D by rw [one_div, Real.log_inv], mul_one_div, le_div_iff₀ hn']
  constructor <;> intro h <;>
    linarith [mul_comm (Real.log (1 - x)) (n : ℝ), mul_neg (n : ℝ) (Real.log (1 - x))]

/-- (helper) `log 6000` to within `10⁻⁸`: `6000 = 2^13·(1 − 137/512)`, with mathlib's bounds on `log 2` and sixteen
terms of the series of `log(1 − x)`. -/
theorem log_6000 : 8699514735 / 10 ^ 9 < Real.log 6000 ∧ Real.log 6000 < 8699514760 / 10 ^ 9 := by
  have h6000 : Real.log 6000 = 13 * Real.log 2 + Real.log (1 - 137 / 512) := by
    rw [show (6000 : ℝ) = 2 ^ 13 * (1 - 137 / 512) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have h137 : (0 : ℝ) < 137 / 512 := by norm_num
  have hs := Real.abs_log_sub_add_sum_range_le (x := 137 / 512) (by rw [abs_of_pos h137]; norm_num) 16
  rw [abs_of_pos h137, abs_le] at hs
  generalize Real.log (1 - 137 / 512) = l at hs h6000
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  norm_num at l2a l2b
  rw [h6000]
  constructor <;> linarith [hs.1, hs.2]

/-- (helper) `−log(1 − x)` to within `x^4/(1 − x)`: `x + x²/2 + x³/3`. -/
theorem neg_log_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x + x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / (1 - x) ≤ -Real.log (1 - x) ∧
      -Real.log (1 - x) ≤ x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / (1 - x) := by
  have hs := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) 3
  have e : ∑ i ∈ Finset.range 3, x ^ (i + 1) / ((i : ℝ) + 1) = x + x ^ 2 / 2 + x ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [e, abs_of_nonneg hx0, show (3 : ℕ) + 1 = 4 from rfl, abs_le] at hs
  constructor <;> linarith [hs.1, hs.2]

/-- **How many plants certify a joint pass of one in a hundred (Section 7, "What can be certified").** With no joint
pass in `n > 0` plants, the one-sided bound at level `δ_s` is `1 − δ_s^(1/n)`. At `δ_s = δ/6 = 1/6000` it is at most
`1/100` exactly when `n ≥ 866`. -/
theorem plants_for_one_percent (n : ℕ) (hn : 0 < n) :
    1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 100 ↔ 866 ≤ n := by
  rw [plants_log_iff 6000 (by norm_num) n hn _ (by norm_num)]
  obtain ⟨hL1, hL2⟩ := log_6000
  obtain ⟨ha1, ha2⟩ := neg_log_one_sub (1 / 100) (by norm_num) (by norm_num)
  generalize -Real.log (1 - 1 / 100) = a at ha1 ha2 ⊢
  generalize Real.log 6000 = L at hL1 hL2 ⊢
  norm_num at ha1 ha2 hL1 hL2
  have ha0 : 0 ≤ a := by linarith
  constructor
  · intro h
    by_contra hn'
    push_neg at hn'
    have hc : (n : ℝ) ≤ 865 := by exact_mod_cast (by omega : n ≤ 865)
    have := mul_le_mul_of_nonneg_right hc ha0
    linarith
  · intro h
    have hc : (866 : ℝ) ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc ha0
    linarith

/-- **How many plants certify a joint pass of one in a million (Section 7, "What can be certified").** At `δ_s = 1/6000`
the bound `1 − δ_s^(1/n)` of `n > 0` plants with no joint pass is at most `10⁻⁶` exactly when `n ≥ 8,699,511`. -/
theorem plants_for_one_in_a_million (n : ℕ) (hn : 0 < n) :
    1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 10 ^ 6 ↔ 8699511 ≤ n := by
  rw [plants_log_iff 6000 (by norm_num) n hn _ (by norm_num)]
  obtain ⟨hL1, hL2⟩ := log_6000
  obtain ⟨ha1, ha2⟩ := neg_log_one_sub (1 / 10 ^ 6) (by norm_num) (by norm_num)
  generalize -Real.log (1 - 1 / 10 ^ 6) = a at ha1 ha2 ⊢
  generalize Real.log 6000 = L at hL1 hL2 ⊢
  norm_num at ha1 ha2 hL1 hL2
  have ha0 : 0 ≤ a := by linarith
  constructor
  · intro h
    by_contra hn'
    push_neg at hn'
    have hc : (n : ℝ) ≤ 8699510 := by exact_mod_cast (by omega : n ≤ 8699510)
    have := mul_le_mul_of_nonneg_right hc ha0
    linarith
  · intro h
    have hc : (8699511 : ℝ) ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc ha0
    linarith

end Veil.Mixtures
