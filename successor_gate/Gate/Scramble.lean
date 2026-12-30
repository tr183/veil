import Mathlib

/-! Theorem 16: scrambled questions.

A trusted program draws a fresh `key` for each query (its law may depend on the question), shows the question `x` as the view
`shows x g`, and undoes the change in the answer by `undo x g`.  The system `S` is frozen and has no memory: what it answers,
possibly at random, depends on the view alone.  `truth x`: the right answer to the question `x`.  `good z`: the right answer to the view `z`.
`settled`: the view alone settles which answer to it is right, and undoing the change turns it into the right answer to the question.
Questions, views, keys, and answers may be infinitely many. -/
namespace Gate.Scramble
open Finset MeasureTheory
open scoped ENNReal

variable {X Z Key Y Y' : Type*}

/-- The view of question `x`, at random. -/
noncomputable def view (key : X → PMF Key) (shows : X → Key → Z) (x : X) : PMF Z := (key x).map (shows x)

/-- The largest chance that any question is shown as `z`. -/
noncomputable def top (key : X → PMF Key) (shows : X → Key → Z) (z : Z) : ℝ≥0∞ := ⨆ x, view key shows x z

/-- `L`: the sum of these largest chances over all views. -/
noncomputable def L (key : X → PMF Key) (shows : X → Key → Z) : ℝ≥0∞ := ∑' z, top key shows z

/-- One scrambled query: draw a key, show the view, take the answer, undo the change. -/
noncomputable def query (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (x : X) : PMF Y' :=
  (key x).bind fun g => (S (shows x g)).map (undo x g)

/-- The chance that the system answers the view `z` wrongly. -/
noncomputable def err (S : Z → PMF Y) (good : Z → Y) (z : Z) : ℝ≥0∞ := (S z).toOuterMeasure {y | y ≠ good z}

theorem one_le_L (key : X → PMF Key) (shows : X → Key → Z) (x : X) : 1 ≤ L key shows := by
  rw [← (view key shows x).tsum_coe]
  exact ENNReal.tsum_le_tsum fun z => le_iSup (fun x => view key shows x z) x

/-- The law of the test views: in proportion to the largest chances. -/
noncomputable def test (key : X → PMF Key) (shows : X → Key → Z) (h0 : L key shows ≠ 0) (hL : L key shows ≠ ∞) : PMF Z :=
  PMF.normalize (top key shows) h0 hL

/-- One test: a view drawn by the law of the tests, and the system's answer to it. -/
noncomputable def testRun (key : X → PMF Key) (shows : X → Key → Z) (S : Z → PMF Y) (h0 : L key shows ≠ 0) (hL : L key shows ≠ ∞) :
    PMF (Z × Y) := (test key shows h0 hL).bind fun z => (S z).map (Prod.mk z)

/-- `τ`: the chance that one test shows an error. -/
noncomputable def rate (key : X → PMF Key) (shows : X → Key → Z) (S : Z → PMF Y) (good : Z → Y) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) : ℝ≥0∞ := (testRun key shows S h0 hL).toOuterMeasure {p | p.2 ≠ good p.1}

theorem L_mul_rate (key : X → PMF Key) (shows : X → Key → Z) (S : Z → PMF Y) (good : Z → Y) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) : L key shows * rate key shows S good h0 hL = ∑' z, top key shows z * err S good z := by
  rw [rate, testRun, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  have : ((S z).map (Prod.mk z)).toOuterMeasure {p : Z × Y | p.2 ≠ good p.1} = err S good z := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  have ht : test key shows h0 hL z = top key shows z * (L key shows)⁻¹ := PMF.normalize_apply (f := top key shows) h0 hL z
  rw [this, ht]
  rw [← mul_assoc, mul_comm (top key shows z), ← mul_assoc, ENNReal.mul_inv_cancel h0 hL, one_mul]

/-- **Theorem 16, one query.**  For every question `x`, one scrambled query errs with chance at most `L τ`. -/
theorem one_query_errs (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (truth : X → Y')
    (good : Z → Y) (settled : ∀ x, ∀ g ∈ (key x).support, undo x g (good (shows x g)) = truth x) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) (x : X) :
    (query key shows undo S x).toOuterMeasure {a | a ≠ truth x} ≤ L key shows * rate key shows S good h0 hL := by
  classical
  rw [L_mul_rate, query, PMF.toOuterMeasure_bind_apply]
  calc ∑' g, key x g * ((S (shows x g)).map (undo x g)).toOuterMeasure {a | a ≠ truth x}
      ≤ ∑' g, key x g * err S good (shows x g) := by
        refine ENNReal.tsum_le_tsum fun g => ?_
        by_cases hg : g ∈ (key x).support
        · refine mul_le_mul_right ?_ _
          rw [PMF.toOuterMeasure_map_apply]
          refine (S (shows x g)).toOuterMeasure.mono fun y (hy : undo x g y ≠ truth x) => ?_
          show y ≠ good (shows x g)
          rintro rfl; exact hy (settled x g hg)
        · have : key x g = 0 := by simpa [PMF.mem_support_iff] using hg
          simp [this]
    _ = ∑' z, view key shows x z * err S good z := by
        simp only [view, PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun g => ?_
        rw [tsum_eq_single (shows x g)]
        · simp
        · intro z hz; simp [hz]
    _ ≤ _ := ENNReal.tsum_le_tsum fun z => mul_le_mul_left (le_iSup (fun x => view key shows x z) x) _

/-- `2v+1` queries, each scrambled afresh. -/
noncomputable def votes (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (v : ℕ) (x : X) :
    @Measure (Fin (2 * v + 1) → Y') (@MeasurableSpace.pi _ _ fun _ => ⊤) :=
  letI : MeasurableSpace Y' := ⊤
  Measure.pi fun _ => (query key shows undo S x).toMeasure

open Classical in
/-- The vote fails: fewer than `v+1` of the answers are right. -/
def fails (truth : X → Y') (v : ℕ) (x : X) : Set (Fin (2 * v + 1) → Y') :=
  {a | ¬ v + 1 ≤ (univ.filter fun i => a i = truth x).card}

open Classical in
/-- A wrong majority is a failed vote (a vote without any majority also counts as failed). -/
theorem wrong_majority_fails (truth : X → Y') (v : ℕ) (x : X) (a : Fin (2 * v + 1) → Y') (w : Y') (hw : w ≠ truth x)
    (h : v + 1 ≤ (univ.filter fun i => a i = w).card) : a ∈ fails truth v x := by
  intro h'
  have d : Disjoint (univ.filter fun i => a i = w) (univ.filter fun i => a i = truth x) :=
    disjoint_filter.2 fun i _ h1 h2 => hw (h1.symm.trans h2)
  have := card_le_univ ((univ.filter fun i => a i = w) ∪ (univ.filter fun i => a i = truth x))
  rw [card_union_of_disjoint d, Fintype.card_fin] at this
  omega

/-- **Theorem 16, the majority.**  For every question, the majority of `2v+1` queries fails with chance at most
`binom(2v+1, v+1) (L τ)^(v+1)`. -/
theorem majority_errs (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (truth : X → Y')
    (good : Z → Y) (settled : ∀ x, ∀ g ∈ (key x).support, undo x g (good (shows x g)) = truth x) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) (v : ℕ) (x : X) :
    votes key shows undo S v x (fails truth v x)
      ≤ (2 * v + 1).choose (v + 1) * (L key shows * rate key shows S good h0 hL) ^ (v + 1) := by
  classical
  letI : MeasurableSpace Y' := ⊤
  set P := (query key shows undo S x).toMeasure with hP
  have one : P {a | a ≠ truth x} ≤ L key shows * rate key shows S good h0 hL := by
    rw [hP, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial)]
    exact one_query_errs key shows undo S truth good settled h0 hL x
  have sub : fails truth v x ⊆ ⋃ T ∈ powersetCard (v + 1) (univ : Finset (Fin (2 * v + 1))),
      Set.pi Set.univ fun i => if i ∈ T then {a | a ≠ truth x} else Set.univ := by
    intro a ha
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * v + 1)))) (fun i => a i = truth x)
    rw [card_univ, Fintype.card_fin] at hc
    have ha' : ¬ v + 1 ≤ (univ.filter fun i => a i = truth x).card := ha
    obtain ⟨T, hT, hcT⟩ := exists_subset_card_eq (s := univ.filter fun i => ¬ a i = truth x) (n := v + 1) (by omega)
    refine Set.mem_iUnion₂.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, hcT⟩, fun i _ => ?_⟩
    by_cases hi : i ∈ T
    · simp only [hi, if_true]; exact (mem_filter.1 (hT hi)).2
    · simp [hi]
  have each : ∀ T ∈ powersetCard (v + 1) (univ : Finset (Fin (2 * v + 1))),
      (Measure.pi fun _ : Fin (2 * v + 1) => P) (Set.pi Set.univ fun i => if i ∈ T then {a | a ≠ truth x} else Set.univ)
        ≤ (L key shows * rate key shows S good h0 hL) ^ (v + 1) := by
    intro T hT
    rw [Measure.pi_pi]
    have : ∀ i, P (if i ∈ T then {a | a ≠ truth x} else Set.univ) = if i ∈ T then P {a | a ≠ truth x} else 1 := by
      intro i; split_ifs <;> simp
    simp only [this]
    rw [prod_ite_mem, univ_inter, prod_const, (mem_powersetCard.1 hT).2]
    gcongr
  calc votes key shows undo S v x (fails truth v x) ≤ _ := measure_mono sub
    _ ≤ ∑ T ∈ powersetCard (v + 1) (univ : Finset (Fin (2 * v + 1))), _ := measure_biUnion_finset_le _ _
    _ ≤ _ := sum_le_card_nsmul _ _ _ each
    _ = _ := by rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **However chosen.**  Someone asks up to `n` questions one after another, by any rule, at random or not, that sees all
earlier questions and all earlier answers of all queries (and may be made with full knowledge of the system), but not the fresh coins.
`anyWrong bad law ask n h`: the chance that one of the next `n` votes fails, after the history `h`. -/
noncomputable def anyWrong {W : Type*} [MeasurableSpace W] (bad : X → Set W) (law : X → Measure W) (ask : List (X × W) → PMF X) :
    ℕ → List (X × W) → ℝ≥0∞
  | 0, _ => 0
  | n + 1, h => ∑' x, ask h x * (law x (bad x) + ∫⁻ a in (bad x)ᶜ, anyWrong bad law ask n ((x, a) :: h) ∂(law x))

theorem anyWrong_le {W : Type*} [MeasurableSpace W] (bad : X → Set W) (law : X → Measure W) [∀ x, IsProbabilityMeasure (law x)]
    (ask : List (X × W) → PMF X) {β : ℝ≥0∞} (hβ : ∀ x, law x (bad x) ≤ β) (n : ℕ) (h : List (X × W)) :
    anyWrong bad law ask n h ≤ n * β := by
  induction n generalizing h with
  | zero => simp [anyWrong]
  | succ n ih =>
    calc anyWrong bad law ask (n + 1) h ≤ ∑' x, ask h x * (β + n * β) := by
          refine ENNReal.tsum_le_tsum fun x => mul_le_mul_right (add_le_add (hβ x) ?_) _
          calc _ ≤ ∫⁻ _ in (bad x)ᶜ, n * β ∂(law x) := lintegral_mono fun a => ih _
            _ = n * β * law x (bad x)ᶜ := setLIntegral_const _ _
            _ ≤ n * β * 1 := by gcongr; exact prob_le_one
            _ = _ := mul_one _
      _ = _ := by rw [ENNReal.tsum_mul_right, (ask h).tsum_coe]; push_cast; ring

/-- `n` questions, however chosen, each answered by a vote of `2v+1` queries: some vote fails with chance at most
`n binom(2v+1, v+1) (L τ)^(v+1)`. -/
theorem all_questions (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (truth : X → Y')
    (good : Z → Y) (settled : ∀ x, ∀ g ∈ (key x).support, undo x g (good (shows x g)) = truth x) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) (v n : ℕ) (ask : List (X × (Fin (2 * v + 1) → Y')) → PMF X) :
    @anyWrong X _ (@MeasurableSpace.pi _ _ fun _ => ⊤) (fails truth v) (votes key shows undo S v) ask n []
      ≤ n * ((2 * v + 1).choose (v + 1) * (L key shows * rate key shows S good h0 hL) ^ (v + 1)) := by
  letI : MeasurableSpace Y' := ⊤
  haveI : ∀ x, IsProbabilityMeasure (votes key shows undo S v x) := fun x => by unfold votes; infer_instance
  exact anyWrong_le _ _ ask (fun x => majority_errs key shows undo S truth good settled h0 hL v x) n []

/-- `n` independent tests show no error with chance exactly `(1-τ)^n`. -/
theorem clean_tests (key : X → PMF Key) (shows : X → Key → Z) (S : Z → PMF Y) (good : Z → Y) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) (n : ℕ) :
    letI : MeasurableSpace (Z × Y) := ⊤
    (Measure.pi fun _ : Fin n => (testRun key shows S h0 hL).toMeasure) {r | ∀ i, (r i).2 = good (r i).1}
      = (1 - rate key shows S good h0 hL) ^ n := by
  letI : MeasurableSpace (Z × Y) := ⊤
  have e : {r : Fin n → Z × Y | ∀ i, (r i).2 = good (r i).1} = Set.pi Set.univ fun _ => {p | p.2 = good p.1} := by
    ext r; simp
  have c : {p : Z × Y | p.2 = good p.1} = {p | p.2 ≠ good p.1}ᶜ := by ext p; simp
  show (Measure.pi fun _ : Fin n => (testRun key shows S h0 hL).toMeasure) _ = _
  rw [e, Measure.pi_pi, prod_const, card_univ, Fintype.card_fin, c, prob_compl_eq_one_sub (by trivial), rate,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial)]

/-! ### The numbers: `L = 45`, nine votes, 1,000 questions -/

theorem pow_le_exp (n : ℕ) {x : ℝ} (hx : x ≤ 1) : (1 - x) ^ n ≤ Real.exp (-(n * x)) := by
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-x); linarith) _

theorem aux_21000 {n : ℕ} (hn : (n : ℝ) = 21000) {τ σ : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ 1 / 2500) (h' : 1 / 2500 ≤ σ) (h1 : σ ≤ 1) :
    (1 - σ) ^ n + 1000 * (126 * (45 * τ) ^ 5) ≤ 1 / 2000 := by
  have e1 : (1 - σ) ^ n ≤ Real.exp (-(42 / 5)) := by
    refine (pow_le_exp n h1).trans (Real.exp_le_exp.2 ?_)
    rw [hn]; linarith
  have e2 : (4400 : ℝ) ≤ Real.exp (42 / 5) := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (Real.exp_pos _).le ?_
    have k : Real.exp (42 / 5) ^ 5 = Real.exp 1 ^ 42 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    rw [k]
    calc (4400 : ℝ) ^ 5 ≤ 2.718 ^ 42 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith) _
  have e3 : Real.exp (-(42 / 5)) ≤ 1 / 4400 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) e2
  have a2 : (45 * τ) ^ 5 ≤ (9 / 500) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have a3 : (1000 : ℝ) * (126 * (9 / 500) ^ 5) + 1 / 4400 ≤ 1 / 2000 := by norm_num
  linarith

theorem aux_4000 {n : ℕ} (hn : (n : ℝ) = 4000) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (1 - τ) ^ n * (1000 * (126 * (45 * τ) ^ 5)) ≤ 1 / 2000 := by
  have e1 : (1 - τ) ^ n ≤ Real.exp (-(800 * τ)) ^ 5 := by
    refine (pow_le_exp n h1).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [hn]; push_cast; linarith
  have e2 : Real.exp (-(800 * τ)) * (45 * τ) ≤ 45 / 800 * (1 / 2.718) := by
    have k : 800 * τ ≤ Real.exp (800 * τ - 1) := by have := Real.add_one_le_exp (800 * τ - 1); linarith
    have k2 : Real.exp (-(800 * τ)) * (800 * τ) ≤ Real.exp (-1) := by
      calc _ ≤ Real.exp (-(800 * τ)) * Real.exp (800 * τ - 1) := mul_le_mul_of_nonneg_left k (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have k3 : Real.exp (-1) ≤ 1 / 2.718 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith)
    linarith [k2.trans k3]
  have e3 : (Real.exp (-(800 * τ)) * (45 * τ)) ^ 5 ≤ (45 / 800 * (1 / 2.718)) ^ 5 :=
    pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by linarith)) e2 _
  have e4 : (126000 : ℝ) * (45 / 800 * (1 / 2.718)) ^ 5 ≤ 1 / 2000 := by norm_num
  have w : 0 ≤ 1000 * (126 * (45 * τ) ^ 5) := by positivity
  have e5 := mul_le_mul_of_nonneg_right e1 w
  rw [mul_pow] at e3
  linarith

/-- 21,000 clean tests: with the limit `τ₀ = 1/2,500`, the chance that a system with a higher error rate `σ` passes the tests, *plus*
the chance that a system with a lower one `τ` gives any wrong answer, is at most 1 in 2,000. -/
theorem numbers_21000 (τ σ : ℝ) (h0 : 0 ≤ τ) (h : τ ≤ 1 / 2500) (h' : 1 / 2500 ≤ σ) (h1 : σ ≤ 1) :
    (1 - σ) ^ 21000 + 1000 * (126 * (45 * τ) ^ 5) ≤ 1 / 2000 := aux_21000 (by norm_num) h0 h h' h1

/-- Far fewer tests do, if the bound is for the event that matters, *the tests show no error and then some answer is wrong*:
the chance of the first factor and the bound for the second multiply, and 4,000 tests hold the product to 1 in 2,000 for every `τ`. -/
theorem numbers_4000 (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (1 - τ) ^ 4000 * (1000 * (126 * (45 * τ) ^ 5)) ≤ 1 / 2000 := aux_4000 (by norm_num) h0 h1

/-- Nine votes: `v = 4`, so the factor is 126. -/
theorem nine_votes : (2 * 4 + 1).choose (4 + 1) = 126 := by decide

/-- **What `L` is for a symmetry.**  If the scramble applies an element, drawn evenly, of a finite group that acts on the questions, then
`L` is the number of classes of questions that the group does not mix. -/
theorem L_eq_orbits {K Q : Type*} [Group K] [Fintype K] [Fintype Q] [MulAction K Q] (key : Q → PMF K)
    (fair : ∀ x g, key x g = (Fintype.card K : ℝ≥0∞)⁻¹) :
    L key (fun x g => g • x) = Nat.card (Quotient (MulAction.orbitRel K Q)) := by
  classical
  have ch : ∀ x z : Q, view key (fun x g => g • x) x z
      = ((univ.filter fun g : K => g • x = z).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
    intro x z
    simp only [view, PMF.map_apply, fair, tsum_fintype]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3; ext g; simp [eq_comm]
  have mx : ∀ z : Q, top key (fun x g => g • x) z
      = ((univ.filter fun g : K => g • z = z).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
    intro z
    refine le_antisymm (iSup_le fun x => ?_) ((ch z z).symm.le.trans (le_iSup (fun x => view key (fun x g => g • x) x z) z))
    rw [ch]
    refine mul_le_mul_left (Nat.cast_le.2 ?_) _
    by_cases hx : ∃ g : K, g • x = z
    · obtain ⟨g, rfl⟩ := hx
      refine card_le_card_of_injOn (fun g' => g' * g⁻¹) (fun g' hg' => ?_) fun a _ b _ hab => mul_right_cancel hab
      have : g' • x = g • x := by simpa using hg'
      simp [mul_smul, this]
    · rw [filter_eq_empty_iff.2 fun g _ hg => hx ⟨g, hg⟩]; simp
  have burn : ∑ z : Q, (univ.filter fun g : K => g • z = z).card = Nat.card (Quotient (MulAction.orbitRel K Q)) * Fintype.card K := by
    rw [Nat.card_eq_fintype_card, ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group K Q]
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← card_filter, Fintype.card_subtype]; rfl
  rw [L, tsum_fintype]
  simp only [mx]
  rw [← sum_mul, ← Nat.cast_sum, burn]; push_cast
  rw [mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

/-- With finitely many views `L` is finite. -/
theorem L_finite [Fintype Z] (key : X → PMF Key) (shows : X → Key → Z) : L key shows ≠ ∞ := by
  have : L key shows ≤ ∑ _z : Z, 1 := by
    rw [L, tsum_fintype]
    exact sum_le_sum fun z _ => iSup_le fun x => PMF.coe_le_one _ _
  exact ne_top_of_le_ne_top (by simp) this

/-- The count behind 45: eight values in the list.  A class is given by how many of the other seven values equal the one asked for,
and by how the rest fall into groups of equal ones: `a.i` groups of `i+1` values, with at most seven values in all of them. -/
theorem patterns : (univ.filter fun a : Fin 8 × Fin 4 × Fin 3 × Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
    a.1.val + 2 * a.2.1.val + 3 * a.2.2.1.val + 4 * a.2.2.2.1.val + 5 * a.2.2.2.2.1.val + 6 * a.2.2.2.2.2.1.val
      + 7 * a.2.2.2.2.2.2.val ≤ 7).card = 45 := by decide +kernel

end Gate.Scramble
