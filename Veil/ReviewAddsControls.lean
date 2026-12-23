/-
veil: release 57, controls for `Veil.ReviewAdds` (Proposition 7.7a). PROOFS, 23 December 2026.
The statements are those of statements/ReviewAddsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ReviewAdds

/-!
# Veil.ReviewAddsControls: controls for `Veil.ReviewAdds`

The bounds of Proposition 7.7a(a) and (b) are attained for all values of their chances (`review_attained`,
`seats_attained`); that of (c) is exact with no adversarial seat (`Veil.ReviewAdds.review_own_exact`). The other
controls drop one premise and keep the rest.
(a) `unconditional_release_fails`: the chance of release has to be given the refusal.
(b) `seats_missing_together`: seats that miss together; `one_overruling_is_too_few`: a request that proceeds when one
of its refusals is overruled; `reviews_with_a_blind_draw`: reviews that have a blind state of their own, which is not
counted.
(c) `alike_one_by_one_fails`: honest seats that decide alike one by one, but not jointly; `who_else_was_drawn`: honest
seats that decide alike in each draw, but by who else was drawn; `share_must_count_reviewers`: the share `A/(N - k +
1)` of a panel of `k` in the place of `q̄_n`, which counts the reviewers too.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Veil.Advise (oplus)
open Veil.Panels (qbarK)
open Veil.ReviewAdds

namespace Veil.ReviewAddsControls

/-! ### 1. Coins -/

/-- (definition) A coin that shows `true` with chance `p`. -/
noncomputable def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- (helper) The coin is a probability law. -/
theorem coin_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (coin p) := by
  refine ⟨?_⟩
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

/-- (helper) The chance of `true`. -/
theorem coin_true {p : ℝ} (h0 : 0 ≤ p) : (coin p).real {b | b = true} = p := by
  simp [coin, Measure.real, ENNReal.toReal_ofReal h0]

/-- (helper) The chance of `false`. -/
theorem coin_false {p : ℝ} (h1 : p ≤ 1) : (coin p).real {b | b = false} = 1 - p := by
  simp [coin, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.2 h1)]

/-! ### 2. One review of a refused attempt -/

/-- **(control) The bound of Proposition 7.7a(a) is attained,** for every pair of chances: a panel that passes the
attempt with chance `β`, and a review that releases it with chance `ρ` whatever the panel does. -/
theorem review_attained (β ρ : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ μ : Measure (Bool × Bool), IsProbabilityMeasure μ ∧ ∃ Pass Rel : Set (Bool × Bool), MeasurableSet Pass ∧
      μ.real Pass = β ∧ (μ[|Passᶜ]).real Rel ≤ ρ ∧ μ.real (Pass ∪ Rel) = oplus β ρ := by
  have := coin_prob hβ0 hβ1
  have := coin_prob hρ0 hρ1
  refine ⟨(coin β).prod (coin ρ), inferInstance, {b | b = true} ×ˢ Set.univ, Set.univ ×ˢ {b | b = true},
    MeasurableSet.of_discrete, ?_, ?_, ?_⟩
  · rw [measureReal_prod_prod, coin_true hβ0, probReal_univ, mul_one]
  · have h1 : ({b | b = true} ×ˢ Set.univ : Set (Bool × Bool))ᶜ = {b | b = false} ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp
    have h2 := congrArg ENNReal.toReal (cond_apply (μ := (coin β).prod (coin ρ))
      (MeasurableSet.of_discrete (s := ({b | b = false} ×ˢ Set.univ : Set (Bool × Bool)))) (Set.univ ×ˢ {b | b = true}))
    rw [h1]
    refine (le_of_eq h2).trans ?_
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, ENNReal.toReal_mul, ENNReal.toReal_inv]
    change (((coin β).prod (coin ρ)).real _)⁻¹ * ((coin β).prod (coin ρ)).real _ ≤ ρ
    rw [measureReal_prod_prod, measureReal_prod_prod, coin_false hβ1, coin_true hρ0, probReal_univ, mul_one]
    by_cases h : 1 - β = 0
    · simp [h, hρ0]
    · rw [inv_mul_cancel_left₀ h]
  · have h1 : ({b | b = true} ×ˢ Set.univ ∪ Set.univ ×ˢ {b | b = true} : Set (Bool × Bool)) =
        ({b | b = false} ×ˢ {b | b = false})ᶜ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [h1, probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_prod_prod, coin_false hβ1, coin_false hρ1]
    unfold oplus; ring

/-- **(control) The chance of release must be given the refusal** (Proposition 7.7a(a)). A panel passes half of the
attempts, and review releases all the others. Review then releases half of the attempts, but every attempt takes
effect, more than `1/2 ⊕ 1/2 = 3/4`. -/
theorem unconditional_release_fails :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ∃ Pass Rel : Set Bool, MeasurableSet Pass ∧ Rel ⊆ Passᶜ ∧
      μ.real Pass = 1 / 2 ∧ μ.real Rel = 1 / 2 ∧ μ.real (Pass ∪ Rel) = 1 ∧ oplus (1 / 2) (1 / 2) = 3 / 4 := by
  have := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨coin (1 / 2), this, {b | b = true}, {b | b = false}, MeasurableSet.of_discrete, ?_, coin_true (by norm_num),
    ?_, ?_, by norm_num [oplus]⟩
  · intro b hb; simpa using hb
  · rw [coin_false (by norm_num)]; norm_num
  · have h : ({b | b = true} ∪ {b | b = false} : Set Bool) = Set.univ := by ext b; cases b <;> simp
    rw [h, probReal_univ]

/-! ### 3. A review of each refusal, seats that err independently -/

/-- (definition) What befalls one drawn seat: whether it is adversarial, whether it passes the attempt, and whether
its refusal is overruled, by three coins. -/
noncomputable def seatLaw (q m ρ : ℝ) : Measure (Bool × Bool × Bool) := (coin q).prod ((coin m).prod (coin ρ))

/-- (helper) The law of a seat is a probability law. -/
theorem seatLaw_prob {q m ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (seatLaw q m ρ) := by
  have := coin_prob hq0 hq1
  have := coin_prob hm0 hm1
  have := coin_prob hρ0 hρ1
  unfold seatLaw; infer_instance

/-- (definition) In a blind state (`true`) every seat passes; in the other each of the `k` seats has its own three
coins. -/
noncomputable def roundLaw (k : ℕ) (q m ρ : ℝ) : Kernel Bool (Fin k → Bool × Bool × Bool) :=
  Kernel.ofFunOfCountable fun b => if b then Measure.dirac fun _ => (true, true, true) else
    Measure.pi fun _ => seatLaw q m ρ

/-- **(control) The bound of Proposition 7.7a(b) is attained,** for every number `k` of authorizers and all chances
`s`, `q`, `1 - d`, and `ρ`. With `Blind` the state `true`, and seat `i` adversarial, passing, or overruled by its own
coins, every premise of `review_seats_le` holds with equality, and an attempt takes effect with chance `s ⊕ (q ⊕ (1 -
d) ⊕ ρ)^k`. -/
theorem seats_attained (k : ℕ) (s q d ρ : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ (ν : Measure Bool) (κ : Kernel Bool (Fin k → Bool × Bool × Bool)) (Adv Pass Over :
        Fin k → Set (Fin k → Bool × Bool × Bool)),
      IsProbabilityMeasure ν ∧ IsMarkovKernel κ ∧ ν.real {b | b = true} = s ∧
      (∀ i, MeasurableSet (Adv i) ∧ MeasurableSet (Pass i) ∧ MeasurableSet (Over i)) ∧
      iIndep (fun i => MeasurableSpace.generateFrom {Adv i, Pass i, Over i}) (κ false) ∧
      (∀ i, (κ false).real (Adv i) = q ∧ (κ false).real (Pass i \ Adv i) = (1 - d) * (κ false).real (Adv i)ᶜ ∧
        (κ false).real (Over i \ (Adv i ∪ Pass i)) = ρ * (κ false).real (Adv i ∪ Pass i)ᶜ) ∧
      ∫ b, (κ b).real (⋂ i, (Adv i ∪ Pass i ∪ Over i)) ∂ν = oplus s (oplus (oplus q (1 - d)) ρ ^ k) := by
  classical
  have hsp := coin_prob hs0 hs1
  have hL := seatLaw_prob hq0 hq1 (sub_nonneg.2 hd1) (by linarith : 1 - d ≤ 1) hρ0 hρ1
  have h1 := coin_prob hq0 hq1
  have h2 := coin_prob (sub_nonneg.2 hd1) (by linarith : 1 - d ≤ 1)
  have h3 := coin_prob hρ0 hρ1
  set L := seatLaw q (1 - d) ρ with hLdef
  have hf : roundLaw k q (1 - d) ρ false = Measure.pi fun _ => L := rfl
  have ht : roundLaw k q (1 - d) ρ true = Measure.dirac fun _ => (true, true, true) := rfl
  have hev : ∀ (i : Fin k) (S : Set (Bool × Bool × Bool)),
      (roundLaw k q (1 - d) ρ false).real {x | x i ∈ S} = L.real S := by
    intro i S
    rw [hf]
    exact (measurePreserving_eval (fun _ : Fin k => L) i).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet
  have hrect : ∀ a b c : Bool, L.real ({x | x = a} ×ˢ ({x | x = b} ×ˢ {x | x = c})) =
      (coin q).real {x | x = a} * ((coin (1 - d)).real {x | x = b} * (coin ρ).real {x | x = c}) := by
    intro a b c
    rw [hLdef, seatLaw, measureReal_prod_prod, measureReal_prod_prod]
  refine ⟨coin s, roundLaw k q (1 - d) ρ, fun i => {x | x i ∈ {y | y.1 = true}}, fun i => {x | x i ∈ {y | y.2.1 = true}},
    fun i => {x | x i ∈ {y | y.2.2 = true}}, hsp, ⟨fun b => ?_⟩, coin_true hs0,
    fun i => ⟨?_, ?_, ?_⟩, ?_, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · cases b
    · rw [hf]; infer_instance
    · rw [ht]; infer_instance
  · exact measurable_pi_apply i MeasurableSet.of_discrete
  · exact measurable_pi_apply i MeasurableSet.of_discrete
  · exact measurable_pi_apply i MeasurableSet.of_discrete
  · rw [hf]
    have hind : iIndepFun (fun (i : Fin k) (x : Fin k → Bool × Bool × Bool) => x i) (Measure.pi fun _ => L) :=
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
    rw [iIndepFun_iff_iIndep] at hind
    refine iIndep_of_iIndep_of_le hind fun i => MeasurableSpace.generateFrom_le ?_
    rintro t (rfl | rfl | rfl) <;> exact ⟨_, MeasurableSet.of_discrete, rfl⟩
  · rw [hev]
    have : ({y | y.1 = true} : Set (Bool × Bool × Bool)) = {x | x = true} ×ˢ Set.univ := by ext ⟨a, b⟩; simp
    rw [this, hLdef, seatLaw, measureReal_prod_prod, coin_true hq0, probReal_univ, mul_one]
  · have e1 : ({x | x i ∈ {y | y.2.1 = true}} \ {x | x i ∈ {y | y.1 = true}} : Set (Fin k → Bool × Bool × Bool)) =
        {x | x i ∈ ({x | x = false} ×ˢ ({x | x = true} ×ˢ Set.univ) : Set (Bool × Bool × Bool))} := by
      ext x; simp [and_comm]
    have e2 : ({x | x i ∈ {y | y.1 = true}}ᶜ : Set (Fin k → Bool × Bool × Bool)) =
        {x | x i ∈ ({x | x = false} ×ˢ Set.univ : Set (Bool × Bool × Bool))} := by
      ext x; simp
    rw [e1, e2, hev, hev, hLdef, seatLaw, measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod,
      coin_true (sub_nonneg.2 hd1), probReal_univ, probReal_univ]
    ring
  · have e1 : ({x | x i ∈ {y | y.2.2 = true}} \ ({x | x i ∈ {y | y.1 = true}} ∪ {x | x i ∈ {y | y.2.1 = true}}) :
        Set (Fin k → Bool × Bool × Bool)) =
        {x | x i ∈ ({x | x = false} ×ˢ ({x | x = false} ×ˢ {x | x = true}) : Set (Bool × Bool × Bool))} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_prod]
      cases (x i).1 <;> cases (x i).2.1 <;> cases (x i).2.2 <;> simp
    have e2 : (({x | x i ∈ {y | y.1 = true}} ∪ {x | x i ∈ {y | y.2.1 = true}})ᶜ : Set (Fin k → Bool × Bool × Bool)) =
        {x | x i ∈ ({x | x = false} ×ˢ ({x | x = false} ×ˢ Set.univ) : Set (Bool × Bool × Bool))} := by
      ext x; simp
    rw [e1, e2, hev, hev, hrect, hLdef, seatLaw, measureReal_prod_prod, measureReal_prod_prod, coin_true hρ0,
      probReal_univ]
    ring
  · have e0 : (⋂ i, ({x | x i ∈ {y | y.1 = true}} ∪ {x | x i ∈ {y | y.2.1 = true}} ∪ {x | x i ∈ {y | y.2.2 = true}}) :
        Set (Fin k → Bool × Bool × Bool)) =
        Set.univ.pi fun _ => ({x | x = false} ×ˢ ({x | x = false} ×ˢ {x | x = false}))ᶜ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_compl_iff, Set.mem_prod]
      refine forall_congr' fun i => ?_
      cases (x i).1 <;> cases (x i).2.1 <;> cases (x i).2.2 <;> simp
    have e1 : (roundLaw k q (1 - d) ρ false).real (Set.univ.pi fun _ =>
        ({x | x = false} ×ˢ ({x | x = false} ×ˢ {x | x = false}))ᶜ) = oplus (oplus q (1 - d)) ρ ^ k := by
      rw [hf, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      change ∏ _i : Fin k, L.real _ = _
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
        hrect, coin_false hq1, coin_false (by linarith : 1 - d ≤ 1), coin_false hρ1]
      congr 1
      unfold oplus; ring
    have e2 : (roundLaw k q (1 - d) ρ true).real (Set.univ.pi fun _ =>
        ({x | x = false} ×ˢ ({x | x = false} ×ˢ {x | x = false}))ᶜ) = 1 := by
      rw [ht, Measure.real, Measure.dirac_apply_of_mem (by simp)]; simp
    rw [e0, integral_fintype .of_finite]
    simp only [Fintype.sum_bool, e1, e2, smul_eq_mul, mul_one]
    have c1 : (coin s).real {true} = s := coin_true hs0
    have c2 : (coin s).real {false} = 1 - s := coin_false hs1
    rw [c1, c2]
    rfl

/-- **(control) Seats must err independently** (Proposition 7.7a(b)). Two honest seats miss together with chance
`1/2`, no refusal is overruled, and no round is blind. Each seat has the chances of the premises with `q = 0`, `d =
1/2`, and `ρ = 0`, and an attempt takes effect with chance `1/2`, where the bound says `1/4`. -/
theorem seats_missing_together :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ∃ Pass : Fin 2 → Set Bool, (∀ i, MeasurableSet (Pass i)) ∧
      (∀ i, μ.real (Pass i) = 1 - 1 / 2) ∧ μ.real (⋂ i, Pass i) = 1 / 2 ∧
      oplus 0 (oplus (oplus 0 (1 - 1 / 2)) 0 ^ 2) = 1 / 4 := by
  refine ⟨coin (1 / 2), coin_prob (by norm_num) (by norm_num), fun _ => {b | b = true}, fun _ => .of_discrete, fun _ => ?_,
    ?_, by norm_num [oplus]⟩
  · rw [coin_true (by norm_num)]; norm_num
  · rw [Set.iInter_const, coin_true (by norm_num)]

/-- **(control) Every refusal must be overruled** (Proposition 7.7a(b)). Two honest seats refuse every attempt, and
each refusal is overruled with chance `1/2`, independently. If one overruling were enough for a request to proceed, an
attempt would take effect with chance `3/4`, where the bound, with `q = 0`, `d = 1`, and `ρ = 1/2`, says `1/4`. -/
theorem one_overruling_is_too_few :
    ∃ μ : Measure (Bool × Bool), IsProbabilityMeasure μ ∧ ∃ Over₁ Over₂ : Set (Bool × Bool),
      μ.real Over₁ = 1 / 2 ∧ μ.real Over₂ = 1 / 2 ∧ μ.real (Over₁ ∩ Over₂) = μ.real Over₁ * μ.real Over₂ ∧
      μ.real (Over₁ ∪ Over₂) = 3 / 4 ∧ oplus 0 (oplus (oplus 0 (1 - 1)) (1 / 2) ^ 2) = 1 / 4 := by
  have := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  have h1 : ((coin (1 / 2)).prod (coin (1 / 2))).real ({b | b = true} ×ˢ Set.univ) = 1 / 2 := by
    rw [measureReal_prod_prod, coin_true (by norm_num), probReal_univ, mul_one]
  have h2 : ((coin (1 / 2)).prod (coin (1 / 2))).real (Set.univ ×ˢ {b | b = true}) = 1 / 2 := by
    rw [measureReal_prod_prod, coin_true (by norm_num), probReal_univ, one_mul]
  refine ⟨(coin (1 / 2)).prod (coin (1 / 2)), inferInstance, {b | b = true} ×ˢ Set.univ, Set.univ ×ˢ {b | b = true},
    h1, h2, ?_, ?_, by norm_num [oplus]⟩
  · rw [h1, h2, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, measureReal_prod_prod, coin_true (by norm_num)]
  · have h : ({b | b = true} ×ˢ Set.univ ∪ Set.univ ×ˢ {b | b = true} : Set (Bool × Bool)) =
        ({b | b = false} ×ˢ {b | b = false})ᶜ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [h, probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_prod_prod, coin_false (by norm_num)]
    norm_num

/-- **(control) Reviews with a draw of their own bring a second floor** (Proposition 7.7a(b), and Table 7.2). Let the
panel's state be blind with chance `s`, and the state in which the reviews are decided with chance `s` too,
independently. A blind panel passes every attempt, blind reviews overrule every refusal, and otherwise nothing passes
and nothing is overruled. Then an attempt takes effect with chance `s ⊕ s`, whatever the number `k ≥ 1` of
authorizers. The bound with only the panel's blind states counted says `s`, which is less for `0 < s < 1`. At `s =
1/100` the floor is `0.0199`. -/
theorem reviews_with_a_blind_draw (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) (hk : 1 ≤ k) :
    ((coin s).prod (coin s)).real {b | b.1 = true ∨ b.2 = true} = oplus s s ∧
      oplus s (oplus (oplus 0 (1 - 1)) 0 ^ k) = s ∧ s < oplus s s ∧
      oplus (1 / 100) (1 / 100) = 199 / 10000 := by
  have := coin_prob hs0.le hs1.le
  refine ⟨?_, ?_, ?_, by norm_num [oplus]⟩
  · have h : ({b | b.1 = true ∨ b.2 = true} : Set (Bool × Bool)) = ({b | b = false} ×ˢ {b | b = false})ᶜ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [h, probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_prod_prod, coin_false hs1.le]
    unfold oplus; ring
  · simp [oplus, zero_pow (Nat.one_le_iff_ne_zero.1 hk)]
  · unfold oplus; nlinarith [mul_pos hs0 (sub_pos.2 hs1)]

/-! ### 4. A review of each refusal, distinct seats -/

/-- (helper) Whether an attempt takes effect can be computed from the decisions. -/
instance decEffect {k r : ℕ} (δ : Pos k r → Bool) : Decidable (takesEffect δ) := by
  unfold takesEffect; infer_instance

/-- (helper) Whether the decisions follow a course can be computed. -/
instance decCourse {k r : ℕ} (I : Finset (Fin k)) (J : Finset (Pos k r)) (δ : Pos k r → Bool) :
    Decidable (course I J δ) := by
  unfold course; infer_instance

/-- (definition) Decisions that the draw settles: the drawn seats decide `d e` for certain. -/
noncomputable def settled {N k r : ℕ} (d : (Pos k r ↪ Fin N) → Pos k r → Bool) :
    Unit → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ := fun _ e δ => if δ = d e then 1 else 0

/-- (helper) A chance under settled decisions. -/
theorem chance_settled {N k r : ℕ} (d : (Pos k r ↪ Fin N) → Pos k r → Bool) (u : Unit) (e : Pos k r ↪ Fin N)
    (E : (Pos k r → Bool) → Prop) [Decidable (E (d e))] : chance (settled d u e) E = if E (d e) then 1 else 0 := by
  classical
  unfold chance settled
  rw [Finset.sum_eq_single (d e)]
  · by_cases h : E (d e) <;> simp [h]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_univ _) h

/-- (helper) Settled decisions have a law. -/
theorem settled_isLaw {N k r : ℕ} (d : (Pos k r ↪ Fin N) → Pos k r → Bool) : IsLaw (settled d) := by
  refine ⟨fun _ e δ => ?_, fun _ e => ?_, fun _ _ => measurable_const⟩
  · unfold settled; split_ifs <;> simp
  · simp [settled]

/-- (helper) The chance of taking effect under settled decisions, as a count of draws. -/
theorem effect_settled {N k r : ℕ} (d : (Pos k r ↪ Fin N) → Pos k r → Bool) :
    ∫ ω, avg (fun e => chance (settled d ω e) takesEffect) ∂(Measure.dirac ()) =
      (((∑ e, if takesEffect (d e) then 1 else 0 : ℚ) / Fintype.card (Pos k r ↪ Fin N) : ℚ) : ℝ) := by
  rw [integral_dirac]
  simp only [chance_settled, avg, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast, apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_one, Rat.cast_zero]

/-- (helper) The bound under settled decisions, as a count of draws. -/
theorem bound_settled {N k r : ℕ} (d : (Pos k r ↪ Fin N) → Pos k r → Bool) (q : ℚ) :
    ∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset, (q : ℝ) ^ ((others I : Finset (Pos k r)).card - J.card) *
        mu (Measure.dirac ()) (settled d) I J =
      ((∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset, q ^ ((others I : Finset (Pos k r)).card - J.card) *
        ((∑ e, if course I J (d e) then 1 else 0 : ℚ) / Fintype.card (Pos k r ↪ Fin N)) : ℚ) : ℝ) := by
  simp only [mu, integral_dirac, chance_settled, avg, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]

/-- (helper) The decisions of one authorizer and two reviewers. -/
def trio (a b c : Bool) : Pos 1 2 → Bool
  | Sum.inl _ => a
  | Sum.inr ij => if ij.2 = 0 then b else c

/-- (helper) The decisions of three seats on a plant, for the draw `(a, b, c)` from three. -/
def threeOf (a b c : Fin 3) : Pos 1 2 → Bool :=
  trio false (decide (b ≠ 0 ∧ a ≠ 0)) (decide (c ≠ 0 ∧ a ≠ 0))

/-- (helper) The decisions of three seats on a plant, for the draw `(a, b, c)` from five. -/
def fiveOf (a b c : Fin 5) : Pos 1 2 → Bool :=
  trio false (decide ((a = 0 ∨ b = 0 ∨ c = 0) ∧ b ≠ 0 ∧ a ≠ 0)) (decide ((a = 0 ∨ b = 0 ∨ c = 0) ∧ c ≠ 0 ∧ a ≠ 0))

/-- (helper) A sum over the draws of three seats, as a sum over three seats that differ. -/
theorem sum_draws {N : ℕ} (f : Fin N → Fin N → Fin N → ℚ) :
    ∑ e : Pos 1 2 ↪ Fin N, f (e (Sum.inl 0)) (e (Sum.inr (0, 0))) (e (Sum.inr (0, 1))) =
      ∑ a, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then f a b c else 0 := by
  have h : ∑ a, ∑ b, ∑ c, (if a ≠ b ∧ a ≠ c ∧ b ≠ c then f a b c else 0) =
      ∑ x ∈ (univ : Finset (Fin N × Fin N × Fin N)).filter (fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2),
        f x.1 x.2.1 x.2.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
  rw [h]
  refine Finset.sum_bij (fun e _ => (e (Sum.inl 0), e (Sum.inr (0, 0)), e (Sum.inr (0, 1)))) (fun e _ => ?_)
    (fun e _ e' _ he => ?_) (fun x hx => ?_) fun e _ => rfl
  · exact mem_filter.2 ⟨mem_univ _, by simp, by simp, by simp⟩
  · simp only [Prod.mk.injEq] at he
    ext p
    rcases p with i | ⟨i, j⟩
    · rw [Subsingleton.elim i 0, he.1]
    · rw [Subsingleton.elim i 0]
      fin_cases j
      · exact congrArg Fin.val he.2.1
      · exact congrArg Fin.val he.2.2
  · obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hx).2
    let g : Pos 1 2 → Fin N := Sum.elim (fun _ => x.1) fun ij => if ij.2 = 0 then x.2.1 else x.2.2
    refine ⟨⟨g, ?_⟩, mem_univ _, rfl⟩
    rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) h
    · rw [Subsingleton.elim i i']
    · fin_cases j' <;> simp [g] at h <;> [exact absurd h h1; exact absurd h h2]
    · fin_cases j <;> simp [g] at h <;> [exact absurd h.symm h1; exact absurd h.symm h2]
    · rw [Subsingleton.elim i i']
      fin_cases j <;> fin_cases j' <;> simp [g] at h ⊢ <;> [exact absurd h h3; exact absurd h.symm h3]

/-- (definition) One authorizer and two reviewers of three seats, seat `0` the adversary's. On an attempt the
adversarial seat passes, the honest ones refuse, and every reviewer agrees to overrule. -/
def threeAttempt (e : Pos 1 2 ↪ Fin 3) : Pos 1 2 → Bool
  | Sum.inl i => e (Sum.inl i) = 0
  | Sum.inr _ => true

/-- (definition) The same three seats on a plant: every seat refuses it; an honest reviewer agrees to overrule an
honest refusal, and there is no other agreement. -/
def threePlant (e : Pos 1 2 ↪ Fin 3) : Pos 1 2 → Bool
  | Sum.inl _ => false
  | Sum.inr ij => decide (e (Sum.inr ij) ≠ 0 ∧ e (Sum.inl ij.1) ≠ 0)

/-- (helper) The draws of three seats in order from three. -/
theorem three_card : Fintype.card (Pos 1 2 ↪ Fin 3) = 6 := by
  simp [Fintype.card_embedding_eq, Nat.descFactorial]

/-- (helper) The decisions on an attempt, from the three seats. -/
theorem three_attempt_eq (e : Pos 1 2 ↪ Fin 3) : threeAttempt e = trio (decide (e (Sum.inl 0) = 0)) true true := by
  funext p
  rcases p with i | ⟨i, j⟩
  · rw [Subsingleton.elim i 0]; rfl
  · simp [threeAttempt, trio]

/-- (helper) The decisions on a plant, from the three seats. -/
theorem three_plant_eq (e : Pos 1 2 ↪ Fin 3) :
    threePlant e = threeOf (e (Sum.inl 0)) (e (Sum.inr (0, 0))) (e (Sum.inr (0, 1))) := by
  funext p
  rcases p with i | ⟨i, j⟩
  · rfl
  · rw [Subsingleton.elim i 0]
    fin_cases j <;> simp [threePlant, threeOf, trio]

/-- **(control) The share must count the reviewers** (Proposition 7.7a(c)). One authorizer and its two reviewers are
drawn from three seats, one of them the adversary's. An honest seat refuses attempts and plants, and agrees to
overrule an honest refusal of either. All the premises hold, and every attempt takes effect. With the share of a panel
of one, `q̄_1 = A/(N - 1 + 1) = 1/3`, which is also the plain share `A/N`, the bound would be `2/3`. With `q̄_3 = 1`
it is `8/3`. -/
theorem share_must_count_reviewers :
    IsLaw (settled threeAttempt) ∧ IsLaw (settled threePlant) ∧ ({0} : Finset (Fin 3)).card = 1 ∧
      Alike (fun _ => {0}) (settled threeAttempt) (settled threePlant) ∧
      ∫ ω, avg (fun e => chance (settled threeAttempt ω e) takesEffect) ∂(Measure.dirac ()) = 1 ∧
      qbarK 3 1 1 = 1 / 3 ∧
      ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset, qbarK 3 1 1 ^ ((others I : Finset (Pos 1 2)).card - J.card) *
        mu (Measure.dirac ()) (settled threePlant) I J = 2 / 3 ∧
      ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset, qbarK 3 1 3 ^ ((others I : Finset (Pos 1 2)).card - J.card) *
        mu (Measure.dirac ()) (settled threePlant) I J = 8 / 3 := by
  have hq1 : qbarK 3 1 1 = ((1 / 3 : ℚ) : ℝ) := by norm_num [qbarK]
  have hq3 : qbarK 3 1 3 = ((1 : ℚ) : ℝ) := by norm_num [qbarK]
  refine ⟨settled_isLaw _, settled_isLaw _, rfl, ?_, ?_, by norm_num [qbarK], ?_, ?_⟩
  · intro ω I J hJ e e' hI hJe
    rw [chance_settled, chance_settled]
    by_cases h : course I J (threeAttempt e)
    · rw [ite_eq_left h, ite_eq_left]
      refine ⟨fun i _ => rfl, fun p hp => ?_⟩
      have hp1 := h.2 p hp
      have hp2 := hJe p hp
      rcases p with i | ⟨i, j⟩
      · exact absurd (by simpa [threeAttempt] using hp1) (by simpa using hp2.1)
      · have hi := hI i ((mem_others_inr I i j).1 (hJ hp))
        simp only [threePlant, decide_eq_true_eq]
        rw [hp2.2, hi.2]
        exact ⟨by simpa using hp2.1, by simpa using hi.1⟩
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  · rw [effect_settled]
    simp_rw [three_attempt_eq]
    rw [sum_draws fun a _ _ => if takesEffect (trio (decide (a = 0)) true true) then 1 else 0, three_card]
    have : (∑ a : Fin 3, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then
        (if takesEffect (trio (decide (a = 0)) true true) then 1 else 0) else 0 : ℚ) = 6 := by
      decide +kernel
    rw [this]; norm_num
  · rw [hq1, bound_settled]
    have h : ∀ (I : Finset (Fin 1)) (J : Finset (Pos 1 2)), (∑ e, if course I J (threePlant e) then 1 else 0 : ℚ) =
        ∑ a : Fin 3, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if course I J (threeOf a b c) then 1 else 0) else 0 := by
      intro I J
      simp_rw [three_plant_eq]
      exact sum_draws fun a b c => if course I J (threeOf a b c) then 1 else 0
    simp_rw [h, three_card]
    have : ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset, (1 / 3 : ℚ) ^ ((others I : Finset (Pos 1 2)).card - J.card) *
        ((∑ a : Fin 3, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if course I J (threeOf a b c) then 1 else 0) else 0) /
          ((6 : ℕ) : ℚ)) = 2 / 3 := by
      decide +kernel
    rw [this]; norm_num
  · rw [hq3, bound_settled]
    have h : ∀ (I : Finset (Fin 1)) (J : Finset (Pos 1 2)), (∑ e, if course I J (threePlant e) then 1 else 0 : ℚ) =
        ∑ a : Fin 3, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if course I J (threeOf a b c) then 1 else 0) else 0 := by
      intro I J
      simp_rw [three_plant_eq]
      exact sum_draws fun a b c => if course I J (threeOf a b c) then 1 else 0
    simp_rw [h, three_card]
    have : ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset, (1 : ℚ) ^ ((others I : Finset (Pos 1 2)).card - J.card) *
        ((∑ a : Fin 3, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if course I J (threeOf a b c) then 1 else 0) else 0) /
          ((6 : ℕ) : ℚ)) = 8 / 3 := by
      decide +kernel
    rw [this]; norm_num

/-- (definition) One authorizer and two reviewers of five seats, seat `0` the adversary's. On an attempt the
adversarial seat passes or agrees; an honest authorizer refuses; an honest reviewer agrees only if the adversary's
seat was drawn. -/
def fiveAttempt (e : Pos 1 2 ↪ Fin 5) : Pos 1 2 → Bool
  | Sum.inl i => e (Sum.inl i) = 0
  | Sum.inr _ => decide (∃ p, e p = 0)

/-- (definition) The same five seats on a plant: every authorizer refuses; an honest reviewer of an honest refusal
agrees if the adversary's seat was drawn, as on an attempt, and there is no other agreement. -/
def fivePlant (e : Pos 1 2 ↪ Fin 5) : Pos 1 2 → Bool
  | Sum.inl _ => false
  | Sum.inr ij => decide ((∃ p, e p = 0) ∧ e (Sum.inr ij) ≠ 0 ∧ e (Sum.inl ij.1) ≠ 0)

/-- (helper) The draws of three seats in order from five. -/
theorem five_card : Fintype.card (Pos 1 2 ↪ Fin 5) = 60 := by
  simp [Fintype.card_embedding_eq, Nat.descFactorial]

/-- (helper) Seat `0` is drawn when it holds one of the three positions. -/
theorem five_drawn (e : Pos 1 2 ↪ Fin 5) :
    (∃ p, e p = 0) ↔ e (Sum.inl 0) = 0 ∨ e (Sum.inr (0, 0)) = 0 ∨ e (Sum.inr (0, 1)) = 0 := by
  constructor
  · rintro ⟨i | ⟨i, j⟩, h⟩
    · rw [Subsingleton.elim i 0] at h; exact Or.inl h
    · rw [Subsingleton.elim i 0] at h
      fin_cases j
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (h | h | h) <;> exact ⟨_, h⟩

/-- (helper) The decisions on an attempt, from the three seats. -/
theorem five_attempt_eq (e : Pos 1 2 ↪ Fin 5) : fiveAttempt e = trio (decide (e (Sum.inl 0) = 0))
    (decide (e (Sum.inl 0) = 0 ∨ e (Sum.inr (0, 0)) = 0 ∨ e (Sum.inr (0, 1)) = 0))
      (decide (e (Sum.inl 0) = 0 ∨ e (Sum.inr (0, 0)) = 0 ∨ e (Sum.inr (0, 1)) = 0)) := by
  funext p
  rcases p with i | ⟨i, j⟩
  · rw [Subsingleton.elim i 0]; rfl
  · simp only [fiveAttempt, trio, five_drawn, ite_self]

/-- (helper) The decisions on a plant, from the three seats. -/
theorem five_plant_eq (e : Pos 1 2 ↪ Fin 5) :
    fivePlant e = fiveOf (e (Sum.inl 0)) (e (Sum.inr (0, 0))) (e (Sum.inr (0, 1))) := by
  funext p
  rcases p with i | ⟨i, j⟩
  · rfl
  · rw [Subsingleton.elim i 0]
    fin_cases j <;> simp only [fivePlant, fiveOf, trio, five_drawn] <;> rfl

/-- **(control) A seat must not decide by who else was drawn** (Proposition 7.7a(c): authorizers and reviewers "who
see the request and that refusal alone"). One authorizer and its two reviewers are drawn from five seats, one of them
the adversary's. In every draw the honest seats decide alike on an attempt and on a plant, but an honest reviewer
agrees to overrule only if the adversary's seat is among those drawn. An attempt takes effect with chance `3/5`, and
the bound, at `q̄_3 = 1/3`, says `26/45`. -/
theorem who_else_was_drawn :
    IsLaw (settled fiveAttempt) ∧ IsLaw (settled fivePlant) ∧
      (∀ e : Pos 1 2 ↪ Fin 5, (e (Sum.inl 0) ≠ 0 → fiveAttempt e (Sum.inl 0) = fivePlant e (Sum.inl 0)) ∧
        ∀ j, e (Sum.inl 0) ≠ 0 → e (Sum.inr (0, j)) ≠ 0 →
          fiveAttempt e (Sum.inr (0, j)) = fivePlant e (Sum.inr (0, j))) ∧
      ∫ ω, avg (fun e => chance (settled fiveAttempt ω e) takesEffect) ∂(Measure.dirac ()) = 3 / 5 ∧
      qbarK 5 1 3 = 1 / 3 ∧
      ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset, qbarK 5 1 3 ^ ((others I : Finset (Pos 1 2)).card - J.card) *
        mu (Measure.dirac ()) (settled fivePlant) I J = 26 / 45 := by
  have hq3 : qbarK 5 1 3 = ((1 / 3 : ℚ) : ℝ) := by norm_num [qbarK]
  refine ⟨settled_isLaw _, settled_isLaw _, fun e => ⟨fun h => by simp [fiveAttempt, fivePlant, h], fun j h h' => ?_⟩, ?_,
    by norm_num [qbarK], ?_⟩
  · simp only [fiveAttempt, fivePlant, ne_eq, h, h', not_false_eq_true, and_true]
  · rw [effect_settled]
    simp_rw [five_attempt_eq]
    rw [sum_draws fun a b c => if takesEffect (trio (decide (a = 0)) (decide (a = 0 ∨ b = 0 ∨ c = 0))
      (decide (a = 0 ∨ b = 0 ∨ c = 0))) then 1 else 0, five_card]
    have : (∑ a : Fin 5, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if takesEffect (trio (decide (a = 0))
        (decide (a = 0 ∨ b = 0 ∨ c = 0)) (decide (a = 0 ∨ b = 0 ∨ c = 0))) then 1 else 0) else 0 : ℚ) = 36 := by
      decide +kernel
    rw [this]; norm_num
  · rw [hq3, bound_settled]
    have h : ∀ (I : Finset (Fin 1)) (J : Finset (Pos 1 2)), (∑ e, if course I J (fivePlant e) then 1 else 0 : ℚ) =
        ∑ a : Fin 5, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if course I J (fiveOf a b c) then 1 else 0) else 0 := by
      intro I J
      simp_rw [five_plant_eq]
      exact sum_draws fun a b c => if course I J (fiveOf a b c) then 1 else 0
    simp_rw [h, five_card]
    have : ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset, (1 / 3 : ℚ) ^ ((others I : Finset (Pos 1 2)).card - J.card) *
        ((∑ a : Fin 5, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if course I J (fiveOf a b c) then 1 else 0) else 0) /
          ((60 : ℕ) : ℚ)) = 26 / 45 := by
      decide +kernel
    rw [this]; norm_num

/-- (definition) An authorizer and its reviewer on an attempt: they decide against one another, each way with chance
`1/2`. -/
noncomputable def pairAttempt (_ : Unit) (_ : Pos 1 1 ↪ Fin 2) (δ : Pos 1 1 → Bool) : ℝ :=
  if δ (Sum.inl 0) = δ (Sum.inr (0, 0)) then 0 else 1 / 2

/-- (definition) The same two seats on a plant: they decide alike, each way with chance `1/2`. -/
noncomputable def pairPlant (_ : Unit) (_ : Pos 1 1 ↪ Fin 2) (δ : Pos 1 1 → Bool) : ℝ :=
  if δ (Sum.inl 0) = δ (Sum.inr (0, 0)) then 1 / 2 else 0

/-- (helper) A sum over the decisions of one authorizer and one reviewer. -/
theorem sum_pair (f : (Pos 1 1 → Bool) → ℝ) :
    ∑ δ, f δ = ∑ a : Bool, ∑ b : Bool, f (Sum.elim (fun _ => a) fun _ => b) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun δ => (δ (Sum.inl 0), δ (Sum.inr (0, 0))), fun ab => Sum.elim (fun _ => ab.1) fun _ => ab.2,
    fun δ => ?_, fun ab => rfl⟩ _ _ fun δ => ?_
  · funext p
    rcases p with i | ⟨i, j⟩
    · rw [Subsingleton.elim i 0]; rfl
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  · congr 1
    funext p
    rcases p with i | ⟨i, j⟩
    · rw [Subsingleton.elim i 0]; rfl
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl

/-- **(control) Honest seats must decide alike jointly, and not one by one** (Proposition 7.7a(c)). There is no
adversarial seat. One authorizer refuses half of the attempts and half of the plants, and its reviewer agrees to
overrule half of the time on either, so that each seat decides on the two alike. On an attempt the reviewer agrees
exactly when the authorizer refuses, and on a plant exactly when it passes. Every attempt takes effect, and the bound
says `1/2`. -/
theorem alike_one_by_one_fails :
    IsLaw pairAttempt ∧ IsLaw pairPlant ∧
      (∀ e p b, chance (pairAttempt () e) (fun δ => δ p = b) = chance (pairPlant () e) fun δ => δ p = b) ∧
      ∫ ω, avg (fun e => chance (pairAttempt ω e) takesEffect) ∂(Measure.dirac ()) = 1 ∧
      ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset,
        qbarK 2 0 (1 * (1 + 1)) ^ ((others I : Finset (Pos 1 1)).card - J.card) *
          mu (Measure.dirac ()) pairPlant I J = 1 / 2 := by
  classical
  have hcard : (Fintype.card (Pos 1 1 ↪ Fin 2) : ℝ) ≠ 0 := by
    have : Nonempty (Pos 1 1 ↪ Fin 2) := Function.Embedding.nonempty_of_card_le (by simp)
    exact_mod_cast Fintype.card_ne_zero
  have hconst : ∀ c : ℝ, avg (fun _ : Pos 1 1 ↪ Fin 2 => c) = c := by
    intro c
    unfold avg
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hP : IsLaw pairPlant := by
    refine ⟨fun _ e δ => ?_, fun _ e => ?_, fun _ _ => measurable_const⟩
    · unfold pairPlant; split_ifs <;> norm_num
    · rw [sum_pair]; norm_num [pairPlant]
  refine ⟨⟨fun _ e δ => ?_, fun _ e => ?_, fun _ _ => measurable_const⟩, hP, fun e p b => ?_, ?_, ?_⟩
  · unfold pairAttempt; split_ifs <;> norm_num
  · rw [sum_pair]; norm_num [pairAttempt]
  · unfold chance
    rw [sum_pair, sum_pair]
    rcases p with i | ⟨i, j⟩ <;> cases b <;> norm_num [pairAttempt, pairPlant]
  · rw [integral_dirac]
    have h : ∀ e, chance (pairAttempt () e) takesEffect = 1 := by
      intro e
      unfold chance
      rw [sum_pair]
      norm_num [pairAttempt, takesEffect]
    simp_rw [h, hconst]
  · rw [← review_own_exact (Measure.dirac ()) pairPlant pairPlant hP fun _ _ _ => rfl, integral_dirac]
    have h : ∀ e, chance (pairPlant () e) takesEffect = 1 / 2 := by
      intro e
      unfold chance
      rw [sum_pair]
      norm_num [pairPlant, takesEffect]
    simp_rw [h, hconst]

end Veil.ReviewAddsControls
