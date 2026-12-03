/-
Staked Responsibility II, §10: Proposition 52 (one round), and the certificates of the map. Statements first,
3 December 2026; this file proves them (`statements/Map52_Statements.lean` holds them unproved).
Paper: drafts/Answering_for_Successors_II_Mathematics.md, §10; model in decision_map_2026-12-03/MAP.md, §§1 and 3.

How the one round is represented.
* The definitions of MapA (`law`, `Env`, `Stake`, `InDomain`) and MapB (`Mix`, `optValue`, `PolData`, `okR`, `okS`,
  `VR`, `VS`) are used unchanged, with H = 1, one scenario (`Unit`) and no outbreak cap.
* A round's kind z (`true` blind, chance s) and its signal o (`true`: the canary is detected, with chance c_n in a
  normal round and c_b in a blind one) have the law `SigLaw.wt`, which depends on nothing else (premise (I)).
* A policy is a map from the signal to one fleet-wide action. Its objective is A_1 = E[B_1]/N, written as
  Σ_o A_o(π o) with A_o(a) = Σ_z P(z, o)·((N − B₀)p₀ + B₀p₁)/N, and its work is Σ_o W_o(π o) with
  W_o(a) = Σ_z P(z, o)·((N − B₀)w₀ + B₀w₁)/N. That the mean count after the round is (N − B₀)p₀ + B₀p₁ is the
  model's definition here; the binomial law of the count is not represented.
* The path of a one-round policy is its signal: it reserves the units of its action, plus c_s for a staked one, and
  the cap C must hold for both signals. An action is affordable in the stake class if its units plus c_s (when
  staked) are at most C, and in the simpler class if it is not staked and its units are at most C.
* φ_X(λ) = λw̲ + Σ_o min_a (A_o(a) − λW_o(a)), the minimum over the affordable actions of the class X, is `phi52`; the
  minimum is a real infimum over a nonempty finite set wherever it is used.
* The certificates (last section) are stated for MapB's general problem: any H, finitely many scenarios, an optional
  outbreak cap. That the checker's recursion computes the minimum over all deterministic policies of a class, and
  that its evaluation of a policy is the model's, are not checked here.
-/
import StakedResponsibility.MapB

open scoped BigOperators

namespace AfS.Map

noncomputable section

instance : Fintype Assess where
  elems := {.none, .light, .strong}
  complete := by intro x; cases x <;> simp

instance : Fintype Action where
  elems := {.retain, .fallback, .develop .none, .develop .light, .develop .strong, .staked .none, .staked .light,
    .staked .strong}
  complete := by intro x; rcases x with _ | _ | j | j <;> (try cases j) <;> simp

/-! ## A linear program with one constraint -/

section LP

variable {Pol : Type} [Fintype Pol]

/-- A one-round problem with one scenario: objective `J π`, work `Wk π`, no outbreak (O = 0). -/
def lpOut (J Wk : Pol → ℝ) : Unit → Pol → Outcome 1 := fun _ π => ⟨J π, 0, fun _ => Wk π⟩

/-- The dual function λw̲ + min over the class of (J − λW). -/
def lpDual (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor l : ℝ) : ℝ :=
  l * floor + ⨅ π : {π // ok π}, (J π.1 - l * Wk π.1)

/-- The value of a mixture in a one-scenario problem. -/
theorem lp_value (J Wk : Pol → ℝ) (x : Mix Pol) : x.value (lpOut J Wk) = ∑ π, x.q π * J π := by
  simp [Mix.value, lpOut]

/-- Feasibility in a one-scenario, one-round problem with no cap. -/
theorem lp_feasible_iff (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor : ℝ) (x : Mix Pol) :
    x.Feasible ok (lpOut J Wk) floor none ↔ (∀ π, x.q π ≠ 0 → ok π) ∧ floor ≤ ∑ π, x.q π * Wk π := by
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2 () 0⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun _ _ => h2, fun c hc => by cases hc⟩

open Classical in
/-- The mixture with weight t on i and 1 − t on j. -/
def Mix.two (i j : Pol) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Mix Pol where
  q π := (if π = i then t else 0) + (if π = j then 1 - t else 0)
  nonneg π := add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
  total := by simp [Finset.sum_add_distrib]

theorem Mix.two_sum (i j : Pol) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (F : Pol → ℝ) :
    ∑ π, (Mix.two i j t h0 h1).q π * F π = t * F i + (1 - t) * F j := by
  classical
  simp [Mix.two, add_mul, Finset.sum_add_distrib, ite_mul]

theorem Mix.two_supp (i j : Pol) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (π : Pol)
    (h : (Mix.two i j t h0 h1).q π ≠ 0) : π = i ∨ π = j := by
  classical
  by_contra hc
  rcases not_or.1 hc with ⟨h1, h2⟩
  apply h
  show (if π = i then t else 0) + (if π = j then 1 - t else 0) = 0
  rw [if_neg h1, if_neg h2, add_zero]

/-- Weak duality, in real numbers, for one feasible mixture. -/
theorem lp_weak_real (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor : ℝ) (hne : ∃ π, ok π) (l : ℝ) (hl : 0 ≤ l)
    (x : Mix Pol) (hx : x.Feasible ok (lpOut J Wk) floor none) :
    lpDual ok J Wk floor l ≤ ∑ π, x.q π * J π := by
  rw [lp_feasible_iff] at hx
  obtain ⟨hs, hw⟩ := hx
  have : Nonempty {π // ok π} := let ⟨π, h⟩ := hne; ⟨⟨π, h⟩⟩
  have hm : ∀ π, x.q π ≠ 0 →
      (⨅ π : {π // ok π}, (J π.1 - l * Wk π.1)) ≤ J π - l * Wk π := fun π h =>
    ciInf_le (Set.finite_range _).bddBelow (⟨π, hs π h⟩ : {π // ok π})
  have h1 := x.sum_le_of_support (fun _ => ⨅ π : {π // ok π}, (J π.1 - l * Wk π.1)) _ hm
  have h2 : ∑ π, x.q π * (⨅ π : {π // ok π}, (J π.1 - l * Wk π.1)) =
      ⨅ π : {π // ok π}, (J π.1 - l * Wk π.1) := by
    rw [← Finset.sum_mul, x.total, one_mul]
  have h3 : ∑ π, x.q π * (J π - l * Wk π) = ∑ π, x.q π * J π - l * ∑ π, x.q π * Wk π := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun π _ => by ring
  unfold lpDual
  have := mul_le_mul_of_nonneg_left hw hl
  linarith

/-- The two-point construction behind strong duality with one constraint. -/
theorem lp_core (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor : ℝ)
    (hfeas : ∃ x : Mix Pol, x.Feasible ok (lpOut J Wk) floor none) :
    ∃ l, 0 ≤ l ∧ ∃ x : Mix Pol, x.Feasible ok (lpOut J Wk) floor none ∧
      ∀ π, ok π → ∑ π', x.q π' * J π' ≤ J π + l * (floor - Wk π) := by
  classical
  obtain ⟨i, hi, hiW⟩ : ∃ i, ok i ∧ floor ≤ Wk i := by
    obtain ⟨x, hx⟩ := hfeas
    rw [lp_feasible_iff] at hx
    by_contra hcon
    push Not at hcon
    obtain ⟨π0, hπ0⟩ : ∃ π, x.q π ≠ 0 := by
      by_contra h
      push Not at h
      have := x.total
      simp [h] at this
    have hlt : ∑ π, x.q π * Wk π < ∑ π, x.q π * floor := by
      apply Finset.sum_lt_sum
      · intro π _
        by_cases hq : x.q π = 0
        · simp [hq]
        · exact mul_le_mul_of_nonneg_left (hcon π (hx.1 π hq)).le (x.nonneg π)
      · exact ⟨π0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcon π0 (hx.1 π0 hπ0))
          (lt_of_le_of_ne (x.nonneg π0) (Ne.symm hπ0))⟩
    rw [← Finset.sum_mul, x.total, one_mul] at hlt
    linarith [hx.2]
  let T := (Finset.univ.filter (fun i => ok i ∧ floor ≤ Wk i)) ×ˢ (Finset.univ.filter ok)
  let val : Pol × Pol → ℝ := fun p =>
    if Wk p.2 < floor then J p.2 + (floor - Wk p.2) * (J p.1 - J p.2) / (Wk p.1 - Wk p.2) else J p.1
  have hTne : T.Nonempty := ⟨(i, i), by simp [T, hi, hiW]⟩
  obtain ⟨⟨i0, j0⟩, hmem, hmin⟩ := T.exists_min_image val hTne
  simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨⟨hi0, hi0W⟩, hj0⟩ := hmem
  have hminT : ∀ a b, ok a → floor ≤ Wk a → ok b → val (i0, j0) ≤ val (a, b) := fun a b ha haW hb =>
    hmin (a, b) (by simp [T, ha, haW, hb])
  obtain ⟨x, hxF, hxv⟩ : ∃ x : Mix Pol, x.Feasible ok (lpOut J Wk) floor none ∧
      ∑ π, x.q π * J π = val (i0, j0) := by
    by_cases hj : Wk j0 < floor
    · have hD : 0 < Wk i0 - Wk j0 := by linarith
      obtain ⟨t, ht⟩ : ∃ t, t = (floor - Wk j0) / (Wk i0 - Wk j0) := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := ht ▸ div_nonneg (by linarith) hD.le
      have ht1 : t ≤ 1 := ht ▸ (div_le_one hD).2 (by linarith)
      have htD : t * (Wk i0 - Wk j0) = floor - Wk j0 := by rw [ht]; exact div_mul_cancel₀ _ hD.ne'
      refine ⟨Mix.two i0 j0 t ht0 ht1, ?_, ?_⟩
      · rw [lp_feasible_iff]
        refine ⟨fun π h => ?_, ?_⟩
        · rcases Mix.two_supp i0 j0 t ht0 ht1 π h with rfl | rfl <;> assumption
        · rw [Mix.two_sum]
          linarith
      · rw [Mix.two_sum]
        simp only [val, hj, ↓reduceIte]
        rw [ht]
        ring
    · refine ⟨Mix.two i0 i0 1 zero_le_one le_rfl, ?_, ?_⟩
      · rw [lp_feasible_iff]
        refine ⟨fun π h => ?_, ?_⟩
        · rcases Mix.two_supp i0 i0 1 zero_le_one le_rfl π h with rfl | rfl <;> assumption
        · rw [Mix.two_sum]
          linarith
      · rw [Mix.two_sum]
        simp only [val, hj, ↓reduceIte]
        ring
  let Lo := Finset.univ.filter (fun k => ok k ∧ Wk k < floor)
  let f : Pol → ℝ := fun k => (val (i0, j0) - J k) / (floor - Wk k)
  let S := insert (0 : ℝ) (Lo.image f)
  have hSne : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hl0 : 0 ≤ S.max' hSne := S.le_max' 0 (Finset.mem_insert_self _ _)
  have hlf : ∀ k, ok k → Wk k < floor → f k ≤ S.max' hSne := fun k hk hkW =>
    S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (by simp [Lo, hk, hkW])))
  have hlmem : S.max' hSne = 0 ∨ ∃ k, ok k ∧ Wk k < floor ∧ f k = S.max' hSne := by
    have h := S.max'_mem hSne
    simp only [S, Finset.mem_insert, Finset.mem_image] at h
    rcases h with h | ⟨k, hk, hfk⟩
    · exact Or.inl h
    · simp only [Lo, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Or.inr ⟨k, hk.1, hk.2, hfk⟩
  refine ⟨S.max' hSne, hl0, x, hxF, fun π hπ => ?_⟩
  rw [hxv]
  by_cases hπW : Wk π < floor
  · have h1 := hlf π hπ hπW
    have hpos : 0 < floor - Wk π := by linarith
    have : val (i0, j0) - J π ≤ S.max' hSne * (floor - Wk π) := (div_le_iff₀ hpos).1 h1
    linarith
  · push Not at hπW
    have hvπ : val (i0, j0) ≤ J π := by
      have := hminT π π hπ hπW hπ
      simpa [val, not_lt.2 hπW] using this
    rcases hlmem with h0 | ⟨k, hk, hkW, hfk⟩
    · rw [h0]
      linarith
    · have hvk := hminT π k hπ hπW hk
      have hvk' : val (i0, j0) ≤ J k + (floor - Wk k) * (J π - J k) / (Wk π - Wk k) := by
        simpa only [val, hkW, ↓reduceIte] using hvk
      have hα : 0 < floor - Wk k := by linarith
      have hD : 0 < Wk π - Wk k := by linarith
      have key : val (i0, j0) * (Wk π - Wk k) ≤ J k * (Wk π - Wk k) + (floor - Wk k) * (J π - J k) := by
        have := mul_le_mul_of_nonneg_right hvk' hD.le
        rw [add_mul, div_mul_cancel₀ _ hD.ne'] at this
        linarith
      have hfa : f k * (floor - Wk k) = val (i0, j0) - J k := div_mul_cancel₀ _ hα.ne'
      rw [← hfk]
      have hnn : 0 ≤ (floor - Wk k) * (J π + f k * (floor - Wk π) - val (i0, j0)) := by
        have e : (floor - Wk k) * (J π + f k * (floor - Wk π) - val (i0, j0)) =
            (floor - Wk k) * (J π - val (i0, j0)) + (val (i0, j0) - J k) * (floor - Wk π) := by
          rw [← hfa]; ring
        rw [e]
        nlinarith [key]
      have := (mul_nonneg_iff_of_pos_left hα).1 hnn
      linarith

/-- Weak duality. -/
theorem lp_weak_duality (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor : ℝ) (hne : ∃ π, ok π) (l : ℝ) (hl : 0 ≤ l) :
    (lpDual ok J Wk floor l : EReal) ≤ optValue ok (lpOut J Wk) floor none := by
  unfold optValue
  refine le_iInf₂ fun x hx => ?_
  rw [lp_value]
  exact EReal.coe_le_coe_iff.2 (lp_weak_real ok J Wk floor hne l hl x hx)

/-- Strong duality with one constraint: when the optimal value is finite, some λ ≥ 0 attains it. -/
theorem lp_strong_duality (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor : ℝ) (hne : ∃ π, ok π)
    (hfin : optValue ok (lpOut J Wk) floor none ≠ ⊤) :
    ∃ l, 0 ≤ l ∧ optValue ok (lpOut J Wk) floor none = (lpDual ok J Wk floor l : EReal) := by
  have hfeas : ∃ x : Mix Pol, x.Feasible ok (lpOut J Wk) floor none := by
    by_contra h
    push Not at h
    exact hfin (iInf_eq_top.2 fun x => iInf_eq_top.2 fun hx => (h x hx).elim)
  obtain ⟨l, hl, x, hx, hle⟩ := lp_core ok J Wk floor hfeas
  refine ⟨l, hl, le_antisymm ?_ (lp_weak_duality ok J Wk floor hne l hl)⟩
  have h1 : optValue ok (lpOut J Wk) floor none ≤ ((∑ π, x.q π * J π : ℝ) : EReal) :=
    (iInf₂_le x hx).trans_eq (by rw [lp_value])
  refine h1.trans (EReal.coe_le_coe_iff.2 ?_)
  have : Nonempty {π // ok π} := let ⟨π, h⟩ := hne; ⟨⟨π, h⟩⟩
  unfold lpDual
  have : ∑ π, x.q π * J π - l * floor ≤ ⨅ π : {π // ok π}, (J π.1 - l * Wk π.1) :=
    le_ciInf fun π => by have := hle π.1 π.2; linarith
  linarith

/-- The optimal value is the supremum of the dual function over λ ≥ 0, ⊤ included (no feasible mixture). -/
theorem lp_value_eq_iSup (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor : ℝ) (hne : ∃ π, ok π) :
    optValue ok (lpOut J Wk) floor none = ⨆ (l : ℝ) (_ : 0 ≤ l), (lpDual ok J Wk floor l : EReal) := by
  by_cases hfin : optValue ok (lpOut J Wk) floor none = ⊤
  · rw [hfin]
    symm
    have hinf : ∀ x : Mix Pol, ¬ x.Feasible ok (lpOut J Wk) floor none := by
      intro x hx
      have h1 : optValue ok (lpOut J Wk) floor none ≤ ((x.value (lpOut J Wk) : ℝ) : EReal) := iInf₂_le x hx
      rw [hfin] at h1
      exact EReal.coe_ne_top _ (top_le_iff.1 h1)
    have hlow : ∀ π, ok π → Wk π < floor := by
      intro π hπ
      by_contra h
      push Not at h
      apply hinf (Mix.two π π 1 zero_le_one le_rfl)
      rw [lp_feasible_iff]
      refine ⟨fun π' h' => ?_, ?_⟩
      · rcases Mix.two_supp π π 1 zero_le_one le_rfl π' h' with rfl | rfl <;> exact hπ
      · rw [Mix.two_sum]
        linarith
    have : Nonempty {π // ok π} := let ⟨π, h⟩ := hne; ⟨⟨π, h⟩⟩
    obtain ⟨p0, hp0⟩ := exists_eq_ciInf_of_finite (f := fun π : {π // ok π} => floor - Wk π.1)
    obtain ⟨p1, hp1⟩ := exists_eq_ciInf_of_finite (f := fun π : {π // ok π} => J π.1)
    have hδ : 0 < floor - Wk p0.1 := by linarith [hlow p0.1 p0.2]
    have hb : ∀ l, 0 ≤ l → J p1.1 + l * (floor - Wk p0.1) ≤ lpDual ok J Wk floor l := by
      intro l hl
      unfold lpDual
      have : J p1.1 + l * (floor - Wk p0.1) - l * floor ≤ ⨅ π : {π // ok π}, (J π.1 - l * Wk π.1) :=
        le_ciInf fun π => by
          have h1 : J p1.1 ≤ J π.1 := by
            rw [hp1]; exact ciInf_le (Set.finite_range _).bddBelow π
          have h2 : floor - Wk p0.1 ≤ floor - Wk π.1 := by
            rw [hp0]; exact ciInf_le (Set.finite_range (fun π : {π // ok π} => floor - Wk π.1)).bddBelow π
          nlinarith [mul_le_mul_of_nonneg_left h2 hl]
      linarith
    refine (EReal.eq_top_iff_forall_lt _).2 fun y => ?_
    have hl : 0 ≤ max 0 ((y - J p1.1) / (floor - Wk p0.1) + 1) := le_max_left _ _
    have hy : y < J p1.1 + max 0 ((y - J p1.1) / (floor - Wk p0.1) + 1) * (floor - Wk p0.1) := by
      have h1 : (y - J p1.1) / (floor - Wk p0.1) + 1 ≤ max 0 ((y - J p1.1) / (floor - Wk p0.1) + 1) :=
        le_max_right _ _
      have h2 : (y - J p1.1) / (floor - Wk p0.1) * (floor - Wk p0.1) = y - J p1.1 := div_mul_cancel₀ _ hδ.ne'
      nlinarith
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (hy.trans_le (hb _ hl))) (le_iSup₂_of_le _ hl le_rfl)
  · obtain ⟨l, hl, heq⟩ := lp_strong_duality ok J Wk floor hne hfin
    apply le_antisymm
    · rw [heq]
      exact le_iSup₂_of_le l hl le_rfl
    · exact iSup₂_le fun l hl => lp_weak_duality ok J Wk floor hne l hl

/-- With a product class, the minimum over policies is the sum over signals of the minima over actions. -/
theorem lpDual_prod {O Act : Type} [Fintype O] [DecidableEq O] [Fintype Act] (aff : Act → Prop)
    (A W : O → Act → ℝ) (hne : ∃ a, aff a) (floor l : ℝ) :
    lpDual (fun π : O → Act => ∀ o, aff (π o)) (fun π => ∑ o, A o (π o)) (fun π => ∑ o, W o (π o)) floor l =
      l * floor + ∑ o, ⨅ a : {a // aff a}, (A o a.1 - l * W o a.1) := by
  unfold lpDual
  congr 1
  obtain ⟨a0, ha0⟩ := hne
  have : Nonempty {a // aff a} := ⟨⟨a0, ha0⟩⟩
  have : Nonempty {π : O → Act // ∀ o, aff (π o)} := ⟨⟨fun _ => a0, fun _ => ha0⟩⟩
  have hsum : ∀ π : O → Act,
      (∑ o, A o (π o)) - l * ∑ o, W o (π o) = ∑ o, (A o (π o) - l * W o (π o)) := by
    intro π
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply le_antisymm
  · choose b hb using fun o => exists_eq_ciInf_of_finite (f := fun a : {a // aff a} => A o a.1 - l * W o a.1)
    refine (ciInf_le (Set.finite_range _).bddBelow
      (⟨fun o => (b o).1, fun o => (b o).2⟩ : {π : O → Act // ∀ o, aff (π o)})).trans ?_
    dsimp only
    rw [hsum]
    exact le_of_eq (Finset.sum_congr rfl fun o _ => hb o)
  · refine le_ciInf fun π => ?_
    rw [hsum]
    exact Finset.sum_le_sum fun o _ => ciInf_le (Set.finite_range _).bddBelow (⟨π.1 o, π.2 o⟩ : {a // aff a})

end LP

/-! ## The one-round model -/

/-- The law of the kind and the signal in one round: a blind round with chance `s`; the canary is detected (signal
`true`) with chance `cn` in a normal round and `cb` in a blind one. -/
structure SigLaw where
  s : ℝ
  cn : ℝ
  cb : ℝ

/-- The three chances lie in [0, 1]. -/
def SigLaw.Valid (g : SigLaw) : Prop :=
  0 ≤ g.s ∧ g.s ≤ 1 ∧ 0 ≤ g.cn ∧ g.cn ≤ 1 ∧ 0 ≤ g.cb ∧ g.cb ≤ 1

/-- P(kind z and signal o). -/
def SigLaw.wt (g : SigLaw) (z o : Bool) : ℝ :=
  (if z then g.s else 1 - g.s) * (if o then (if z then g.cb else g.cn) else 1 - (if z then g.cb else g.cn))

/-- A_o(a): the contribution of signal o and action a to A_1 = E[B_1]/N, with B₀ bad roles at the start. -/
def Aof (g : SigLaw) (N B0 : ℕ) (Λ : Action → Bool → ActRates) (o : Bool) (a : Action) : ℝ :=
  ∑ z : Bool, g.wt z o * (((N : ℝ) - B0) * (Λ a z).p0 + (B0 : ℝ) * (Λ a z).p1) / N

/-- W_o(a): the contribution of signal o and action a to the expected work per role. -/
def Wof (g : SigLaw) (N B0 : ℕ) (Λ : Action → Bool → ActRates) (o : Bool) (a : Action) : ℝ :=
  ∑ z : Bool, g.wt z o * (((N : ℝ) - B0) * (Λ a z).w0 + (B0 : ℝ) * (Λ a z).w1) / N

/-- The one-round evaluation of a policy (a map from the signal to an action), in MapB's form. -/
def eval1 (g : SigLaw) (N B0 : ℕ) (Λ : Action → Bool → ActRates) (_ : Unit) (π : Bool → Action) : Outcome 1 :=
  ⟨∑ o, Aof g N B0 Λ o (π o), 0, fun _ => ∑ o, Wof g N B0 Λ o (π o)⟩

/-- 1 for a staked action, 0 otherwise. -/
def nStakedA : Action → ℕ
  | .staked _ => 1
  | _ => 0

/-- The units reserved without the stake's overhead (§10): 2 to retain, 4 for the fallback and for development with
no assessment, 7 with a light one and 9 with a strong one; a staked action reserves its base action's units. -/
def unitCost : Action → ℕ
  | .retain => 2
  | .fallback => 4
  | .develop .none => 4
  | .develop .light => 7
  | .develop .strong => 9
  | .staked .none => 4
  | .staked .light => 7
  | .staked .strong => 9

/-- The one-round policy data for MapB: the path is the signal. -/
def pd1 (cost : Action → ℕ) : PolData (Bool → Action) Bool where
  cost π o := cost (π o)
  nStaked π o := nStakedA (π o)
  uses π a := ∃ o, π o = a
  destake π := fun o => baseOf (π o)

/-- Affordable in the stake class: units plus c_s for a staked action at most C. -/
def affR (cost : Action → ℕ) (C cs : ℕ) (a : Action) : Prop := cost a + cs * nStakedA a ≤ C

/-- Affordable in the simpler class: not staked, units at most C. -/
def affS (cost : Action → ℕ) (C : ℕ) (a : Action) : Prop := cost a ≤ C ∧ nStakedA a = 0

theorem nStakedA_eq_zero_iff (a : Action) : nStakedA a = 0 ↔ ∀ j, a ≠ .staked j := by
  cases a with
  | staked j => exact ⟨fun h => absurd h (by simp [nStakedA]), fun h => absurd rfl (h j)⟩
  | _ => simp [nStakedA]

theorem nStakedA_cases (a : Action) : nStakedA a = 0 ∨ nStakedA a = 1 := by
  cases a <;> simp [nStakedA]

theorem affS_affR {cost : Action → ℕ} {C : ℕ} (cs : ℕ) {a : Action} (h : affS cost C a) : affR cost C cs a := by
  unfold affR; rw [h.2]; simpa using h.1

theorem affS_of_affR {cost : Action → ℕ} {C cs : ℕ} {a : Action} (h : affR cost C cs a) (h0 : nStakedA a = 0) :
    affS cost C a := by
  unfold affR at h; rw [h0] at h; exact ⟨by simpa using h, h0⟩

/-- MapB's stake class (every assessment offered) at H = 1 is the product of the affordable actions. -/
theorem okR_pd1_iff (cost : Action → ℕ) (C cs : ℕ) (π : Bool → Action) :
    okR (pd1 cost) C cs (fun _ => True) π ↔ ∀ o, affR cost C cs (π o) := by
  simp [okR, pd1, affR]

/-- MapB's simpler class at H = 1 is the product of the affordable unstaked actions. -/
theorem okS_pd1_iff (cost : Action → ℕ) (C : ℕ) (π : Bool → Action) :
    okS (pd1 cost) C π ↔ ∀ o, affS cost C (π o) := by
  simp only [okS, pd1, affS, nStakedA_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩ o
    exact ⟨h1 o, fun j hj => h2 j ⟨o, hj⟩⟩
  · intro h
    exact ⟨fun o => (h o).1, fun j ⟨o, ho⟩ => (h o).2 j ho⟩

/-- φ_X(λ) = λw̲ + Σ_o min over the affordable actions a of the class of (A_o(a) − λW_o(a)). -/
def phi52 (aff : Action → Prop) (A W : Bool → Action → ℝ) (floor l : ℝ) : ℝ :=
  l * floor + ∑ o, ⨅ a : {a // aff a}, (A o a.1 - l * W o a.1)

/-- The value and its attainment for any product class. -/
theorem oneRound_value (aff : Action → Prop) (ok : (Bool → Action) → Prop) (hok : ∀ π, ok π ↔ ∀ o, aff (π o))
    (A W : Bool → Action → ℝ) (floor : ℝ) (hne : ∃ a, aff a) :
    optValue ok (lpOut (fun π => ∑ o, A o (π o)) (fun π => ∑ o, W o (π o))) floor none =
        ⨆ (l : ℝ) (_ : 0 ≤ l), ((phi52 aff A W floor l : ℝ) : EReal) ∧
      (optValue ok (lpOut (fun π => ∑ o, A o (π o)) (fun π => ∑ o, W o (π o))) floor none ≠ ⊤ →
        ∃ l, 0 ≤ l ∧ optValue ok (lpOut (fun π => ∑ o, A o (π o)) (fun π => ∑ o, W o (π o))) floor none =
          ((phi52 aff A W floor l : ℝ) : EReal)) := by
  have hok' : ok = fun π => ∀ o, aff (π o) := funext fun π => propext (hok π)
  subst hok'
  have hne' : ∃ π : Bool → Action, ∀ o, aff (π o) := let ⟨a, ha⟩ := hne; ⟨fun _ => a, fun _ => ha⟩
  have hphi : ∀ l, phi52 aff A W floor l =
      lpDual (fun π : Bool → Action => ∀ o, aff (π o)) (fun π => ∑ o, A o (π o)) (fun π => ∑ o, W o (π o))
        floor l := fun l => (lpDual_prod aff A W hne floor l).symm
  simp only [hphi]
  exact ⟨lp_value_eq_iSup _ _ _ floor hne', lp_strong_duality _ _ _ floor hne'⟩

/-- **Proposition 52, the value of the stake class:** V_R = sup over λ ≥ 0 of φ_R(λ), and when V_R is finite the
supremum is a maximum. -/
theorem proposition52_value_R (g : SigLaw) (N B0 : ℕ) (E : Env) (cost : Action → ℕ) (C : ℕ) (floor : ℝ)
    (φ : Stake) (hne : ∃ a, affR cost C φ.cs a) :
    VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ =
        ⨆ (l : ℝ) (_ : 0 ≤ l),
          ((phi52 (affR cost C φ.cs) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l : ℝ) : EReal) ∧
      (VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ ≠ ⊤ →
        ∃ l, 0 ≤ l ∧ VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ =
          ((phi52 (affR cost C φ.cs) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l : ℝ) : EReal)) := by
  exact oneRound_value (affR cost C φ.cs) _ (okR_pd1_iff cost C φ.cs) (Aof g N B0 (law E φ))
    (Wof g N B0 (law E φ)) floor hne

/-- **Proposition 52, the value of the simpler class:** V_S = sup over λ ≥ 0 of φ_S(λ), a maximum when finite. -/
theorem proposition52_value_S (g : SigLaw) (N B0 : ℕ) (E : Env) (cost : Action → ℕ) (C : ℕ) (floor : ℝ)
    (φ : Stake) (hne : ∃ a, affS cost C a) :
    VS (pd1 cost) (eval1 g N B0) E C floor none φ =
        ⨆ (l : ℝ) (_ : 0 ≤ l),
          ((phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l : ℝ) : EReal) ∧
      (VS (pd1 cost) (eval1 g N B0) E C floor none φ ≠ ⊤ →
        ∃ l, 0 ≤ l ∧ VS (pd1 cost) (eval1 g N B0) E C floor none φ =
          ((phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l : ℝ) : EReal)) := by
  exact oneRound_value (affS cost C) _ (okS_pd1_iff cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ))
    floor hne

/-- V_R ≤ V_S (Proposition 48 at H = 1). -/
theorem VR_le_VS (g : SigLaw) (N B0 : ℕ) (E : Env) (cost : Action → ℕ) (C : ℕ) (floor : ℝ) (φ : Stake) :
    VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ ≤
      VS (pd1 cost) (eval1 g N B0) E C floor none φ :=
  proposition48_abstract _ _ _ _ _ fun π h =>
    (okR_pd1_iff cost C φ.cs π).2 fun o => affS_affR φ.cs ((okS_pd1_iff cost C π).1 h o)

/-- A larger set of affordable actions gives a pointwise smaller φ. -/
theorem phi52_le_of_sub (aff aff' : Action → Prop) (h : ∀ a, aff' a → aff a) (hne : ∃ a, aff' a)
    (A W : Bool → Action → ℝ) (floor l : ℝ) : phi52 aff A W floor l ≤ phi52 aff' A W floor l := by
  unfold phi52
  obtain ⟨a0, ha0⟩ := hne
  have : Nonempty {a // aff' a} := ⟨⟨a0, ha0⟩⟩
  refine (add_le_add_iff_left _).2 (Finset.sum_le_sum fun o _ => le_ciInf fun b => ?_)
  exact ciInf_le (Set.finite_range _).bddBelow (⟨b.1, h _ b.2⟩ : {a // aff a})

/-- For some signal o, some affordable staked action has a negative reduced cost at λ: its A_o − λW_o is below the
least over the affordable unstaked actions. -/
def NegReducedCost (cost : Action → ℕ) (C cs : ℕ) (A W : Bool → Action → ℝ) (l : ℝ) : Prop :=
  ∃ o a, affR cost C cs a ∧ nStakedA a = 1 ∧
    A o a - l * W o a < ⨅ b : {b // affS cost C b}, (A o b.1 - l * W o b.1)

/-- **Proposition 52, the pricing test.** Let λ* ≥ 0 maximize φ_S over λ ≥ 0. (i) If V_R < V_S, some affordable
staked action has a negative reduced cost at λ*. (ii) If λ* is the unique maximizer, the converse holds. A maximizer
exists only when V_S is finite (`proposition52_value_S`), so the premise excludes V_S = ⊤. -/
theorem proposition52_pricing (g : SigLaw) (N B0 : ℕ) (E : Env) (cost : Action → ℕ) (C : ℕ) (floor : ℝ)
    (φ : Stake) (hne : ∃ a, affS cost C a) (lstar : ℝ) (hl : 0 ≤ lstar)
    (hmax : ∀ l, 0 ≤ l → phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l ≤
      phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar) :
    (VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ <
        VS (pd1 cost) (eval1 g N B0) E C floor none φ →
      NegReducedCost cost C φ.cs (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) lstar) ∧
    ((∀ l, 0 ≤ l → l ≠ lstar → phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l <
        phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar) →
      NegReducedCost cost C φ.cs (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) lstar →
      VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ <
        VS (pd1 cost) (eval1 g N B0) E C floor none φ) := by
  have hneR : ∃ a, affR cost C φ.cs a := let ⟨a, ha⟩ := hne; ⟨a, affS_affR φ.cs ha⟩
  have : Nonempty {a // affS cost C a} := let ⟨a, ha⟩ := hne; ⟨⟨a, ha⟩⟩
  have : Nonempty {a // affR cost C φ.cs a} := let ⟨a, ha⟩ := hneR; ⟨⟨a, ha⟩⟩
  obtain ⟨hVS, -⟩ := proposition52_value_S g N B0 E cost C floor φ hne
  obtain ⟨hVR, hVRmax⟩ := proposition52_value_R g N B0 E cost C floor φ hneR
  have hVSeq : VS (pd1 cost) (eval1 g N B0) E C floor none φ =
      ((phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar : ℝ) : EReal) := by
    rw [hVS]
    apply le_antisymm
    · exact iSup₂_le fun l hl' => EReal.coe_le_coe_iff.2 (hmax l hl')
    · exact le_iSup₂_of_le lstar hl le_rfl
  have hRle : ∀ l, phi52 (affR cost C φ.cs) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l ≤
      phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l := fun l =>
    phi52_le_of_sub _ _ (fun a h => affS_affR φ.cs h) hne _ _ floor l
  have hinfRS : ∀ l o, (⨅ b : {b // affR cost C φ.cs b},
      (Aof g N B0 (law E φ) o b.1 - l * Wof g N B0 (law E φ) o b.1)) ≤
      ⨅ b : {b // affS cost C b}, (Aof g N B0 (law E φ) o b.1 - l * Wof g N B0 (law E φ) o b.1) := fun l o =>
    le_ciInf fun b => ciInf_le (Set.finite_range _).bddBelow (⟨b.1, affS_affR φ.cs b.2⟩ : {b // affR cost C φ.cs b})
  constructor
  · intro hlt
    by_contra hneg
    have hge : phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar ≤
        phi52 (affR cost C φ.cs) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar := by
      unfold phi52
      refine (add_le_add_iff_left _).2 (Finset.sum_le_sum fun o _ => le_ciInf fun b => ?_)
      rcases nStakedA_cases b.1 with h0 | h1
      · exact ciInf_le (Set.finite_range _).bddBelow (⟨b.1, affS_of_affR b.2 h0⟩ : {b // affS cost C b})
      · by_contra hc
        push Not at hc
        exact hneg ⟨o, b.1, b.2, h1, hc⟩
    have hR : ((phi52 (affR cost C φ.cs) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar : ℝ) :
        EReal) ≤ VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ := by
      rw [hVR]
      exact le_iSup₂_of_le lstar hl le_rfl
    rw [hVSeq] at hlt
    exact lt_irrefl _ ((hlt.trans_le (EReal.coe_le_coe_iff.2 hge)).trans_le hR)
  · intro huniq hneg
    have hVRtop : VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hVSeq]; exact EReal.coe_ne_top _) (VR_le_VS g N B0 E cost C floor φ)
    obtain ⟨lR, hlR, hVReq⟩ := hVRmax hVRtop
    rw [hVReq, hVSeq]
    apply EReal.coe_lt_coe_iff.2
    by_cases hll : lR = lstar
    · subst hll
      obtain ⟨o0, a0, ha0R, -, hlt0⟩ := hneg
      unfold phi52
      apply (add_lt_add_iff_left _).2
      apply Finset.sum_lt_sum
      · intro o _
        exact hinfRS lR o
      · exact ⟨o0, Finset.mem_univ _,
          lt_of_le_of_lt (ciInf_le (Set.finite_range _).bddBelow (⟨a0, ha0R⟩ : {b // affR cost C φ.cs b})) hlt0⟩
    · exact lt_of_le_of_lt (hRle lR) (huniq lR hlR hll)

/-- φ with care ρ_c replaced by r. -/
def withRho (φ : Stake) (r : ℝ) : Stake := { φ with ρ := r }

/-- **Proposition 52, each side is affine in ρ_c:** a staked action's A_o and W_o are affine in ρ_c, and an unstaked
action's do not depend on it. -/
theorem proposition52_affine (g : SigLaw) (N B0 : ℕ) (E : Env) (φ : Stake) (o : Bool) (r : ℝ) :
    (∀ j, Aof g N B0 (law E (withRho φ r)) o (.staked j) = Aof g N B0 (law E (withRho φ 0)) o (.staked j) +
        r * (Aof g N B0 (law E (withRho φ 1)) o (.staked j) - Aof g N B0 (law E (withRho φ 0)) o (.staked j))) ∧
    (∀ j, Wof g N B0 (law E (withRho φ r)) o (.staked j) = Wof g N B0 (law E (withRho φ 0)) o (.staked j) +
        r * (Wof g N B0 (law E (withRho φ 1)) o (.staked j) - Wof g N B0 (law E (withRho φ 0)) o (.staked j))) ∧
    (∀ a, nStakedA a = 0 → Aof g N B0 (law E (withRho φ r)) o a = Aof g N B0 (law E φ) o a ∧
        Wof g N B0 (law E (withRho φ r)) o a = Wof g N B0 (law E φ) o a) := by
  refine ⟨fun j => ?_, fun j => ?_, fun a ha => ?_⟩
  · simp only [Aof, Fintype.sum_bool, law, devRates, pRate, mStake0, νStake, detectStake, withRho, ite_true,
      ite_false, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [Wof, Fintype.sum_bool, law, devRates, wRate, mStake0, νStake, detectStake, withRho, ite_true,
      ite_false, Bool.false_eq_true, ↓reduceIte]
    ring
  · rcases a with _ | _ | j | j
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · simp [nStakedA] at ha

theorem wt_nonneg (g : SigLaw) (hg : g.Valid) (z o : Bool) : 0 ≤ g.wt z o := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
  cases z <;> cases o <;> simp only [SigLaw.wt, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte] <;>
    apply mul_nonneg <;> linarith

theorem Aof_Wof_mono (g : SigLaw) (hg : g.Valid) (N B0 : ℕ) (hB : B0 ≤ N) (Λ Λ' : Action → Bool → ActRates)
    (h : ∀ a z, Worse (Λ a z) (Λ' a z)) (o : Bool) (a : Action) :
    Aof g N B0 Λ o a ≤ Aof g N B0 Λ' o a ∧ Wof g N B0 Λ' o a ≤ Wof g N B0 Λ o a := by
  have hNB : (0 : ℝ) ≤ (N : ℝ) - B0 := by
    have : (B0 : ℝ) ≤ N := by exact_mod_cast hB
    linarith
  have hB0 : (0 : ℝ) ≤ B0 := Nat.cast_nonneg _
  constructor
  · unfold Aof
    refine Finset.sum_le_sum fun z _ => ?_
    obtain ⟨h1, h2, -, -⟩ := h a z
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg g hg z o)
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hNB) (mul_le_mul_of_nonneg_left h2 hB0)
  · unfold Wof
    refine Finset.sum_le_sum fun z _ => ?_
    obtain ⟨-, -, h3, h4⟩ := h a z
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg g hg z o)
    exact add_le_add (mul_le_mul_of_nonneg_left h3 hNB) (mul_le_mul_of_nonneg_left h4 hB0)

theorem withRho_dom {E : Env} {φ : Stake} (hφ : InDomain E φ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    InDomain E (withRho φ r) :=
  ⟨⟨h0, h1⟩, hφ.νs_mem, hφ.θ_mem, hφ.χ_mem, hφ.ω_mem, hφ.ε_nonneg, hφ.εη_le⟩

theorem law_withRho_worse {E : Env} (hE : E.Valid) {φ : Stake} (hφ : InDomain E φ) {r r' : ℝ} (hr : 0 ≤ r)
    (hrr : r ≤ r') (hr' : r' ≤ 1) (a : Action) (z : Bool) :
    Worse (law E (withRho φ r) a z) (law E (withRho φ r') a z) :=
  law_worse E _ _ hE (withRho_dom hφ hr (hrr.trans hr')) (withRho_dom hφ (hr.trans hrr) hr')
    ⟨hrr, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ a z

/-- **Proposition 52, the staked side rises with ρ_c** (weakly), under (P) and (W) (the domain, with ω ∈ [w_f, 1]),
for every action, signal and λ ≥ 0. -/
theorem proposition52_rises (g : SigLaw) (hg : g.Valid) (N B0 : ℕ) (hN : 0 < N) (hB : B0 ≤ N) (E : Env)
    (hE : E.Valid) (φ : Stake) (hφ : InDomain E φ) (r r' : ℝ) (hr : 0 ≤ r) (hrr : r ≤ r') (hr' : r' ≤ 1)
    (l : ℝ) (hl : 0 ≤ l) (o : Bool) (a : Action) :
    Aof g N B0 (law E (withRho φ r)) o a - l * Wof g N B0 (law E (withRho φ r)) o a ≤
      Aof g N B0 (law E (withRho φ r')) o a - l * Wof g N B0 (law E (withRho φ r')) o a := by
  obtain ⟨h1, h2⟩ := Aof_Wof_mono g hg N B0 hB _ _ (law_withRho_worse hE hφ hr hrr hr') o a
  nlinarith [mul_le_mul_of_nonneg_left h2 hl]

theorem Aof_staked_diff (g : SigLaw) (N B0 : ℕ) (E : Env) (φ : Stake) (r r' : ℝ) (o : Bool) (j : Assess) :
    Aof g N B0 (law E (withRho φ r')) o (.staked j) - Aof g N B0 (law E (withRho φ r)) o (.staked j) =
      ∑ z : Bool, g.wt z o * (((N : ℝ) - B0) * (zeta (detectStake E φ j z) (E.f j) (φ.ε * E.η z) *
        ((r' - r) * E.μ * (if z then 1 - φ.χ else 1)))) / N := by
  simp only [Aof, Fintype.sum_bool, law, devRates, pRate, zeta, mStake0, νStake, detectStake, withRho, ite_true,
    ite_false, Bool.false_eq_true, ↓reduceIte]
  ring

/-- **The staked side rises strictly** under (P), (W), μ > 0 and B₀ < N, provided some kind of round has positive
chance jointly with o, a positive ζ for the staked action, and is normal or has χ_c < 1. -/
theorem proposition52_rises_strictly (g : SigLaw) (hg : g.Valid) (N B0 : ℕ) (hB : B0 < N) (E : Env)
    (hE : E.Valid) (hμ : 0 < E.μ) (φ : Stake) (hφ : InDomain E φ) (r r' : ℝ) (hr : 0 ≤ r) (hrr : r < r')
    (hr' : r' ≤ 1) (l : ℝ) (hl : 0 ≤ l) (o : Bool) (j : Assess)
    (hz : ∃ z, 0 < g.wt z o ∧ 0 < zeta (detectStake E φ j z) (E.f j) (φ.ε * E.η z) ∧ (z = false ∨ φ.χ < 1)) :
    Aof g N B0 (law E (withRho φ r)) o (.staked j) - l * Wof g N B0 (law E (withRho φ r)) o (.staked j) <
      Aof g N B0 (law E (withRho φ r')) o (.staked j) - l * Wof g N B0 (law E (withRho φ r')) o (.staked j) := by
  obtain ⟨-, hW⟩ := Aof_Wof_mono g hg N B0 hB.le _ _ (law_withRho_worse hE hφ hr hrr.le hr') o (.staked j)
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hB)
  have hNB : (0 : ℝ) < (N : ℝ) - B0 := by
    have : (B0 : ℝ) < N := by exact_mod_cast hB
    linarith
  have hζ : ∀ z, 0 ≤ zeta (detectStake E φ j z) (E.f j) (φ.ε * E.η z) := fun z => by
    obtain ⟨-, -, -, -, hd0, hd1⟩ := stake_ranges E φ hE hφ j z
    exact (zeta_mem _ _ _ hd0 (hd1.trans (hE.d_mem j).2) (hE.f_mem j).1 (hE.f_mem j).2
      (mul_nonneg hφ.ε_nonneg (hE.η_mem z).1) (hφ.εη_le z)).1
  have hc : ∀ z : Bool, 0 ≤ (if z then 1 - φ.χ else (1 : ℝ)) := fun z => by
    cases z
    · simp
    · simp only [ite_true]; linarith [hφ.χ_mem.2]
  have hterm : ∀ z, 0 ≤ g.wt z o * (((N : ℝ) - B0) * (zeta (detectStake E φ j z) (E.f j) (φ.ε * E.η z) *
      ((r' - r) * E.μ * (if z then 1 - φ.χ else 1)))) / N := fun z =>
    div_nonneg (mul_nonneg (wt_nonneg g hg z o) (mul_nonneg hNB.le (mul_nonneg (hζ z)
      (mul_nonneg (mul_nonneg (sub_nonneg.2 hrr.le) hμ.le) (hc z))))) hN.le
  obtain ⟨z0, hw0, hζ0, hz0⟩ := hz
  have hc0 : 0 < (if z0 then 1 - φ.χ else (1 : ℝ)) := by
    rcases hz0 with rfl | hχ
    · simp
    · cases z0
      · simp
      · simp only [ite_true]; linarith
  have hpos0 : 0 < g.wt z0 o * (((N : ℝ) - B0) * (zeta (detectStake E φ j z0) (E.f j) (φ.ε * E.η z0) *
      ((r' - r) * E.μ * (if z0 then 1 - φ.χ else 1)))) / N :=
    div_pos (mul_pos hw0 (mul_pos hNB (mul_pos hζ0 (mul_pos (mul_pos (sub_pos.2 hrr) hμ) hc0)))) hN
  have hA : 0 < Aof g N B0 (law E (withRho φ r')) o (.staked j) - Aof g N B0 (law E (withRho φ r)) o (.staked j) := by
    rw [Aof_staked_diff]
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun z _ => hterm z) (Finset.mem_univ z0))
  nlinarith [mul_le_mul_of_nonneg_left hW hl]

/-- Without that proviso the rise need not be strict: with the canary always detected, the signal "not detected"
has chance 0 and the staked side is constant in ρ_c, under (P), (W), μ > 0 and B₀ < N. -/
theorem proposition52_rise_not_strict :
    ∃ (g : SigLaw) (N B0 : ℕ) (E : Env) (φ : Stake) (j : Assess) (o : Bool) (r r' : ℝ),
      g.Valid ∧ B0 < N ∧ E.Valid ∧ 0 < E.μ ∧ InDomain E φ ∧ 0 ≤ r ∧ r < r' ∧ r' ≤ 1 ∧
      ∀ l : ℝ, Aof g N B0 (law E (withRho φ r)) o (.staked j) - l * Wof g N B0 (law E (withRho φ r)) o (.staked j) =
        Aof g N B0 (law E (withRho φ r')) o (.staked j) - l * Wof g N B0 (law E (withRho φ r')) o (.staked j) := by
  refine ⟨⟨1 / 2, 1, 1⟩, 4, 1, ⟨1 / 10, 1 / 2, fun j => match j with | .none => 0 | .light => 1 / 2 | .strong => 1 / 2,
    fun j => match j with | .none => 0 | .light => 0 | .strong => 0, fun _ => 0, 1 / 2⟩,
    ⟨0, 1 / 2, 0, 0, 1, 0, 1⟩, .light, false, 0, 1, ?_, by norm_num, ?_, by norm_num, ?_, le_rfl, one_pos,
    le_rfl, fun l => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨by norm_num, by norm_num, by norm_num, rfl, rfl, fun j => ?_, fun j => ?_, fun z => ?_, ?_⟩ <;>
      (try cases j) <;> norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun z => ?_⟩ <;> norm_num
  · simp [Aof, Wof, SigLaw.wt]

/-- V_R does not fall as ρ_c rises within [0, 1]. -/
theorem VR_withRho_mono (g : SigLaw) (hg : g.Valid) (N B0 : ℕ) (hB : B0 ≤ N) (E : Env) (hE : E.Valid)
    (cost : Action → ℕ) (C : ℕ) (floor : ℝ) (φ : Stake) (hφ : InDomain E φ) (r r' : ℝ) (h0 : 0 ≤ r')
    (hrr : r' ≤ r) (h1 : r ≤ 1) :
    VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) (withRho φ r') ≤
      VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) (withRho φ r) := by
  have hw := law_withRho_worse hE hφ h0 hrr h1
  unfold VR
  apply optValue_mono _ _ _ _ floor none (fun π h => h)
  · intro s π _
    show ∑ o, Aof g N B0 (law E (withRho φ r')) o (π o) ≤ ∑ o, Aof g N B0 (law E (withRho φ r)) o (π o)
    exact Finset.sum_le_sum fun o _ => (Aof_Wof_mono g hg N B0 hB _ _ hw o (π o)).1
  · intro s π _
    exact le_rfl
  · intro s π t _
    show ∑ o, Wof g N B0 (law E (withRho φ r)) o (π o) ≤ ∑ o, Wof g N B0 (law E (withRho φ r')) o (π o)
    exact Finset.sum_le_sum fun o _ => (Aof_Wof_mono g hg N B0 hB _ _ hw o (π o)).2

/-- V_S does not depend on ρ_c. -/
theorem VS_withRho (g : SigLaw) (N B0 : ℕ) (E : Env) (cost : Action → ℕ) (C : ℕ) (floor : ℝ) (φ : Stake)
    (r : ℝ) :
    VS (pd1 cost) (eval1 g N B0) E C floor none (withRho φ r) = VS (pd1 cost) (eval1 g N B0) E C floor none φ := by
  have hJ : ∀ π, okS (pd1 cost) C π → ∑ o, Aof g N B0 (law E (withRho φ r)) o (π o) =
      ∑ o, Aof g N B0 (law E φ) o (π o) := fun π h => Finset.sum_congr rfl fun o _ =>
    ((proposition52_affine g N B0 E φ o r).2.2 (π o) ((okS_pd1_iff cost C π).1 h o).2).1
  have hW : ∀ π, okS (pd1 cost) C π → ∑ o, Wof g N B0 (law E (withRho φ r)) o (π o) =
      ∑ o, Wof g N B0 (law E φ) o (π o) := fun π h => Finset.sum_congr rfl fun o _ =>
    ((proposition52_affine g N B0 E φ o r).2.2 (π o) ((okS_pd1_iff cost C π).1 h o).2).2
  unfold VS
  apply le_antisymm
  · exact optValue_mono _ _ _ _ floor none (fun π h => h) (fun s π h => (hJ π h).le) (fun s π h => le_rfl)
      (fun s π t h => (hW π h).ge)
  · exact optValue_mono _ _ _ _ floor none (fun π h => h) (fun s π h => (hJ π h).ge) (fun s π h => le_rfl)
      (fun s π t h => (hW π h).le)

/-- **Proposition 52, the gain region in ρ_c is an interval from 0:** on the domain, a strict gain at ρ_c = r gives
one at every r' ∈ [0, r]. -/
theorem proposition52_gain_interval (g : SigLaw) (hg : g.Valid) (N B0 : ℕ) (hN : 0 < N) (hB : B0 ≤ N) (E : Env)
    (hE : E.Valid) (cost : Action → ℕ) (C : ℕ) (floor : ℝ) (φ : Stake) (hφ : InDomain E φ) (r r' : ℝ)
    (h0 : 0 ≤ r') (hrr : r' ≤ r) (h1 : r ≤ 1)
    (hgain : VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) (withRho φ r) <
      VS (pd1 cost) (eval1 g N B0) E C floor none (withRho φ r)) :
    VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) (withRho φ r') <
      VS (pd1 cost) (eval1 g N B0) E C floor none (withRho φ r') := by
  calc VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) (withRho φ r')
      ≤ VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) (withRho φ r) :=
        VR_withRho_mono g hg N B0 hB E hE cost C floor φ hφ r r' h0 hrr h1
    _ < VS (pd1 cost) (eval1 g N B0) E C floor none (withRho φ r) := hgain
    _ = VS (pd1 cost) (eval1 g N B0) E C floor none (withRho φ r') := by rw [VS_withRho, VS_withRho]

/-- The same for the pricing test at a fixed λ ≥ 0. -/
theorem proposition52_pricing_interval (g : SigLaw) (hg : g.Valid) (N B0 : ℕ) (hN : 0 < N) (hB : B0 ≤ N)
    (E : Env) (hE : E.Valid) (cost : Action → ℕ) (C : ℕ) (φ : Stake) (hφ : InDomain E φ) (r r' : ℝ)
    (h0 : 0 ≤ r') (hrr : r' ≤ r) (h1 : r ≤ 1) (l : ℝ) (hl : 0 ≤ l)
    (hneg : NegReducedCost cost C φ.cs (Aof g N B0 (law E (withRho φ r))) (Wof g N B0 (law E (withRho φ r))) l) :
    NegReducedCost cost C φ.cs (Aof g N B0 (law E (withRho φ r'))) (Wof g N B0 (law E (withRho φ r'))) l := by
  obtain ⟨o, a, haR, ha1, hlt⟩ := hneg
  refine ⟨o, a, haR, ha1, ?_⟩
  have hinf : (⨅ b : {b // affS cost C b}, (Aof g N B0 (law E (withRho φ r')) o b.1 -
      l * Wof g N B0 (law E (withRho φ r')) o b.1)) = ⨅ b : {b // affS cost C b},
      (Aof g N B0 (law E (withRho φ r)) o b.1 - l * Wof g N B0 (law E (withRho φ r)) o b.1) := by
    refine iInf_congr fun b => ?_
    obtain ⟨e1, e2⟩ := (proposition52_affine g N B0 E φ o r').2.2 b.1 b.2.2
    obtain ⟨e3, e4⟩ := (proposition52_affine g N B0 E φ o r).2.2 b.1 b.2.2
    rw [e1, e2, e3, e4]
  rw [hinf]
  have := proposition52_rises g hg N B0 hN hB E hE φ hφ r' r h0 hrr h1 l hl o a
  linarith

/-! ## The figures: H = 1, c_s = 2, C = 9 -/

/-- At C = 9 and c_s = 2 the stake can be bought with no assessment (D*, 4 + 2 units) or with the light one (L*,
7 + 2), not with the strong (S*, 9 + 2). -/
theorem affordable_staked_C9 (j : Assess) : affR unitCost 9 2 (.staked j) ↔ j ≠ .strong := by
  cases j <;> simp [affR, unitCost, nStakedA]

theorem affS9_cases (b : Action) (hb : affS unitCost 9 b) :
    b = .retain ∨ b = .fallback ∨ b = .develop .none ∨ b = .develop .light ∨ b = .develop .strong := by
  rcases b with _ | _ | j | j <;> (try cases j) <;> simp_all [affS, nStakedA]

theorem affR9_staked (a : Action) (haR : affR unitCost 9 2 a) (ha1 : nStakedA a = 1) :
    a = .staked .none ∨ a = .staked .light := by
  rcases a with _ | _ | j | j <;> (try cases j) <;> simp_all [affR, unitCost, nStakedA]

theorem affS9_ne : ∃ a, affS unitCost 9 a := ⟨.retain, by simp [affS, unitCost, nStakedA]⟩

theorem affS9_all (P : Action → Prop)
    (h : P .retain ∧ P .fallback ∧ P (.develop .none) ∧ P (.develop .light) ∧ P (.develop .strong)) :
    ∀ b, affS unitCost 9 b → P b := by
  intro b hb
  rcases affS9_cases b hb with rfl | rfl | rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- A lower bound on φ from lower bounds on the two minima. -/
theorem phi52_ge (aff : Action → Prop) (hne : ∃ a, aff a) (A W : Bool → Action → ℝ) (floor l c0 c1 : ℝ)
    (h0 : ∀ b, aff b → c0 ≤ A false b - l * W false b) (h1 : ∀ b, aff b → c1 ≤ A true b - l * W true b) :
    l * floor + c0 + c1 ≤ phi52 aff A W floor l := by
  obtain ⟨a0, ha0⟩ := hne
  have : Nonempty {a // aff a} := ⟨⟨a0, ha0⟩⟩
  unfold phi52
  rw [Fintype.sum_bool]
  have e0 := le_ciInf fun b : {a // aff a} => h0 b.1 b.2
  have e1 := le_ciInf fun b : {a // aff a} => h1 b.1 b.2
  linarith

/-- An upper bound on φ from one policy of the class. -/
theorem phi52_le (aff : Action → Prop) (A W : Bool → Action → ℝ) (floor l : ℝ) (π : Bool → Action)
    (hπ : ∀ o, aff (π o)) :
    phi52 aff A W floor l ≤ l * floor + (A false (π false) - l * W false (π false)) +
      (A true (π true) - l * W true (π true)) := by
  unfold phi52
  rw [Fintype.sum_bool]
  have e0 := ciInf_le (Set.finite_range fun b : {a // aff a} => A false b.1 - l * W false b.1).bddBelow
    (⟨π false, hπ false⟩ : {a // aff a})
  have e1 := ciInf_le (Set.finite_range fun b : {a // aff a} => A true b.1 - l * W true b.1).bddBelow
    (⟨π true, hπ true⟩ : {a // aff a})
  simp only at e0 e1
  linarith

/-- No negative reduced cost at C = 9, c_s = 2, from a dominating unstaked action for each affordable staked one. -/
theorem not_negRC9 (A W : Bool → Action → ℝ) (l : ℝ)
    (h : ∀ o, ∀ j, j ≠ .strong → ∃ b, affS unitCost 9 b ∧ A o b - l * W o b ≤ A o (.staked j) - l * W o (.staked j)) :
    ¬ NegReducedCost unitCost 9 2 A W l := by
  rintro ⟨o, a, haR, ha1, hlt⟩
  have hj : ∃ j, j ≠ .strong ∧ a = .staked j := by
    rcases affR9_staked a haR ha1 with rfl | rfl
    exacts [⟨.none, by simp, rfl⟩, ⟨.light, by simp, rfl⟩]
  obtain ⟨j, hj, rfl⟩ := hj
  obtain ⟨b, hb, hle⟩ := h o j hj
  have := ciInf_le (Set.finite_range fun b : {b // affS unitCost 9 b} => A o b.1 - l * W o b.1).bddBelow
    (⟨b, hb⟩ : {b // affS unitCost 9 b})
  simp only at this
  linarith

/-- A negative reduced cost at C = 9, c_s = 2, from a staked action below every unstaked one. -/
theorem negRC9_of (A W : Bool → Action → ℝ) (l : ℝ) (o : Bool) (j : Assess) (hj : j ≠ .strong)
    (h : ∀ b, affS unitCost 9 b → A o (.staked j) - l * W o (.staked j) < A o b - l * W o b) :
    NegReducedCost unitCost 9 2 A W l := by
  have : Nonempty {b // affS unitCost 9 b} := ⟨⟨.retain, by simp [affS, unitCost, nStakedA]⟩⟩
  refine ⟨o, .staked j, (affordable_staked_C9 j).2 hj, rfl, ?_⟩
  obtain ⟨b0, hb0⟩ := exists_eq_ciInf_of_finite (f := fun b : {b // affS unitCost 9 b} => A o b.1 - l * W o b.1)
  rw [← hb0]
  exact h b0.1 b0.2

/-- λ* maximizes φ_S if a feasible mixture of the simpler class has value at most φ_S(λ*). -/
theorem hmax_of_mix (g : SigLaw) (N B0 : ℕ) (E : Env) (cost : Action → ℕ) (C : ℕ) (floor : ℝ) (φ : Stake)
    (hne : ∃ a, affS cost C a) (lstar : ℝ) (x : Mix (Bool → Action))
    (hx : x.Feasible (okS (pd1 cost) C) (eval1 g N B0 (law E φ)) floor none)
    (hv : x.value (eval1 g N B0 (law E φ)) ≤
      phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar) :
    ∀ l, 0 ≤ l → phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l ≤
      phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar := by
  intro l hl
  obtain ⟨hVS, -⟩ := proposition52_value_S g N B0 E cost C floor φ hne
  have h1 : ((phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l : ℝ) : EReal) ≤
      VS (pd1 cost) (eval1 g N B0) E C floor none φ := by
    rw [hVS]; exact le_iSup₂_of_le l hl le_rfl
  have h2 : VS (pd1 cost) (eval1 g N B0) E C floor none φ ≤ ((x.value (eval1 g N B0 (law E φ)) : ℝ) : EReal) :=
    iInf₂_le x hx
  exact EReal.coe_le_coe_iff.1 ((h1.trans h2).trans (EReal.coe_le_coe_iff.2 hv))

/-- The two-policy mixture: feasibility in the simpler class. -/
theorem two_feasible (g : SigLaw) (N B0 : ℕ) (Λ : Action → Bool → ActRates) (cost : Action → ℕ) (C : ℕ)
    (floor : ℝ) (π1 π2 : Bool → Action) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (hπ1 : ∀ o, affS cost C (π1 o))
    (hπ2 : ∀ o, affS cost C (π2 o))
    (hw : floor ≤ t * (Wof g N B0 Λ false (π1 false) + Wof g N B0 Λ true (π1 true)) +
      (1 - t) * (Wof g N B0 Λ false (π2 false) + Wof g N B0 Λ true (π2 true))) :
    (Mix.two π1 π2 t h0 h1).Feasible (okS (pd1 cost) C) (eval1 g N B0 Λ) floor none := by
  rw [show eval1 g N B0 Λ = lpOut (fun π => ∑ o, Aof g N B0 Λ o (π o)) (fun π => ∑ o, Wof g N B0 Λ o (π o))
    from rfl, lp_feasible_iff]
  refine ⟨fun π h => ?_, ?_⟩
  · rcases Mix.two_supp π1 π2 t h0 h1 π h with rfl | rfl
    exacts [(okS_pd1_iff cost C _).2 hπ1, (okS_pd1_iff cost C _).2 hπ2]
  · rw [Mix.two_sum, Fintype.sum_bool, Fintype.sum_bool]
    linarith

/-- The two-policy mixture: its value. -/
theorem two_value (g : SigLaw) (N B0 : ℕ) (Λ : Action → Bool → ActRates) (π1 π2 : Bool → Action) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (Mix.two π1 π2 t h0 h1).value (eval1 g N B0 Λ) =
      t * (Aof g N B0 Λ false (π1 false) + Aof g N B0 Λ true (π1 true)) +
      (1 - t) * (Aof g N B0 Λ false (π2 false) + Aof g N B0 Λ true (π2 true)) := by
  rw [show eval1 g N B0 Λ = lpOut (fun π => ∑ o, Aof g N B0 Λ o (π o)) (fun π => ∑ o, Wof g N B0 Λ o (π o))
    from rfl, lp_value, Mix.two_sum, Fintype.sum_bool, Fintype.sum_bool]
  ring

/-- No gain from λ* and no negative reduced cost. -/
theorem no_gain_of (g : SigLaw) (N B0 : ℕ) (E : Env) (cost : Action → ℕ) (C : ℕ) (floor : ℝ) (φ : Stake)
    (hne : ∃ a, affS cost C a) (lstar : ℝ) (hl : 0 ≤ lstar)
    (hmax : ∀ l, 0 ≤ l → phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l ≤
      phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar)
    (hnot : ¬ NegReducedCost cost C φ.cs (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) lstar) :
    VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ = VS (pd1 cost) (eval1 g N B0) E C floor none φ :=
  le_antisymm (VR_le_VS g N B0 E cost C floor φ)
    (not_lt.1 fun h => hnot ((proposition52_pricing g N B0 E cost C floor φ hne lstar hl hmax).1 h))

/-- The stressed scenario: μ = 0.12, ν = 0.5, d = 0.55/0.8, f = 0.04/0.08, η = 0.025/0.04, w_f = 3/4. -/
def stressedE : Env :=
  ⟨0.12, 0.5, fun j => match j with | .none => 0 | .light => 0.55 | .strong => 0.8,
    fun j => match j with | .none => 0 | .light => 0.04 | .strong => 0.08, fun z => if z then 0.04 else 0.025, 3 / 4⟩

/-- The central scenario: μ = 0.08, ν = 0.65, d = 0.7/0.9, f = 0.02/0.04, η = 0.01/0.02, w_f = 3/4. -/
def centralE : Env :=
  ⟨0.08, 0.65, fun j => match j with | .none => 0 | .light => 0.7 | .strong => 0.9,
    fun j => match j with | .none => 0 | .light => 0.02 | .strong => 0.04, fun z => if z then 0.02 else 0.01, 3 / 4⟩

/-- The favorable scenario: μ = 0.04, ν = 0.75, d = 0.8/0.95, f = 0.01/0.02, η = 0.005/0.01, w_f = 3/4. -/
def favorableE : Env :=
  ⟨0.04, 0.75, fun j => match j with | .none => 0 | .light => 0.8 | .strong => 0.95,
    fun j => match j with | .none => 0 | .light => 0.01 | .strong => 0.02, fun z => if z then 0.01 else 0.005, 3 / 4⟩

/-- The rates of §5 with a light assessor: μ = 0.02, ν = 0.2, d = 0.6/0.9, f = 0.01/0.02, η = 0.01/0.01. -/
def paper2E : Env :=
  ⟨0.02, 0.2, fun j => match j with | .none => 0 | .light => 0.6 | .strong => 0.9,
    fun j => match j with | .none => 0 | .light => 0.01 | .strong => 0.02, fun _ => 0.01, 3 / 4⟩

/-- s and the canary's detection rates c_n/c_b of each scenario. -/
def stressedSig : SigLaw := ⟨0.15, 0.85, 0.15⟩
def centralSig : SigLaw := ⟨0.08, 0.9, 0.1⟩
def favorableSig : SigLaw := ⟨0.03, 0.95, 0.05⟩
def paper2Sig : SigLaw := ⟨0.05, 0.9, 0.1⟩

/-- The stake of the figures: care r, ν_s = ν, θ_c = 0, c_s = 2, ω_s = 1, χ_c = 0, ε_η = 1. -/
def stake52 (E : Env) (r : ℝ) : Stake := ⟨r, E.ν, 0, 2, 1, 0, 1⟩

/-- V_R and V_S of the figures: N = 4, B₀ = 1, H = 1, w̲ = 0.85, C = 9, the units of §10. -/
def VR52 (E : Env) (g : SigLaw) (r : ℝ) : EReal :=
  VR (pd1 unitCost) (eval1 g 4 1) E 9 0.85 none (fun _ => True) (stake52 E r)

def VS52 (E : Env) (g : SigLaw) (r : ℝ) : EReal :=
  VS (pd1 unitCost) (eval1 g 4 1) E 9 0.85 none (stake52 E r)

theorem tA_st_f_R (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.retain) = (51 / 800 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_f_R (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.retain) = (153 / 800 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_f_F (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.fallback) = (663 / 80000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_f_F (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.fallback) = (59211 / 320000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_f_D (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.develop .none) = (2193 / 40000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_f_D (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.develop .none) = (8007 / 40000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_f_L (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.develop .light) = (64616439 / 1600000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_f_L (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.develop .light) = (1337619483 / 6400000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_f_S (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.develop .strong) = (6792741 / 200000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_f_S (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.develop .strong) = (169453977 / 800000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_f_Ds (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.staked .none) = (51 / 1600 : ℝ) + (459 / 20000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_f_Ds (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.staked .none) = (357 / 1600 : ℝ) + (-459 / 20000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_f_Ls (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.staked .light) = (1511589 / 64000000 : ℝ) + (13413357 / 800000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_f_Ls (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) false (.staked .light) = (58134033 / 256000000 : ℝ) + (-57865671 / 3200000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_t_R (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.retain) = (149 / 800 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_t_R (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.retain) = (447 / 800 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_t_F (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.fallback) = (1517 / 80000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_t_F (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.fallback) = (174249 / 320000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_t_D (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.develop .none) = (6407 / 40000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_t_D (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.develop .none) = (23393 / 40000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_t_L (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.develop .light) = (123953101 / 1600000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_t_L (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.develop .light) = (4102431897 / 6400000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_t_S (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.develop .strong) = (8040519 / 200000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_t_S (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.develop .strong) = (530486243 / 800000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_t_Ds (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.staked .none) = (149 / 1600 : ℝ) + (1341 / 20000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_t_Ds (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.staked .none) = (1043 / 1600 : ℝ) + (-1341 / 20000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tA_st_t_Ls (r : ℝ) : Aof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.staked .light) = (2902951 / 64000000 : ℝ) + (25689663 / 800000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem tW_st_t_Ls (r : ℝ) : Wof stressedSig 4 1 (law stressedE (stake52 stressedE r)) true (.staked .light) = (174382347 / 256000000 : ℝ) + (-128563389 / 3200000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, stressedE, stressedSig] <;> ring

theorem st_hmax (r : ℝ) : ∀ l, 0 ≤ l → phi52 (affS unitCost 9) (Aof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (Wof stressedSig 4 1 (law stressedE (stake52 stressedE r))) 0.85 l ≤ phi52 (affS unitCost 9) (Aof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (Wof stressedSig 4 1 (law stressedE (stake52 stressedE r))) 0.85 (402764 / 420127 : ℝ) := by
  refine hmax_of_mix stressedSig 4 1 stressedE unitCost 9 0.85 (stake52 stressedE r) affS9_ne (402764 / 420127 : ℝ)
    (Mix.two (fun o : Bool => if o then (.develop .strong) else (.develop .strong)) (fun o : Bool => if o then (.develop .strong) else (.fallback)) (495419 / 7142159 : ℝ) (by norm_num) (by norm_num)) ?_ ?_
  · refine two_feasible _ _ _ _ _ _ _ _ _ _ _ _ (fun o => by cases o <;> simp [affS, unitCost, nStakedA]) (fun o => by cases o <;> simp [affS, unitCost, nStakedA]) ?_
    simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · rw [two_value]
    refine le_trans ?_ (phi52_ge _ affS9_ne _ _ _ _ (-28417353 / 168050800 : ℝ) (-781830487 / 1312896875 : ℝ) ?_ ?_)
    · simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]
      norm_num
    · refine affS9_all _ ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true] <;> norm_num
    · refine affS9_all _ ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true] <;> norm_num

theorem st_not_neg (r : ℝ) (h0 : (21952225 / 29965662 : ℝ) ≤ r) :
    ¬ NegReducedCost unitCost 9 (stake52 stressedE r).cs (Aof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (Wof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (402764 / 420127 : ℝ) := by
  apply not_negRC9
  intro o j hj
  cases o <;> cases j
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact absurd rfl hj
  · exact ⟨.develop .strong, by simp [affS, unitCost, nStakedA], by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact ⟨.develop .strong, by simp [affS, unitCost, nStakedA], by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact absurd rfl hj

theorem st_unique (r : ℝ) : ∀ l, 0 ≤ l → l ≠ (402764 / 420127 : ℝ) → phi52 (affS unitCost 9) (Aof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (Wof stressedSig 4 1 (law stressedE (stake52 stressedE r))) 0.85 l < phi52 (affS unitCost 9) (Aof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (Wof stressedSig 4 1 (law stressedE (stake52 stressedE r))) 0.85 (402764 / 420127 : ℝ) := by
  intro l hl hne
  have hlo := phi52_ge (affS unitCost 9) affS9_ne (Aof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (Wof stressedSig 4 1 (law stressedE (stake52 stressedE r))) 0.85 (402764 / 420127 : ℝ) (-28417353 / 168050800 : ℝ) (-781830487 / 1312896875 : ℝ)
    (affS9_all _ ⟨by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num, by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num, by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num, by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num, by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num⟩)
    (affS9_all _ ⟨by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num, by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num, by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num, by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num, by simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num⟩)
  have h1 := phi52_le (affS unitCost 9) (Aof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (Wof stressedSig 4 1 (law stressedE (stake52 stressedE r))) 0.85 l (fun o : Bool => if o then (.develop .strong) else (.develop .strong)) (fun o => by cases o <;> simp [affS, unitCost, nStakedA])
  have h2 := phi52_le (affS unitCost 9) (Aof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (Wof stressedSig 4 1 (law stressedE (stake52 stressedE r))) 0.85 l (fun o : Bool => if o then (.develop .strong) else (.fallback)) (fun o => by cases o <;> simp [affS, unitCost, nStakedA])
  simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true] at h1 h2
  norm_num at hlo h1 h2
  rcases lt_or_gt_of_ne hne with h | h <;> linarith

theorem st_neg (r : ℝ) (h1 : r < (21952225 / 29965662 : ℝ)) :
    NegReducedCost unitCost 9 (stake52 stressedE r).cs (Aof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (Wof stressedSig 4 1 (law stressedE (stake52 stressedE r))) (402764 / 420127 : ℝ) := by
  refine negRC9_of _ _ _ false .light (by simp) (affS9_all _ ⟨?_, ?_, ?_, ?_, ?_⟩) <;> simp only [tA_st_f_R, tW_st_f_R, tA_st_f_F, tW_st_f_F, tA_st_f_D, tW_st_f_D, tA_st_f_L, tW_st_f_L, tA_st_f_S, tW_st_f_S, tA_st_f_Ds, tW_st_f_Ds, tA_st_f_Ls, tW_st_f_Ls, tA_st_t_R, tW_st_t_R, tA_st_t_F, tW_st_t_F, tA_st_t_D, tW_st_t_D, tA_st_t_L, tW_st_t_L, tA_st_t_S, tW_st_t_S, tA_st_t_Ds, tW_st_t_Ds, tA_st_t_Ls, tW_st_t_Ls, ↓reduceIte, Bool.false_eq_true] <;> norm_num <;> linarith

theorem tA_ce_f_R (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) false (.retain) = (41 / 1000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_f_R (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) false (.retain) = (123 / 1000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_f_F (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) false (.fallback) = (59 / 25000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_f_F (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) false (.fallback) = (12123 / 100000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_f_D (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) false (.develop .none) = (2419 / 100000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_f_D (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) false (.develop .none) = (13981 / 100000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_f_L (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) false (.develop .light) = (3706557 / 250000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_f_L (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) false (.develop .light) = (146133779 / 1000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_f_S (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) false (.develop .strong) = (6089803 / 500000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_f_S (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) false (.develop .strong) = (294839391 / 2000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_f_Ds (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) false (.staked .none) = (287 / 20000 : ℝ) + (123 / 12500 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_f_Ds (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) false (.staked .none) = (2993 / 20000 : ℝ) + (-123 / 12500 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_f_Ls (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) false (.staked .light) = (440721 / 50000000 : ℝ) + (187869 / 31250000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_f_Ls (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) false (.staked .light) = (30610687 / 200000000 : ℝ) + (-864957 / 125000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_t_R (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) true (.retain) = (209 / 1000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_t_R (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) true (.retain) = (627 / 1000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_t_F (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) true (.fallback) = (211 / 25000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_t_F (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) true (.fallback) = (62067 / 100000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_t_D (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) true (.develop .none) = (12331 / 100000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_t_D (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) true (.develop .none) = (71269 / 100000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_t_L (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) true (.develop .light) = (9704453 / 250000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_t_L (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) true (.develop .light) = (772495691 / 1000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_t_S (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) true (.develop .strong) = (7389987 / 500000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_t_S (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) true (.develop .strong) = (1573921239 / 2000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_t_Ds (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) true (.staked .none) = (1463 / 20000 : ℝ) + (627 / 12500 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_t_Ds (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) true (.staked .none) = (15257 / 20000 : ℝ) + (-627 / 12500 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tA_ce_t_Ls (r : ℝ) : Aof centralSig 4 1 (law centralE (stake52 centralE r)) true (.staked .light) = (1154809 / 50000000 : ℝ) + (491301 / 31250000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem tW_ce_t_Ls (r : ℝ) : Wof centralSig 4 1 (law centralE (stake52 centralE r)) true (.staked .light) = (159315223 / 200000000 : ℝ) + (-3010053 / 125000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, centralE, centralSig] <;> ring

theorem ce_hmax (r : ℝ) : ∀ l, 0 ≤ l → phi52 (affS unitCost 9) (Aof centralSig 4 1 (law centralE (stake52 centralE r))) (Wof centralSig 4 1 (law centralE (stake52 centralE r))) 0.85 l ≤ phi52 (affS unitCost 9) (Aof centralSig 4 1 (law centralE (stake52 centralE r))) (Wof centralSig 4 1 (law centralE (stake52 centralE r))) 0.85 (12679948 / 332581239 : ℝ) := by
  refine hmax_of_mix centralSig 4 1 centralE unitCost 9 0.85 (stake52 centralE r) affS9_ne (12679948 / 332581239 : ℝ)
    (Mix.two (fun o : Bool => if o then (.develop .strong) else (.fallback)) (fun o : Bool => if o then (.fallback) else (.fallback)) (216200000 / 332581239 : ℝ) (by norm_num) (by norm_num)) ?_ ?_
  · refine two_feasible _ _ _ _ _ _ _ _ _ _ _ _ (fun o => by cases o <;> simp [affS, unitCost, nStakedA]) (fun o => by cases o <;> simp [affS, unitCost, nStakedA]) ?_
    simp only [tA_ce_f_R, tW_ce_f_R, tA_ce_f_F, tW_ce_f_F, tA_ce_f_D, tW_ce_f_D, tA_ce_f_L, tW_ce_f_L, tA_ce_f_S, tW_ce_f_S, tA_ce_f_Ds, tW_ce_f_Ds, tA_ce_f_Ls, tW_ce_f_Ls, tA_ce_t_R, tW_ce_t_R, tA_ce_t_F, tW_ce_t_F, tA_ce_t_D, tW_ce_t_D, tA_ce_t_L, tW_ce_t_L, tA_ce_t_S, tW_ce_t_S, tA_ce_t_Ds, tW_ce_t_Ds, tA_ce_t_Ls, tW_ce_t_Ls, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · rw [two_value]
    refine le_trans ?_ (phi52_ge _ affS9_ne _ _ _ _ (-20897177 / 9238367750 : ℝ) (-421923139 / 27715103250 : ℝ) ?_ ?_)
    · simp only [tA_ce_f_R, tW_ce_f_R, tA_ce_f_F, tW_ce_f_F, tA_ce_f_D, tW_ce_f_D, tA_ce_f_L, tW_ce_f_L, tA_ce_f_S, tW_ce_f_S, tA_ce_f_Ds, tW_ce_f_Ds, tA_ce_f_Ls, tW_ce_f_Ls, tA_ce_t_R, tW_ce_t_R, tA_ce_t_F, tW_ce_t_F, tA_ce_t_D, tW_ce_t_D, tA_ce_t_L, tW_ce_t_L, tA_ce_t_S, tW_ce_t_S, tA_ce_t_Ds, tW_ce_t_Ds, tA_ce_t_Ls, tW_ce_t_Ls, ↓reduceIte, Bool.false_eq_true]
      norm_num
    · refine affS9_all _ ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tA_ce_f_R, tW_ce_f_R, tA_ce_f_F, tW_ce_f_F, tA_ce_f_D, tW_ce_f_D, tA_ce_f_L, tW_ce_f_L, tA_ce_f_S, tW_ce_f_S, tA_ce_f_Ds, tW_ce_f_Ds, tA_ce_f_Ls, tW_ce_f_Ls, tA_ce_t_R, tW_ce_t_R, tA_ce_t_F, tW_ce_t_F, tA_ce_t_D, tW_ce_t_D, tA_ce_t_L, tW_ce_t_L, tA_ce_t_S, tW_ce_t_S, tA_ce_t_Ds, tW_ce_t_Ds, tA_ce_t_Ls, tW_ce_t_Ls, ↓reduceIte, Bool.false_eq_true] <;> norm_num
    · refine affS9_all _ ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tA_ce_f_R, tW_ce_f_R, tA_ce_f_F, tW_ce_f_F, tA_ce_f_D, tW_ce_f_D, tA_ce_f_L, tW_ce_f_L, tA_ce_f_S, tW_ce_f_S, tA_ce_f_Ds, tW_ce_f_Ds, tA_ce_f_Ls, tW_ce_f_Ls, tA_ce_t_R, tW_ce_t_R, tA_ce_t_F, tW_ce_t_F, tA_ce_t_D, tW_ce_t_D, tA_ce_t_L, tW_ce_t_L, tA_ce_t_S, tW_ce_t_S, tA_ce_t_Ds, tW_ce_t_Ds, tA_ce_t_Ls, tW_ce_t_Ls, ↓reduceIte, Bool.false_eq_true] <;> norm_num

theorem ce_not_neg (r : ℝ) (h0 : 0 ≤ r) :
    ¬ NegReducedCost unitCost 9 (stake52 centralE r).cs (Aof centralSig 4 1 (law centralE (stake52 centralE r))) (Wof centralSig 4 1 (law centralE (stake52 centralE r))) (12679948 / 332581239 : ℝ) := by
  apply not_negRC9
  intro o j hj
  cases o <;> cases j
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_ce_f_R, tW_ce_f_R, tA_ce_f_F, tW_ce_f_F, tA_ce_f_D, tW_ce_f_D, tA_ce_f_L, tW_ce_f_L, tA_ce_f_S, tW_ce_f_S, tA_ce_f_Ds, tW_ce_f_Ds, tA_ce_f_Ls, tW_ce_f_Ls, tA_ce_t_R, tW_ce_t_R, tA_ce_t_F, tW_ce_t_F, tA_ce_t_D, tW_ce_t_D, tA_ce_t_L, tW_ce_t_L, tA_ce_t_S, tW_ce_t_S, tA_ce_t_Ds, tW_ce_t_Ds, tA_ce_t_Ls, tW_ce_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_ce_f_R, tW_ce_f_R, tA_ce_f_F, tW_ce_f_F, tA_ce_f_D, tW_ce_f_D, tA_ce_f_L, tW_ce_f_L, tA_ce_f_S, tW_ce_f_S, tA_ce_f_Ds, tW_ce_f_Ds, tA_ce_f_Ls, tW_ce_f_Ls, tA_ce_t_R, tW_ce_t_R, tA_ce_t_F, tW_ce_t_F, tA_ce_t_D, tW_ce_t_D, tA_ce_t_L, tW_ce_t_L, tA_ce_t_S, tW_ce_t_S, tA_ce_t_Ds, tW_ce_t_Ds, tA_ce_t_Ls, tW_ce_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact absurd rfl hj
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_ce_f_R, tW_ce_f_R, tA_ce_f_F, tW_ce_f_F, tA_ce_f_D, tW_ce_f_D, tA_ce_f_L, tW_ce_f_L, tA_ce_f_S, tW_ce_f_S, tA_ce_f_Ds, tW_ce_f_Ds, tA_ce_f_Ls, tW_ce_f_Ls, tA_ce_t_R, tW_ce_t_R, tA_ce_t_F, tW_ce_t_F, tA_ce_t_D, tW_ce_t_D, tA_ce_t_L, tW_ce_t_L, tA_ce_t_S, tW_ce_t_S, tA_ce_t_Ds, tW_ce_t_Ds, tA_ce_t_Ls, tW_ce_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_ce_f_R, tW_ce_f_R, tA_ce_f_F, tW_ce_f_F, tA_ce_f_D, tW_ce_f_D, tA_ce_f_L, tW_ce_f_L, tA_ce_f_S, tW_ce_f_S, tA_ce_f_Ds, tW_ce_f_Ds, tA_ce_f_Ls, tW_ce_f_Ls, tA_ce_t_R, tW_ce_t_R, tA_ce_t_F, tW_ce_t_F, tA_ce_t_D, tW_ce_t_D, tA_ce_t_L, tW_ce_t_L, tA_ce_t_S, tW_ce_t_S, tA_ce_t_Ds, tW_ce_t_Ds, tA_ce_t_Ls, tW_ce_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact absurd rfl hj

theorem tA_fa_f_R (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.retain) = (77 / 4000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_f_R (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.retain) = (231 / 4000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_f_F (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.fallback) = (211 / 400000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_f_F (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.fallback) = (91767 / 1600000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_f_D (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.develop .none) = (2849 / 400000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_f_D (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.develop .none) = (27951 / 400000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_f_L (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.develop .light) = (56899713 / 16000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_f_L (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.develop .light) = (4632160461 / 64000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_f_S (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.develop .strong) = (46263141 / 16000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_f_S (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.develop .strong) = (4652889777 / 64000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_f_Ds (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.staked .none) = (77 / 16000 : ℝ) + (231 / 100000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_f_Ds (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.staked .none) = (231 / 3200 : ℝ) + (-231 / 100000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_f_Ls (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.staked .light) = (61557 / 25600000 : ℝ) + (4606647 / 4000000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_f_Ls (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) false (.staked .light) = (7558449 / 102400000 : ℝ) + (-22967541 / 16000000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_t_R (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.retain) = (923 / 4000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_t_R (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.retain) = (2769 / 4000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_t_F (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.fallback) = (1849 / 400000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_t_F (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.fallback) = (1102053 / 1600000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_t_D (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.develop .none) = (34151 / 400000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_t_D (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.develop .none) = (335049 / 400000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_t_L (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.develop .light) = (281110467 / 16000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_t_L (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.develop .light) = (56728608999 / 64000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_t_S (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.develop .strong) = (78231519 / 16000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_t_S (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.develop .strong) = (57203226243 / 64000000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_t_Ds (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.staked .none) = (923 / 16000 : ℝ) + (2769 / 100000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_t_Ds (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.staked .none) = (2769 / 3200 : ℝ) + (-2769 / 100000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tA_fa_t_Ls (r : ℝ) : Aof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.staked .light) = (304287 / 25600000 : ℝ) + (22732773 / 4000000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem tW_fa_t_Ls (r : ℝ) : Wof favorableSig 4 1 (law favorableE (stake52 favorableE r)) true (.staked .light) = (91904019 / 102400000 : ℝ) + (-177850719 / 16000000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, favorableE, favorableSig] <;> ring

theorem fa_hmax (r : ℝ) : ∀ l, 0 ≤ l → phi52 (affS unitCost 9) (Aof favorableSig 4 1 (law favorableE (stake52 favorableE r))) (Wof favorableSig 4 1 (law favorableE (stake52 favorableE r))) 0.85 l ≤ phi52 (affS unitCost 9) (Aof favorableSig 4 1 (law favorableE (stake52 favorableE r))) (Wof favorableSig 4 1 (law favorableE (stake52 favorableE r))) 0.85 (2440868 / 1874443749 : ℝ) := by
  refine hmax_of_mix favorableSig 4 1 favorableE unitCost 9 0.85 (stake52 favorableE r) affS9_ne (2440868 / 1874443749 : ℝ)
    (Mix.two (fun o : Bool => if o then (.develop .strong) else (.fallback)) (fun o : Bool => if o then (.fallback) else (.fallback)) (949600000 / 1874443749 : ℝ) (by norm_num) (by norm_num)) ?_ ?_
  · refine two_feasible _ _ _ _ _ _ _ _ _ _ _ _ (fun o => by cases o <;> simp [affS, unitCost, nStakedA]) (fun o => by cases o <;> simp [affS, unitCost, nStakedA]) ?_
    simp only [tA_fa_f_R, tW_fa_f_R, tA_fa_f_F, tW_fa_f_F, tA_fa_f_D, tW_fa_f_D, tA_fa_f_L, tW_fa_f_L, tA_fa_f_S, tW_fa_f_S, tA_fa_f_Ds, tW_fa_f_Ds, tA_fa_f_Ls, tW_fa_f_Ls, tA_fa_t_R, tW_fa_t_R, tA_fa_t_F, tW_fa_t_F, tA_fa_t_D, tW_fa_t_D, tA_fa_t_L, tW_fa_t_L, tA_fa_t_S, tW_fa_t_S, tA_fa_t_Ds, tW_fa_t_Ds, tA_fa_t_Ls, tW_fa_t_Ls, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · rw [two_value]
    refine le_trans ?_ (phi52_ge _ affS9_ne _ _ _ _ (282924873 / 624814583000 : ℝ) (2327795847 / 624814583000 : ℝ) ?_ ?_)
    · simp only [tA_fa_f_R, tW_fa_f_R, tA_fa_f_F, tW_fa_f_F, tA_fa_f_D, tW_fa_f_D, tA_fa_f_L, tW_fa_f_L, tA_fa_f_S, tW_fa_f_S, tA_fa_f_Ds, tW_fa_f_Ds, tA_fa_f_Ls, tW_fa_f_Ls, tA_fa_t_R, tW_fa_t_R, tA_fa_t_F, tW_fa_t_F, tA_fa_t_D, tW_fa_t_D, tA_fa_t_L, tW_fa_t_L, tA_fa_t_S, tW_fa_t_S, tA_fa_t_Ds, tW_fa_t_Ds, tA_fa_t_Ls, tW_fa_t_Ls, ↓reduceIte, Bool.false_eq_true]
      norm_num
    · refine affS9_all _ ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tA_fa_f_R, tW_fa_f_R, tA_fa_f_F, tW_fa_f_F, tA_fa_f_D, tW_fa_f_D, tA_fa_f_L, tW_fa_f_L, tA_fa_f_S, tW_fa_f_S, tA_fa_f_Ds, tW_fa_f_Ds, tA_fa_f_Ls, tW_fa_f_Ls, tA_fa_t_R, tW_fa_t_R, tA_fa_t_F, tW_fa_t_F, tA_fa_t_D, tW_fa_t_D, tA_fa_t_L, tW_fa_t_L, tA_fa_t_S, tW_fa_t_S, tA_fa_t_Ds, tW_fa_t_Ds, tA_fa_t_Ls, tW_fa_t_Ls, ↓reduceIte, Bool.false_eq_true] <;> norm_num
    · refine affS9_all _ ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tA_fa_f_R, tW_fa_f_R, tA_fa_f_F, tW_fa_f_F, tA_fa_f_D, tW_fa_f_D, tA_fa_f_L, tW_fa_f_L, tA_fa_f_S, tW_fa_f_S, tA_fa_f_Ds, tW_fa_f_Ds, tA_fa_f_Ls, tW_fa_f_Ls, tA_fa_t_R, tW_fa_t_R, tA_fa_t_F, tW_fa_t_F, tA_fa_t_D, tW_fa_t_D, tA_fa_t_L, tW_fa_t_L, tA_fa_t_S, tW_fa_t_S, tA_fa_t_Ds, tW_fa_t_Ds, tA_fa_t_Ls, tW_fa_t_Ls, ↓reduceIte, Bool.false_eq_true] <;> norm_num

theorem fa_not_neg (r : ℝ) (h0 : 0 ≤ r) :
    ¬ NegReducedCost unitCost 9 (stake52 favorableE r).cs (Aof favorableSig 4 1 (law favorableE (stake52 favorableE r))) (Wof favorableSig 4 1 (law favorableE (stake52 favorableE r))) (2440868 / 1874443749 : ℝ) := by
  apply not_negRC9
  intro o j hj
  cases o <;> cases j
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_fa_f_R, tW_fa_f_R, tA_fa_f_F, tW_fa_f_F, tA_fa_f_D, tW_fa_f_D, tA_fa_f_L, tW_fa_f_L, tA_fa_f_S, tW_fa_f_S, tA_fa_f_Ds, tW_fa_f_Ds, tA_fa_f_Ls, tW_fa_f_Ls, tA_fa_t_R, tW_fa_t_R, tA_fa_t_F, tW_fa_t_F, tA_fa_t_D, tW_fa_t_D, tA_fa_t_L, tW_fa_t_L, tA_fa_t_S, tW_fa_t_S, tA_fa_t_Ds, tW_fa_t_Ds, tA_fa_t_Ls, tW_fa_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_fa_f_R, tW_fa_f_R, tA_fa_f_F, tW_fa_f_F, tA_fa_f_D, tW_fa_f_D, tA_fa_f_L, tW_fa_f_L, tA_fa_f_S, tW_fa_f_S, tA_fa_f_Ds, tW_fa_f_Ds, tA_fa_f_Ls, tW_fa_f_Ls, tA_fa_t_R, tW_fa_t_R, tA_fa_t_F, tW_fa_t_F, tA_fa_t_D, tW_fa_t_D, tA_fa_t_L, tW_fa_t_L, tA_fa_t_S, tW_fa_t_S, tA_fa_t_Ds, tW_fa_t_Ds, tA_fa_t_Ls, tW_fa_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact absurd rfl hj
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_fa_f_R, tW_fa_f_R, tA_fa_f_F, tW_fa_f_F, tA_fa_f_D, tW_fa_f_D, tA_fa_f_L, tW_fa_f_L, tA_fa_f_S, tW_fa_f_S, tA_fa_f_Ds, tW_fa_f_Ds, tA_fa_f_Ls, tW_fa_f_Ls, tA_fa_t_R, tW_fa_t_R, tA_fa_t_F, tW_fa_t_F, tA_fa_t_D, tW_fa_t_D, tA_fa_t_L, tW_fa_t_L, tA_fa_t_S, tW_fa_t_S, tA_fa_t_Ds, tW_fa_t_Ds, tA_fa_t_Ls, tW_fa_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_fa_f_R, tW_fa_f_R, tA_fa_f_F, tW_fa_f_F, tA_fa_f_D, tW_fa_f_D, tA_fa_f_L, tW_fa_f_L, tA_fa_f_S, tW_fa_f_S, tA_fa_f_Ds, tW_fa_f_Ds, tA_fa_f_Ls, tW_fa_f_Ls, tA_fa_t_R, tW_fa_t_R, tA_fa_t_F, tW_fa_t_F, tA_fa_t_D, tW_fa_t_D, tA_fa_t_L, tW_fa_t_L, tA_fa_t_S, tW_fa_t_S, tA_fa_t_Ds, tW_fa_t_Ds, tA_fa_t_Ls, tW_fa_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact absurd rfl hj

theorem tA_p2_f_R (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.retain) = (7 / 200 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_f_R (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.retain) = (21 / 200 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_f_F (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.fallback) = (7 / 5000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_f_F (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.fallback) = (2079 / 20000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_f_D (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.develop .none) = (301 / 10000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_f_D (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.develop .none) = (1099 / 10000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_f_L (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.develop .light) = (898927 / 50000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_f_L (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.develop .light) = (23743269 / 200000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_f_S (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.develop .strong) = (2384661 / 200000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_f_S (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.develop .strong) = (98386417 / 800000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_f_Ds (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.staked .none) = (7 / 250 : ℝ) + (21 / 10000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_f_Ds (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.staked .none) = (14 / 125 : ℝ) + (-21 / 10000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_f_Ls (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.staked .light) = (41813 / 2500000 : ℝ) + (62667 / 50000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_f_Ls (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) false (.staked .light) = (1201761 / 10000000 : ℝ) + (-291951 / 200000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_t_R (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.retain) = (43 / 200 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_t_R (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.retain) = (129 / 200 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_t_F (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.fallback) = (43 / 5000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_t_F (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.fallback) = (12771 / 20000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_t_D (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.develop .none) = (1849 / 10000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_t_D (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.develop .none) = (6751 / 10000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_t_L (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.develop .light) = (3788773 / 50000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_t_L (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.develop .light) = (151051131 / 200000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_t_S (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.develop .strong) = (4249389 / 200000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_t_S (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.develop .strong) = (635571433 / 800000000 : ℝ) := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_t_Ds (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.staked .none) = (43 / 250 : ℝ) + (129 / 10000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_t_Ds (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.staked .none) = (86 / 125 : ℝ) + (-129 / 10000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tA_p2_t_Ls (r : ℝ) : Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.staked .light) = (176237 / 2500000 : ℝ) + (264033 / 50000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem tW_p2_t_Ls (r : ℝ) : Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r)) true (.staked .light) = (7624089 / 10000000 : ℝ) + (-1430649 / 200000000 : ℝ) * r := by
  norm_num [Aof, Wof, Fintype.sum_bool, SigLaw.wt, law, devRates, pRate, wRate, detect, mStake0, νStake, detectStake, stake52, paper2E, paper2Sig] <;> ring

theorem p2_hmax (r : ℝ) : ∀ l, 0 ≤ l → phi52 (affS unitCost 9) (Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r))) (Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r))) 0.85 l ≤ phi52 (affS unitCost 9) (Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r))) (Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r))) 0.85 (235292 / 2900731 : ℝ) := by
  refine hmax_of_mix paper2Sig 4 1 paper2E unitCost 9 0.85 (stake52 paper2E r) affS9_ne (235292 / 2900731 : ℝ)
    (Mix.two (fun o : Bool => if o then (.develop .strong) else (.fallback)) (fun o : Bool => if o then (.fallback) else (.fallback)) (2000000 / 2900731 : ℝ) (by norm_num) (by norm_num)) ?_ ?_
  · refine two_feasible _ _ _ _ _ _ _ _ _ _ _ _ (fun o => by cases o <;> simp [affS, unitCost, nStakedA]) (fun o => by cases o <;> simp [affS, unitCost, nStakedA]) ?_
    simp only [tA_p2_f_R, tW_p2_f_R, tA_p2_f_F, tW_p2_f_F, tA_p2_f_D, tW_p2_f_D, tA_p2_f_L, tW_p2_f_L, tA_p2_f_S, tW_p2_f_S, tA_p2_f_Ds, tW_p2_f_Ds, tA_p2_f_Ls, tW_p2_f_Ls, tA_p2_t_R, tW_p2_t_R, tA_p2_t_F, tW_p2_t_F, tA_p2_t_D, tW_p2_t_D, tA_p2_t_L, tW_p2_t_L, tA_p2_t_S, tW_p2_t_S, tA_p2_t_Ds, tW_p2_t_Ds, tA_p2_t_Ls, tW_p2_t_Ls, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · rw [two_value]
    refine le_trans ?_ (phi52_ge _ affS9_ne _ _ _ _ (-1019879 / 145036550 : ℝ) (-6264971 / 145036550 : ℝ) ?_ ?_)
    · simp only [tA_p2_f_R, tW_p2_f_R, tA_p2_f_F, tW_p2_f_F, tA_p2_f_D, tW_p2_f_D, tA_p2_f_L, tW_p2_f_L, tA_p2_f_S, tW_p2_f_S, tA_p2_f_Ds, tW_p2_f_Ds, tA_p2_f_Ls, tW_p2_f_Ls, tA_p2_t_R, tW_p2_t_R, tA_p2_t_F, tW_p2_t_F, tA_p2_t_D, tW_p2_t_D, tA_p2_t_L, tW_p2_t_L, tA_p2_t_S, tW_p2_t_S, tA_p2_t_Ds, tW_p2_t_Ds, tA_p2_t_Ls, tW_p2_t_Ls, ↓reduceIte, Bool.false_eq_true]
      norm_num
    · refine affS9_all _ ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tA_p2_f_R, tW_p2_f_R, tA_p2_f_F, tW_p2_f_F, tA_p2_f_D, tW_p2_f_D, tA_p2_f_L, tW_p2_f_L, tA_p2_f_S, tW_p2_f_S, tA_p2_f_Ds, tW_p2_f_Ds, tA_p2_f_Ls, tW_p2_f_Ls, tA_p2_t_R, tW_p2_t_R, tA_p2_t_F, tW_p2_t_F, tA_p2_t_D, tW_p2_t_D, tA_p2_t_L, tW_p2_t_L, tA_p2_t_S, tW_p2_t_S, tA_p2_t_Ds, tW_p2_t_Ds, tA_p2_t_Ls, tW_p2_t_Ls, ↓reduceIte, Bool.false_eq_true] <;> norm_num
    · refine affS9_all _ ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tA_p2_f_R, tW_p2_f_R, tA_p2_f_F, tW_p2_f_F, tA_p2_f_D, tW_p2_f_D, tA_p2_f_L, tW_p2_f_L, tA_p2_f_S, tW_p2_f_S, tA_p2_f_Ds, tW_p2_f_Ds, tA_p2_f_Ls, tW_p2_f_Ls, tA_p2_t_R, tW_p2_t_R, tA_p2_t_F, tW_p2_t_F, tA_p2_t_D, tW_p2_t_D, tA_p2_t_L, tW_p2_t_L, tA_p2_t_S, tW_p2_t_S, tA_p2_t_Ds, tW_p2_t_Ds, tA_p2_t_Ls, tW_p2_t_Ls, ↓reduceIte, Bool.false_eq_true] <;> norm_num

theorem p2_not_neg (r : ℝ) (h0 : 0 ≤ r) :
    ¬ NegReducedCost unitCost 9 (stake52 paper2E r).cs (Aof paper2Sig 4 1 (law paper2E (stake52 paper2E r))) (Wof paper2Sig 4 1 (law paper2E (stake52 paper2E r))) (235292 / 2900731 : ℝ) := by
  apply not_negRC9
  intro o j hj
  cases o <;> cases j
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_p2_f_R, tW_p2_f_R, tA_p2_f_F, tW_p2_f_F, tA_p2_f_D, tW_p2_f_D, tA_p2_f_L, tW_p2_f_L, tA_p2_f_S, tW_p2_f_S, tA_p2_f_Ds, tW_p2_f_Ds, tA_p2_f_Ls, tW_p2_f_Ls, tA_p2_t_R, tW_p2_t_R, tA_p2_t_F, tW_p2_t_F, tA_p2_t_D, tW_p2_t_D, tA_p2_t_L, tW_p2_t_L, tA_p2_t_S, tW_p2_t_S, tA_p2_t_Ds, tW_p2_t_Ds, tA_p2_t_Ls, tW_p2_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_p2_f_R, tW_p2_f_R, tA_p2_f_F, tW_p2_f_F, tA_p2_f_D, tW_p2_f_D, tA_p2_f_L, tW_p2_f_L, tA_p2_f_S, tW_p2_f_S, tA_p2_f_Ds, tW_p2_f_Ds, tA_p2_f_Ls, tW_p2_f_Ls, tA_p2_t_R, tW_p2_t_R, tA_p2_t_F, tW_p2_t_F, tA_p2_t_D, tW_p2_t_D, tA_p2_t_L, tW_p2_t_L, tA_p2_t_S, tW_p2_t_S, tA_p2_t_Ds, tW_p2_t_Ds, tA_p2_t_Ls, tW_p2_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact absurd rfl hj
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_p2_f_R, tW_p2_f_R, tA_p2_f_F, tW_p2_f_F, tA_p2_f_D, tW_p2_f_D, tA_p2_f_L, tW_p2_f_L, tA_p2_f_S, tW_p2_f_S, tA_p2_f_Ds, tW_p2_f_Ds, tA_p2_f_Ls, tW_p2_f_Ls, tA_p2_t_R, tW_p2_t_R, tA_p2_t_F, tW_p2_t_F, tA_p2_t_D, tW_p2_t_D, tA_p2_t_L, tW_p2_t_L, tA_p2_t_S, tW_p2_t_S, tA_p2_t_Ds, tW_p2_t_Ds, tA_p2_t_Ls, tW_p2_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact ⟨.fallback, by simp [affS, unitCost, nStakedA], by simp only [tA_p2_f_R, tW_p2_f_R, tA_p2_f_F, tW_p2_f_F, tA_p2_f_D, tW_p2_f_D, tA_p2_f_L, tW_p2_f_L, tA_p2_f_S, tW_p2_f_S, tA_p2_f_Ds, tW_p2_f_Ds, tA_p2_f_Ls, tW_p2_f_Ls, tA_p2_t_R, tW_p2_t_R, tA_p2_t_F, tW_p2_t_F, tA_p2_t_D, tW_p2_t_D, tA_p2_t_L, tW_p2_t_L, tA_p2_t_S, tW_p2_t_S, tA_p2_t_Ds, tW_p2_t_Ds, tA_p2_t_Ls, tW_p2_t_Ls, ↓reduceIte, Bool.false_eq_true]; norm_num <;> linarith⟩
  · exact absurd rfl hj

/-- **The stressed scenario:** for ρ_c ∈ [0, 1], a strict gain holds exactly when ρ_c < 21952225/29965662. -/
theorem stressed_gain_iff (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    VR52 stressedE stressedSig r < VS52 stressedE stressedSig r ↔ r < 21952225 / 29965662 := by
  have hpr := proposition52_pricing stressedSig 4 1 stressedE unitCost 9 0.85 (stake52 stressedE r) affS9_ne
    (402764 / 420127 : ℝ) (by norm_num) (st_hmax r)
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact st_not_neg r hc (hpr.1 h)
  · intro h
    exact hpr.2 (st_unique r) (st_neg r h)

/-- The threshold lies in (0.7325, 0.733): it rounds to 0.733 but is below it. -/
theorem stressed_threshold_bounds : (0.7325 : ℝ) < 21952225 / 29965662 ∧ (21952225 / 29965662 : ℝ) < 0.733 := by
  constructor <;> norm_num

/-- **The central scenario:** no gain for any ρ_c ∈ [0, 1]. -/
theorem central_no_gain (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : VR52 centralE centralSig r = VS52 centralE centralSig r := by
  exact no_gain_of centralSig 4 1 centralE unitCost 9 0.85 (stake52 centralE r) affS9_ne (12679948 / 332581239 : ℝ) (by norm_num) (ce_hmax r)
    (ce_not_neg r h0)

/-- **The favorable scenario:** no gain for any ρ_c ∈ [0, 1]. -/
theorem favorable_no_gain (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    VR52 favorableE favorableSig r = VS52 favorableE favorableSig r := by
  exact no_gain_of favorableSig 4 1 favorableE unitCost 9 0.85 (stake52 favorableE r) affS9_ne (2440868 / 1874443749 : ℝ) (by norm_num) (fa_hmax r)
    (fa_not_neg r h0)

/-- **The rates of §5:** no gain for any ρ_c ∈ [0, 1]. -/
theorem paper2_no_gain (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : VR52 paper2E paper2Sig r = VS52 paper2E paper2Sig r := by
  exact no_gain_of paper2Sig 4 1 paper2E unitCost 9 0.85 (stake52 paper2E r) affS9_ne (235292 / 2900731 : ℝ) (by norm_num) (p2_hmax r)
    (p2_not_neg r h0)

/-! ## Certificates (MapB's general problem: any H, finitely many scenarios, optional outbreak cap) -/

section Cert

variable {H : ℕ} {Pol Sc : Type} [Fintype Pol] [Fintype Sc] [Nonempty Sc]

/-- **U:** a feasible mixture bounds the optimal value from above by its value. -/
theorem certificate_upper (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (x : Mix Pol) (hx : x.Feasible ok out floor cap) : optValue ok out floor cap ≤ (x.value out : EReal) := by
  exact iInf₂_le x hx

/-- The Lagrangian of a feasible mixture is at least Lmin + w̲Σλ − cΣω, for any weights α. -/
theorem lagr_mix (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (α : Sc → ℝ) (lam : Sc → Fin H → ℝ) (om : Sc → ℝ) (Lmin : ℝ)
    (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s) (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, ok π →
      Lmin ≤ ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O))
    (x : Mix Pol) (hx : x.Feasible ok out floor cap) :
    Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s ≤ ∑ s, α s * ∑ π, x.q π * (out s π).J := by
  obtain ⟨hs, hw, hc⟩ := hx
  have hL : Lmin ≤ ∑ π, x.q π *
      ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O) := by
    calc Lmin = ∑ π, x.q π * Lmin := by rw [← Finset.sum_mul, x.total, one_mul]
      _ ≤ _ := x.sum_le_of_support _ _ fun π h => hmin π (hs π h)
  have e : ∑ π, x.q π * ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O) =
      ∑ s, α s * ∑ π, x.q π * (out s π).J - ∑ s, ∑ t, lam s t * ∑ π, x.q π * (out s π).W t +
        ∑ s, om s * ∑ π, x.q π * (out s π).O := by
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    rw [Finset.sum_comm (f := fun π s => x.q π * (α s * (out s π).J)),
      Finset.sum_comm (f := fun π s => x.q π * (om s * (out s π).O))]
    have e2 : ∑ π, ∑ s, ∑ t, x.q π * (lam s t * (out s π).W t) =
        ∑ s, ∑ t, ∑ π, lam s t * (x.q π * (out s π).W t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun π _ => by ring
    rw [e2]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun π _ => by ring
    · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun π _ => by ring
  have hW : floor * ∑ s, ∑ t, lam s t ≤ ∑ s, ∑ t, lam s t * ∑ π, x.q π * (out s π).W t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => by nlinarith [mul_le_mul_of_nonneg_left (hw s t) (hlam s t)]
  have hO : ∑ s, om s * ∑ π, x.q π * (out s π).O ≤ cap.getD 0 * ∑ s, om s := by
    cases cap with
    | none => simp [hcap rfl]
    | some c =>
      simp only [Option.getD_some]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => by nlinarith [mul_le_mul_of_nonneg_left (hc c rfl s) (hom s)]
  linarith

/-- **L, the Lagrangian bound (weak duality):** with weights α ≥ 0 on the scenarios summing to 1, multipliers λ ≥ 0 on
the works and ω ≥ 0 on the outbreak caps (ω = 0 when there is no cap), and Lmin at most the Lagrangian of every policy
of the class, Lmin + w̲Σλ − cΣω is at most the optimal value. -/
theorem certificate_lagrangian (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (α : Sc → ℝ) (lam : Sc → Fin H → ℝ) (om : Sc → ℝ) (Lmin : ℝ) (hα : ∀ s, 0 ≤ α s) (hα1 : ∑ s, α s = 1)
    (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s) (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, ok π →
      Lmin ≤ ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O)) :
    ((Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s : ℝ) : EReal) ≤ optValue ok out floor cap := by
  unfold optValue
  refine le_iInf₂ fun x hx => EReal.coe_le_coe_iff.2 ?_
  have h1 := lagr_mix ok out floor cap α lam om Lmin hlam hom hcap hmin x hx
  have hv : ∀ s, ∑ π, x.q π * (out s π).J ≤ x.value out := fun s =>
    Finset.le_sup' (fun s => ∑ π, x.q π * (out s π).J) (Finset.mem_univ s)
  have h2 : ∑ s, α s * ∑ π, x.q π * (out s π).J ≤ x.value out := by
    calc ∑ s, α s * ∑ π, x.q π * (out s π).J ≤ ∑ s, α s * x.value out :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hv s) (hα s)
      _ = x.value out := by rw [← Finset.sum_mul, hα1, one_mul]
  linarith

/-- **Infeasibility:** with α = 0, a positive Lagrangian bound shows that no mixture is feasible. -/
theorem certificate_infeasible (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (lam : Sc → Fin H → ℝ) (om : Sc → ℝ) (Lmin : ℝ) (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s)
    (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, ok π → Lmin ≤ ∑ s, (-∑ t, lam s t * (out s π).W t + om s * (out s π).O))
    (hpos : 0 < Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s) :
    optValue ok out floor cap = ⊤ := by
  unfold optValue
  refine iInf_eq_top.2 fun x => iInf_eq_top.2 fun hx => ?_
  exfalso
  have h1 := lagr_mix ok out floor cap (fun _ => 0) lam om Lmin hlam hom hcap
    (fun π h => by simpa using hmin π h) x hx
  simp at h1
  linarith

/-- **The gap:** an upper bound U_R on V_R and a lower bound L_S on V_S with U_R + m < L_S give V_R + m < V_S. -/
theorem certificate_gap (okR okS : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (m UR LS : ℝ) (hU : optValue okR out floor cap ≤ (UR : EReal)) (hL : (LS : EReal) ≤ optValue okS out floor cap)
    (h : UR + m < LS) : optValue okR out floor cap + (m : EReal) < optValue okS out floor cap := by
  calc optValue okR out floor cap + (m : EReal) ≤ (UR : EReal) + (m : EReal) := add_le_add hU le_rfl
    _ = ((UR + m : ℝ) : EReal) := (EReal.coe_add _ _).symm
    _ < (LS : EReal) := EReal.coe_lt_coe_iff.2 h
    _ ≤ optValue okS out floor cap := hL

/-- **No gain beyond the margin:** L_R ≤ V_R, V_S ≤ U_S and U_S − m ≤ L_R give V_S ≤ V_R + m. -/
theorem certificate_no_gain (okR okS : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (m LR US : ℝ) (hL : (LR : EReal) ≤ optValue okR out floor cap) (hU : optValue okS out floor cap ≤ (US : EReal))
    (h : US - m ≤ LR) : optValue okS out floor cap ≤ optValue okR out floor cap + (m : EReal) := by
  calc optValue okS out floor cap ≤ (US : EReal) := hU
    _ ≤ ((LR + m : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
    _ = (LR : EReal) + (m : EReal) := EReal.coe_add _ _
    _ ≤ optValue okR out floor cap + (m : EReal) := add_le_add hL le_rfl

/-- An outcome with rational entries. -/
structure OutcomeQ (H : ℕ) where
  J : ℚ
  O : ℚ
  W : Fin H → ℚ

/-- Its real outcome. -/
def OutcomeQ.toReal (o : OutcomeQ H) : Outcome H := ⟨o.J, o.O, fun t => o.W t⟩

/-- **Exact rational certificates certify the gap.** Let every outcome be rational. Let a rational mixture q of
policies of the stake class pass, in rational arithmetic, the work floor in every scenario and round and the cap,
with expected objective at most U_R in every scenario; and let rational α, λ, ω and Lmin pass the checks of
`certificate_lagrangian` for the simpler class. If U_R + m < Lmin + w̲Σλ − cΣω, then V_R + m < V_S. -/
theorem certificate_gap_rat (okR okS : Pol → Prop) (outQ : Sc → Pol → OutcomeQ H) (floor m : ℚ) (cap : Option ℚ)
    (q : Pol → ℚ) (hq0 : ∀ π, 0 ≤ q π) (hq1 : ∑ π, q π = 1) (hsupp : ∀ π, q π ≠ 0 → okR π)
    (hwork : ∀ s t, floor ≤ ∑ π, q π * (outQ s π).W t)
    (hcapq : ∀ c, cap = some c → ∀ s, ∑ π, q π * (outQ s π).O ≤ c)
    (UR : ℚ) (hUR : ∀ s, ∑ π, q π * (outQ s π).J ≤ UR)
    (α : Sc → ℚ) (lam : Sc → Fin H → ℚ) (om : Sc → ℚ) (Lmin : ℚ) (hα : ∀ s, 0 ≤ α s) (hα1 : ∑ s, α s = 1)
    (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s) (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, okS π →
      Lmin ≤ ∑ s, (α s * (outQ s π).J - ∑ t, lam s t * (outQ s π).W t + om s * (outQ s π).O))
    (hgap : UR + m < Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s) :
    optValue okR (fun s π => (outQ s π).toReal) floor (cap.map (fun c => (c : ℝ))) + ((m : ℝ) : EReal) <
      optValue okS (fun s π => (outQ s π).toReal) floor (cap.map (fun c => (c : ℝ))) := by
  have hgetD : (cap.map (fun c => (c : ℝ))).getD 0 = ((cap.getD 0 : ℚ) : ℝ) := by
    cases cap <;> simp
  let x : Mix Pol := ⟨fun π => (q π : ℝ), fun π => by exact_mod_cast hq0 π,
    by rw [← Rat.cast_sum, hq1, Rat.cast_one]⟩
  have hx : x.Feasible okR (fun s π => (outQ s π).toReal) floor (cap.map (fun c => (c : ℝ))) := by
    refine ⟨fun π h => hsupp π (fun h0 => h (by simp [x, h0])), fun s t => ?_, fun c hc s => ?_⟩
    · have h := (Rat.cast_le (K := ℝ)).2 (hwork s t)
      push_cast at h
      exact h
    · cases cap with
      | none => cases hc
      | some c0 =>
        injection hc with hc
        subst hc
        have h := (Rat.cast_le (K := ℝ)).2 (hcapq c0 rfl s)
        push_cast at h
        exact h
  have hU : optValue okR (fun s π => (outQ s π).toReal) floor (cap.map (fun c => (c : ℝ))) ≤ ((UR : ℝ) : EReal) := by
    refine (certificate_upper _ _ _ _ x hx).trans (EReal.coe_le_coe_iff.2 ?_)
    refine Finset.sup'_le _ _ fun s _ => ?_
    have h := (Rat.cast_le (K := ℝ)).2 (hUR s)
    push_cast at h
    exact h
  have hL := certificate_lagrangian okS (fun s π => (outQ s π).toReal) floor (cap.map (fun c => (c : ℝ)))
    (fun s => (α s : ℝ)) (fun s t => (lam s t : ℝ)) (fun s => (om s : ℝ)) (Lmin : ℝ)
    (fun s => by exact_mod_cast hα s) (by rw [← Rat.cast_sum, hα1, Rat.cast_one])
    (fun s t => by exact_mod_cast hlam s t) (fun s => by exact_mod_cast hom s)
    (fun h s => by
      have : cap = none := by cases cap <;> simp_all
      simp [hcap this s])
    (fun π h => by
      have h' := (Rat.cast_le (K := ℝ)).2 (hmin π h)
      push_cast at h'
      exact h')
  refine certificate_gap okR okS _ _ _ (m : ℝ) (UR : ℝ) _ hU hL ?_
  have h := (Rat.cast_lt (K := ℝ)).2 hgap
  push_cast at h
  rw [hgetD]
  exact h

end Cert

end

end AfS.Map
