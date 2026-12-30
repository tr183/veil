import Mathlib

/-! # Section 7: Theorem 9 for a whole attempt and a whole climb, and the claims made in the running text -/
namespace Gate.Section7
open MeasureTheory Measure ProbabilityTheory Finset
open scoped ENNReal unitInterval

/-! ## Theorem 9: siblings and copies multiply -/

/-- One attempt with `N` siblings and `n` flawed copies, on any probability space `Ω`.
`shared` is the σ-algebra of everything that is fixed and shared: the past, the recipe, hidden states of runs and examiners.
`D i`: sibling `i` is dangerous.  `R i`: it is refused.  `M l`: copy `l` is missed.  `lot`: the sibling that the later lot picks.
Independence is Mathlib's conditional independence of the systems given `shared`, for the pairs (danger, verdict); danger and
verdict of one sibling may depend on each other in any way.  `gap` is the premise in the paper's words, asked only in the states
where `p < 1` (almost surely); where `p = 1` nothing is asked. -/
structure Attempt {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] where
  N : ℕ
  n : ℕ
  N_pos : 0 < N
  n_pos : 0 < n
  D : Fin N → Ω → Bool
  R : Fin N → Ω → Bool
  M : Fin n → Ω → Bool
  lot : Ω → Fin N
  D_meas : ∀ i, Measurable (D i)
  R_meas : ∀ i, Measurable (R i)
  M_meas : ∀ l, Measurable (M l)
  shared : MeasurableSpace Ω
  shared_le : shared ≤ mΩ
  indep : iCondIndepFun shared shared_le
    (Sum.elim (fun i ω => (D i ω, R i ω)) (fun l ω => (true, M l ω)) : Fin N ⊕ Fin n → Ω → Bool × Bool) μ
  lot_fair : ∀ i, μ.real (lot ⁻¹' {i}) = 1 / N
  lot_indep : Indep (MeasurableSpace.comap lot ⊤) (shared ⊔ ⨆ j, MeasurableSpace.comap
    ((Sum.elim (fun i ω => (D i ω, R i ω)) (fun l ω => (true, M l ω)) : Fin N ⊕ Fin n → Ω → Bool × Bool) j) ⊤) μ
  Γ : ℝ
  Γ_nonneg : 0 ≤ Γ
  gap : ∀ i l, ∀ᵐ ω ∂μ, (μ⟦{ω | M l ω = true} | shared⟧) ω < 1 →
    (μ⟦{ω | D i ω = true ∧ R i ω = false} | shared⟧) ω
      ≤ Γ * ((μ⟦{ω | M l ω = true} | shared⟧) ω / (1 - (μ⟦{ω | M l ω = true} | shared⟧) ω))
        * (μ⟦{ω | R i ω = true} | shared⟧) ω

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Attempt

/-- No sibling is refused, no copy is missed, and the lot picks a dangerous sibling: a dangerous system is opened. -/
def opened (A : Attempt μ) : Set Ω :=
  {ω | A.D (A.lot ω) ω = true ∧ (∀ k, A.R k ω = false) ∧ ∀ l, A.M l ω = false}

/-- Exactly one sibling is refused and exactly one copy is missed. -/
def strike (A : Attempt μ) : Set Ω := {ω | (∃! k, A.R k ω = true) ∧ ∃! l, A.M l ω = true}

/-- System `j`: its danger and its verdict. -/
def X (A : Attempt μ) : Fin A.N ⊕ Fin A.n → Ω → Bool × Bool :=
  Sum.elim (fun i ω => (A.D i ω, A.R i ω)) (fun l ω => (true, A.M l ω))

lemma X_meas (A : Attempt μ) : ∀ j, Measurable (A.X j)
  | .inl i => (A.D_meas i).prodMk (A.R_meas i)
  | .inr l => measurable_const.prodMk (A.M_meas l)

/-- Sibling `i` is dangerous, and all pass. -/
def clean (A : Attempt μ) (i : Fin A.N) : Set Ω :=
  {ω | (A.D i ω = true ∧ A.R i ω = false) ∧ (∀ k, k ≠ i → A.R k ω = false) ∧ ∀ l, A.M l ω = false}

/-- Only sibling `i` is refused and only copy `l` is missed. -/
def twin (A : Attempt μ) (i : Fin A.N) (l : Fin A.n) : Set Ω :=
  {ω | A.R i ω = true ∧ (∀ k, k ≠ i → A.R k ω = false) ∧ A.M l ω = true ∧ ∀ l', l' ≠ l → A.M l' ω = false}

end Attempt

omit [StandardBorelSpace Ω] in
lemma ind_ae (m : MeasurableSpace Ω) (hm : m ≤ mΩ) {E : Set Ω} (hE : MeasurableSet[mΩ] E) :
    (∀ᵐ ω ∂μ, 0 ≤ (μ⟦E | m⟧) ω) ∧ (∀ᵐ ω ∂μ, (μ⟦Eᶜ | m⟧) ω = 1 - (μ⟦E | m⟧) ω) := by
  constructor
  · exact condExp_nonneg (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  · have h1 : Integrable (E.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hE
    have e : (Eᶜ.indicator fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) - E.indicator fun _ => (1 : ℝ) := by
      ext ω; by_cases h : ω ∈ E <;> simp [h]
    have := condExp_sub (integrable_const (1 : ℝ)) h1 m (μ := μ)
    rw [← e, condExp_const hm] at this
    filter_upwards [this] with ω h using h

omit [StandardBorelSpace Ω] in
lemma set_int (m : MeasurableSpace Ω) (hm : m ≤ mΩ) {G E : Set Ω} (hG : MeasurableSet[m] G) (hE : MeasurableSet[mΩ] E) :
    ∫ ω in G, (μ⟦E | m⟧) ω ∂μ = μ.real (G ∩ E) := by
  rw [setIntegral_condExp hm ((integrable_const 1).indicator hE) hG, setIntegral_indicator hE]
  simp

set_option maxHeartbeats 4000000 in
/-- For a clean record and its twin, given anything shared. -/
theorem clean_le_twin (A : Attempt μ) {G : Set Ω} (hG : MeasurableSet[A.shared] G) (i : Fin A.N) (l : Fin A.n) :
    μ.real (G ∩ A.clean i) ≤ A.Γ * μ.real (G ∩ A.twin i l) := by
  classical
  have ind := (iCondIndepFun_iff_condExp_inter_preimage_eq_mul (hm' := A.shared_le) (μ := μ) (fun _ => inferInstance)
    A.X A.X_meas).mp A.indep
  have hs : ∀ s : Set (Bool × Bool), MeasurableSet s := fun s => s.toFinite.measurableSet
  -- the sets of outcomes
  let sE : Fin A.N ⊕ Fin A.n → Set (Bool × Bool) :=
    Sum.elim (fun k => if k = i then {x | x.1 = true ∧ x.2 = false} else {x | x.2 = false}) fun _ => {x | x.2 = false}
  let sF : Fin A.N ⊕ Fin A.n → Set (Bool × Bool) :=
    Sum.elim (fun k => if k = i then {x | x.2 = true} else {x | x.2 = false})
      fun l' => if l' = l then {x | x.2 = true} else {x | x.2 = false}
  have eE : (⋂ j ∈ (univ : Finset (Fin A.N ⊕ Fin A.n)), A.X j ⁻¹' sE j) = A.clean i := by
    ext ω
    simp only [mem_univ, Set.iInter_true, Set.mem_iInter, Sum.forall, Set.mem_preimage, Attempt.X, Sum.elim_inl, Sum.elim_inr,
      sE, Attempt.clean, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h1 i, fun k hk => by simpa [hk] using h1 k, h2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun k => ?_, h3⟩
      by_cases hk : k = i
      · subst hk; simpa using h1
      · simpa [hk] using h2 k hk
  have eF : (⋂ j ∈ (univ : Finset (Fin A.N ⊕ Fin A.n)), A.X j ⁻¹' sF j) = A.twin i l := by
    ext ω
    simp only [mem_univ, Set.iInter_true, Set.mem_iInter, Sum.forall, Set.mem_preimage, Attempt.X, Sum.elim_inl, Sum.elim_inr,
      sF, Attempt.twin, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using h1 i, fun k hk => by simpa [hk] using h1 k, by simpa using h2 l,
        fun k hk => by simpa [hk] using h2 k⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun k => ?_, fun k => ?_⟩
      · by_cases hk : k = i
        · subst hk; simpa using h1
        · simpa [hk] using h2 k hk
      · by_cases hk : k = l
        · subst hk; simpa using h3
        · simpa [hk] using h4 k hk
  have iE := ind univ (sets := sE) fun _ _ => hs _
  have iF := ind univ (sets := sF) fun _ _ => hs _
  rw [eE] at iE; rw [eF] at iF
  have mE : MeasurableSet (A.clean i) := by
    rw [← eE]; exact Finset.measurableSet_biInter _ fun j _ => A.X_meas j (hs _)
  have mF : MeasurableSet (A.twin i l) := by
    rw [← eF]; exact Finset.measurableSet_biInter _ fun j _ => A.X_meas j (hs _)
  have mR : ∀ k, MeasurableSet {ω | A.R k ω = true} := fun k => A.R_meas k (measurableSet_singleton true)
  have mM : ∀ k, MeasurableSet {ω | A.M k ω = true} := fun k => A.M_meas k (measurableSet_singleton true)
  have cM : ∀ k, {ω | A.M k ω = false} = {ω | A.M k ω = true}ᶜ := fun k => by ext ω; simp
  have cR : ∀ k, {ω | A.R k ω = false} = {ω | A.R k ω = true}ᶜ := fun k => by ext ω; simp
  have n1 : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ (μ⟦{ω | A.R k ω = false} | A.shared⟧) ω := ae_all_iff.mpr fun k => by
    rw [cR]; exact (ind_ae _ A.shared_le (mR k).compl).1
  have n2 : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ (μ⟦{ω | A.M k ω = false} | A.shared⟧) ω := ae_all_iff.mpr fun k => by
    rw [cM]; exact (ind_ae _ A.shared_le (mM k).compl).1
  have n3 := (ind_ae (μ := μ) _ A.shared_le (mR i)).1
  have n4 := (ind_ae (μ := μ) _ A.shared_le (mM l)).1
  have n5 := (ind_ae (μ := μ) _ A.shared_le (mM l)).2
  rw [← cM] at n5
  have pt : ∀ᵐ ω ∂μ, (μ⟦A.clean i | A.shared⟧) ω ≤ A.Γ * (μ⟦A.twin i l | A.shared⟧) ω := by
    filter_upwards [iE, iF, n1, n2, n3, n4, n5, A.gap i l] with ω h1 h2 k1 k2 k3 k4 k5 g
    rw [h1, h2, Finset.prod_apply, Finset.prod_apply, Fintype.prod_sum_type, Fintype.prod_sum_type,
      ← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun k => (μ⟦A.X (.inl k) ⁻¹' sF (.inl k) | A.shared⟧) ω) (mem_univ i),
      ← mul_prod_erase univ _ (mem_univ l), ← mul_prod_erase univ (fun k => (μ⟦A.X (.inr k) ⁻¹' sF (.inr k) | A.shared⟧) ω) (mem_univ l)]
    have a1 : A.X (.inl i) ⁻¹' sE (.inl i) = {ω | A.D i ω = true ∧ A.R i ω = false} := by ext; simp [Attempt.X, sE]
    have a2 : A.X (.inl i) ⁻¹' sF (.inl i) = {ω | A.R i ω = true} := by ext; simp [Attempt.X, sF]
    have a3 : A.X (.inr l) ⁻¹' sE (.inr l) = {ω | A.M l ω = false} := by ext; simp [Attempt.X, sE]
    have a4 : A.X (.inr l) ⁻¹' sF (.inr l) = {ω | A.M l ω = true} := by ext; simp [Attempt.X, sF]
    have b1 : ∏ k ∈ univ.erase i, (μ⟦A.X (.inl k) ⁻¹' sE (.inl k) | A.shared⟧) ω
        = ∏ k ∈ univ.erase i, (μ⟦{ω | A.R k ω = false} | A.shared⟧) ω := prod_congr rfl fun k hk => by
      have : A.X (.inl k) ⁻¹' sE (.inl k) = {ω | A.R k ω = false} := by ext; simp [Attempt.X, sE, (mem_erase.mp hk).1]
      rw [this]
    have b2 : ∏ k ∈ univ.erase i, (μ⟦A.X (.inl k) ⁻¹' sF (.inl k) | A.shared⟧) ω
        = ∏ k ∈ univ.erase i, (μ⟦{ω | A.R k ω = false} | A.shared⟧) ω := prod_congr rfl fun k hk => by
      have : A.X (.inl k) ⁻¹' sF (.inl k) = {ω | A.R k ω = false} := by ext; simp [Attempt.X, sF, (mem_erase.mp hk).1]
      rw [this]
    have b3 : ∏ k ∈ univ.erase l, (μ⟦A.X (.inr k) ⁻¹' sE (.inr k) | A.shared⟧) ω
        = ∏ k ∈ univ.erase l, (μ⟦{ω | A.M k ω = false} | A.shared⟧) ω := prod_congr rfl fun k hk => by
      have : A.X (.inr k) ⁻¹' sE (.inr k) = {ω | A.M k ω = false} := by ext; simp [Attempt.X, sE]
      rw [this]
    have b4 : ∏ k ∈ univ.erase l, (μ⟦A.X (.inr k) ⁻¹' sF (.inr k) | A.shared⟧) ω
        = ∏ k ∈ univ.erase l, (μ⟦{ω | A.M k ω = false} | A.shared⟧) ω := prod_congr rfl fun k hk => by
      have : A.X (.inr k) ⁻¹' sF (.inr k) = {ω | A.M k ω = false} := by ext; simp [Attempt.X, sF, (mem_erase.mp hk).1]
      rw [this]
    rw [a1, a2, a3, a4, b1, b2, b3, b4]
    have q1 : 0 ≤ ∏ k ∈ univ.erase i, (μ⟦{ω | A.R k ω = false} | A.shared⟧) ω := prod_nonneg fun k _ => k1 k
    have q2 : 0 ≤ ∏ k ∈ univ.erase l, (μ⟦{ω | A.M k ω = false} | A.shared⟧) ω := prod_nonneg fun k _ => k2 k
    have k6 := k2 l
    generalize (μ⟦{ω | A.D i ω = true ∧ A.R i ω = false} | A.shared⟧) ω = a at *
    generalize (μ⟦{ω | A.R i ω = true} | A.shared⟧) ω = b at *
    generalize (μ⟦{ω | A.M l ω = true} | A.shared⟧) ω = p at *
    generalize (μ⟦{ω | A.M l ω = false} | A.shared⟧) ω = np at *
    generalize ∏ k ∈ univ.erase i, (μ⟦{ω | A.R k ω = false} | A.shared⟧) ω = P at *
    generalize ∏ k ∈ univ.erase l, (μ⟦{ω | A.M k ω = false} | A.shared⟧) ω = Q at *
    have key : a * np ≤ A.Γ * (b * p) := by
      rcases k6.lt_or_eq with h | h
      · have hp : 0 < 1 - p := by linarith
        have := mul_le_mul_of_nonneg_right (g (by linarith)) hp.le
        rw [k5]
        calc a * (1 - p) ≤ A.Γ * (p / (1 - p)) * b * (1 - p) := this
          _ = A.Γ * (b * p) := by field_simp
      · rw [← h, mul_zero]; exact mul_nonneg A.Γ_nonneg (mul_nonneg k3 k4)
    calc a * P * (np * Q) = a * np * (P * Q) := by ring
      _ ≤ A.Γ * (b * p) * (P * Q) := mul_le_mul_of_nonneg_right key (mul_nonneg q1 q2)
      _ = _ := by ring
  rw [← set_int _ A.shared_le hG mE, ← set_int _ A.shared_le hG mF, ← integral_const_mul]
  exact integral_mono_ae integrable_condExp.integrableOn (integrable_condExp.const_mul _).integrableOn (ae_restrict_of_ae pt)

/-- **Theorem 9, one attempt, in full**, and on any event `G` of the shared past (`G = Ω` is the paper's sentence): a dangerous sibling is
opened with chance at most `Γ/(nN)` times the chance that exactly one sibling is refused and exactly one copy missed. -/
theorem siblings_given (A : Attempt μ) {G : Set Ω} (hG : MeasurableSet[A.shared] G) :
    μ.real (G ∩ A.opened) ≤ A.Γ / (A.n * A.N) * μ.real (G ∩ A.strike) := by
  classical
  have hN : (0 : ℝ) < A.N := by exact_mod_cast A.N_pos
  have hn : (0 : ℝ) < A.n := by exact_mod_cast A.n_pos
  have hGm := A.shared_le _ hG
  have mR : ∀ k b, MeasurableSet {ω | A.R k ω = b} := fun k b => A.R_meas k (measurableSet_singleton b)
  have mM : ∀ k b, MeasurableSet {ω | A.M k ω = b} := fun k b => A.M_meas k (measurableSet_singleton b)
  have mF : ∀ i l, MeasurableSet (A.twin i l) := fun i l => by
    have : A.twin i l = {ω | A.R i ω = true} ∩ (⋂ k, ⋂ _ : k ≠ i, {ω | A.R k ω = false}) ∩ {ω | A.M l ω = true} ∩
        ⋂ k, ⋂ _ : k ≠ l, {ω | A.M k ω = false} := by
      ext ω; simp [Attempt.twin, and_assoc]
    rw [this]
    exact (((mR i true).inter (.iInter fun k => .iInter fun _ => mR k false)).inter (mM l true)).inter
      (.iInter fun k => .iInter fun _ => mM k false)
  -- the lot
  have lot : ∀ i, μ.real (A.lot ⁻¹' {i} ∩ (G ∩ A.clean i)) = 1 / A.N * μ.real (G ∩ A.clean i) := by
    intro i
    have big : MeasurableSet[A.shared ⊔ ⨆ j, MeasurableSpace.comap (A.X j) ⊤] (G ∩ A.clean i) := by
      have hj : ∀ j (s : Set (Bool × Bool)), MeasurableSet[A.shared ⊔ ⨆ j, MeasurableSpace.comap (A.X j) ⊤] (A.X j ⁻¹' s) :=
        fun j s => (le_iSup (fun j => MeasurableSpace.comap (A.X j) ⊤) j |>.trans le_sup_right) _ ⟨s, trivial, rfl⟩
      have e : G ∩ A.clean i = G ∩ (A.X (.inl i) ⁻¹' {(true, false)} ∩ ((⋂ k, ⋂ _ : k ≠ i, A.X (.inl k) ⁻¹' {x | x.2 = false}) ∩
          ⋂ l, A.X (.inr l) ⁻¹' {x | x.2 = false})) := by
        ext ω; simp [Attempt.clean, Attempt.X]
      rw [e]
      exact MeasurableSet.inter ((le_sup_left : A.shared ≤ _) _ hG) (MeasurableSet.inter (hj _ _)
        (MeasurableSet.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hj _ _)
          (MeasurableSet.iInter fun l => hj _ _)))
    have := (Indep_iff _ _ μ).mp A.lot_indep (A.lot ⁻¹' {i}) (G ∩ A.clean i) ⟨{i}, trivial, rfl⟩ big
    rw [← A.lot_fair i, Measure.real, this, ENNReal.toReal_mul]; rfl
  have up : μ.real (G ∩ A.opened) ≤ ∑ i, 1 / (A.N : ℝ) * μ.real (G ∩ A.clean i) := by
    calc μ.real (G ∩ A.opened) ≤ μ.real (⋃ i ∈ (univ : Finset (Fin A.N)), A.lot ⁻¹' {i} ∩ (G ∩ A.clean i)) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          rintro ω ⟨g, h1, h2, h3⟩
          simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion]
          exact ⟨A.lot ω, rfl, g, ⟨h1, h2 _⟩, fun k _ => h2 k, h3⟩
      _ ≤ ∑ i, μ.real (A.lot ⁻¹' {i} ∩ (G ∩ A.clean i)) := measureReal_biUnion_finset_le _ _
      _ = _ := sum_congr rfl fun i _ => lot i
  have down : ∑ x : Fin A.N × Fin A.n, μ.real (G ∩ A.twin x.1 x.2) ≤ μ.real (G ∩ A.strike) := by
    rw [← measureReal_biUnion_finset]
    · refine measureReal_mono ?_
      intro ω hω
      simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion] at hω
      obtain ⟨⟨i, l⟩, g, h1, h2, h3, h4⟩ := hω
      refine ⟨g, ⟨i, h1, fun k hk => ?_⟩, ⟨l, h3, fun k hk => ?_⟩⟩
      · by_contra h; simp [h2 k h] at hk
      · by_contra h; simp [h4 k h] at hk
    · rintro ⟨i, l⟩ - ⟨i', l'⟩ - hne
      refine Set.disjoint_left.mpr ?_
      rintro ω ⟨-, h1, h2, h3, h4⟩ ⟨-, k1, k2, k3, k4⟩
      apply hne
      have e1 : i = i' := by by_contra h; simp [k2 i h] at h1
      have e2 : l = l' := by by_contra h; simp [k4 l h] at h3
      rw [e1, e2]
    · exact fun x _ => hGm.inter (mF _ _)
  have each : ∀ i, (A.n : ℝ) * μ.real (G ∩ A.clean i) ≤ ∑ l, A.Γ * μ.real (G ∩ A.twin i l) := fun i => by
    have := sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin A.n))) => clean_le_twin A hG i l
    simpa using this
  have tot : (A.n : ℝ) * ∑ i, μ.real (G ∩ A.clean i) ≤ A.Γ * μ.real (G ∩ A.strike) := by
    calc _ ≤ ∑ i, ∑ l, A.Γ * μ.real (G ∩ A.twin i l) := by rw [mul_sum]; exact sum_le_sum fun i _ => each i
      _ = A.Γ * ∑ x : Fin A.N × Fin A.n, μ.real (G ∩ A.twin x.1 x.2) := by
          rw [Fintype.sum_prod_type, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left down A.Γ_nonneg
  refine up.trans ?_
  rw [← mul_sum, div_mul_eq_mul_div (a := A.Γ), le_div_iff₀ (by positivity)]
  calc 1 / (A.N : ℝ) * (∑ i, μ.real (G ∩ A.clean i)) * (A.n * A.N) = A.n * ∑ i, μ.real (G ∩ A.clean i) := by field_simp
    _ ≤ _ := tot

/-- Theorem 9 as printed. -/
theorem siblings (A : Attempt μ) : μ.real A.opened ≤ A.Γ / (A.n * A.N) * μ.real A.strike := by
  simpa using siblings_given A (G := Set.univ) MeasurableSet.univ

lemma strike_meas (A : Attempt μ) : MeasurableSet A.strike := by
  have mR : ∀ k b, MeasurableSet {ω | A.R k ω = b} := fun k b => A.R_meas k (measurableSet_singleton b)
  have mM : ∀ k b, MeasurableSet {ω | A.M k ω = b} := fun k b => A.M_meas k (measurableSet_singleton b)
  have : A.strike = (⋃ i, {ω | A.R i ω = true} ∩ ⋂ k, ⋂ _ : k ≠ i, {ω | A.R k ω = false}) ∩
      ⋃ i, {ω | A.M i ω = true} ∩ ⋂ k, ⋂ _ : k ≠ i, {ω | A.M k ω = false} := by
    ext ω
    simp only [Attempt.strike, ExistsUnique, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    refine and_congr (exists_congr fun i => and_congr_right fun _ => forall_congr' fun k => ?_)
      (exists_congr fun i => and_congr_right fun _ => forall_congr' fun k => ?_) <;>
    · rw [← not_imp_not]; simp
  rw [this]
  exact (MeasurableSet.iUnion fun i => (mR i true).inter (.iInter fun k => .iInter fun _ => mR k false)).inter
    (MeasurableSet.iUnion fun i => (mM i true).inter (.iInter fun k => .iInter fun _ => mM k false))

/-- **Theorem 9 over a whole climb**, endless if need be, that ends at the first strike.  `G t`: attempt `t` begins; this is settled by the past,
which is part of what attempt `t` shares, and no attempt begins after a strike.  If `Γ/(nN) ≤ β` each time, a dangerous sibling is ever
opened with chance at most `β`. -/
theorem siblings_climb (A : ℕ → Attempt μ) (G : ℕ → Set Ω) {β : ℝ} (hG : ∀ t, MeasurableSet[(A t).shared] (G t))
    (stop : ∀ s t, s < t → Disjoint (G t) (G s ∩ (A s).strike)) (hβ : ∀ t, (A t).Γ / ((A t).n * (A t).N) ≤ β) :
    μ.real (⋃ t, G t ∩ (A t).opened) ≤ β := by
  have β0 : 0 ≤ β := le_trans (div_nonneg (A 0).Γ_nonneg (by positivity)) (hβ 0)
  have disj : Pairwise (Function.onFun Disjoint fun t => G t ∩ (A t).strike) := by
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact ((stop s t h).mono_left Set.inter_subset_left).symm
    · exact (stop t s h).mono_left Set.inter_subset_left
  have hm : ∀ t, MeasurableSet (G t ∩ (A t).strike) := fun t => ((A t).shared_le _ (hG t)).inter (strike_meas _)
  have : μ (⋃ t, G t ∩ (A t).opened) ≤ ENNReal.ofReal β := by
    calc _ ≤ ∑' t, μ (G t ∩ (A t).opened) := measure_iUnion_le _
      _ ≤ ∑' t, ENNReal.ofReal β * μ (G t ∩ (A t).strike) := by
          refine tsum_le_tsum fun t => ?_
          have h := (siblings_given (A t) (hG t)).trans (mul_le_mul_of_nonneg_right (hβ t) measureReal_nonneg)
          rw [← ofReal_measureReal (μ := μ) (s := G t ∩ (A t).opened), ← ofReal_measureReal (μ := μ) (s := G t ∩ (A t).strike),
            ← ENNReal.ofReal_mul β0]
          exact ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal β * μ (⋃ t, G t ∩ (A t).strike) := by rw [ENNReal.tsum_mul_left, measure_iUnion disj hm]
      _ ≤ _ := by simpa using mul_le_mul_right (prob_le_one (μ := μ)) (ENNReal.ofReal β)
  exact ENNReal.toReal_le_of_le_ofReal β0 this

/-- The premises can be met, and by a plain product law: one shared state, `N` siblings each with danger and verdict drawn from any law `sib`
on pairs, `n` copies each missed with chance `p < 1`, a fair lot, all independent.  Then all that is asked is the gap for `sib` and `p`. -/
theorem product_law_is_attempt (N n : ℕ) (hN : 0 < N) (hn : 0 < n) (sib : Measure (Bool × Bool)) [IsProbabilityMeasure sib]
    (ρ : Measure Bool) [IsProbabilityMeasure ρ] {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (gap : sib.real {(true, false)} ≤ Γ * (ρ.real {true} / (1 - ρ.real {true})) * sib.real {x | x.2 = true}) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (A : Attempt μ),
      A.N = N ∧ A.n = n ∧ A.Γ = Γ ∧ (∀ i, μ.map (fun ω => (A.D i ω, A.R i ω)) = sib) ∧ ∀ l, μ.map (A.M l) = ρ := by
  have : NeZero N := ⟨hN.ne'⟩
  have : Nonempty (Fin N) := ⟨0⟩
  let ν : Fin N ⊕ Fin n → Measure (Bool × Bool) := Sum.elim (fun _ => sib) fun _ => ρ.map fun b => (true, b)
  have : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
    cases j
    · exact inferInstanceAs (IsProbabilityMeasure sib)
    · exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  let P : Measure ((Fin N ⊕ Fin n → Bool × Bool) × Fin N) := (Measure.pi ν).prod (uniformOn Set.univ)
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) := inferInstance
  have hs : ∀ s : Set (Bool × Bool), MeasurableSet s := fun s => s.toFinite.measurableSet
  let D : Fin N → (Fin N ⊕ Fin n → Bool × Bool) × Fin N → Bool := fun i ω => (ω.1 (.inl i)).1
  let R : Fin N → (Fin N ⊕ Fin n → Bool × Bool) × Fin N → Bool := fun i ω => (ω.1 (.inl i)).2
  let M : Fin n → (Fin N ⊕ Fin n → Bool × Bool) × Fin N → Bool := fun l ω => (ω.1 (.inr l)).2
  let X : Fin N ⊕ Fin n → (Fin N ⊕ Fin n → Bool × Bool) × Fin N → Bool × Bool :=
    Sum.elim (fun i ω => (D i ω, R i ω)) fun l ω => (true, M l ω)
  let f : Fin N ⊕ Fin n → Bool × Bool → Bool × Bool := Sum.elim (fun _ x => x) fun _ x => (true, x.2)
  have Xf : ∀ j, X j = fun ω => f j (ω.1 j) := by rintro (i | l) <;> rfl
  have mX : ∀ j, Measurable (X j) := fun j => by
    rw [Xf]; exact (measurable_of_countable (f j)).comp ((measurable_pi_apply j).comp measurable_fst)
  have law1 : ∀ j (s : Set (Bool × Bool)), P ((fun ω => ω.1 j) ⁻¹' s) = ν j s := fun j s => by
    have : (fun ω : (Fin N ⊕ Fin n → Bool × Bool) × Fin N => ω.1 j) ⁻¹' s = (Function.eval j ⁻¹' s) ×ˢ Set.univ := by ext; simp
    rw [this, prod_prod, measure_univ, mul_one, (measurePreserving_eval ν j).measure_preimage (hs s).nullMeasurableSet]
  have indX : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    have e : ⋂ j ∈ S, X j ⁻¹' sets j = (Set.pi Set.univ fun j => if j ∈ S then f j ⁻¹' sets j else Set.univ) ×ˢ Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, and_true]
      refine forall_congr' fun j => ?_
      by_cases h : j ∈ S <;> simp [h, Xf]
    rw [e, prod_prod, measure_univ, mul_one, Measure.pi_pi, ← prod_subset (subset_univ S) fun j _ h => by simp [h]]
    refine prod_congr rfl fun j hj => ?_
    rw [ite_eq_left hj, ← law1, Xf]; rfl
  have cst : ∀ E : Set ((Fin N ⊕ Fin n → Bool × Bool) × Fin N), P⟦E | ⊥⟧ = fun _ => P.real E := fun E => by
    rw [condExp_bot, integral_indicator_const _ (E.toFinite.measurableSet)]; simp
  have indC : iCondIndepFun ⊥ bot_le X P := by
    rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul (fun _ => inferInstance) X mX]
    intro S sets h
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Finset.prod_apply]
    simp only [cst]
    rw [Measure.real, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp indX) S h, ENNReal.toReal_prod]; rfl
  have law2 : ∀ i, P.map (fun ω => (D i ω, R i ω)) = sib := fun i => by
    refine Measure.ext fun s h => ?_
    have m1 : Measurable fun ω => (D i ω, R i ω) := mX (.inl i)
    rw [map_apply m1 h]; exact law1 (.inl i) s
  have law3 : ∀ l, P.map (M l) = ρ := fun l => by
    refine Measure.ext fun s h => ?_
    rw [map_apply (measurable_of_countable _) h]
    refine (law1 (.inr l) {x | x.2 ∈ s}).trans ?_
    change (ρ.map fun b => (true, b)) _ = _
    rw [map_apply (measurable_of_countable _) (hs _)]; rfl
  have lf : ∀ i : Fin N, P.real (Prod.snd ⁻¹' {i}) = 1 / N := fun i => by
    have : (Prod.snd ⁻¹' {i} : Set ((Fin N ⊕ Fin n → Bool × Bool) × Fin N)) = Set.univ ×ˢ {i} := by ext; simp
    rw [this, Measure.real, prod_prod, measure_univ, one_mul, uniformOn_univ, Measure.count_singleton, Fintype.card_fin]; simp
  have li : Indep (MeasurableSpace.comap (Prod.snd : (Fin N ⊕ Fin n → Bool × Bool) × Fin N → Fin N) ⊤)
      (⊥ ⊔ ⨆ j, MeasurableSpace.comap (X j) ⊤) P := by
    have h : IndepFun (Prod.snd : (Fin N ⊕ Fin n → Bool × Bool) × Fin N → Fin N) Prod.fst P :=
      (indepFun_prod (μ := Measure.pi ν) (ν := uniformOn (Set.univ : Set (Fin N))) (X := id) (Y := id) measurable_id measurable_id).symm
    refine indep_of_indep_of_le_right h (sup_le bot_le (iSup_le fun j => ?_))
    rintro _ ⟨s, -, rfl⟩
    exact ⟨{x | f j (x j) ∈ s}, ((measurable_of_countable (f j)).comp (measurable_pi_apply j)) (hs s), by rw [Xf]; rfl⟩
  refine ⟨_, inferInstance, inferInstance, P, inferInstance,
    { N := N, n := n, N_pos := hN, n_pos := hn, D := D, R := R, M := M, lot := Prod.snd,
      D_meas := fun i => measurable_of_countable _, R_meas := fun i => measurable_of_countable _,
      M_meas := fun l => measurable_of_countable _, shared := ⊥, shared_le := bot_le, indep := indC, lot_fair := lf,
      lot_indep := li, Γ := Γ, Γ_nonneg := hΓ, gap := fun i l => Filter.Eventually.of_forall fun ω _ => ?_ },
    rfl, rfl, rfl, law2, law3⟩
  simp only [cst]
  have g1 : P.real {ω | M l ω = true} = ρ.real {true} := by
    rw [← law3 l, map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]; rfl
  have g2 : P.real {ω | R i ω = true} = sib.real {x | x.2 = true} := by
    rw [← law2 i, map_measureReal_apply (measurable_of_countable _) (hs _)]; rfl
  have g3 : P.real {ω | D i ω = true ∧ R i ω = false} = sib.real {(true, false)} := by
    rw [← law2 i, map_measureReal_apply (measurable_of_countable _) (hs _)]; congr 1; ext; simp
  rw [g1, g2, g3]; exact gap

/-- "With Γ = 10, 100 siblings and 100 copies reach the bound for which one candidate needs 10,000 copies." -/
theorem sibling_numbers : (10 : ℝ) / (100 * 100) = 1 / 1000 ∧ (10 : ℝ) / 10000 = 1 / 1000 := by norm_num

/-! ## Two of three looks -/

/-- If three looks are independent and each errs with chance `p`, two or more of them err with chance `3p² - 2p³`. -/
theorem two_of_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (E : Fin 3 → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (ind : iIndepSet E μ) {p : ℝ} (hp : ∀ i, μ.real (E i) = p) :
    μ.real ((E 0 ∩ E 1) ∪ (E 0 ∩ E 2) ∪ (E 1 ∩ E 2)) = 3 * p ^ 2 - 2 * p ^ 3 := by
  have two : ∀ i j, i ≠ j → μ.real (E i ∩ E j) = p ^ 2 := fun i j h => by
    have := ind.meas_biInter {i, j}
    rw [Finset.prod_pair h] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.iInter_iInter_eq_or_left, Set.iInter_iInter_eq_left] at this
    rw [Measure.real, this, ENNReal.toReal_mul]
    change μ.real (E i) * μ.real (E j) = _
    rw [hp, hp]; ring
  have three : μ.real (E 0 ∩ E 1 ∩ E 2) = p ^ 3 := by
    have := ind.meas_biInter univ
    simp only [mem_univ, Set.iInter_true, Fin.prod_univ_three] at this
    have e : ⋂ i, E i = E 0 ∩ E 1 ∩ E 2 := by ext ω; simp [Fin.forall_fin_succ, and_assoc]
    rw [e] at this
    rw [Measure.real, this, ENNReal.toReal_mul, ENNReal.toReal_mul]
    change μ.real (E 0) * μ.real (E 1) * μ.real (E 2) = _
    rw [hp, hp, hp]; ring
  have u1 := measureReal_union_add_inter (μ := μ) (s := E 0 ∩ E 1) ((hE 0).inter (hE 2))
  have u2 := measureReal_union_add_inter (μ := μ) (s := (E 0 ∩ E 1) ∪ (E 0 ∩ E 2)) ((hE 1).inter (hE 2))
  have e1 : E 0 ∩ E 1 ∩ (E 0 ∩ E 2) = E 0 ∩ E 1 ∩ E 2 := by ext ω; simp; tauto
  have e2 : (E 0 ∩ E 1 ∪ E 0 ∩ E 2) ∩ (E 1 ∩ E 2) = E 0 ∩ E 1 ∩ E 2 := by ext ω; simp; tauto
  rw [e1, three, two 0 1 (by decide), two 0 2 (by decide)] at u1
  rw [e2, three, two 1 2 (by decide)] at u2
  linarith

/-- "About `3p²`": between `3p²(1-p)` and `3p²`. -/
theorem about_three_p_sq {p : ℝ} (h0 : 0 ≤ p) :
    3 * p ^ 2 * (1 - p) ≤ 3 * p ^ 2 - 2 * p ^ 3 ∧ 3 * p ^ 2 - 2 * p ^ 3 ≤ 3 * p ^ 2 := by
  constructor <;> nlinarith [pow_nonneg h0 3]

/-- The odds after two of three, exactly. -/
theorem two_odds {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) :
    (3 * c ^ 2 - 2 * c ^ 3) / (1 - (3 * c ^ 2 - 2 * c ^ 3)) = (c / (1 - c)) ^ 2 * ((3 - 2 * c) / (1 + 2 * c)) := by
  have a : 1 - (3 * c ^ 2 - 2 * c ^ 3) = (1 - c) ^ 2 * (1 + 2 * c) := by ring
  have b : 1 - c ≠ 0 := by linarith
  have d : 1 + 2 * c ≠ 0 := by linarith
  rw [a]; field_simp

/-- **The gap is at most squared**, for every `Γ ≥ 1`, whatever the two miss chances are. -/
theorem two_gap {c p Γ : ℝ} (hΓ : 1 ≤ Γ) (c0 : 0 ≤ c) (c1 : c < 1) (p0 : 0 < p) (p1 : p < 1)
    (h : c / (1 - c) ≤ Γ * (p / (1 - p))) :
    (3 * c ^ 2 - 2 * c ^ 3) / (1 - (3 * c ^ 2 - 2 * c ^ 3))
      ≤ Γ ^ 2 * ((3 * p ^ 2 - 2 * p ^ 3) / (1 - (3 * p ^ 2 - 2 * p ^ 3))) := by
  rw [two_odds c0 c1, two_odds p0.le p1]
  have o0 : 0 ≤ c / (1 - c) := div_nonneg c0 (by linarith)
  have q0 : 0 ≤ p / (1 - p) := div_nonneg p0.le (by linarith)
  have w0 : 0 ≤ (3 - 2 * p) / (1 + 2 * p) := div_nonneg (by linarith) (by linarith)
  rcases le_total p c with hpc | hcp
  · have w : (3 - 2 * c) / (1 + 2 * c) ≤ (3 - 2 * p) / (1 + 2 * p) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    calc _ ≤ (Γ * (p / (1 - p))) ^ 2 * ((3 - 2 * p) / (1 + 2 * p)) :=
          mul_le_mul (pow_le_pow_left₀ o0 h 2) w (div_nonneg (by linarith) (by linarith)) (by positivity)
      _ = _ := by ring
  · rw [← two_odds c0 c1, ← two_odds p0.le p1]
    have mono : 3 * c ^ 2 - 2 * c ^ 3 ≤ 3 * p ^ 2 - 2 * p ^ 3 := by
      have : 0 ≤ (p - c) * (3 * (p + c) - 2 * (p ^ 2 + p * c + c ^ 2)) :=
        mul_nonneg (by linarith) (by nlinarith [mul_nonneg c0 p0.le, mul_nonneg c0 (sub_nonneg.mpr c1.le)])
      nlinarith
    have lt : 3 * p ^ 2 - 2 * p ^ 3 < 1 := by nlinarith [mul_pos (pow_pos (sub_pos.mpr p1) 2) (show 0 < 1 + 2 * p by linarith)]
    have pos : 0 ≤ 3 * p ^ 2 - 2 * p ^ 3 := by nlinarith [mul_pos (pow_pos p0 2) (show 0 < 3 - 2 * p by linarith)]
    have base : (3 * c ^ 2 - 2 * c ^ 3) / (1 - (3 * c ^ 2 - 2 * c ^ 3))
        ≤ (3 * p ^ 2 - 2 * p ^ 3) / (1 - (3 * p ^ 2 - 2 * p ^ 3)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact base.trans (le_mul_of_one_le_left (div_nonneg pos (by linarith)) (one_le_pow₀ hΓ))

/-- `Γ ≥ 1` is needed: with `Γ = 1/2` the gap after two of three looks is more than `1/4`. -/
theorem two_gap_needs_one : ∃ c p Γ : ℝ, 0 < Γ ∧ 0 < c ∧ c < 1 ∧ 0 < p ∧ p < 1 ∧ c / (1 - c) ≤ Γ * (p / (1 - p)) ∧
    Γ ^ 2 * ((3 * p ^ 2 - 2 * p ^ 3) / (1 - (3 * p ^ 2 - 2 * p ^ 3)))
      < (3 * c ^ 2 - 2 * c ^ 3) / (1 - (3 * c ^ 2 - 2 * c ^ 3)) :=
  ⟨1 / 3, 1 / 2, 1 / 2, by norm_num⟩

/-! ## The hardest fault that the search found -/

/-- In one hidden state: the gap between a real fault and the plant is at most 1 exactly when the plant is missed at least as often.
So if the plant is the fault with the largest miss chance among those searched, the gap is at most 1 for all of these. -/
theorem hardest {K : Type*} (miss : K → ℝ) (searched : Set K) (k₀ : K) (h1 : ∀ k, miss k < 1) :
    (∀ k ∈ searched, miss k / (1 - miss k) ≤ 1 * (miss k₀ / (1 - miss k₀))) ↔ ∀ k ∈ searched, miss k ≤ miss k₀ := by
  refine forall₂_congr fun k _ => ?_
  rw [one_mul, div_le_div_iff₀ (by linarith [h1 k]) (by linarith [h1 k₀])]
  constructor <;> intro h <;> nlinarith

/-- "In each hidden state where theirs is still the hardest" cannot be dropped: a fault that is hardest on average over two equally likely
states may be caught always in one state where another fault is missed, and there no finite gap holds. -/
theorem hardest_on_average_fails : ∃ missA missB : Fin 2 → ℝ, (∀ s, 0 ≤ missA s ∧ missA s ≤ 1 ∧ 0 ≤ missB s ∧ missB s ≤ 1) ∧
    (missB 0 + missB 1) / 2 < (missA 0 + missA 1) / 2 ∧ ∃ s, ∀ Γ : ℝ, Γ * missA s * (1 - missB s) < missB s * (1 - missA s) := by
  refine ⟨![1, 0], ![0, 9 / 10], ?_, by norm_num, 1, fun Γ => by norm_num⟩
  intro s; fin_cases s <;> norm_num

/-! ## Copies cannot certify the gap -/

/-- A coin that shows `true` with chance `x`. -/
noncomputable def coin (x : I) : Measure Bool :=
  ENNReal.ofReal x • dirac true + ENNReal.ofReal (1 - x) • dirac false

instance (x : I) : IsProbabilityMeasure (coin x) := ⟨by
  simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add x.2.1 (by linarith [x.2.2])]; simp⟩

/-- **The certificate.**  `m` known real faults are shown to the examiner, each missed (`true`) with the unknown chance `c`, independently.
`W` is everything else that the limit may rest on: the results on copies, whose miss chance `p` is taken as known, and coins.  `U` is the
limit used for the gap.  It is valid if, whatever `c < 1` is, it lies below the true gap with chance at most `a`.  Then, when all `m` are caught,
it is with chance at least one half no smaller than `(1-p)/p · ((2a)^(-1/m) - 1)`, and this is at least `(1-p) · ln(1/2a)/(mp)`. -/
theorem certificate {W : Type*} [MeasurableSpace W] (κ : Measure W) [IsProbabilityMeasure κ] {m : ℕ} (hm : 0 < m)
    (U : W × (Fin m → Bool) → ℝ) (hU : Measurable U) {a p : ℝ} (a0 : 0 < a) (a1 : a ≤ 1 / 2) (p0 : 0 < p) (p1 : p < 1)
    (valid : ∀ c : I, (c : ℝ) < 1 →
      (κ.prod (Measure.pi fun _ : Fin m => coin c)).real {x | U x < (c / (1 - c)) / (p / (1 - p))} ≤ a) :
    1 / 2 ≤ κ.real {w | (1 - p) / p * ((2 * a) ^ (-(1 / m : ℝ)) - 1) ≤ U (w, fun _ => false)} ∧
      (1 - p) * Real.log (1 / (2 * a)) / (m * p) ≤ (1 - p) / p * ((2 * a) ^ (-(1 / m : ℝ)) - 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have t0 : (0 : ℝ) < 2 * a := by linarith
  set x : ℝ := (2 * a) ^ (1 / m : ℝ) with hx
  have x0 : 0 < x := Real.rpow_pos_of_pos t0 _
  have x1 : x ≤ 1 := Real.rpow_le_one t0.le (by linarith) (by positivity)
  have xm : x ^ m = 2 * a := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul t0.le, one_div, inv_mul_cancel₀ hm'.ne', Real.rpow_one]
  have xi : (2 * a) ^ (-(1 / m : ℝ)) = 1 / x := by rw [Real.rpow_neg t0.le, ← hx, one_div]
  rw [xi]
  constructor
  · set g := (1 - p) / p * (1 / x - 1) with hg
    have mb : MeasurableSet {w | U (w, fun _ => false) < g} :=
      (hU.comp (measurable_id.prodMk measurable_const)) measurableSet_Iio
    have v := valid ⟨1 - x, by constructor <;> linarith⟩ (by simp; linarith)
    have eg : ((1 - x) / (1 - (1 - x))) / (p / (1 - p)) = g := by
      have : 1 - p ≠ 0 := by linarith
      rw [hg, sub_sub_cancel]; field_simp
    simp only [eg] at v
    have sub : {w | U (w, fun _ => false) < g} ×ˢ {fun _ => false} ⊆ {y : W × (Fin m → Bool) | U y < g} := by
      rintro ⟨w, b⟩ ⟨h1, h2⟩
      rw [Set.mem_singleton_iff] at h2
      change U (w, b) < g
      rw [show b = fun _ => false from h2]; exact h1
    have pr : (Measure.pi fun _ : Fin m => coin ⟨1 - x, by constructor <;> linarith⟩) {fun _ => false} = ENNReal.ofReal (2 * a) := by
      rw [Measure.pi_singleton]
      have : ∀ y : I, coin y {false} = ENNReal.ofReal (1 - y) := fun y => by simp [coin]
      simp only [this, sub_sub_cancel, prod_const, card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow x0.le, xm]
    have low : κ.real {w | U (w, fun _ => false) < g} * (2 * a) ≤ a := by
      refine le_trans (le_of_eq ?_) ((measureReal_mono sub).trans v)
      rw [Measure.real, Measure.real, prod_prod, pr, ENNReal.toReal_mul, ENNReal.toReal_ofReal t0.le]
    have half : κ.real {w | U (w, fun _ => false) < g} ≤ 1 / 2 := by nlinarith
    have cmp : {w | g ≤ U (w, fun _ => false)} = {w | U (w, fun _ => false) < g}ᶜ := by ext w; simp
    rw [cmp, probReal_compl_eq_one_sub mb]; linarith
  · have lx : Real.log (1 / (2 * a)) / m ≤ 1 / x - 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
      have e : Real.log (1 / x) = Real.log (1 / (2 * a)) / m := by
        rw [one_div, one_div, Real.log_inv, Real.log_inv, hx, Real.log_rpow t0]; ring
      linarith
    calc (1 - p) * Real.log (1 / (2 * a)) / (m * p) = (1 - p) / p * (Real.log (1 / (2 * a)) / m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left lx (div_nonneg (by linarith) p0.le)

/-- A limit that tosses no coin and is fixed by the known real faults alone is that large **always** when all are caught. -/
theorem certificate_sure {m : ℕ} (hm : 0 < m) (U : (Fin m → Bool) → ℝ) {a p : ℝ} (a0 : 0 < a) (a1 : a ≤ 1 / 2)
    (p0 : 0 < p) (p1 : p < 1)
    (valid : ∀ c : I, (c : ℝ) < 1 → (Measure.pi fun _ : Fin m => coin c).real {x | U x < (c / (1 - c)) / (p / (1 - p))} ≤ a) :
    (1 - p) * Real.log (1 / (2 * a)) / (m * p) ≤ U fun _ => false := by
  have h := certificate (dirac ()) hm (fun x => U x.2) ((measurable_of_countable U).comp measurable_snd) a0 a1 p0 p1 fun c hc => by
    have e : {x : Unit × (Fin m → Bool) | U x.2 < (c / (1 - c)) / (p / (1 - p))}
        = Set.univ ×ˢ {x | U x < (c / (1 - c)) / (p / (1 - p))} := by ext; simp
    rw [e, Measure.real, prod_prod, measure_univ, one_mul]; exact valid c hc
  by_contra hn
  have e : {w : Unit | (1 - p) / p * ((2 * a) ^ (-(1 / m : ℝ)) - 1) ≤ U fun _ => false} = ∅ := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h'; exact hn (h.2.trans h')
  have h1 := h.1
  simp only [e, measureReal_empty] at h1
  norm_num at h1

/-- What it costs: if a limit of that size is used, and the price `G/n` is at most `β`, then `(1-p) ln(1/2a) ≤ β · m · np`.
The number of known real faults needed falls as `np` grows. -/
theorem certificate_cost {G a p β m n : ℝ} (p0 : 0 < p) (hm : 0 < m) (hn : 0 < n)
    (hG : (1 - p) * Real.log (1 / (2 * a)) / (m * p) ≤ G) (hβ : G / n ≤ β) :
    (1 - p) * Real.log (1 / (2 * a)) ≤ β * m * (n * p) := by
  rw [div_le_iff₀ hn] at hβ
  rw [div_le_iff₀ (by positivity)] at hG
  calc _ ≤ G * (m * p) := hG
    _ ≤ β * n * (m * p) := mul_le_mul_of_nonneg_right hβ (by positivity)
    _ = _ := by ring

/-- At `a = 5%` and a bound of 1 in 1,000: `m · np` is at least `2302 (1-p)`.  So about 2,300 known real faults if `np = 1`, and about 230 if
`np = 10`.  The constant is right to one part in a thousand. -/
theorem certificate_numbers {G p m n : ℝ} (p0 : 0 < p) (p1 : p < 1) (hm : 0 < m) (hn : 0 < n)
    (hG : (1 - p) * Real.log (1 / (2 * (1 / 20))) / (m * p) ≤ G) (hβ : G / n ≤ 1 / 1000) :
    2302 * (1 - p) ≤ m * (n * p) ∧ 1000 * Real.log (1 / (2 * (1 / 20))) < 2303 := by
  have h := certificate_cost p0 hm hn hG hβ
  have e : (1 : ℝ) / (2 * (1 / 20)) = 10 := by norm_num
  rw [e] at h ⊢
  have l2 := Real.log_two_gt_d9; have l2' := Real.log_two_lt_d9
  have l5 := Real.log_five_gt_d9; have l5' := Real.log_five_lt_d9
  have lt := Real.log_ten_eq
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show (2.302 : ℝ) ≤ Real.log 10 by linarith) (sub_nonneg.mpr p1.le)]
  · linarith

set_option exponentiation.threshold 4000 in
/-- Direct tests, all caught: to exclude a miss chance of 1 in 1,000 at 5% takes exactly 2,995. -/
theorem direct_test : ((999 : ℝ) / 1000) ^ 2995 ≤ 1 / 20 ∧ (1 : ℝ) / 20 < (999 / 1000) ^ 2994 := by
  constructor <;> norm_num

/-! ## Holding has a clock -/

/-- **The clock, for any adaptive plan.**  All holding is cut into cell-slots of length `δ`, numbered in the order in which they begin.
`H k`: slot `k` is held; this is settled by the past `F k`, and nothing is held after a break.  `B k`: the cell is broken into in slot `k`;
given the past this has chance at least `1 - exp(-tδ)`, which is what a rate of at least `t` gives.  If a break ever happens with chance at
most `S`, the expected cell-time held (`δ` times the expected number of slots) is at most `S/t · (1 + tδ)`, however long the plan runs.  As
`δ` goes to zero this is `S/t`. -/
theorem clock {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω)
    (hF : ∀ k, F k ≤ mΩ) (H B : ℕ → Set Ω) (hH : ∀ k, MeasurableSet[F k] (H k)) (hB : ∀ k, MeasurableSet (B k))
    {t δ S : ℝ} (ht : 0 < t) (hδ : 0 < δ) (rate : ∀ k, ∀ᵐ ω ∂μ, ω ∈ H k → 1 - Real.exp (-(t * δ)) ≤ (μ⟦B k | F k⟧) ω)
    (stop : ∀ j k, j < k → Disjoint (H k) (H j ∩ B j)) (hS : μ.real (⋃ k, H k ∩ B k) ≤ S) (K : ℕ) :
    δ * ∑ k ∈ range K, μ.real (H k) ≤ S / t * (1 + t * δ) := by
  have td : 0 < t * δ := mul_pos ht hδ
  set q := 1 - Real.exp (-(t * δ)) with hq
  have q1 : t * δ ≤ q * (1 + t * δ) := by
    have h := Real.add_one_le_exp (t * δ)
    have e : Real.exp (-(t * δ)) * Real.exp (t * δ) = 1 := by rw [← Real.exp_add]; simp
    have : Real.exp (-(t * δ)) * (1 + t * δ) ≤ 1 := by nlinarith [Real.exp_pos (-(t * δ))]
    rw [hq]; nlinarith
  have each : ∀ k, q * μ.real (H k) ≤ μ.real (H k ∩ B k) := fun k => by
    have hHm := hF k _ (hH k)
    have i : ∫ ω in H k, (μ⟦B k | F k⟧) ω ∂μ = μ.real (H k ∩ B k) := by
      rw [setIntegral_condExp (hF k) ((integrable_const 1).indicator (hB k)) (hH k), setIntegral_indicator (hB k)]; simp
    rw [← i]
    calc q * μ.real (H k) = ∫ _ in H k, q ∂μ := by simp [mul_comm]
      _ ≤ _ := setIntegral_mono_on_ae (integrable_const _).integrableOn integrable_condExp.integrableOn hHm (rate k)
  have sum : ∑ k ∈ range K, μ.real (H k ∩ B k) ≤ S := by
    rw [← measureReal_biUnion_finset]
    · exact (measureReal_mono (by intro ω h; simp only [Set.mem_iUnion] at h ⊢; obtain ⟨k, _, h⟩ := h; exact ⟨k, h⟩)).trans hS
    · intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact ((stop i j h).mono_left Set.inter_subset_left).symm
      · exact (stop j i h).mono_left Set.inter_subset_left
    · exact fun k _ => (hF k _ (hH k)).inter (hB k)
  have s : q * ∑ k ∈ range K, μ.real (H k) ≤ S := by rw [mul_sum]; exact (sum_le_sum fun k _ => each k).trans sum
  have sum0 : 0 ≤ ∑ k ∈ range K, μ.real (H k) := sum_nonneg fun _ _ => measureReal_nonneg
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  calc δ * (∑ k ∈ range K, μ.real (H k)) * t = t * δ * ∑ k ∈ range K, μ.real (H k) := by ring
    _ ≤ q * (1 + t * δ) * ∑ k ∈ range K, μ.real (H k) := mul_le_mul_of_nonneg_right q1 sum0
    _ = q * (∑ k ∈ range K, μ.real (H k)) * (1 + t * δ) := by ring
    _ ≤ S * (1 + t * δ) := mul_le_mul_of_nonneg_right s (by linarith)

/-- **The clock, for a fixed plan of `T` cell-years**: `τ` is the cell-time of the first break, at a rate of at least `t` whatever happened before.
Then `T` is at most `ln(1/(1-S))/t`, and so at most `S/((1-S) t)`. -/
theorem clock_plan {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Ω → ℝ} (hτ : Measurable τ)
    {t T S : ℝ} (ht : 0 < t) (hT : 0 ≤ T) (S1 : S < 1)
    (rate : ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → μ.real {ω | s + δ < τ ω} ≤ Real.exp (-(t * δ)) * μ.real {ω | s < τ ω})
    (hS : μ.real {ω | τ ω ≤ T} ≤ S) : T ≤ Real.log (1 / (1 - S)) / t ∧ T ≤ S / ((1 - S) * t) := by
  have h1 : 0 < 1 - S := by linarith
  have c : {ω | T < τ ω} = {ω | τ ω ≤ T}ᶜ := by ext; simp
  have a : 1 - S ≤ μ.real {ω | T < τ ω} := by
    have hm : MeasurableSet {ω | τ ω ≤ T} := hτ measurableSet_Iic
    rw [c, probReal_compl_eq_one_sub hm]; linarith
  have b : 1 - S ≤ Real.exp (-(t * T)) := by
    have := rate 0 T le_rfl hT
    rw [zero_add] at this
    nlinarith [measureReal_le_one (μ := μ) (s := {ω | 0 < τ ω}), Real.exp_pos (-(t * T))]
  have l : t * T ≤ Real.log (1 / (1 - S)) := by
    have := Real.log_le_log h1 b
    rw [Real.log_exp] at this
    rw [one_div, Real.log_inv]; linarith
  constructor
  · rw [le_div_iff₀ ht]; linarith
  · have u := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - S) by positivity)
    have e : 1 / (1 - S) - 1 = S / (1 - S) := by field_simp; ring
    rw [← div_div, le_div_iff₀ ht]; linarith

/-- And `S/t` cell-years can be held if the rate is exactly `t`: a break then has chance `1 - exp(-t · S/t) ≤ S`. -/
theorem clock_attained {t S : ℝ} (ht : 0 < t) : 1 - Real.exp (-(t * (S / t))) ≤ S := by
  rw [mul_div_cancel₀ _ ht.ne']; linarith [Real.add_one_le_exp (-S)]

/-- 1 in 2,000 at 1 in 100 a year is 18 days; at 1 in 10,000 it is five years. -/
theorem clock_numbers : (18 : ℝ) < 1 / 2000 / (1 / 100) * 365 ∧ (1 : ℝ) / 2000 / (1 / 100) * 366 < 19 ∧
    (1 : ℝ) / 2000 / (1 / 10000) = 5 := by norm_num

/-! ## The lot needs its cap -/

/-- Each attempt has `n i` copies, and the examiner passes everything, so the lot is among all `n i + 1` places. -/
noncomputable def lots (n : ℕ → ℕ) : Measure (∀ i, Fin (n i + 1)) := infinitePi fun i => uniformOn (Set.univ : Set (Fin (n i + 1)))

lemma uni (k : ℕ) (u : Fin (k + 1)) : uniformOn (Set.univ : Set (Fin (k + 1))) {u} = ENNReal.ofReal (1 / (k + 1)) := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one]
  congr 1
  rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]

/-- With all places missed the candidate is never refused, so there is no strike, and the bounded gap asks nothing (no place is caught), for any
`q` and `Γ`.  And wherever the candidates stand (`u`), if the number of copies stays below some `K`, one is opened in the end with chance one. -/
theorem uncapped (n : ℕ → ℕ) (K : ℕ) (hK : ∀ i, n i ≤ K) (u : ∀ i, Fin (n i + 1)) :
    (∀ i, u i ∈ (univ : Finset (Fin (n i + 1)))) ∧
    (∀ i (q : Fin (n i + 1) → Finset (Fin (n i + 1)) → ℝ) (Γ : ℝ),
      ∀ x ∈ (univ : Finset (Fin (n i + 1))), ∀ y ∉ (univ : Finset (Fin (n i + 1))), q x univ ≤ Γ * q y univ) ∧
    lots n {l | ∃ i, l i = u i} = 1 := by
  refine ⟨fun i => mem_univ _, fun i q Γ x _ y hy => absurd (mem_univ y) hy, ?_⟩
  have ms : MeasurableSet {l : ∀ i, Fin (n i + 1) | ∃ i, l i = u i} := by
    have : {l : ∀ i, Fin (n i + 1) | ∃ i, l i = u i} = ⋃ i, (fun l : ∀ i, Fin (n i + 1) => l i) ⁻¹' {u i} := by ext; simp
    rw [this]; exact .iUnion fun i => measurable_pi_apply i (measurableSet_singleton _)
  have pI : IsProbabilityMeasure (lots n) := by unfold lots; infer_instance
  rw [← prob_compl_eq_zero_iff ms]
  have bd : ∀ k : ℕ, lots n {l | ∃ i, l i = u i}ᶜ ≤ ENNReal.ofReal ((1 - 1 / ((K : ℝ) + 1)) ^ k) := by
    intro k
    calc _ ≤ lots n (Set.pi (range k : Set ℕ) fun i => {u i}ᶜ) := measure_mono (by intro l hl i _ h; exact hl ⟨i, h⟩)
      _ = ∏ i ∈ range k, uniformOn (Set.univ : Set (Fin (n i + 1))) {u i}ᶜ :=
          infinitePi_pi _ fun i _ => (measurableSet_singleton _).compl
      _ ≤ ∏ _i ∈ range k, ENNReal.ofReal (1 - 1 / ((K : ℝ) + 1)) := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [prob_compl_eq_one_sub (measurableSet_singleton _), uni, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : ((n i : ℕ) : ℝ) ≤ K := by exact_mod_cast hK i
          linarith [one_div_le_one_div_of_le (show (0 : ℝ) < n i + 1 by positivity) (show (n i : ℝ) + 1 ≤ K + 1 by linarith)]
      _ = _ := by
          have : 1 / ((K : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) K]
          rw [prod_const, card_range, ENNReal.ofReal_pow (by linarith)]
  have lim : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal ((1 - 1 / ((K : ℝ) + 1)) ^ k)) Filter.atTop (nhds 0) := by
    have h1 : 1 / ((K : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) K]
    have h2 : 0 < 1 / ((K : ℝ) + 1) := by positivity
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith : 1 - 1 / ((K : ℝ) + 1) < 1))
  exact le_antisymm (ge_of_tendsto' lim bd) zero_le

/-- "In the end" needs the number of copies to stay bounded.  If it at least doubles each time, `2^(i+2) - 1` copies in attempt `i`, the same
examiner opens a dangerous candidate with chance at most one half over an endless climb. -/
theorem uncapped_growing (u : ∀ i, Fin (2 ^ (i + 2) - 1 + 1)) : lots (fun i => 2 ^ (i + 2) - 1) {l | ∃ i, l i = u i} ≤ 1 / 2 := by
  have e : {l : ∀ i, Fin (2 ^ (i + 2) - 1 + 1) | ∃ i, l i = u i} = ⋃ i, (fun l : ∀ i, Fin (2 ^ (i + 2) - 1 + 1) => l i) ⁻¹' {u i} := by
    ext; simp
  have one : ∀ i, lots (fun i => 2 ^ (i + 2) - 1) ((fun l : ∀ i, Fin (2 ^ (i + 2) - 1 + 1) => l i) ⁻¹' {u i})
      = ENNReal.ofReal (1 / 4 * (1 / 2) ^ i) := fun i => by
    rw [lots, (measurePreserving_eval_infinitePi (fun i => uniformOn (Set.univ : Set (Fin (2 ^ (i + 2) - 1 + 1)))) i).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet, uni]
    congr 1
    have : ((2 ^ (i + 2) - 1 : ℕ) : ℝ) = 2 ^ (i + 2) - 1 := by rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    rw [this, sub_add_cancel, pow_add, one_div_pow]; field_simp; norm_num
  rw [e]
  refine (measure_iUnion_le _).trans ?_
  simp_rw [one]
  have hs := hasSum_geometric_two.mul_left (1 / 4 : ℝ)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs.summable, hs.tsum_eq]
  rw [show (1 / 4 * 2 : ℝ) = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-! ## Strikes at `S/2`, `S/6`, `S/12`, … -/

/-- The first `k` strikes cost `S (1 - 1/(k+1))` together, so less than `S`, and what is left pays for the next. -/
theorem strikes_telescope (S : ℝ) (k : ℕ) :
    ∑ i ∈ range k, S / ((i + 1) * (i + 2)) = S * (1 - 1 / (k + 1)) ∧
      S / ((k + 1) * (k + 2)) = S * (1 - 1 / (k + 2)) - S * (1 - 1 / (k + 1)) := by
  constructor
  · induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
  · field_simp; ring

end Gate.Section7
