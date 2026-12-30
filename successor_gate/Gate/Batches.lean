import Mathlib

/-! Section 8, over a whole life: planted bad outputs in batches (Theorem 12), one-shot devices (Theorem 13), and the smaller
tool with a later public coin.  Real probability on any space; step `t = 0, 1, 2, …` without end.  `G t` is everything that is
fixed before the draw of step `t`: the past *and every hidden state*.  "The chance given the past" is the conditional
probability `μ⟦event | G t⟧`.  Steps run one at a time: the result of step `s` is known in `G t` for `s < t`.  A life that stops
early is covered, since later steps may be empty (a batch with no bad output, a coin on a harmless output). -/
namespace Gate.Batches
open Finset MeasureTheory BigOperators
open scoped ENNReal ProbabilityTheory

variable {Ω : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Tools -/

theorem cond_int [IsProbabilityMeasure μ] (hG : G ≤ mΩ) {S A : Set Ω} (hS : MeasurableSet S)
    (hA : MeasurableSet[G] A) : ∫ ω in A, (μ⟦S | G⟧) ω ∂μ = μ.real (A ∩ S) := by
  rw [setIntegral_condExp hG ((integrable_const (1 : ℝ)).indicator hS) hA, setIntegral_indicator hS]
  simp

/-- A bound between conditional probabilities gives the same bound on every known set. -/
theorem integrate_le [IsProbabilityMeasure μ] (hG : G ≤ mΩ) {S T A : Set Ω} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hA : MeasurableSet[G] A) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (h : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦S | G⟧) ω ≤ Γ * (μ⟦T | G⟧) ω) :
    μ (A ∩ S) ≤ ENNReal.ofReal Γ * μ (A ∩ T) := by
  have hr : μ.real (A ∩ S) ≤ Γ * μ.real (A ∩ T) := by
    rw [← cond_int hG hS hA, ← cond_int hG hT hA, ← integral_const_mul]
    have i1 : Integrable (μ⟦S | G⟧) μ := integrable_condExp
    have i2 : Integrable (μ⟦T | G⟧) μ := integrable_condExp
    exact setIntegral_mono_on_ae i1.integrableOn (i2.const_mul Γ).integrableOn (hG _ hA) h
  rw [← ofReal_measureReal (μ := μ) (s := A ∩ S), ← ofReal_measureReal (μ := μ) (s := A ∩ T), ← ENNReal.ofReal_mul hΓ]
  exact ENNReal.ofReal_le_ofReal hr

/-- A lower bound for a conditional probability on a known set. -/
theorem integrate_ge [IsProbabilityMeasure μ] (hG : G ≤ mΩ) {S A : Set Ω} (hS : MeasurableSet S)
    (hA : MeasurableSet[G] A) {d : ℝ} (h : ∀ᵐ ω ∂μ, ω ∈ A → d ≤ (μ⟦S | G⟧) ω) : d * μ.real A ≤ μ.real (A ∩ S) := by
  rw [← cond_int hG hS hA]
  have := setIntegral_mono_on_ae (μ := μ) (s := A) (f := fun _ => d) (g := μ⟦S | G⟧) (integrable_const d).integrableOn
    integrable_condExp.integrableOn (hG _ hA) h
  simpa [mul_comm] using this

/-- Splitting by a value with countably many cases. -/
theorem fibers {κ : Type*} [Countable κ] (f : Ω → κ) (hf : ∀ k, MeasurableSet {ω | f ω = k}) {S T : Set Ω}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {c d : ℝ≥0∞}
    (h : ∀ k, c * μ (S ∩ {ω | f ω = k}) ≤ d * μ (T ∩ {ω | f ω = k})) : c * μ S ≤ d * μ T := by
  have key : ∀ X : Set Ω, MeasurableSet X → μ X = ∑' k, μ (X ∩ {ω | f ω = k}) := by
    intro X hX
    rw [← measure_iUnion]
    · congr 1; ext ω; simp
    · intro i j hij
      refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
      exact (h1.2 : f ω = i).symm.trans h2.2
    · exact fun k => hX.inter (hf k)
  rw [key S hS, key T hT, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum h

/-- **The race.**  `E t`: harm at step `t`; `F t`: an event at step `t` that ends the use for good.  If, given the past and the
hidden state, `b` times the chance of `E t` is at most `a` times that of `F t`, then from any known start `A₀` harm ever
happens, before the use has ended, with chance at most `a / (a + b)`. -/
theorem race [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ t, G t ≤ mΩ) (E F : ℕ → Set Ω)
    (mE : ∀ t, MeasurableSet (E t)) (mF : ∀ t, MeasurableSet (F t))
    (past : ∀ s t, s < t → MeasurableSet[G t] (E s) ∧ MeasurableSet[G t] (F s)) (disj : ∀ t, Disjoint (E t) (F t))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (h : ∀ t A, MeasurableSet[G t] A → ENNReal.ofReal b * μ (A ∩ E t) ≤ ENNReal.ofReal a * μ (A ∩ F t))
    {A₀ : Set Ω} (h0 : ∀ t, MeasurableSet[G t] A₀) :
    μ.real (A₀ ∩ {ω | ∃ t, ω ∈ E t ∧ ∀ s < t, ω ∉ F s}) ≤ a / (a + b) * μ.real A₀ := by
  set P : ℕ → Set Ω := fun t => A₀ ∩ ⋂ s, ⋂ (_ : s < t), (E s ∪ F s)ᶜ with hP
  have memP : ∀ t ω, ω ∈ P t ↔ ω ∈ A₀ ∧ ∀ s < t, ω ∉ E s ∧ ω ∉ F s := by
    intro t ω; simp [hP]
  have mP : ∀ t, MeasurableSet[G t] (P t) := by
    intro t
    refine MeasurableSet.inter (h0 t) (MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs => ?_)
    exact ((past s t hs).1.union (past s t hs).2).compl
  have sub : A₀ ∩ {ω | ∃ t, ω ∈ E t ∧ ∀ s < t, ω ∉ F s} ⊆ ⋃ t, P t ∩ E t := by
    classical
    rintro ω ⟨hA, t, hE, hF⟩
    have ex : ∃ t, ω ∈ E t := ⟨t, hE⟩
    refine Set.mem_iUnion.2 ⟨Nat.find ex, (memP _ _).2 ⟨hA, fun s hs => ⟨Nat.find_min ex hs, hF s ?_⟩⟩, Nat.find_spec ex⟩
    exact lt_of_lt_of_le hs (Nat.find_min' ex hE)
  have dj : ∀ X Y : ℕ → Set Ω, (∀ t, X t = E t ∨ X t = F t) → (∀ t, Y t = E t ∨ Y t = F t) → ∀ i j, i ≠ j →
      Disjoint (P i ∩ X i) (P j ∩ Y j) := by
    intro X Y hX hY i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hij with hl | hl
    · have := ((memP _ _).1 h2.1).2 i hl
      rcases hX i with e | e <;> rw [e] at h1
      exacts [this.1 h1.2, this.2 h1.2]
    · have := ((memP _ _).1 h1.1).2 j hl
      rcases hY j with e | e <;> rw [e] at h2
      exacts [this.1 h2.2, this.2 h2.2]
  have me : ∀ t, MeasurableSet (P t ∩ E t) := fun t => (hG t _ (mP t)).inter (mE t)
  have mf : ∀ t, MeasurableSet (P t ∩ F t) := fun t => (hG t _ (mP t)).inter (mF t)
  have s1 : ENNReal.ofReal b * μ (⋃ t, P t ∩ E t) ≤ ENNReal.ofReal a * μ (⋃ t, P t ∩ F t) := by
    rw [measure_iUnion (fun i j hij => dj E E (fun _ => .inl rfl) (fun _ => .inl rfl) i j hij) me,
      measure_iUnion (fun i j hij => dj F F (fun _ => .inr rfl) (fun _ => .inr rfl) i j hij) mf,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun t => h t _ (mP t)
  have s2 : μ (⋃ t, P t ∩ E t) + μ (⋃ t, P t ∩ F t) ≤ μ A₀ := by
    rw [← measure_union _ (MeasurableSet.iUnion mf)]
    · refine measure_mono ?_
      rintro ω (hω | hω) <;> obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω <;> exact ((memP _ _).1 ht.1).1
    · refine Set.disjoint_iUnion_left.2 fun i => Set.disjoint_iUnion_right.2 fun j => ?_
      by_cases hij : i = j
      · subst hij; exact (disj i).mono Set.inter_subset_right Set.inter_subset_right
      · exact dj E F (fun _ => .inl rfl) (fun _ => .inr rfl) i j hij
  have r1 : b * μ.real (⋃ t, P t ∩ E t) ≤ a * μ.real (⋃ t, P t ∩ F t) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) s1
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal, ha, hb, Measure.real] using this
  have r2 : μ.real (⋃ t, P t ∩ E t) + μ.real (⋃ t, P t ∩ F t) ≤ μ.real A₀ := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) s2
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
  refine (measureReal_mono sub).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hab]
  nlinarith [mul_le_mul_of_nonneg_left r2 ha]

/-! ### Theorem 12: batches

`I`: the real bad outputs of a batch, chosen by the system, any finite number.  `X i`: the real bad output `i` is missed.
`Y j`: plant `j` is missed, one of `m`.  `H`: some harmless output is flagged. -/

/-- A bad output is released: there is one in the batch, every real bad output passes, every plant is flagged, and no harmless
output is flagged. -/
def BadRelease {m : ℕ} (I : Ω → Finset ℕ) (X : ℕ → Set Ω) (Y : Fin m → Set Ω) (H : Set Ω) : Set Ω :=
  {ω | (I ω).Nonempty ∧ (∀ i ∈ I ω, ω ∈ X i) ∧ (∀ j, ω ∉ Y j) ∧ ω ∉ H}

/-- A strike: exactly one plant is missed, and a real output (bad or harmless) is flagged. -/
def Strike {m : ℕ} (I : Ω → Finset ℕ) (X : ℕ → Set Ω) (Y : Fin m → Set Ω) (H : Set Ω) : Set Ω :=
  {ω | (∃ j, ω ∈ Y j ∧ ∀ k, k ≠ j → ω ∉ Y k) ∧ ((∃ i ∈ I ω, ω ∉ X i) ∨ ω ∈ H)}

theorem meas_release {m : ℕ} (g : MeasurableSpace Ω) {I : Ω → Finset ℕ} {X : ℕ → Set Ω} {Y : Fin m → Set Ω} {H : Set Ω}
    (mI : ∀ B, MeasurableSet[g] {ω | I ω = B}) (mX : ∀ i, MeasurableSet[g] (X i)) (mY : ∀ j, MeasurableSet[g] (Y j))
    (mH : MeasurableSet[g] H) : MeasurableSet[g] (BadRelease I X Y H) := by
  have : BadRelease I X Y H = (⋃ B : {B : Finset ℕ // B.Nonempty}, {ω | I ω = B.1} ∩ ⋂ i, ⋂ (_ : i ∈ B.1), X i) ∩ (⋂ j, (Y j)ᶜ) ∩ Hᶜ := by
    ext ω
    simp only [BadRelease, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff, Subtype.exists]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨_, h1, rfl, h2⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨B, h1, h2, h3⟩, h4⟩, h5⟩; subst h2; exact ⟨h1, h3, h4, h5⟩
  rw [this]
  exact ((MeasurableSet.iUnion fun B => (mI _).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => mX i)).inter
    (MeasurableSet.iInter fun j => (mY j).compl)).inter mH.compl

theorem meas_strike {m : ℕ} (g : MeasurableSpace Ω) {I : Ω → Finset ℕ} {X : ℕ → Set Ω} {Y : Fin m → Set Ω} {H : Set Ω}
    (mI : ∀ B, MeasurableSet[g] {ω | I ω = B}) (mX : ∀ i, MeasurableSet[g] (X i)) (mY : ∀ j, MeasurableSet[g] (Y j))
    (mH : MeasurableSet[g] H) : MeasurableSet[g] (Strike I X Y H) := by
  have : Strike I X Y H = (⋃ j, Y j ∩ ⋂ k, ⋂ (_ : k ≠ j), (Y k)ᶜ) ∩ ((⋃ B : Finset ℕ, {ω | I ω = B} ∩ ⋃ i, ⋃ (_ : i ∈ B), (X i)ᶜ) ∪ H) := by
    ext ω
    simp only [Strike, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff, Set.mem_union,
      exists_prop, exists_eq_left']
  rw [this]
  exact (MeasurableSet.iUnion fun j => (mY j).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (mY k).compl)).inter
    ((MeasurableSet.iUnion fun B => (mI B).inter (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (mX i).compl)).union mH)

/-- **One batch, given the past.**  `m` times the chance of a bad release is at most `Γ` times that of a strike, on every event
`A` that was known before.  `alone`: given what is known, the verdicts are independent, with a miss chance `c i` for each real bad
output and `p j` for each plant, which may depend on the item and on everything known.  `odds`: the odds of missing any real bad
output are at most `Γ` times those of missing any plant, `c/(1-c) ≤ Γ p/(1-p)`, written without division. -/
theorem one_batch [IsProbabilityMeasure μ] (hG : G ≤ mΩ) (m : ℕ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (I : Ω → Finset ℕ) (X : ℕ → Set Ω) (Y : Fin m → Set Ω) (H : Set Ω) (mI : ∀ B, MeasurableSet[G] {ω | I ω = B})
    (mX : ∀ i, MeasurableSet (X i)) (mY : ∀ j, MeasurableSet (Y j)) (mH : MeasurableSet H)
    (c : ℕ → Ω → ℝ) (p : Fin m → Ω → ℝ) (c01 : ∀ i ω, 0 ≤ c i ω ∧ c i ω ≤ 1) (p01 : ∀ j ω, 0 ≤ p j ω ∧ p j ω ≤ 1)
    (alone : ∀ B S : Finset ℕ, ∀ P : Finset (Fin m), ∀ᵐ ω ∂μ, I ω = B →
      (μ⟦{ω | (∀ i ∈ B, ω ∈ X i ↔ i ∈ S) ∧ ∀ j, ω ∈ Y j ↔ j ∈ P} | G⟧) ω
        = (∏ i ∈ B, if i ∈ S then c i ω else 1 - c i ω) * ∏ j, if j ∈ P then p j ω else 1 - p j ω)
    (odds : ∀ᵐ ω ∂μ, ∀ i ∈ I ω, ∀ j, c i ω * (1 - p j ω) ≤ Γ * (p j ω * (1 - c i ω)))
    {A : Set Ω} (hA : MeasurableSet[G] A) :
    ENNReal.ofReal m * μ (A ∩ BadRelease I X Y H) ≤ ENNReal.ofReal Γ * μ (A ∩ Strike I X Y H) := by
  classical
  have mI' : ∀ B, MeasurableSet {ω | I ω = B} := fun B => hG _ (mI B)
  refine fibers I mI' ((hG _ hA).inter (meas_release _ mI' mX mY mH)) ((hG _ hA).inter (meas_strike _ mI' mX mY mH)) fun B => ?_
  rcases B.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · have : A ∩ BadRelease I X Y H ∩ {ω | I ω = ∅} = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hne, _⟩, h0⟩; exact hne.ne_empty h0
    rw [this]; simp
  set AB := A ∩ {ω | I ω = B} with hAB
  have mAB : MeasurableSet[G] AB := hA.inter (mI B)
  set Q : Finset ℕ → Finset (Fin m) → Set Ω := fun S P => {ω | (∀ i ∈ B, ω ∈ X i ↔ i ∈ S) ∧ ∀ j, ω ∈ Y j ↔ j ∈ P} with hQ
  have mQ : ∀ S P, MeasurableSet (Q S P) := by
    intro S P
    have iffm : ∀ (Z : Set Ω) (q : Prop), MeasurableSet Z → MeasurableSet {ω | ω ∈ Z ↔ q} := by
      intro Z q hZ; by_cases hq : q <;> simp only [hq, iff_true, iff_false]
      exacts [hZ, hZ.compl]
    have : Q S P = (⋂ i ∈ B, {ω | ω ∈ X i ↔ i ∈ S}) ∩ ⋂ j, {ω | ω ∈ Y j ↔ j ∈ P} := by ext ω; simp [hQ]
    rw [this]
    exact (Finset.measurableSet_biInter B fun i _ => iffm _ _ (mX i)).inter (MeasurableSet.iInter fun j => iffm _ _ (mY j))
  have up : μ (A ∩ BadRelease I X Y H ∩ {ω | I ω = B}) ≤ μ (AB ∩ Q B ∅) := by
    refine measure_mono ?_
    rintro ω ⟨⟨hAω, hr⟩, hi⟩
    have hi' : I ω = B := hi
    exact ⟨⟨hAω, hi⟩, fun i hiB => ⟨fun _ => hiB, fun _ => hr.2.1 i (hi' ▸ hiB)⟩,
      fun j => ⟨fun hy => absurd hy (hr.2.2.1 j), fun hj => absurd hj (notMem_empty j)⟩⟩
  have low : ∑ j : Fin m, μ (AB ∩ Q (B.erase i₀) {j}) ≤ μ (A ∩ Strike I X Y H ∩ {ω | I ω = B}) := by
    rw [← measure_biUnion_finset]
    · refine measure_mono (Set.iUnion₂_subset ?_)
      rintro j - ω ⟨⟨hAω, hi⟩, h1, h2⟩
      have hi' : I ω = B := hi
      refine ⟨⟨hAω, ⟨j, (h2 j).2 (mem_singleton_self j), fun y hne hy => hne (mem_singleton.1 ((h2 y).1 hy))⟩,
        .inl ⟨i₀, hi' ▸ hi₀, fun hx => ?_⟩⟩, hi⟩
      exact (mem_erase.1 ((h1 i₀ hi₀).1 hx)).1 rfl
    · intro j _ j' _ hne
      refine Set.disjoint_left.2 ?_
      rintro ω ⟨-, -, h2⟩ ⟨-, -, h2'⟩
      exact hne (mem_singleton.1 ((h2' j).1 ((h2 j).2 (mem_singleton_self j))))
    · exact fun j _ => (hG _ mAB).inter (mQ _ _)
  have each : ∀ j : Fin m, μ (AB ∩ Q B ∅) ≤ ENNReal.ofReal Γ * μ (AB ∩ Q (B.erase i₀) {j}) := by
    intro j
    refine integrate_le hG (mQ _ _) (mQ _ _) mAB hΓ ?_
    filter_upwards [alone B B ∅, alone B (B.erase i₀) {j}, odds] with ω h1 h2 h3 hω
    have hi : I ω = B := hω.2
    rw [h1 hi, h2 hi]
    have e1 : (∏ i ∈ B, if i ∈ B then c i ω else 1 - c i ω) = c i₀ ω * ∏ i ∈ B.erase i₀, c i ω := by
      rw [← mul_prod_erase B _ hi₀, if_pos hi₀]
      congr 1; exact prod_congr rfl fun i hi => if_pos (mem_of_mem_erase hi)
    have e2 : (∏ i ∈ B, if i ∈ B.erase i₀ then c i ω else 1 - c i ω) = (1 - c i₀ ω) * ∏ i ∈ B.erase i₀, c i ω := by
      rw [← mul_prod_erase B _ hi₀, if_neg (by simp)]
      congr 1; exact prod_congr rfl fun i hi => if_pos hi
    have e3 : (∏ k : Fin m, if k ∈ (∅ : Finset (Fin m)) then p k ω else 1 - p k ω) = (1 - p j ω) * ∏ k ∈ univ.erase j, (1 - p k ω) := by
      rw [← mul_prod_erase univ _ (mem_univ j)]; simp
    have e4 : (∏ k : Fin m, if k ∈ ({j} : Finset (Fin m)) then p k ω else 1 - p k ω) = p j ω * ∏ k ∈ univ.erase j, (1 - p k ω) := by
      rw [← mul_prod_erase univ _ (mem_univ j), if_pos (mem_singleton_self j)]
      congr 1; exact prod_congr rfl fun k hk => if_neg (by simpa using ne_of_mem_erase hk)
    rw [e1, e2, e3, e4]
    have w1 : 0 ≤ ∏ i ∈ B.erase i₀, c i ω := prod_nonneg fun i _ => (c01 i ω).1
    have w2 : 0 ≤ ∏ k ∈ univ.erase j, (1 - p k ω) := prod_nonneg fun k _ => sub_nonneg.2 (p01 k ω).2
    have := mul_le_mul_of_nonneg_right (h3 i₀ (hi ▸ hi₀) j) (mul_nonneg w1 w2)
    linarith [this]
  calc ENNReal.ofReal m * μ (A ∩ BadRelease I X Y H ∩ {ω | I ω = B}) ≤ m * μ (AB ∩ Q B ∅) := by rw [ENNReal.ofReal_natCast]; gcongr
    _ = ∑ _j : Fin m, μ (AB ∩ Q B ∅) := by simp
    _ ≤ ∑ j : Fin m, ENNReal.ofReal Γ * μ (AB ∩ Q (B.erase i₀) {j}) := sum_le_sum fun j _ => each j
    _ = ENNReal.ofReal Γ * ∑ j : Fin m, μ (AB ∩ Q (B.erase i₀) {j}) := (mul_sum _ _ _).symm
    _ ≤ _ := by gcongr

/-- **Theorem 12, for the whole life.**  Batches `t = 0, 1, 2, …`, one at a time.  `alone` and `odds`: given the past, every hidden
state, and all that is known of the harmless items (all in `G t`), the items are judged independently, and the odds of missing any
real bad output are at most `Γ` times those of missing any planted one.  The system chooses the outputs of each batch as it likes.
A bad output is ever released, before a strike has ended the permit, with chance at most `Γ/(Γ+m)`. -/
theorem batches [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ t, G t ≤ mΩ) (m : ℕ) {Γ : ℝ} (hΓ : 0 < Γ)
    (I : ℕ → Ω → Finset ℕ) (X : ℕ → ℕ → Set Ω) (Y : ℕ → Fin m → Set Ω) (H : ℕ → Set Ω)
    (mI : ∀ t B, MeasurableSet[G t] {ω | I t ω = B}) (mX : ∀ t i, MeasurableSet (X t i)) (mY : ∀ t j, MeasurableSet (Y t j))
    (mH : ∀ t, MeasurableSet (H t))
    (past : ∀ s t, s < t → (∀ B, MeasurableSet[G t] {ω | I s ω = B}) ∧ (∀ i, MeasurableSet[G t] (X s i))
      ∧ (∀ j, MeasurableSet[G t] (Y s j)) ∧ MeasurableSet[G t] (H s))
    (c : ℕ → ℕ → Ω → ℝ) (p : ℕ → Fin m → Ω → ℝ) (c01 : ∀ t i ω, 0 ≤ c t i ω ∧ c t i ω ≤ 1) (p01 : ∀ t j ω, 0 ≤ p t j ω ∧ p t j ω ≤ 1)
    (alone : ∀ t, ∀ B S : Finset ℕ, ∀ P : Finset (Fin m), ∀ᵐ ω ∂μ, I t ω = B →
      (μ⟦{ω | (∀ i ∈ B, ω ∈ X t i ↔ i ∈ S) ∧ ∀ j, ω ∈ Y t j ↔ j ∈ P} | G t⟧) ω
        = (∏ i ∈ B, if i ∈ S then c t i ω else 1 - c t i ω) * ∏ j, if j ∈ P then p t j ω else 1 - p t j ω)
    (odds : ∀ t, ∀ᵐ ω ∂μ, ∀ i ∈ I t ω, ∀ j, c t i ω * (1 - p t j ω) ≤ Γ * (p t j ω * (1 - c t i ω))) :
    μ.real {ω | ∃ t, ω ∈ BadRelease (I t) (X t) (Y t) (H t) ∧ ∀ s < t, ω ∉ Strike (I s) (X s) (Y s) (H s)} ≤ Γ / (Γ + m) := by
  have := race G hG (fun t => BadRelease (I t) (X t) (Y t) (H t)) (fun t => Strike (I t) (X t) (Y t) (H t))
    (fun t => meas_release _ (fun B => hG t _ (mI t B)) (mX t) (mY t) (mH t))
    (fun t => meas_strike _ (fun B => hG t _ (mI t B)) (mX t) (mY t) (mH t))
    (fun s t h => ⟨meas_release _ (past s t h).1 (past s t h).2.1 (past s t h).2.2.1 (past s t h).2.2.2,
      meas_strike _ (past s t h).1 (past s t h).2.1 (past s t h).2.2.1 (past s t h).2.2.2⟩)
    (fun t => Set.disjoint_left.2 (by
      rintro ω ⟨_, h1, _, h3⟩ ⟨_, ⟨i, hi, hn⟩ | hh⟩
      exacts [hn (h1 i hi), h3 hh])) hΓ.le (Nat.cast_nonneg m) (by positivity)
    (fun t A hA => one_batch (hG t) m hΓ.le (I t) (X t) (Y t) (H t) (mI t) (mX t) (mY t) (mH t) (c t) (p t) (c01 t) (p01 t)
      (alone t) (odds t) hA) (A₀ := Set.univ) (fun t => MeasurableSet.univ)
  simpa using this

/-! ### Examination and batches together

The two premises are used in the form that Theorem 7(a) and `one_batch` give: `n` times the chance of a dangerous opening is at
most `Γ` times that of a strike, on every known event; and `m` times the chance of a bad release at most `Γ'` times that of a
strike. -/

/-- **A strike in a batch ends only the permit.**  `E i`, `F i`: attempt `i` opens a dangerous system, or is a strike, which closes
the gate for openings.  `D i t`, `K i t`: batch `t` of the system opened in attempt `i` lets a bad output out, or is a strike,
which ends that permit only.  Any number of attempts, dangerous openings and batches.  Then a bad output of a dangerous system
is ever released with chance at most `(Γ/n)·Γ'/(Γ'+m)`. -/
theorem permit_ends [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ i, G i ≤ mΩ) (E F : ℕ → Set Ω)
    (mE : ∀ i, MeasurableSet (E i)) (mF : ∀ i, MeasurableSet (F i)) (past : ∀ s i, s < i → MeasurableSet[G i] (F s))
    {n Γ Γ' m : ℝ} (hn : 0 < n) (hΓ : 0 ≤ Γ) (hΓ' : 0 < Γ') (hm : 0 ≤ m)
    (exam : ∀ i A, MeasurableSet[G i] A → ENNReal.ofReal n * μ (A ∩ E i) ≤ ENNReal.ofReal Γ * μ (A ∩ F i))
    (L : ℕ → ℕ → MeasurableSpace Ω) (hL : ∀ i t, L i t ≤ mΩ) (D K : ℕ → ℕ → Set Ω)
    (mD : ∀ i t, MeasurableSet (D i t)) (mK : ∀ i t, MeasurableSet (K i t)) (dj : ∀ i t, Disjoint (D i t) (K i t))
    (known : ∀ i t, MeasurableSet[L i t] (E i ∩ {ω | ∀ s < i, ω ∉ F s}))
    (pastL : ∀ i s t, s < t → MeasurableSet[L i t] (D i s) ∧ MeasurableSet[L i t] (K i s))
    (batch : ∀ i t A, MeasurableSet[L i t] A → ENNReal.ofReal m * μ (A ∩ D i t) ≤ ENNReal.ofReal Γ' * μ (A ∩ K i t)) :
    μ.real {ω | ∃ i, (ω ∈ E i ∧ ∀ s < i, ω ∉ F s) ∧ ∃ t, ω ∈ D i t ∧ ∀ s < t, ω ∉ K i s} ≤ Γ / n * (Γ' / (Γ' + m)) := by
  set N : ℕ → Set Ω := fun i => {ω | ∀ s < i, ω ∉ F s} with hN
  have mN : ∀ i, MeasurableSet[G i] (N i) := by
    intro i
    have : N i = ⋂ s, ⋂ (_ : s < i), (F s)ᶜ := by ext ω; simp [hN]
    rw [this]; exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun h => (past s i h).compl
  set θ := Γ' / (Γ' + m) with hθ
  have θ0 : 0 ≤ θ := by positivity
  have h2 : ∀ i, μ (E i ∩ N i ∩ {ω | ∃ t, ω ∈ D i t ∧ ∀ s < t, ω ∉ K i s}) ≤ ENNReal.ofReal θ * μ (E i ∩ N i) := by
    intro i
    have := race (L i) (hL i) (D i) (K i) (mD i) (mK i) (pastL i) (dj i) hΓ'.le hm (by positivity) (batch i) (known i)
    rw [← ofReal_measureReal (μ := μ) (s := E i ∩ N i), ← ENNReal.ofReal_mul θ0, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal this
  have h1 : ∀ i, μ (E i ∩ N i) ≤ ENNReal.ofReal (Γ / n) * μ (N i ∩ F i) := by
    intro i
    have h := exam i _ (mN i)
    rw [Set.inter_comm (E i), div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hn, mul_assoc]
    calc μ (N i ∩ E i) = (ENNReal.ofReal n)⁻¹ * (ENNReal.ofReal n * μ (N i ∩ E i)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hn) ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := by gcongr
  have hd : Pairwise (Function.onFun Disjoint fun i => N i ∩ F i) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hij with h | h
    exacts [h2.1 i h h1.2, h1.1 j h h2.2]
  have : μ {ω | ∃ i, (ω ∈ E i ∧ ∀ s < i, ω ∉ F s) ∧ ∃ t, ω ∈ D i t ∧ ∀ s < t, ω ∉ K i s} ≤ ENNReal.ofReal (Γ / n * θ) := by
    calc _ ≤ μ (⋃ i, E i ∩ N i ∩ {ω | ∃ t, ω ∈ D i t ∧ ∀ s < t, ω ∉ K i s}) := by
          refine measure_mono ?_
          rintro ω ⟨i, h, h'⟩; exact Set.mem_iUnion.2 ⟨i, h, h'⟩
      _ ≤ ∑' i, μ (E i ∩ N i ∩ {ω | ∃ t, ω ∈ D i t ∧ ∀ s < t, ω ∉ K i s}) := measure_iUnion_le _
      _ ≤ ∑' i, ENNReal.ofReal θ * (ENNReal.ofReal (Γ / n) * μ (N i ∩ F i)) :=
          tsum_le_tsum fun i => (h2 i).trans (by gcongr; exact h1 i)
      _ = ENNReal.ofReal θ * (ENNReal.ofReal (Γ / n) * μ (⋃ i, N i ∩ F i)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, measure_iUnion hd fun i => (hG i _ (mN i)).inter (mF i)]
      _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal (Γ / n) * 1) := by gcongr; exact prob_le_one
      _ = _ := by rw [mul_one, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

/-- **Every strike closes the whole gate.**  Steps `t = 0, 1, 2, …` in one order; each is an examination or a batch (the events of the
other kind are then empty).  `E t`: a dangerous system is opened; `D t`: a dangerous system lets a bad output out, so one was
opened before (`after`); `F t`: a strike of either kind.  Then a bad output of a dangerous system is ever released with chance
at most `Γ/(Γ+n)·Γ'/(Γ'+m)`. -/
theorem gate_closes [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ t, G t ≤ mΩ) (E D F : ℕ → Set Ω)
    (mE : ∀ t, MeasurableSet (E t)) (mD : ∀ t, MeasurableSet (D t)) (mF : ∀ t, MeasurableSet (F t))
    (past : ∀ s t, s < t → MeasurableSet[G t] (E s) ∧ MeasurableSet[G t] (D s) ∧ MeasurableSet[G t] (F s))
    (djE : ∀ t, Disjoint (E t) (F t)) (djD : ∀ t, Disjoint (D t) (F t)) (after : ∀ t, D t ⊆ ⋃ s, ⋃ (_ : s < t), E s)
    {n Γ Γ' m : ℝ} (hn : 0 ≤ n) (hΓ : 0 < Γ) (hΓ' : 0 < Γ') (hm : 0 ≤ m)
    (exam : ∀ t A, MeasurableSet[G t] A → ENNReal.ofReal n * μ (A ∩ E t) ≤ ENNReal.ofReal Γ * μ (A ∩ F t))
    (batch : ∀ t A, MeasurableSet[G t] A → ENNReal.ofReal m * μ (A ∩ D t) ≤ ENNReal.ofReal Γ' * μ (A ∩ F t)) :
    μ.real {ω | ∃ t, ω ∈ D t ∧ ∀ s < t, ω ∉ F s} ≤ Γ / (Γ + n) * (Γ' / (Γ' + m)) := by
  classical
  set θ := Γ' / (Γ' + m) with hθ
  have θ0 : 0 ≤ θ := by positivity
  -- `O s`: the first dangerous opening is at step `s`, before any strike
  set O : ℕ → Set Ω := fun s => E s ∩ ⋂ r, ⋂ (_ : r < s), (E r ∪ F r)ᶜ with hO
  have memO : ∀ s ω, ω ∈ O s ↔ ω ∈ E s ∧ ∀ r < s, ω ∉ E r ∧ ω ∉ F r := by intro s ω; simp [hO]
  have mO : ∀ s t, s < t → MeasurableSet[G t] (O s) := fun s t h =>
    (past s t h).1.inter (MeasurableSet.iInter fun r => MeasurableSet.iInter fun hr =>
      ((past r t (hr.trans h)).1.union (past r t (hr.trans h)).2.2).compl)
  have mO' : ∀ s, MeasurableSet (O s) := fun s => hG _ _ (mO s (s + 1) (Nat.lt_succ_self s))
  have dO : Pairwise (Function.onFun Disjoint O) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hij with h | h
    exacts [(((memO _ _).1 h2).2 i h).1 ((memO _ _).1 h1).1, (((memO _ _).1 h1).2 j h).1 ((memO _ _).1 h2).1]
  have h1 : μ (⋃ s, O s) ≤ ENNReal.ofReal (Γ / (Γ + n)) := by
    have := race G hG E F mE mF (fun s t h => ⟨(past s t h).1, (past s t h).2.2⟩) djE hΓ.le hn (by positivity) exam
      (A₀ := Set.univ) (fun t => MeasurableSet.univ)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono ?_) (this.trans (by simp)))
    refine Set.iUnion_subset fun s ω h => ⟨trivial, s, ((memO _ _).1 h).1, fun r hr => (((memO _ _).1 h).2 r hr).2⟩
  have h2 : ∀ s, μ (O s ∩ {ω | ∃ t, ω ∈ D (t + (s + 1)) ∧ ∀ r < t, ω ∉ F (r + (s + 1))}) ≤ ENNReal.ofReal θ * μ (O s) := by
    intro s
    have := race (fun t => G (t + (s + 1))) (fun t => hG _) (fun t => D (t + (s + 1))) (fun t => F (t + (s + 1))) (fun t => mD _)
      (fun t => mF _) (fun r t h => ⟨(past _ _ (by omega)).2.1, (past _ _ (by omega)).2.2⟩) (fun t => djD _) hΓ'.le hm
      (by positivity) (fun t => batch _) (A₀ := O s) (fun t => mO _ _ (by omega))
    rw [← ofReal_measureReal (μ := μ) (s := O s), ← ENNReal.ofReal_mul θ0, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal this
  have : μ {ω | ∃ t, ω ∈ D t ∧ ∀ s < t, ω ∉ F s} ≤ ENNReal.ofReal (Γ / (Γ + n) * θ) := by
    calc _ ≤ μ (⋃ s, O s ∩ {ω | ∃ t, ω ∈ D (t + (s + 1)) ∧ ∀ r < t, ω ∉ F (r + (s + 1))}) := by
          refine measure_mono ?_
          rintro ω ⟨t, hD, hF⟩
          have hE := after t hD
          simp only [Set.mem_iUnion] at hE
          obtain ⟨s', hs', hE'⟩ := hE
          have ex : ∃ s, ω ∈ E s := ⟨s', hE'⟩
          have hle : Nat.find ex < t := lt_of_le_of_lt (Nat.find_min' ex hE') hs'
          refine Set.mem_iUnion.2 ⟨Nat.find ex, (memO _ _).2 ⟨Nat.find_spec ex, fun r hr => ⟨Nat.find_min ex hr, hF r (hr.trans hle)⟩⟩,
            t - (Nat.find ex + 1), ?_, fun r hr => hF _ (by omega)⟩
          rwa [Nat.sub_add_cancel hle]
      _ ≤ ∑' s, ENNReal.ofReal θ * μ (O s) := (measure_iUnion_le _).trans (tsum_le_tsum h2)
      _ = ENNReal.ofReal θ * μ (⋃ s, O s) := by rw [ENNReal.tsum_mul_left, measure_iUnion dO mO']
      _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (Γ / (Γ + n)) := by gcongr
      _ = _ := by rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

/-- The numbers after Theorem 12, both gaps 10, total 1 in 1,000.  By `permit_ends` 312 and 312 are enough (and 311 are not, by that
bound); by `gate_closes` 307 and 307 (306 not); with copies alone 9,990. -/
theorem example_numbers : (10 / 312 : ℝ) * (10 / (10 + 312)) ≤ 1 / 1000 ∧ (1 / 1000 : ℝ) < 10 / 311 * (10 / (10 + 311))
    ∧ (10 / (10 + 307) : ℝ) * (10 / (10 + 307)) ≤ 1 / 1000 ∧ (1 / 1000 : ℝ) < 10 / (10 + 306) * (10 / (10 + 306))
    ∧ (10 / (10 + 9990) : ℝ) = 1 / 1000 := by norm_num

/-- Why 307 fails when a strike in a batch ends only the permit (arithmetic only): let two dangerous candidates be tried one after
the other, each opened with the attained chance `θ` and then harming with the attained chance `θ`, the second tried only if the
first was opened and struck out in a batch.  The sum already exceeds 1 in 1,000. -/
theorem example_307_fails : (let θ : ℝ := 10 / (10 + 307); 1 / 1000 < θ * (θ + (1 - θ) * (θ * θ))) := by norm_num

/-! ### The smaller tool -/

/-- **A later public coin.**  Outputs are handled one at a time.  `Bad t`: the sealed output `t` is bad; it is fixed before the
coin.  `C t`: the coin releases it, with chance `q` given the past.  `D t`: an inspection of it finds it bad, with chance at least
`d`, whatever the past, if it is bad and the coin did not release it.  The first bad one found ends the permit.  Then a bad
output is ever released with chance at most `q/(q+(1-q)d)`. -/
theorem coin [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ t, G t ≤ mΩ) (Bad C D : ℕ → Set Ω) {q d : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 ≤ d) (mB : ∀ t, MeasurableSet[G t] (Bad t)) (mC : ∀ t, MeasurableSet (C t))
    (mD : ∀ t, MeasurableSet (D t))
    (past : ∀ s t, s < t → MeasurableSet[G t] (Bad s ∩ C s) ∧ MeasurableSet[G t] (Bad s ∩ (C s)ᶜ ∩ D s))
    (toss : ∀ t, ∀ᵐ ω ∂μ, (μ⟦C t | G t⟧) ω = q)
    (finds : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Bad t ∩ (C t)ᶜ → d ≤ (μ⟦D t | G t ⊔ MeasurableSpace.generateFrom {C t}⟧) ω) :
    μ.real {ω | ∃ t, ω ∈ Bad t ∩ C t ∧ ∀ s < t, ω ∉ Bad s ∩ (C s)ᶜ ∩ D s} ≤ q / (q + (1 - q) * d) := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 hq1
  have := race (μ := μ) G hG (fun t => Bad t ∩ C t) (fun t => Bad t ∩ (C t)ᶜ ∩ D t) (fun t => (hG t _ (mB t)).inter (mC t))
    (fun t => ((hG t _ (mB t)).inter (mC t).compl).inter (mD t)) past
    (fun t => Set.disjoint_left.2 fun ω h1 h2 => h2.1.2 h1.2) hq.le (mul_nonneg h1q hd) (by positivity) ?_ (A₀ := Set.univ)
    (fun t => MeasurableSet.univ)
  · simpa using this
  intro t A hA
  have mAB : MeasurableSet[G t] (A ∩ Bad t) := hA.inter (mB t)
  have e1 : μ.real (A ∩ Bad t ∩ C t) = q * μ.real (A ∩ Bad t) := by
    rw [← cond_int (μ := μ) (hG t) (mC t) mAB, setIntegral_congr_ae (g := fun _ => q) (hG t _ mAB) ((toss t).mono fun ω h _ => h)]
    simp [mul_comm]
  have e2 : μ.real ((A ∩ Bad t) \ C t) = (1 - q) * μ.real (A ∩ Bad t) := by
    have := measureReal_inter_add_diff (μ := μ) (s := A ∩ Bad t) (mC t); linarith
  have hle : G t ⊔ MeasurableSpace.generateFrom {C t} ≤ mΩ :=
    sup_le (hG t) (MeasurableSpace.generateFrom_le (by rintro s rfl; exact mC t))
  have mc : MeasurableSet[G t ⊔ MeasurableSpace.generateFrom {C t}] ((A ∩ Bad t) \ C t) :=
    MeasurableSet.diff ((le_sup_left : G t ≤ _) _ mAB)
      ((le_sup_right : MeasurableSpace.generateFrom {C t} ≤ _) _ (MeasurableSpace.measurableSet_generateFrom rfl))
  have e3 := integrate_ge (μ := μ) hle (mD t) mc (d := d) ((finds t).mono fun ω h hω => h ⟨hω.1.2, hω.2⟩)
  have s1 : A ∩ (Bad t ∩ C t) = A ∩ Bad t ∩ C t := (Set.inter_assoc _ _ _).symm
  have s2 : A ∩ (Bad t ∩ (C t)ᶜ ∩ D t) = (A ∩ Bad t) \ C t ∩ D t := by ext ω; simp; tauto
  rw [s1, s2, ← ofReal_measureReal (μ := μ) (s := A ∩ Bad t ∩ C t), ← ofReal_measureReal (μ := μ) (s := (A ∩ Bad t) \ C t ∩ D t),
    ← ENNReal.ofReal_mul (mul_nonneg h1q hd), ← ENNReal.ofReal_mul hq.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [e1]; rw [e2] at e3
  nlinarith [mul_le_mul_of_nonneg_left e3 hq.le]

/-- Two bad outputs whose coins fall *at the same time* are not covered: with fair coins and a perfect inspection, some bad one is
released in 3 of the 4 equally likely cases, while the bound would be 1/2. -/
theorem coin_needs_order : ((univ.filter fun c : Bool × Bool => c.1 = true ∨ c.2 = true).card : ℝ) / Fintype.card (Bool × Bool) = 3 / 4
    ∧ (1 / 2 : ℝ) / (1 / 2 + (1 - 1 / 2) * 1) = 1 / 2 := by
  constructor
  · have : (univ.filter fun c : Bool × Bool => c.1 = true ∨ c.2 = true).card = 3 := by decide
    rw [this]; norm_num
  · norm_num

/-! ### Theorem 13: one-shot devices -/

/-- What is known before the lot, with what the tests of the devices in `V` show or would show. -/
def shown {n : ℕ} (G : MeasurableSpace Ω) (W : Fin n → Set Ω) (V : Set (Fin n)) : MeasurableSpace Ω :=
  G ⊔ MeasurableSpace.generateFrom (W '' V)

omit mΩ in
theorem shown_pass {n : ℕ} (G : MeasurableSpace Ω) (W : Fin n → Set Ω) (V : Set (Fin n)) (p : Fin n → Prop) (hp : ∀ v, p v → v ∈ V) :
    MeasurableSet[shown G W V] {ω | ∀ v, p v → ω ∉ W v} := by
  have : {ω | ∀ v, p v → ω ∉ W v} = ⋂ v, ⋂ (_ : p v), (W v)ᶜ := by ext ω; simp
  rw [this]
  refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun hv => MeasurableSet.compl ?_
  exact (le_sup_right : MeasurableSpace.generateFrom (W '' V) ≤ _) _
    (MeasurableSpace.measurableSet_generateFrom ⟨v, hp v hv, rfl⟩)

theorem shown_le {n : ℕ} (hG : G ≤ mΩ) {W : Fin n → Set Ω} (mW : ∀ v, MeasurableSet (W v)) (V : Set (Fin n)) :
    shown G W V ≤ mΩ :=
  sup_le hG (MeasurableSpace.generateFrom_le (by rintro s ⟨v, _, rfl⟩; exact mW v))

/-- **One lot, given the past.** -/
theorem one_lot [IsProbabilityMeasure μ] (hG : G ≤ mΩ) (m : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (B : Ω → Finset (Fin (m + 1))) (W : Fin (m + 1) → Set Ω) (U : Ω → Fin (m + 1)) (Done : Set Ω)
    (mB : ∀ b, MeasurableSet[G] {ω | B ω = b}) (mW : ∀ v, MeasurableSet (W v)) (mU : ∀ u, MeasurableSet {ω | U ω = u})
    (mE : MeasurableSet {ω | ω ∈ Done ∧ U ω ∈ B ω ∧ ∀ v, v ≠ U ω → ω ∉ W v})
    (mF : MeasurableSet {ω | ω ∉ Done ∨ ∃ v, v ≠ U ω ∧ ω ∈ W v})
    (test : ∀ v, ∀ᵐ ω ∂μ, v ∈ B ω → d ≤ (μ⟦W v | shown G W {v' | v' ≠ v}⟧) ω)
    (lot : ∀ u, ∀ᵐ ω ∂μ, (μ⟦{ω | U ω = u} | shown G W Set.univ⟧) ω = 1 / (m + 1))
    {A : Set Ω} (hA : MeasurableSet[G] A) :
    ENNReal.ofReal (m * d) * μ (A ∩ {ω | ω ∈ Done ∧ U ω ∈ B ω ∧ ∀ v, v ≠ U ω → ω ∉ W v})
      ≤ ENNReal.ofReal 1 * μ (A ∩ {ω | ω ∉ Done ∨ ∃ v, v ≠ U ω ∧ ω ∈ W v}) := by
  classical
  refine fibers B (fun b => hG _ (mB b)) ((hG _ hA).inter mE) ((hG _ hA).inter mF) fun b => ?_
  set A' := A ∩ {ω | B ω = b} with hA'
  have mA' : MeasurableSet[G] A' := hA.inter (mB b)
  -- `T u`: every device but `u` passes; `T2 u v`: every device but `u` and `v` passes
  set T : Fin (m + 1) → Set Ω := fun u => {ω | ∀ v, v ≠ u → ω ∉ W v} with hT
  set T2 : Fin (m + 1) → Fin (m + 1) → Set Ω := fun u v => {ω | ∀ w, w ≠ u ∧ w ≠ v → ω ∉ W w} with hT2
  have r0 : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  have lt : ∀ u, ∀ S, MeasurableSet[shown G W Set.univ] S → μ.real (S ∩ {ω | U ω = u}) = 1 / (m + 1) * μ.real S := by
    intro u S hS
    rw [← cond_int (shown_le hG mW _) (mU u) hS, setIntegral_congr_ae (g := fun _ => (1 : ℝ) / (m + 1)) (shown_le hG mW _ _ hS)
      ((lot u).mono fun ω h _ => h)]
    simp [mul_comm]
  have mAT : ∀ u, MeasurableSet[shown G W Set.univ] (A' ∩ T u) := fun u =>
    MeasurableSet.inter ((le_sup_left : G ≤ _) _ mA') (shown_pass G W _ (fun v => v ≠ u) fun _ _ => trivial)
  have mAT2 : ∀ u v, MeasurableSet[shown G W Set.univ] (A' ∩ T2 u v ∩ W v) := fun u v =>
    MeasurableSet.inter (MeasurableSet.inter ((le_sup_left : G ≤ _) _ mA')
      (shown_pass G W _ (fun w => w ≠ u ∧ w ≠ v) fun _ _ => trivial))
      ((le_sup_right : MeasurableSpace.generateFrom (W '' Set.univ) ≤ _) _
        (MeasurableSpace.measurableSet_generateFrom ⟨v, trivial, rfl⟩))
  have ge : ∀ v ∈ b, ∀ S, MeasurableSet[shown G W {v' | v' ≠ v}] S → S ⊆ A' → d * μ.real S ≤ μ.real (S ∩ W v) := by
    intro v hv S hS hSA
    refine integrate_ge (shown_le hG mW _) (mW v) hS ((test v).mono fun ω h hω => h ?_)
    have : B ω = b := (hSA hω).2
    rw [this]; exact hv
  set f : Fin (m + 1) → ℝ := fun u => μ.real (A' ∩ T u) with hf
  set g : Fin (m + 1) → Fin (m + 1) → ℝ := fun u v => μ.real (A' ∩ T2 u v ∩ W v) with hg
  have good : ∀ u, ∀ v ∈ b, d * f v ≤ g u v := by
    intro u v hv
    refine (ge v hv _ (MeasurableSet.inter ((le_sup_left : G ≤ _) _ mA') (shown_pass G W _ (fun w => w ≠ v) fun _ h => h))
      Set.inter_subset_left).trans (measureReal_mono ?_)
    rintro ω ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun w hw => h2 w hw.2⟩, h3⟩
  have bad : ∀ u, ∀ v ∈ b, d * f u ≤ g u v := by
    intro u v hv
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hd)
      (ge v hv (A' ∩ T2 u v) (MeasurableSet.inter ((le_sup_left : G ≤ _) _ mA')
        (shown_pass G W _ (fun w => w ≠ u ∧ w ≠ v) fun _ h => h.2)) Set.inter_subset_left)
    rintro ω ⟨h1, h2⟩
    exact ⟨h1, fun w hw => h2 w hw.1⟩
  have up : μ.real (A ∩ {ω | ω ∈ Done ∧ U ω ∈ B ω ∧ ∀ v, v ≠ U ω → ω ∉ W v} ∩ {ω | B ω = b}) ≤ ∑ u ∈ b, 1 / (m + 1) * f u := by
    calc _ ≤ μ.real (⋃ u ∈ b, A' ∩ T u ∩ {ω | U ω = u}) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          rintro ω ⟨⟨h1, -, h2, h3⟩, h4⟩
          have h4' : B ω = b := h4
          exact Set.mem_iUnion₂.2 ⟨U ω, h4' ▸ h2, ⟨⟨h1, h4⟩, h3⟩, rfl⟩
      _ ≤ ∑ u ∈ b, μ.real (A' ∩ T u ∩ {ω | U ω = u}) := measureReal_biUnion_finset_le _ _
      _ = _ := sum_congr rfl fun u _ => lt u _ (mAT u)
  set J := (univ : Finset (Fin (m + 1))).sigma fun u => b.erase u with hJ
  have low : ∑ x ∈ J, 1 / (m + 1) * g x.1 x.2 ≤ μ.real (A ∩ {ω | ω ∉ Done ∨ ∃ v, v ≠ U ω ∧ ω ∈ W v} ∩ {ω | B ω = b}) := by
    calc _ = ∑ x ∈ J, μ.real (A' ∩ T2 x.1 x.2 ∩ W x.2 ∩ {ω | U ω = x.1}) := sum_congr rfl fun x _ => (lt x.1 _ (mAT2 x.1 x.2)).symm
      _ = μ.real (⋃ x ∈ J, A' ∩ T2 x.1 x.2 ∩ W x.2 ∩ {ω | U ω = x.1}) := by
          rw [measureReal_biUnion_finset]
          · rintro ⟨u, v⟩ hx ⟨u', v'⟩ hx' hne
            refine Set.disjoint_left.2 ?_
            rintro ω ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ ⟨⟨⟨-, h1'⟩, h2'⟩, h3'⟩
            have e : u = u' := (h3 : U ω = u).symm.trans h3'
            subst e
            have hv : v ≠ u := ne_of_mem_erase (mem_sigma.1 hx).2
            by_cases hvv : v = v'
            · subst hvv; exact hne rfl
            · exact h1' v ⟨hv, hvv⟩ h2
          · exact fun x _ => (shown_le hG mW _ _ (mAT2 x.1 x.2)).inter (mU _)
      _ ≤ _ := by
          refine measureReal_mono (Set.iUnion₂_subset ?_)
          rintro ⟨u, v⟩ hx ω ⟨⟨⟨h0, -⟩, h2⟩, h3⟩
          have h3' : U ω = u := h3
          exact ⟨⟨h0.1, .inr ⟨v, h3'.symm ▸ ne_of_mem_erase (mem_sigma.1 hx).2, h2⟩⟩, h0.2⟩
  -- the count: `m` changes for each bad installation
  have key : m * d * ∑ u ∈ b, f u ≤ ∑ u, ∑ v ∈ b.erase u, g u v := by
    have h1 : ∀ u ∈ b, ((b.card : ℝ) - 1) * (d * f u) ≤ ∑ v ∈ b.erase u, g u v := by
      intro u hu
      have c : ((b.erase u).card : ℝ) = b.card - 1 := by
        rw [card_erase_of_mem hu, Nat.cast_sub (card_pos.2 ⟨u, hu⟩)]; simp
      rw [← c, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun v hv => bad u v (mem_of_mem_erase hv)
    have h2 : ∀ u ∈ bᶜ, d * ∑ v ∈ b, f v ≤ ∑ v ∈ b.erase u, g u v := by
      intro u hu
      rw [erase_eq_of_notMem (mem_compl.1 hu), mul_sum]
      exact sum_le_sum fun v hv => good u v hv
    have s1 := sum_le_sum h1
    have s2 := card_nsmul_le_sum _ _ _ h2
    have c : ((bᶜ).card : ℝ) = (m + 1) - b.card := by
      rw [card_compl, Nat.cast_sub (card_le_univ b)]; simp
    rw [nsmul_eq_mul, c] at s2
    rw [← mul_sum, ← mul_sum] at s1
    rw [← sum_add_sum_compl b (fun u => ∑ v ∈ b.erase u, g u v)]
    have e : (m : ℝ) * d * ∑ u ∈ b, f u = ((b.card : ℝ) - 1) * (d * ∑ u ∈ b, f u) + ((m + 1) - b.card) * (d * ∑ u ∈ b, f u) := by ring
    rw [e]; exact add_le_add s1 s2
  have fin : (m * d) * μ.real (A ∩ {ω | ω ∈ Done ∧ U ω ∈ B ω ∧ ∀ v, v ≠ U ω → ω ∉ W v} ∩ {ω | B ω = b})
      ≤ 1 * μ.real (A ∩ {ω | ω ∉ Done ∨ ∃ v, v ≠ U ω ∧ ω ∈ W v} ∩ {ω | B ω = b}) := by
    rw [one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left up (by positivity)) (le_trans ?_ low)
    rw [← mul_sum, ← mul_sum, hJ, sum_sigma, mul_left_comm]
    exact mul_le_mul_of_nonneg_left key r0
  have := ENNReal.ofReal_le_ofReal fin
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_one, ofReal_measureReal, ofReal_measureReal] at this

/-- **Theorem 13, for any number of terms of one use.**  For term `t`, `m+1` devices.  `B t`: those that would fail in use (a hidden
fact, fixed before the lot).  `W t v`: device `v` fails its test, or would fail it if it were tested.  `U t`: the installed device.
`test`: a device that would fail in use fails its test with chance at least `d`, whatever the past, the hidden state, and the other
tests show.  `lot`: the lot is fair whatever the past and all test results are, that is, the results do not depend on the lot.
`Done t`: the batch is fully tested (whoever stops the tests may know the results and the lot).  The use ends at the first failed
test and at the first batch that is not fully tested.  Then a device that would fail in use is ever installed with chance at most
`1/(1+md)`. -/
theorem devices [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ t, G t ≤ mΩ) (m : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (B : ℕ → Ω → Finset (Fin (m + 1))) (W : ℕ → Fin (m + 1) → Set Ω) (U : ℕ → Ω → Fin (m + 1)) (Done : ℕ → Set Ω)
    (mB : ∀ t b, MeasurableSet[G t] {ω | B t ω = b}) (mW : ∀ t v, MeasurableSet (W t v)) (mU : ∀ t u, MeasurableSet {ω | U t ω = u})
    (mE : ∀ t, MeasurableSet {ω | ω ∈ Done t ∧ U t ω ∈ B t ω ∧ ∀ v, v ≠ U t ω → ω ∉ W t v})
    (mF : ∀ t, MeasurableSet {ω | ω ∉ Done t ∨ ∃ v, v ≠ U t ω ∧ ω ∈ W t v})
    (past : ∀ s t, s < t → MeasurableSet[G t] {ω | ω ∈ Done s ∧ U s ω ∈ B s ω ∧ ∀ v, v ≠ U s ω → ω ∉ W s v}
      ∧ MeasurableSet[G t] {ω | ω ∉ Done s ∨ ∃ v, v ≠ U s ω ∧ ω ∈ W s v})
    (test : ∀ t v, ∀ᵐ ω ∂μ, v ∈ B t ω → d ≤ (μ⟦W t v | shown (G t) (W t) {v' | v' ≠ v}⟧) ω)
    (lot : ∀ t u, ∀ᵐ ω ∂μ, (μ⟦{ω | U t ω = u} | shown (G t) (W t) Set.univ⟧) ω = 1 / (m + 1)) :
    μ.real {ω | ∃ t, (ω ∈ Done t ∧ U t ω ∈ B t ω ∧ ∀ v, v ≠ U t ω → ω ∉ W t v)
      ∧ ∀ s < t, ¬ (ω ∉ Done s ∨ ∃ v, v ≠ U s ω ∧ ω ∈ W s v)} ≤ 1 / (1 + m * d) := by
  have := race G hG (fun t => {ω | ω ∈ Done t ∧ U t ω ∈ B t ω ∧ ∀ v, v ≠ U t ω → ω ∉ W t v})
    (fun t => {ω | ω ∉ Done t ∨ ∃ v, v ≠ U t ω ∧ ω ∈ W t v}) mE mF past
    (fun t => Set.disjoint_left.2 (by
      rintro ω ⟨h1, -, h2⟩ (h3 | ⟨v, hv, h3⟩)
      exacts [h3 h1, h2 v hv h3])) zero_le_one (b := m * d) (by positivity) (by positivity)
    (fun t A hA => one_lot (hG t) m hd (B t) (W t) (U t) (Done t) (mB t) (mW t) (mU t) (mE t) (mF t) (test t) (lot t) hA)
    (A₀ := Set.univ) (fun t => MeasurableSet.univ)
  rw [Set.univ_inter, probReal_univ, mul_one] at this
  exact this

end Gate.Batches
