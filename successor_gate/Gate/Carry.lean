import Mathlib

/-! When a measured gap carries over to a better examiner.  `μ`: the law of real faults, `ν`: that of planted ones.  `g x`: the
chance that an examiner misses the fault `x`. -/
namespace Gate.Carry
open MeasureTheory Set
open scoped ENNReal

/-- **Hardness.**  `X` carries any order, also a partial one; `x ≤ y` reads "`y` is at least as hard".  The gap `G` holds for every
examiner whose miss chance never falls as faults get harder iff it holds for the share of every set that contains with each fault
all harder ones. -/
theorem hardness {X : Type*} [MeasurableSpace X] [Preorder X] (μ ν : Measure X) (G : ℝ≥0∞) :
    (∀ g : X → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → Monotone g → Measurable g →
        ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ G * ∫⁻ x, ENNReal.ofReal (g x) ∂ν) ↔
      ∀ U : Set X, IsUpperSet U → MeasurableSet U → μ U ≤ G * ν U := by
  constructor
  · intro h U hU hm
    have e : ∀ x, ENNReal.ofReal (U.indicator (1 : X → ℝ) x) = U.indicator (1 : X → ℝ≥0∞) x := by
      intro x; by_cases hx : x ∈ U <;> simp [hx]
    have := h (U.indicator 1) (fun x => by by_cases hx : x ∈ U <;> simp [hx]) (by
      intro x y hxy
      by_cases hx : x ∈ U
      · simp [hx, hU hxy hx]
      · by_cases hy : y ∈ U <;> simp [hx, hy]) (measurable_one.indicator hm)
    simpa [e, lintegral_indicator_one hm] using this
  · intro h g h01 hg hm
    rw [lintegral_eq_lintegral_meas_lt μ (.of_forall fun x => (h01 x).1) hm.aemeasurable,
      lintegral_eq_lintegral_meas_lt ν (.of_forall fun x => (h01 x).1) hm.aemeasurable]
    have ml : Measurable fun t : ℝ => ν {x | t < g x} :=
      (Antitone.measurable fun a b hab => measure_mono fun x (hx : b < g x) => lt_of_le_of_lt hab hx)
    rw [← lintegral_const_mul _ ml]
    exact lintegral_mono fun t => h _ (fun x y hxy (hx : t < g x) => hx.trans_le (hg hxy)) (hm measurableSet_Ioi)

/-- After `n` independent looks, each fault with its own chance `x` of being missed by one look, the average miss chance lies
between the `n`-th power of the average for one look and that average. -/
theorem looks_between {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) (n : ℕ) :
    (∑ i ∈ s, w i * x i) ^ (n + 1) ≤ ∑ i ∈ s, w i * x i ^ (n + 1) ∧
      ∑ i ∈ s, w i * x i ^ (n + 1) ≤ ∑ i ∈ s, w i * x i := by
  constructor
  · simpa using (convexOn_pow (n + 1)).map_sum_le (t := s) (w := w) (p := x) hw h1 (fun i hi => (hx i hi).1)
  · refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
    exact pow_le_of_le_one (hx i hi).1 (hx i hi).2 (Nat.succ_ne_zero n)

/-- Both ends are attained: real faults that are always or never found, planted ones that are all alike. -/
theorem looks_attained (c p : ℝ) (n : ℕ) :
    c * 1 ^ (n + 1) + (1 - c) * 0 ^ (n + 1) = c ∧ (1 : ℝ) * p ^ (n + 1) = p ^ (n + 1) := by simp

/-- **Looks multiply a gap.** -/
theorem looks_multiply {c p : ℝ} (hp : 0 < p) (hpc : p ≤ c) (hc : c < 1) (n : ℕ) :
    (c / p) ^ (n + 1) ≤ (c ^ (n + 1) / (1 - c ^ (n + 1))) / (p ^ (n + 1) / (1 - p ^ (n + 1))) := by
  have hc0 : 0 < c := hp.trans_le hpc
  have a : c ^ (n + 1) < 1 := pow_lt_one₀ hc0.le hc (Nat.succ_ne_zero n)
  have b : p ^ (n + 1) ≤ c ^ (n + 1) := pow_le_pow_left₀ hp.le hpc _
  have pp : 0 < p ^ (n + 1) := by positivity
  have cp : 0 < c ^ (n + 1) := by positivity
  rw [div_pow, div_div_div_eq, div_le_div_iff₀ pp (mul_pos (by linarith) pp)]
  nlinarith [mul_pos cp pp, mul_nonneg (mul_nonneg cp.le pp.le) (sub_nonneg.2 b)]

/-- If a look misses planted faults at least as often as real ones, more looks never bring the ratio of the odds above one. -/
theorem looks_safe {c p : ℝ} (hc : 0 ≤ c) (hpc : c ≤ p) (hp : p < 1) (n : ℕ) :
    c ^ (n + 1) / (1 - c ^ (n + 1)) ≤ p ^ (n + 1) / (1 - p ^ (n + 1)) := by
  have a : p ^ (n + 1) < 1 := pow_lt_one₀ (hc.trans hpc) hp (Nat.succ_ne_zero n)
  have b : c ^ (n + 1) ≤ p ^ (n + 1) := pow_le_pow_left₀ hc hpc _
  exact div_le_div₀ (pow_nonneg (hc.trans hpc) _) b (by linarith) (by linarith)

/-- From miss rates to odds. -/
theorem odds_of_rate {c p G : ℝ} (hc : c ≤ G * p) (hc1 : 0 ≤ c) (h : G * p < 1) (hp : 0 < p) (hp1 : p < 1) :
    (c / (1 - c)) / (p / (1 - p)) ≤ G * (1 - p) / (1 - G * p) := by
  have : 0 < 1 - c := by linarith
  have h2 : 0 < 1 - G * p := by linarith
  have h3 : 0 < 1 - p := by linarith
  rw [div_div_div_eq, div_le_div_iff₀ (by positivity) h2]
  have : c * (1 - G * p) ≤ G * p * (1 - c) := by nlinarith
  nlinarith

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- A sum with weights of measured examiners, and of one that misses everything, inherits the gap. -/
theorem carries (M : ι → X → ℝ) (g : X → ℝ) (a0 : ℝ) (a : ι → ℝ) (h0 : 0 ≤ a0) (ha : ∀ i, 0 ≤ a i)
    (hg : ∀ x, g x = a0 + ∑ i, a i * M i x) (μ ν : X → ℝ) (hμ : ∑ x, μ x = 1) (hν : ∑ x, ν x = 1) {G : ℝ} (hG : 1 ≤ G)
    (h : ∀ i, ∑ x, μ x * M i x ≤ G * ∑ x, ν x * M i x) : ∑ x, μ x * g x ≤ G * ∑ x, ν x * g x := by
  have e : ∀ κ : X → ℝ, ∑ x, κ x = 1 → ∑ x, κ x * g x = a0 + ∑ i, a i * ∑ x, κ x * M i x := by
    intro κ hκ
    simp_rw [hg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hκ, one_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  rw [e μ hμ, e ν hν, mul_add, Finset.mul_sum]
  refine add_le_add (by nlinarith) (Finset.sum_le_sum fun i _ => ?_)
  calc _ ≤ a i * (G * ∑ x, ν x * M i x) := mul_le_mul_of_nonneg_left (h i) (ha i)
    _ = _ := by ring

/-- Farkas' lemma (Bartl's proof). -/
theorem farkas {V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℕ) (a : Fin k → V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] ℝ)
    (h : ∀ x, (∀ i, a i x ≤ 0) → b x ≤ 0) : ∃ l : Fin k → ℝ, (∀ i, 0 ≤ l i) ∧ b = ∑ i, l i • a i := by
  induction k generalizing b with
  | zero =>
    refine ⟨fun _ => 0, fun _ => le_rfl, LinearMap.ext fun x => ?_⟩
    have h1 := h x (fun i => i.elim0)
    have h2 := h (-x) (fun i => i.elim0)
    simp at h2 ⊢; linarith
  | succ k ih =>
    by_cases hk : ∀ x, (∀ i : Fin k, a i.castSucc x ≤ 0) → b x ≤ 0
    · obtain ⟨l, hl, e⟩ := ih (fun i => a i.castSucc) b hk
      refine ⟨Fin.snoc l 0, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hl]
      · rw [Fin.sum_univ_castSucc]; simpa using e
    · push Not at hk
      obtain ⟨z, hz, hbz⟩ := hk
      set c := a (Fin.last k) with hc
      have hcz : 0 < c z := by
        by_contra hn
        refine absurd (h z fun i => ?_) (not_le.2 hbz)
        exact Fin.lastCases (not_lt.1 hn) hz i
      obtain ⟨l, hl, e⟩ := ih (fun i => a i.castSucc - (a i.castSucc z / c z) • c) (b - (b z / c z) • c) (by
        intro x hx
        have := h (x - (c x / c z) • z) (fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [← hc]; simp [hcz.ne']
          · have := hx j
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul] at this ⊢
            calc _ = _ := by ring
              _ ≤ 0 := this)
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul] at this ⊢
        calc _ = _ := by ring
          _ ≤ 0 := this)
      refine ⟨Fin.snoc l (b z / c z - ∑ i, l i * (a i.castSucc z / c z)), fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, sub_nonneg]
          exact (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hl i)
            (div_nonpos_of_nonpos_of_nonneg (hz i) hcz.le)).trans (div_pos hbz hcz).le
        · simpa using hl j
      · refine LinearMap.ext fun x => ?_
        have ex := LinearMap.congr_fun e x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, mul_sub,
          Finset.sum_sub_distrib] at ex
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, sub_mul, Finset.sum_mul, ← hc]
        have e3 : ∑ i, l i * (a i.castSucc z / c z * c x) = ∑ i, l i * (a i.castSucc z / c z) * c x :=
          Finset.sum_congr rfl fun i _ => by ring
        linarith

/-- **No other examiner inherits it.**  If `g` is not a sum with nonnegative weights of the measured examiners and of the one that
misses everything, there are real and planted populations and a gap `G ≥ 1` that hold for every measured examiner and not for `g`. -/
theorem carries_only [Nonempty X] (k : ℕ) (M : Fin k → X → ℝ) (g : X → ℝ)
    (hno : ¬ ∃ (a0 : ℝ) (a : Fin k → ℝ), 0 ≤ a0 ∧ (∀ i, 0 ≤ a i) ∧ ∀ x, g x = a0 + ∑ i, a i * M i x) :
    ∃ (μ ν : X → ℝ) (G : ℝ), (∀ x, 0 ≤ μ x) ∧ (∀ x, 0 ≤ ν x) ∧ ∑ x, μ x = 1 ∧ ∑ x, ν x = 1 ∧ 1 ≤ G ∧
      (∀ i, ∑ x, μ x * M i x ≤ G * ∑ x, ν x * M i x) ∧ G * ∑ x, ν x * g x < ∑ x, μ x * g x := by
  classical
  let φ : (X → ℝ) → ((X → ℝ) →ₗ[ℝ] ℝ) := fun m => ∑ x, m x • LinearMap.proj x
  have φa : ∀ m w, φ m w = ∑ x, w x * m x := by intro m w; simp [φ, LinearMap.sum_apply, mul_comm]
  let A : Fin (k + 1) → X → ℝ := Fin.snoc M 1
  have hw : ∃ w : X → ℝ, (∀ i, φ (A i) w ≤ 0) ∧ 0 < φ g w := by
    by_contra hcon
    push Not at hcon
    obtain ⟨l, hl, e⟩ := farkas (k + 1) (fun i => φ (A i)) (φ g) hcon
    refine hno ⟨l (Fin.last k), fun i => l i.castSucc, hl _, fun i => hl _, fun x => ?_⟩
    have := LinearMap.congr_fun e (Pi.single x 1)
    have ev : ∀ m : X → ℝ, φ m (Pi.single x 1) = m x := fun m => by simp [φa, Pi.single_apply]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, ev, smul_eq_mul, Fin.sum_univ_castSucc, A, Fin.snoc_castSucc,
      Fin.snoc_last, Pi.one_apply, mul_one] at this
    rw [this]; ring
  obtain ⟨w, hw, hg⟩ := hw
  have h1 : ∑ x, w x ≤ 0 := by simpa [A, φa] using hw (Fin.last k)
  have hM : ∀ i, ∑ x, w x * M i x ≤ 0 := fun i => by simpa [A, φa] using hw i.castSucc
  rw [φa] at hg
  set P := ∑ x, max (w x) 0 with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun x _ => le_max_right _ _
  set t := 1 / (P + 1) with ht
  have ht0 : 0 < t := by positivity
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have htP : t * P ≤ 1 := by rw [ht, one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  set r := (1 - t * P) / Fintype.card X with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hN.le
  set G := 1 - t * ∑ x, w x with hG
  have hG1 : 1 ≤ G := by have := mul_nonpos_of_nonneg_of_nonpos ht0.le h1; linarith
  have hG0 : G ≠ 0 := by linarith
  have rs : ∑ _x : X, r = 1 - t * P := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hr]; field_simp
  let μ : X → ℝ := fun x => t * max (w x) 0 + r
  let ν : X → ℝ := fun x => (μ x - t * w x) / G
  have sμ : ∑ x, μ x = 1 := by simp only [μ, Finset.sum_add_distrib, ← Finset.mul_sum, rs]; ring
  have diff : ∀ m : X → ℝ, ∑ x, μ x * m x - G * ∑ x, ν x * m x = t * ∑ x, w x * m x := by
    intro m
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ν]; field_simp; ring
  refine ⟨μ, ν, G, fun x => add_nonneg (mul_nonneg ht0.le (le_max_right _ _)) hr0, fun x => ?_, sμ, ?_, hG1, fun i => ?_, ?_⟩
  · refine div_nonneg ?_ (by linarith)
    have := mul_le_mul_of_nonneg_left (le_max_left (w x) 0) ht0.le
    simp only [μ]; linarith
  · simp only [ν, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, sμ]
    exact div_self hG0
  · have := diff (M i); have := mul_nonpos_of_nonneg_of_nonpos ht0.le (hM i); linarith
  · have := diff g; have := mul_pos ht0 hg; linarith

/-- Farkas' lemma for any finite index type. -/
theorem farkas' {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ] (a : κ → V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] ℝ)
    (h : ∀ x, (∀ i, a i x ≤ 0) → b x ≤ 0) : ∃ l : κ → ℝ, (∀ i, 0 ≤ l i) ∧ b = ∑ i, l i • a i := by
  let e := Fintype.equivFin κ
  obtain ⟨l, hl, q⟩ := farkas (Fintype.card κ) (fun i => a (e.symm i)) b
    fun x hx => h x fun i => by simpa using hx (e i)
  refine ⟨fun i => l (e i), fun i => hl _, q.trans ?_⟩
  rw [← e.sum_comp]; simp

/-- **Exactly these examiners inherit a gap `G` that is fixed beforehand.**  The gap passes from the measured examiners `M i` to `g`,
for all populations, iff `g` lies between `a0 / G` and `a0` plus one and the same weighted sum of the measured ones. -/
theorem inherits_iff [Nonempty X] (M : ι → X → ℝ) (g : X → ℝ) {G : ℝ} (hG : 1 ≤ G) :
    (∀ μ ν : X → ℝ, (∀ x, 0 ≤ μ x) → (∀ x, 0 ≤ ν x) → ∑ x, μ x = 1 → ∑ x, ν x = 1 →
        (∀ i, ∑ x, μ x * M i x ≤ G * ∑ x, ν x * M i x) → ∑ x, μ x * g x ≤ G * ∑ x, ν x * g x) ↔
      ∃ (a0 : ℝ) (a : ι → ℝ), (∀ i, 0 ≤ a i) ∧
        ∀ x, a0 / G + ∑ i, a i * M i x ≤ g x ∧ g x ≤ a0 + ∑ i, a i * M i x := by
  classical
  have hG0 : 0 < G := by linarith
  constructor
  · intro h
    let P (x : X) : ((X → ℝ) × (X → ℝ)) →ₗ[ℝ] ℝ := (LinearMap.proj x).comp (LinearMap.fst ℝ _ _)
    let Q (x : X) : ((X → ℝ) × (X → ℝ)) →ₗ[ℝ] ℝ := (LinearMap.proj x).comp (LinearMap.snd ℝ _ _)
    let D (m : X → ℝ) : ((X → ℝ) × (X → ℝ)) →ₗ[ℝ] ℝ := ∑ x, m x • P x - G • ∑ x, m x • Q x
    let E : ((X → ℝ) × (X → ℝ)) →ₗ[ℝ] ℝ := ∑ x, P x - ∑ x, Q x
    have eP : ∀ x z, P x z = z.1 x := fun _ _ => rfl
    have eQ : ∀ x z, Q x z = z.2 x := fun _ _ => rfl
    have eD : ∀ m z, D m z = ∑ x, z.1 x * m x - G * ∑ x, z.2 x * m x := by
      intro m z; simp [D, eP, eQ, LinearMap.sum_apply, mul_comm]
    have eE : ∀ z, E z = ∑ x, z.1 x - ∑ x, z.2 x := by intro z; simp [E, eP, eQ, LinearMap.sum_apply]
    let a : (X ⊕ X) ⊕ (Bool ⊕ ι) → ((X → ℝ) × (X → ℝ)) →ₗ[ℝ] ℝ :=
      Sum.elim (Sum.elim (fun x => -P x) (fun x => -Q x)) (Sum.elim (fun b => if b then E else -E) (fun i => D (M i)))
    obtain ⟨l, hl, q⟩ := farkas' a (D g) (by
      intro z hz
      have z1 : ∀ x, 0 ≤ z.1 x := fun x => by have := hz (.inl (.inl x)); simpa [a, eP] using this
      have z2 : ∀ x, 0 ≤ z.2 x := fun x => by have := hz (.inl (.inr x)); simpa [a, eQ] using this
      have e1 : E z ≤ 0 := by have := hz (.inr (.inl true)); simpa [a] using this
      have e2 : -E z ≤ 0 := by have := hz (.inr (.inl false)); simpa [a] using this
      have hM : ∀ i, D (M i) z ≤ 0 := fun i => by have := hz (.inr (.inr i)); simpa [a] using this
      rw [eE] at e1 e2
      have es : ∑ x, z.2 x = ∑ x, z.1 x := by linarith
      rcases (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => z1 x).eq_or_lt with h0 | hpos
      · have a1 : ∀ x, z.1 x = 0 := fun x => (Finset.sum_eq_zero_iff_of_nonneg fun x _ => z1 x).1 h0.symm x (Finset.mem_univ x)
        have a2 : ∀ x, z.2 x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ => z2 x).1 (es.trans h0.symm) x (Finset.mem_univ x)
        rw [eD]; simp [a1, a2]
      · set σ := ∑ x, z.1 x with hσ
        have sc : ∀ (u m : X → ℝ), ∑ x, u x / σ * m x = (∑ x, u x * m x) / σ := by
          intro u m; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
        have := h (fun x => z.1 x / σ) (fun x => z.2 x / σ) (fun x => div_nonneg (z1 x) hpos.le)
          (fun x => div_nonneg (z2 x) hpos.le) (by rw [← Finset.sum_div]; exact div_self hpos.ne')
          (by rw [← Finset.sum_div, es]; exact div_self hpos.ne') (fun i => by
            have := hM i; rw [eD] at this
            rw [sc, sc, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hpos.le)
        rw [sc, sc, ← mul_div_assoc, div_le_div_iff_of_pos_right hpos] at this
        rw [eD]; linarith)
    have at1 : ∀ x, g x = -l (.inl (.inl x)) + (l (.inr (.inl true)) - l (.inr (.inl false))) + ∑ i, l (.inr (.inr i)) * M i x := by
      intro x
      have := LinearMap.congr_fun q (Pi.single x 1, 0)
      simp [a, eD, eE, eP, eQ, LinearMap.sum_apply, Fintype.sum_sum_type, Pi.single_apply] at this
      linarith
    have at2 : ∀ x, G * g x = l (.inl (.inr x)) + (l (.inr (.inl true)) - l (.inr (.inl false)))
        + G * ∑ i, l (.inr (.inr i)) * M i x := by
      intro x
      have := LinearMap.congr_fun q (0, Pi.single x 1)
      simp [a, eD, eE, eP, eQ, LinearMap.sum_apply, Fintype.sum_sum_type, Pi.single_apply] at this
      have e : ∑ i, l (.inr (.inr i)) * (G * M i x) = G * ∑ i, l (.inr (.inr i)) * M i x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    refine ⟨l (.inr (.inl true)) - l (.inr (.inl false)), fun i => l (.inr (.inr i)), fun i => hl _, fun x => ⟨?_, ?_⟩⟩
    · have := at2 x; have := hl (.inl (.inr x))
      rw [← mul_le_mul_iff_right₀ hG0, mul_add, mul_div_cancel₀ _ hG0.ne']; linarith
    · have := at1 x; have := hl (.inl (.inl x)); linarith
  · rintro ⟨a0, a, ha, hg⟩ μ ν hμ hν sμ sν h
    have e : ∀ (κ : X → ℝ) (b : ℝ), ∑ x, κ x = 1 →
        ∑ x, κ x * (b + ∑ i, a i * M i x) = b + ∑ i, a i * ∑ x, κ x * M i x := by
      intro κ b hκ
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hκ, one_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
    calc ∑ x, μ x * g x ≤ ∑ x, μ x * (a0 + ∑ i, a i * M i x) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x).2 (hμ x)
      _ = a0 + ∑ i, a i * ∑ x, μ x * M i x := e μ a0 sμ
      _ ≤ a0 + ∑ i, a i * (G * ∑ x, ν x * M i x) := by
          gcongr with i; exacts [ha i, h i]
      _ = G * (a0 / G + ∑ i, a i * ∑ x, ν x * M i x) := by
          rw [mul_add, mul_div_cancel₀ _ hG0.ne', Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      _ = G * ∑ x, ν x * (a0 / G + ∑ i, a i * M i x) := by rw [e ν _ sν]
      _ ≤ G * ∑ x, ν x * g x := by
          gcongr with x; exacts [hν x, (hg x).1]

/-- If moreover `g` always catches some kind of fault and `G > 1`, only exact weighted sums inherit the gap. -/
theorem inherits_exact {M : ι → X → ℝ} {g : X → ℝ} {G a0 : ℝ} {a : ι → ℝ} (hG : 1 < G) (hM : ∀ i x, 0 ≤ M i x)
    (ha : ∀ i, 0 ≤ a i) (hg : ∀ x, a0 / G + ∑ i, a i * M i x ≤ g x ∧ g x ≤ a0 + ∑ i, a i * M i x)
    {x0 : X} (h0 : g x0 = 0) : ∀ x, g x = ∑ i, a i * M i x := by
  have hG0 : 0 < G := by linarith
  have s0 : 0 ≤ ∑ i, a i * M i x0 := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hM i x0)
  have h1 : a0 / G ≤ 0 := by have := (hg x0).1; linarith
  have h2 : a0 ≤ 0 := by have := (div_le_iff₀ hG0).1 h1; linarith
  have h3 : a0 / G ≤ a0 := by have := (hg x0).1.trans (hg x0).2; linarith
  have h4 : 0 ≤ a0 := by have := (div_le_iff₀ hG0).1 h3; nlinarith
  have h5 : a0 = 0 := le_antisymm h2 h4
  intro x; have := hg x; simp only [h5, zero_div, zero_add] at this; exact le_antisymm this.2 this.1

/-- Two looks do not inherit the gap of one: real faults half always found and half never, planted ones missed by a quarter of looks. -/
theorem two_looks_fail : (1 / 2 : ℝ) * 0 + 1 / 2 * 1 ≤ 2 * (1 / 4) ∧ ¬ (1 / 2 : ℝ) * 0 ^ 2 + 1 / 2 * 1 ^ 2 ≤ 2 * (1 / 4) ^ 2 := by
  norm_num

end Gate.Carry
