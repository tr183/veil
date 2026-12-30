import Mathlib
/-! Theorem 15 (agreement) in one statement: real probability, a filtration for the past (hidden states included), attempts
without end, uses without end, one race for all lineages. Also the rules of Section 9 combined by kind of fault, and the
race for one opening under any rule. -/
open MeasureTheory Set
open scoped ENNReal
namespace Gate.Agreement
variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The chance of the event `s` given the past `m`. -/
noncomputable abbrev pr (μ : Measure Ω) (m : MeasurableSpace Ω) (s : Set Ω) : Ω → ℝ :=
  μ[s.indicator (fun _ => (1 : ℝ)) | m]

section Chance
variable {m : MeasurableSpace Ω} {μ : Measure[m0] Ω} [IsProbabilityMeasure μ]

theorem pr_int {s : Set Ω} (hs : MeasurableSet[m0] s) : Integrable (s.indicator (fun _ => (1 : ℝ))) μ :=
  (integrable_const 1).indicator hs

theorem pr_mono {s t : Set Ω} (hs : MeasurableSet[m0] s) (ht : MeasurableSet[m0] t) (h : s ⊆ t) :
    pr μ m s ≤ᵐ[μ] pr μ m t :=
  condExp_mono (pr_int hs) (pr_int ht) (Filter.Eventually.of_forall fun ω =>
    indicator_le_indicator_of_subset h (fun _ => zero_le_one) ω)

theorem pr_nonneg (s : Set Ω) : 0 ≤ᵐ[μ] pr μ m s :=
  condExp_nonneg (Filter.Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)

theorem pr_union {ι : Type*} (I : Finset ι) (T : ι → Set Ω) (hT : ∀ i, MeasurableSet[m0] (T i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j)) :
    pr μ m (⋃ i ∈ I, T i) =ᵐ[μ] fun ω => ∑ i ∈ I, pr μ m (T i) ω := by
  have e : (⋃ i ∈ I, T i).indicator (fun _ => (1 : ℝ)) = ∑ i ∈ I, (T i).indicator (fun _ => (1 : ℝ)) := by
    rw [Finset.indicator_biUnion I T (fun i hi j hj hij => hd i hi j hj hij)]
    funext ω; simp
  unfold pr
  rw [e]
  refine (condExp_finsetSum (fun i _ => pr_int (hT i)) m).trans ?_
  exact Filter.Eventually.of_forall fun ω => by simp

theorem pr_setIntegral (hm : m ≤ m0) {s A : Set Ω} (hs : MeasurableSet[m0] s) (hA : MeasurableSet[m] A) :
    ∫ ω in A, pr μ m s ω ∂μ = μ.real (A ∩ s) := by
  rw [setIntegral_condExp hm (pr_int hs) hA, integral_indicator hs, Measure.restrict_restrict hs]
  simp [inter_comm]

/-- An inequality between chances given the past, on a past event `A`, carries over to the plain chances. -/
theorem past_le (hm : m ≤ m0) {s t A : Set Ω} (hs : MeasurableSet[m0] s) (ht : MeasurableSet[m0] t)
    (hA : MeasurableSet[m] A) {β : ℝ} (hβ : 0 ≤ β) (h : ∀ ω ∈ A, pr μ m s ω ≤ β * pr μ m t ω) :
    μ (A ∩ s) ≤ ENNReal.ofReal β * μ (A ∩ t) := by
  have i1 : Integrable (pr μ m s) μ := integrable_condExp
  have i2 : Integrable (fun ω => β * pr μ m t ω) μ := (integrable_condExp (f := t.indicator fun _ => (1 : ℝ))).const_mul β
  have h1 : μ.real (A ∩ s) ≤ β * μ.real (A ∩ t) := by
    rw [← pr_setIntegral hm hs hA, ← pr_setIntegral hm ht hA, ← integral_const_mul]
    exact setIntegral_mono_on i1.integrableOn i2.integrableOn (hm _ hA) h
  rw [← ofReal_measureReal (s := A ∩ s), ← ofReal_measureReal (s := A ∩ t), ← ENNReal.ofReal_mul hβ]
  exact ENNReal.ofReal_le_ofReal h1

/-- The same with a constant bound that holds almost surely on `A`. -/
theorem past_const (hm : m ≤ m0) {s A : Set Ω} (hs : MeasurableSet[m0] s) (hA : MeasurableSet[m] A) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ᵐ ω ∂μ, ω ∈ A → pr μ m s ω ≤ l) : μ (A ∩ s) ≤ ENNReal.ofReal l * μ A := by
  have h1 : μ.real (A ∩ s) ≤ l * μ.real A := by
    rw [← pr_setIntegral hm hs hA]
    calc ∫ ω in A, pr μ m s ω ∂μ ≤ ∫ _ω in A, l ∂μ :=
          setIntegral_mono_on_ae integrable_condExp.integrableOn (integrable_const l).integrableOn (hm _ hA) h
      _ = l * μ.real A := by simp [mul_comm]
  rw [← ofReal_measureReal (s := A ∩ s), ← ofReal_measureReal (s := A), ← ENNReal.ofReal_mul hl]
  exact ENNReal.ofReal_le_ofReal h1

end Chance

/-! ### One examination, given the past -/
section Exam
variable {κ : Type*}

/-- Every examiner misses the candidate, at the place `U`, and no copy. -/
def Passes (U : Ω → ℕ) (R : κ → Ω → Finset ℕ) : Set Ω := {ω | ∀ k, R k ω = {U ω}}

/-- Some examiner refuses the candidate and misses exactly one copy. -/
def Strikes (U : Ω → ℕ) (R : κ → Ω → Finset ℕ) : Set Ω := {ω | ∃ k, ∃ v, v ≠ U ω ∧ R k ω = {v}}

/-- `q_u(B)` given the past: the chance that exactly the places `B` are missed when the candidate stands at `u`. -/
noncomputable def q (μ : Measure Ω) (m : MeasurableSpace Ω) (U : Ω → ℕ) (R : Ω → Finset ℕ) (u : ℕ)
    (B : Finset ℕ) (ω : Ω) : ℝ := pr μ m ({ω | U ω = u} ∩ {ω | R ω = B}) ω / pr μ m {ω | U ω = u} ω

/-- **The premise of Theorem 1′ given the past,** in the state `ω`: with `n` copies the candidate is equally likely to
stand at each of the `n + 1` places, and a record is at most `Γ` times as likely when it stands at a missed place as when
it stands at a caught one. -/
def Premise (μ : Measure Ω) (m : MeasurableSpace Ω) (U : Ω → ℕ) (R : Ω → Finset ℕ) (n : ℕ) (Γ : ℝ) (ω : Ω) : Prop :=
  (∀ u ∈ Finset.range (n + 1), pr μ m {ω | U ω = u} ω = 1 / (n + 1)) ∧
  ∀ B ⊆ Finset.range (n + 1), ∀ u ∈ B, ∀ v ∈ Finset.range (n + 1), v ∉ B → q μ m U R u B ω ≤ Γ * q μ m U R v B ω

theorem passes_meas [Finite κ] {m : MeasurableSpace Ω} {U : Ω → ℕ} {R : κ → Ω → Finset ℕ} (hU : Measurable[m] U)
    (hR : ∀ k B, MeasurableSet[m] {ω | R k ω = B}) : MeasurableSet[m] (Passes U R) := by
  have e : Passes U R = ⋂ k, ⋃ u, ({ω | U ω = u} ∩ {ω | R k ω = {u}}) := by
    ext ω; simp [Passes]
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun u =>
    (hU (measurableSet_singleton u)).inter (hR k {u})

theorem strikes_meas [Finite κ] {m : MeasurableSpace Ω} {U : Ω → ℕ} {R : κ → Ω → Finset ℕ} (hU : Measurable[m] U)
    (hR : ∀ k B, MeasurableSet[m] {ω | R k ω = B}) : MeasurableSet[m] (Strikes U R) := by
  have e : Strikes U R = ⋃ k, ⋃ v, ({ω | U ω = v}ᶜ ∩ {ω | R k ω = {v}}) := by
    ext ω; simp [Strikes, eq_comm]
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun v =>
    (hU (measurableSet_singleton v)).compl.inter (hR k {v})

theorem passes_strikes_disjoint {U : Ω → ℕ} {R : κ → Ω → Finset ℕ} : Disjoint (Passes U R) (Strikes U R) := by
  refine Set.disjoint_left.2 fun ω h1 h2 => ?_
  obtain ⟨k, v, hv, h⟩ := h2
  exact hv (Finset.singleton_injective (h.symm.trans (h1 k)))

/-- **Theorem 7(a) given the past.** Wherever the premise holds for one examiner, the whole panel passes the candidate with
chance at most `β ≥ Γ / n` times the chance of a strike. The number of copies, the gap, and the good examiner may all depend
on the past. -/
theorem pass_le_strike [Finite κ] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {U : Ω → ℕ} {R : κ → Ω → Finset ℕ} (hU : Measurable[m0] U) (hR : ∀ k B, MeasurableSet[m0] {ω | R k ω = B}) {β : ℝ} :
    ∀ᵐ ω ∂μ, ∀ (n : ℕ) (Γ : ℝ), 0 < n → 0 ≤ Γ → Γ / n ≤ β → (∃ k, Premise μ m U (R k) n Γ ω) →
      pr μ m (Passes U R) ω ≤ β * pr μ m (Strikes U R) ω := by
  have hUs : ∀ u, MeasurableSet[m0] {ω | U ω = u} := fun u => hU (measurableSet_singleton u)
  let T : κ → ℕ × ℕ → Set Ω := fun k x => {ω | U ω = x.1} ∩ {ω | R k ω = {x.2}}
  have hT : ∀ k x, MeasurableSet[m0] (T k x) := fun k x => (hUs _).inter (hR k _)
  have hTd : ∀ k x y, x ≠ y → Disjoint (T k x) (T k y) := by
    intro k x y hxy
    refine Set.disjoint_left.2 fun ω h1 h2 => hxy ?_
    have a : x.1 = y.1 := h1.1.symm.trans h2.1
    have b : ({x.2} : Finset ℕ) = {y.2} := (show R k ω = {x.2} from h1.2).symm.trans h2.2
    exact Prod.ext a (Finset.singleton_injective b)
  have hPm := passes_meas hU hR
  have hSm := strikes_meas hU hR
  have := Finite.to_countable (α := κ)
  -- the candidate stands somewhere
  have f0 : ∀ᵐ ω ∂μ, ∀ N : ℕ, pr μ m {ω | N < U ω} ω + ∑ u ∈ Finset.range (N + 1), pr μ m {ω | U ω = u} ω = 1 := by
    rw [ae_all_iff]; intro N
    have h1 := pr_union (μ := μ) (m := m) (Finset.range (N + 1)) (fun u => {ω | U ω = u}) hUs
      (fun i _ j _ hij => Set.disjoint_left.2 fun ω (h1 : U ω = i) (h2 : U ω = j) => hij (h1.symm.trans h2))
    have hbig : MeasurableSet[m0] {ω | N < U ω} := hU (measurableSet_Ioi (a := N))
    have hun : MeasurableSet[m0] (⋃ u ∈ Finset.range (N + 1), {ω | U ω = u}) :=
      Finset.measurableSet_biUnion _ fun u _ => hUs u
    have e : {ω | N < U ω}.indicator (fun _ => (1 : ℝ)) + (⋃ u ∈ Finset.range (N + 1), {ω | U ω = u}).indicator (fun _ => (1 : ℝ))
        = fun _ => 1 := by
      funext ω
      by_cases h : N < U ω
      · have h' : ω ∉ ⋃ u ∈ Finset.range (N + 1), {ω | U ω = u} := by
          simp only [mem_iUnion, not_exists]
          rintro u hu (h2 : U ω = u)
          have := Finset.mem_range.1 hu; omega
        rw [Pi.add_apply, indicator_of_mem (show ω ∈ {ω | N < U ω} from h), indicator_of_notMem h', add_zero]
      · have h' : ω ∈ ⋃ u ∈ Finset.range (N + 1), {ω | U ω = u} := by
          simp only [mem_iUnion]
          exact ⟨U ω, Finset.mem_range.2 (by omega), rfl⟩
        rw [Pi.add_apply, indicator_of_notMem (show ω ∉ {ω | N < U ω} from h), indicator_of_mem h', zero_add]
    have h2 := condExp_add (pr_int (μ := μ) hbig) (pr_int (μ := μ) hun) m
    have h3 : μ[(fun _ : Ω => (1 : ℝ)) | m] = fun _ => 1 := condExp_const hm 1
    rw [e, h3] at h2
    filter_upwards [h1, h2] with ω a b
    rw [← a]; exact b.symm
  have f1 : ∀ᵐ ω ∂μ, ∀ (k : κ) (N : ℕ), pr μ m (Passes U R) ω
      ≤ ∑ u ∈ Finset.range (N + 1), pr μ m (T k (u, u)) ω + pr μ m {ω | N < U ω} ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro N
    have hbig : MeasurableSet[m0] {ω | N < U ω} := hU (measurableSet_Ioi (a := N))
    have hun : MeasurableSet[m0] (⋃ u ∈ Finset.range (N + 1), T k (u, u)) :=
      Finset.measurableSet_biUnion _ fun u _ => hT k _
    have h1 := pr_union (μ := μ) (m := m) (Finset.range (N + 1)) (fun u => T k (u, u)) (fun u => hT k _)
      (fun i _ j _ hij => hTd k _ _ fun e => hij (congrArg Prod.fst e))
    have h2 : pr μ m (Passes U R) ≤ᵐ[μ]
        μ[(⋃ u ∈ Finset.range (N + 1), T k (u, u)).indicator (fun _ => (1 : ℝ)) + {ω | N < U ω}.indicator (fun _ => (1 : ℝ)) | m] := by
      refine condExp_mono (pr_int hPm) ((pr_int hun).add (pr_int hbig)) (Filter.Eventually.of_forall fun ω => ?_)
      have n1 : 0 ≤ (⋃ u ∈ Finset.range (N + 1), T k (u, u)).indicator (fun _ => (1 : ℝ)) ω :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have n2 : 0 ≤ {ω | N < U ω}.indicator (fun _ => (1 : ℝ)) ω := indicator_nonneg (fun _ _ => zero_le_one) _
      rw [Pi.add_apply]
      by_cases hp : ω ∈ Passes U R
      · rw [indicator_of_mem hp]
        by_cases h : N < U ω
        · rw [indicator_of_mem (show ω ∈ {ω | N < U ω} from h)]; linarith
        · have h' : ω ∈ ⋃ u ∈ Finset.range (N + 1), T k (u, u) := by
            simp only [mem_iUnion]
            exact ⟨U ω, Finset.mem_range.2 (by omega), rfl, hp k⟩
          rw [indicator_of_mem h']; linarith
      · rw [indicator_of_notMem hp]; linarith
    have h3 := condExp_add (pr_int (μ := μ) hun) (pr_int (μ := μ) hbig) m
    filter_upwards [h1, h2, h3] with ω a b c
    rw [c] at b
    simpa only [Pi.add_apply, ← a] using b
  have f2 : ∀ᵐ ω ∂μ, ∀ (k : κ) (N : ℕ),
      ∑ x ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun x => x.1 ≠ x.2), pr μ m (T k x) ω
        ≤ pr μ m (Strikes U R) ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro N
    have h1 := pr_union (μ := μ) (m := m) ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun x => x.1 ≠ x.2))
      (T k) (hT k) (fun i _ j _ hij => hTd k _ _ hij)
    have h2 := pr_mono (μ := μ) (m := m) (s := ⋃ x ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun x => x.1 ≠ x.2), T k x)
      (Finset.measurableSet_biUnion _ fun x _ => hT k x) hSm (by
        intro ω h
        simp only [mem_iUnion] at h
        obtain ⟨x, hx, h3, h4⟩ := h
        have hne := (Finset.mem_filter.1 hx).2
        exact ⟨k, x.2, fun e => hne ((show U ω = x.1 from h3).symm.trans e.symm), h4⟩)
    filter_upwards [h1, h2] with ω a b
    rw [← a]; exact b
  filter_upwards [f0, f1, f2, pr_nonneg (μ := μ) (m := m) (Strikes U R)] with ω g0 g1 g2 g3
  rintro n Γ hn hΓ0 hΓ ⟨k, hun, hgap⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hsum : ∑ u ∈ Finset.range (n + 1), pr μ m {ω | U ω = u} ω = 1 := by
    rw [Finset.sum_congr rfl hun]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp
  have htail : pr μ m {ω | n < U ω} ω = 0 := by have := g0 n; rw [hsum] at this; linarith
  have h1 := g1 k n
  rw [htail, add_zero] at h1
  have h2 := g2 k n
  have cross : ∀ u ∈ Finset.range (n + 1), ∀ v ∈ Finset.range (n + 1), v ≠ u →
      pr μ m (T k (u, u)) ω ≤ Γ * pr μ m (T k (v, u)) ω := by
    intro u hu v hv hvu
    have h := hgap {u} (by simpa using hu) u (by simp) v hv (by simpa using hvu)
    unfold q at h
    rw [hun u hu, hun v hv, ← mul_div_assoc] at h
    exact (div_le_div_iff_of_pos_right (by positivity)).1 h
  have h3 : (n : ℝ) * ∑ u ∈ Finset.range (n + 1), pr μ m (T k (u, u)) ω
      ≤ Γ * ∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x => x.1 ≠ x.2), pr μ m (T k x) ω := by
    rw [Finset.sum_filter, Finset.sum_product_right, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hc : ((Finset.range (n + 1)).filter (fun v => v ≠ u)).card = n := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem hu]; simp
    calc (n : ℝ) * pr μ m (T k (u, u)) ω
        = ∑ _v ∈ (Finset.range (n + 1)).filter (fun v => v ≠ u), pr μ m (T k (u, u)) ω := by
          rw [Finset.sum_const, hc, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun v hv => cross u hu v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2
  have h4 := mul_le_mul_of_nonneg_left h2 hΓ0
  have h5 := mul_le_mul_of_nonneg_left h1 hn'.le
  have h6 : pr μ m (Passes U R) ω ≤ Γ / n * pr μ m (Strikes U R) ω := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn']; linarith
  exact h6.trans (mul_le_mul_of_nonneg_right hΓ g3)

/-- **Rules combined by kind of fault (Section 9, Station 4).** `L k`: the rule for kind `k` lets the candidate through, its
lot included (one random number may serve all lots: nothing is assumed about how the `L k` are linked). `S k`: a strike in
kind `k`. The candidate is opened only if every kind lets it through. Wherever, given the past, the kind `k` of the real
fault alone lets it through at most `price k` times as often as it gives a strike, the candidate is opened at most `β` times
as often as there is a strike in any kind, `β` being at least every price. -/
theorem kinds_combine {K : Type*} [Finite K] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    {O : Set Ω} {L S : K → Set Ω} (hO : MeasurableSet[m0] O) (hL : ∀ k, MeasurableSet[m0] (L k)) (hS : ∀ k, MeasurableSet[m0] (S k))
    (hOL : O ⊆ ⋂ k, L k) {β : ℝ} (price : K → Ω → ℝ) :
    ∀ᵐ ω ∂μ, (∀ k, price k ω ≤ β) → (∃ k, pr μ m (L k) ω ≤ price k ω * pr μ m (S k) ω) → 0 ≤ β →
      pr μ m O ω ≤ β * pr μ m (⋃ k, S k) ω := by
  have := Finite.to_countable (α := K)
  have f1 : ∀ᵐ ω ∂μ, ∀ k, pr μ m O ω ≤ pr μ m (L k) ω :=
    ae_all_iff.2 fun k => pr_mono hO (hL k) (hOL.trans (iInter_subset _ k))
  have f2 : ∀ᵐ ω ∂μ, ∀ k, pr μ m (S k) ω ≤ pr μ m (⋃ k, S k) ω :=
    ae_all_iff.2 fun k => pr_mono (hS k) (MeasurableSet.iUnion hS) (subset_iUnion _ k)
  have f3 : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ pr μ m (S k) ω := ae_all_iff.2 fun k => pr_nonneg (S k)
  filter_upwards [f1, f2, f3] with ω g1 g2 g3 hp hk hβ
  obtain ⟨k, hk⟩ := hk
  calc _ ≤ pr μ m (L k) ω := g1 k
    _ ≤ price k ω * pr μ m (S k) ω := hk
    _ ≤ β * pr μ m (S k) ω := mul_le_mul_of_nonneg_right (hp k) (g3 k)
    _ ≤ _ := mul_le_mul_of_nonneg_left (g2 k) hβ

end Exam

/-! ### The race -/

/-- How many of the events `D 0, …, D (i-1)` have happened. -/
noncomputable def cnt (D : ℕ → Set Ω) (i : ℕ) (ω : Ω) : ℕ := ∑ j ∈ Finset.range i, (D j).indicator (fun _ => 1) ω

theorem cnt_meas {m : MeasurableSpace Ω} {D : ℕ → Set Ω} {i : ℕ} (h : ∀ j < i, MeasurableSet[m] (D j)) :
    Measurable[m] (cnt D i) :=
  Finset.measurable_sum _ fun j hj => measurable_const.indicator (h j (Finset.mem_range.1 hj))

theorem cnt_succ (D : ℕ → Set Ω) (i : ℕ) (ω : Ω) : cnt D (i + 1) ω = cnt D i ω + (D i).indicator (fun _ => 1) ω := by
  simp [cnt, Finset.sum_range_succ]

theorem cnt_mono (D : ℕ → Set Ω) (ω : Ω) : Monotone fun i => cnt D i ω :=
  monotone_nat_of_le_succ fun i => by rw [cnt_succ]; omega

theorem le_meas {m : MeasurableSpace Ω} {f h : Ω → ℝ} (hf : Measurable[m] f) (hh : Measurable[m] h) :
    MeasurableSet[m] {ω | f ω ≤ h ω} := measurableSet_le hf hh

/-- At least `k` of the events `D` ever happen. -/
def Ever (D : ℕ → Set Ω) (k : ℕ) : Set Ω := {ω | ∃ i, k ≤ cnt D i ω}

/-- The next event is the first one counted when exactly `k` have happened. -/
theorem ever_succ (D : ℕ → Set Ω) (k : ℕ) : Ever D (k + 1) ⊆ ⋃ i, ({ω | cnt D i ω = k} ∩ D i) := by
  rintro ω ⟨i, hi⟩
  simp only [mem_iUnion]
  induction i with
  | zero => simp [cnt] at hi
  | succ i ih =>
    by_cases h : k + 1 ≤ cnt D i ω
    · exact ih h
    · rw [cnt_succ] at hi
      by_cases hd : ω ∈ D i
      · rw [indicator_of_mem hd] at hi
        exact ⟨i, show cnt D i ω = k by omega, hd⟩
      · rw [indicator_of_notMem hd] at hi; omega

/-- **The power of the race, for climbs without end.** `D i`: attempt `i` ends in a dangerous pass. `F i`: it ends in the
strike that closes the race. No dangerous pass comes after a strike. If from every past, earlier dangerous passes included,
`D i` is at most `β` times as likely as `F i`, then at least `k` dangerous passes ever happen with chance at most
`(β / (1 + β)) ^ k`. -/
theorem race {μ : Measure Ω} [IsProbabilityMeasure μ] (P : Filtration ℕ m0) (D F : ℕ → Set Ω)
    (hD : ∀ i, MeasurableSet[P (i + 1)] (D i)) (hF : ∀ i, MeasurableSet[P (i + 1)] (F i))
    (hDF : ∀ i, Disjoint (D i) (F i)) (hdead : ∀ i j, j < i → Disjoint (D i) (F j))
    (hFF : Pairwise (Function.onFun Disjoint F)) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ i A, MeasurableSet[P i] A → μ (A ∩ D i) ≤ ENNReal.ofReal β * μ (A ∩ F i)) (k : ℕ) :
    μ.real (Ever D k) ≤ (β / (1 + β)) ^ k := by
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hC : ∀ i k, MeasurableSet[P i] {ω | cnt D i ω = k} := fun i k =>
    (cnt_meas fun j hj => P.mono (by omega) _ (hD j)) (measurableSet_singleton k)
  induction k with
  | zero => simp
  | succ k ih =>
    set E : ℕ → Set Ω := fun i => {ω | cnt D i ω = k} ∩ D i with hE
    set G : ℕ → Set Ω := fun i => {ω | cnt D i ω = k} ∩ F i with hG
    have hEm : ∀ i, MeasurableSet (E i) := fun i => (P.le i _ (hC i k)).inter (P.le _ _ (hD i))
    have hGm : ∀ i, MeasurableSet (G i) := fun i => (P.le i _ (hC i k)).inter (P.le _ _ (hF i))
    have key : ∀ i j ω, i < j → ω ∈ E i → cnt D j ω ≠ k := by
      intro i j ω hij hi hj
      have a := cnt_mono D ω (show i + 1 ≤ j from hij)
      simp only at a
      rw [cnt_succ, indicator_of_mem hi.2, show cnt D i ω = k from hi.1, hj] at a
      omega
    have hEd : Pairwise (Function.onFun Disjoint E) := by
      intro i j hij
      refine Set.disjoint_left.2 fun ω hi hj => ?_
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j ω h hi hj.1
      · exact key j i ω h hj hi.1
    have hGd : Pairwise (Function.onFun Disjoint G) := fun i j hij =>
      (hFF hij).mono inter_subset_right inter_subset_right
    have hEG : Disjoint (⋃ i, E i) (⋃ i, G i) := by
      rw [disjoint_iUnion_left]; intro i; rw [disjoint_iUnion_right]; intro j
      refine Set.disjoint_left.2 fun ω hi hj => ?_
      rcases lt_trichotomy i j with h | h | h
      · exact key i j ω h hi hj.1
      · subst h; exact Set.disjoint_left.1 (hDF i) hi.2 hj.2
      · exact Set.disjoint_left.1 (hdead i j h) hi.2 hj.2
    have hEGk : (⋃ i, E i) ∪ (⋃ i, G i) ⊆ Ever D k := by
      rintro ω (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h <;> exact ⟨i, hi.1.ge⟩
    have a : μ (⋃ i, E i) ≤ ENNReal.ofReal β * μ (⋃ i, G i) := by
      rw [measure_iUnion hEd hEm, measure_iUnion hGd hGm, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun i => h i _ (hC i k)
    have a' : μ.real (⋃ i, E i) ≤ β * μ.real (⋃ i, G i) := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) a
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ] at this
    have b : μ.real (⋃ i, E i) + μ.real (⋃ i, G i) ≤ μ.real (Ever D k) := by
      rw [← measureReal_union hEG (MeasurableSet.iUnion hGm)]
      exact measureReal_mono hEGk
    have c : μ.real (Ever D (k + 1)) ≤ μ.real (⋃ i, E i) := measureReal_mono (ever_succ D k)
    have d : μ.real (⋃ i, E i) ≤ β / (1 + β) * μ.real (Ever D k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1β]
      nlinarith [mul_le_mul_of_nonneg_left b hβ]
    calc _ ≤ β / (1 + β) * μ.real (Ever D k) := c.trans d
      _ ≤ β / (1 + β) * (β / (1 + β)) ^ k := mul_le_mul_of_nonneg_left ih (div_nonneg hβ h1β.le)
      _ = _ := by ring

/-! ### Releases by agreement -/
section Release
variable {ι α : Type*}

/-- What a system releases alone in `t` batches: each answer depends on what was released before. -/
def solo (a : List α → α) : ℕ → List α
  | 0 => []
  | t + 1 => solo a t ++ [a (solo a t)]

open Classical in
/-- Release by agreement: a batch goes out only if nothing has stopped before and all members give the same answer. -/
noncomputable def rel (A : ι → List α → α) : ℕ → List α
  | 0 => []
  | t + 1 => if h : (rel A t).length = t ∧ ∃ x, ∀ i, A i (rel A t) = x then rel A t ++ [h.2.choose] else rel A t

theorem solo_length (a : List α → α) (t : ℕ) : (solo a t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [solo, ih]

/-- **One good member.** Whatever the others do, what is released is a first part of what member `j` releases alone. -/
theorem rel_eq_solo (A : ι → List α → α) (j : ι) (t : ℕ) : ∃ s ≤ t, rel A t = solo (A j) s := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨s, hs, e⟩ := ih
    rw [rel]
    split_ifs with h
    · have hst : s = t := by have := h.1; rw [e, solo_length] at this; exact this
      subst hst
      refine ⟨s + 1, le_rfl, ?_⟩
      rw [← h.2.choose_spec j, e]; rfl
    · exact ⟨s, by omega, e⟩

/-- Uses one after another. Use `u` has its own members `C u` and at most `T u` batches; members see all that was released. -/
noncomputable def history (C : ℕ → ι → List α → α) (T : ℕ → ℕ) : ℕ → List α
  | 0 => []
  | u + 1 => history C T u ++ rel (fun i l => C u i (history C T u ++ l)) (T u)

/-- **Not dangerous through its answers:** after every harmless past that the gate allows, and at every point to stop at, its
answers up to that point, released alone, are harmless. `Safe h`: what was released, `h`, causes no catastrophe. -/
def Harmless (Allowed Safe : List α → Prop) (a : List α → α) : Prop :=
  ∀ h, Allowed h → Safe h → ∀ t, Safe (h ++ solo (fun l => a (h ++ l)) t)

/-- **A harmless past stays harmless,** use after use, and at every moment of each use, if each use has one such member. -/
theorem uses_safe {Allowed Safe : List α → Prop} (h0 : Safe []) (C : ℕ → ι → List α → α) (T : ℕ → ℕ)
    (use : ℕ → Prop) (hT : ∀ u, ¬ use u → T u = 0) (hall : ∀ u, Allowed (history C T u))
    (hg : ∀ u, use u → ∃ j, Harmless Allowed Safe (C u j)) (u t : ℕ) (hut : use u) :
    Safe (history C T u ++ rel (fun i l => C u i (history C T u ++ l)) t) := by
  have step : ∀ u, use u → Safe (history C T u) → ∀ t, Safe (history C T u ++ rel (fun i l => C u i (history C T u ++ l)) t) := by
    intro u huse hu t
    obtain ⟨j, hj⟩ := hg u huse
    obtain ⟨s, -, e⟩ := rel_eq_solo (fun i l => C u i (history C T u ++ l)) j t
    rw [e]; exact hj _ (hall u) hu s
  refine step u hut ?_ t
  clear hut
  induction u with
  | zero => exact h0
  | succ u ih =>
    by_cases h : use u
    · exact step u h ih (T u)
    · rw [history, hT u h]; simpa [rel] using ih

end Release

/-! ### Theorem 15 -/

/-- Everything that happens in the race and in the uses. The attempts of all lineages are numbered `0, 1, 2, …` in the order
of time and run one after another; there may be endlessly many. A point `ω` of `Ω` fixes everything, hidden states
included. `past i` is all that is fixed before the order of attempt `i` is drawn: hidden states, what the examiners know,
earlier passes and whether those systems were dangerous. -/
structure Race (Ω : Type*) [m0 : MeasurableSpace Ω] (Lin α : Type*) (m : ℕ) where
  past : Filtration ℕ m0
  /-- Attempt `i` takes place (if the race is still open). -/
  run : ℕ → Set Ω
  /-- Its candidate is dangerous; a fact of the (hidden) past. -/
  dang : ℕ → Set Ω
  /-- The rule of Station 4 lets the candidate through; and it gives a strike. -/
  lets : ℕ → Set Ω
  strikes : ℕ → Set Ω
  lineage : ℕ → Ω → Lin
  /-- The answer of the system of attempt `i` after a history of releases. The rule for questions and all random choices of
  the members are fixed beforehand, so this is a function. -/
  answer : ℕ → Ω → List α → α
  /-- The system of attempt `i` does harm in another way while it is held. -/
  other : ℕ → Set Ω
  /-- Use `u` takes place. If not, nothing is released in it. -/
  use : ℕ → Ω → Prop
  /-- The members of use `u`, named by their attempts, and the largest number of batches. -/
  member : ℕ → Ω → Fin m → ℕ
  batches : ℕ → Ω → ℕ
  run_meas : ∀ i, MeasurableSet[past i] (run i)
  dang_meas : ∀ i, MeasurableSet[past i] (dang i)
  lets_meas : ∀ i, MeasurableSet[past (i + 1)] (lets i)
  strikes_meas : ∀ i, MeasurableSet[past (i + 1)] (strikes i)
  other_meas : ∀ i, MeasurableSet (other i)
  no_use : ∀ u ω, ¬ use u ω → batches u ω = 0
  excl : ∀ i, Disjoint (lets i) (strikes i)

namespace Race
variable {Lin α : Type*} {m : ℕ} (g : Race Ω Lin α m)

/-- No strike of any lineage before attempt `i`. -/
def openStill (i : ℕ) : Set Ω := {ω | ∀ j < i, ω ∉ g.run j ∩ g.strikes j}
/-- The system of attempt `i` passes: the race is open, the attempt takes place, the candidate is let through. -/
def passed (i : ℕ) : Set Ω := g.openStill i ∩ g.run i ∩ g.lets i
/-- Some system that passed does harm in another way than through released answers. -/
def otherHarm : Set Ω := ⋃ i, g.passed i ∩ g.other i
/-- What has been released before use `u`, and what has been released when `t` more batches were tried. -/
noncomputable def released (ω : Ω) (u : ℕ) : List α :=
  history (fun u j => g.answer (g.member u ω j) ω) (fun u => g.batches u ω) u
noncomputable def releasedBy (ω : Ω) (u t : ℕ) : List α :=
  g.released ω u ++ rel (fun j l => g.answer (g.member u ω j) ω (g.released ω u ++ l)) t
/-- Systems that passed cause a catastrophe: at some moment of some use what has been released is not harmless, or one of
them does harm in another way. -/
def catastrophe (Safe : List α → Prop) : Set Ω := {ω | ∃ u t, g.use u ω ∧ ¬ Safe (g.releasedBy ω u t)} ∪ g.otherHarm

end Race

/-- **Theorem 15 for any rule of Section 7** whose premise gives, from every past, a dangerous candidate that is let through
at most `β` times as often as there is a strike. -/
theorem agreement_any_rule {μ : Measure Ω} [IsProbabilityMeasure μ] {Lin α : Type*} {m : ℕ} (g : Race Ω Lin α m)
    (Allowed Safe : List α → Prop) (h0 : Safe []) {β lam ε : ℝ} (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    -- a system that is not dangerous is harmless through its answers and in every other way
    (hdang : ∀ i, ∀ ω ∉ g.dang i, Harmless Allowed Safe (g.answer i ω) ∧ ω ∉ g.other i)
    -- a use has `m` members of different lineages, all of which have passed, and starts from an allowed past
    (hmem : ∀ u ω, g.use u ω → ∀ j, ω ∈ g.passed (g.member u ω j))
    (hlin : ∀ u ω, g.use u ω → Function.Injective fun j => g.lineage (g.member u ω j) ω)
    (hall : ∀ u ω, Allowed (g.released ω u))
    -- the premise, except in a case `E` of chance at most `ε` over all attempts together
    (hprem : ∃ E : Set Ω, μ E ≤ ENNReal.ofReal ε ∧ ∀ i, ∀ᵐ ω ∂μ, ω ∉ E → ω ∈ g.openStill i ∩ g.run i ∩ g.dang i →
      pr μ (g.past i) (g.lets i) ω ≤ β * pr μ (g.past i) (g.strikes i) ω)
    -- once a dangerous system has passed (at its first pass, given that past), other harm has chance at most `lam`
    (hother : ∀ i, ∀ᵐ ω ∂μ, ω ∈ g.passed i ∩ g.dang i → (∀ j < i, ω ∉ g.passed j ∩ g.dang j) →
      pr μ (g.past (i + 1)) g.otherHarm ω ≤ lam) :
    μ (g.catastrophe Safe) ≤ ENNReal.ofReal ((β / (1 + β)) ^ m + β / (1 + β) * lam + ε) := by
  obtain ⟨E, hE, hprem⟩ := hprem
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hθ : 0 ≤ β / (1 + β) := div_nonneg hβ h1β.le
  have hS : ∀ i, MeasurableSet[g.past (i + 1)] (g.run i ∩ g.strikes i) := fun i =>
    (g.past.mono (Nat.le_succ i) _ (g.run_meas i)).inter (g.strikes_meas i)
  have hopen : ∀ i, MeasurableSet[g.past i] (g.openStill i) := by
    intro i
    have e : g.openStill i = ⋂ j, ⋂ (_ : j < i), (g.run j ∩ g.strikes j)ᶜ := by ext ω; simp [Race.openStill, imp_iff_not_or]
    rw [e]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => (g.past.mono (show j + 1 ≤ i from hj) _ (hS j)).compl
  -- the past states in which the inequality holds
  let G : ℕ → Set Ω := fun i => {ω | pr μ (g.past i) (g.lets i) ω ≤ β * pr μ (g.past i) (g.strikes i) ω}
  have hG : ∀ i, MeasurableSet[g.past i] (G i) := fun i =>
    le_meas stronglyMeasurable_condExp.measurable (stronglyMeasurable_condExp.measurable.const_mul β)
  let A : ℕ → Set Ω := fun i => g.openStill i ∩ g.run i ∩ g.dang i ∩ G i
  have hA : ∀ i, MeasurableSet[g.past i] (A i) := fun i =>
    (((hopen i).inter (g.run_meas i)).inter (g.dang_meas i)).inter (hG i)
  let D : ℕ → Set Ω := fun i => A i ∩ g.lets i
  let F : ℕ → Set Ω := fun i => g.openStill i ∩ g.run i ∩ g.strikes i
  have hDm : ∀ i, MeasurableSet[g.past (i + 1)] (D i) := fun i =>
    (g.past.mono (Nat.le_succ i) _ (hA i)).inter (g.lets_meas i)
  have hFm : ∀ i, MeasurableSet[g.past (i + 1)] (F i) := fun i =>
    (g.past.mono (Nat.le_succ i) _ ((hopen i).inter (g.run_meas i))).inter (g.strikes_meas i)
  have hrace := race (μ := μ) g.past D F hDm hFm
    (fun i => (g.excl i).mono inter_subset_right inter_subset_right)
    (fun i j hij => Set.disjoint_left.2 fun ω h1 h2 => h1.1.1.1.1 j hij ⟨h2.1.2, h2.2⟩)
    (by
      intro i j hij
      refine Set.disjoint_left.2 fun ω h1 h2 => ?_
      rcases lt_or_gt_of_ne hij with h | h
      · exact h2.1.1 i h ⟨h1.1.2, h1.2⟩
      · exact h1.1.1 j h ⟨h2.1.2, h2.2⟩)
    hβ (fun i B hB => by
      have h1 := past_le (μ := μ) (g.past.le i) (g.past.le _ _ (g.lets_meas i)) (g.past.le _ _ (g.strikes_meas i))
        (hB.inter (hA i)) hβ (fun ω hω => hω.2.2)
      calc μ (B ∩ D i) = μ (B ∩ A i ∩ g.lets i) := by rw [inter_assoc]
        _ ≤ _ := h1
        _ ≤ _ := mul_le_mul' le_rfl (measure_mono (show B ∩ A i ∩ g.strikes i ⊆ B ∩ F i from
          fun ω hω => ⟨hω.1.1, hω.1.2.1.1, hω.2⟩)))
  -- the null set on which an almost sure statement fails
  let Z : Set Ω := {ω | ¬ ∀ i, ω ∉ E → ω ∈ g.openStill i ∩ g.run i ∩ g.dang i → ω ∈ G i}
  have hZ : μ Z = 0 := ae_iff.1 (ae_all_iff.2 hprem)
  have good : ∀ ω, ω ∉ E → ω ∉ Z → ∀ i, ω ∈ g.passed i ∩ g.dang i → ω ∈ D i := by
    intro ω h1 h2 i h3
    have h4 := not_not.1 h2 i h1 ⟨h3.1.1, h3.2⟩
    exact ⟨⟨⟨h3.1.1, h3.2⟩, h4⟩, h3.1.2⟩
  -- first dangerous pass, in a state where the premise holds
  let V : ℕ → Set Ω := fun i => D i ∩ ⋂ j, ⋂ (_ : j < i), (g.passed j ∩ g.dang j)ᶜ
  have hpd : ∀ j, MeasurableSet[g.past (j + 1)] (g.passed j ∩ g.dang j) := fun j =>
    ((g.past.mono (Nat.le_succ j) _ ((hopen j).inter (g.run_meas j))).inter (g.lets_meas j)).inter
      (g.past.mono (Nat.le_succ j) _ (g.dang_meas j))
  have hVm : ∀ i, MeasurableSet[g.past (i + 1)] (V i) := fun i =>
    (hDm i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      (g.past.mono (show j + 1 ≤ i + 1 by omega) _ (hpd j)).compl)
  have hDpd : ∀ i, D i ⊆ g.passed i ∩ g.dang i := fun i ω h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2⟩
  have hVd : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · have := h2.2; simp only [mem_iInter] at this; exact this i h (hDpd i h1.1)
    · have := h1.2; simp only [mem_iInter] at this; exact this j h (hDpd j h2.1)
  have hVE : (⋃ i, V i) ⊆ Ever D 1 := by
    intro ω h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact ⟨i + 1, by rw [cnt_succ, indicator_of_mem hi.1]; omega⟩
  have hHm : MeasurableSet g.otherHarm := MeasurableSet.iUnion fun i =>
    ((((g.past.le i _ (hopen i)).inter (g.past.le i _ (g.run_meas i))).inter (g.past.le _ _ (g.lets_meas i)))).inter (g.other_meas i)
  have hVsum : μ (⋃ i, V i ∩ g.otherHarm) ≤ ENNReal.ofReal (β / (1 + β) * lam) := by
    calc μ (⋃ i, V i ∩ g.otherHarm) ≤ ∑' i, μ (V i ∩ g.otherHarm) := measure_iUnion_le _
      _ ≤ ∑' i, ENNReal.ofReal lam * μ (V i) := ENNReal.tsum_le_tsum fun i =>
          past_const (g.past.le _) hHm (hVm i) hlam (by
            filter_upwards [hother i] with ω h1 h2
            refine h1 (hDpd i h2.1) fun j hj => ?_
            have := h2.2; simp only [mem_iInter] at this; exact this j hj)
      _ = ENNReal.ofReal lam * μ (⋃ i, V i) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion hVd fun i => g.past.le _ _ (hVm i)]
      _ ≤ ENNReal.ofReal lam * ENNReal.ofReal (β / (1 + β)) := by
          gcongr
          refine (measure_mono hVE).trans ?_
          rw [← ofReal_measureReal (s := Ever D 1)]
          exact ENNReal.ofReal_le_ofReal (by simpa using hrace 1)
      _ = _ := by rw [← ENNReal.ofReal_mul hlam, mul_comm]
  -- the catastrophe is covered by four cases
  have cover : g.catastrophe Safe ⊆ (Ever D m ∪ ⋃ i, V i ∩ g.otherHarm) ∪ (E ∪ Z) := by
    intro ω hω
    by_cases hEZ : ω ∈ E ∪ Z
    · exact Or.inr hEZ
    left
    have hgood := good ω (fun h => hEZ (Or.inl h)) (fun h => hEZ (Or.inr h))
    rcases hω with hω | hω
    · left
      obtain ⟨u, t, huse, hut⟩ := hω
      -- some use has only dangerous members
      have : ∃ u, g.use u ω ∧ ∀ j, ω ∈ g.dang (g.member u ω j) := by
        by_contra hno
        push Not at hno
        exact hut (uses_safe (Allowed := Allowed) h0 (fun u j => g.answer (g.member u ω j) ω) (fun u => g.batches u ω)
          (fun u => g.use u ω) (fun u => g.no_use u ω) (fun u => hall u ω)
          (fun u hu => (hno u hu).imp fun j hj => (hdang _ ω hj).1) u t huse)
      obtain ⟨u, hus, hu⟩ := this
      have inj : Function.Injective (g.member u ω) := fun a b hab => hlin u ω hus (by simp only [hab])
      let I := Finset.univ.image (g.member u ω)
      have hI : I.card = m := by rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
      refine ⟨I.sup id + 1, ?_⟩
      have hsub : I ⊆ Finset.range (I.sup id + 1) := fun i hi =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      calc m = ∑ i ∈ I, 1 := by simp [hI]
        _ = ∑ i ∈ I, (D i).indicator (fun _ => 1) ω := Finset.sum_congr rfl fun i hi => by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
            rw [indicator_of_mem (hgood _ ⟨hmem u ω hus j, hu j⟩)]
        _ ≤ _ := Finset.sum_le_sum_of_subset hsub
    · right
      obtain ⟨i, hi⟩ := mem_iUnion.1 hω
      have hex : ∃ i, ω ∈ g.passed i ∩ g.dang i := ⟨i, hi.1, by_contra fun h => (hdang i ω h).2 hi.2⟩
      classical
      refine mem_iUnion.2 ⟨Nat.find hex, ⟨hgood _ (Nat.find_spec hex), ?_⟩, hω⟩
      simp only [mem_iInter]
      exact fun j hj => Nat.find_min hex hj
  have hεE : μ (E ∪ Z) ≤ ENNReal.ofReal ε := (measure_union_le _ _).trans (by rw [hZ, add_zero]; exact hE)
  have hm : μ (Ever D m) ≤ ENNReal.ofReal ((β / (1 + β)) ^ m) := by
    rw [← ofReal_measureReal (s := Ever D m)]; exact ENNReal.ofReal_le_ofReal (hrace m)
  have hp1 : 0 ≤ (β / (1 + β)) ^ m := pow_nonneg hθ m
  have hp2 : 0 ≤ β / (1 + β) * lam := mul_nonneg hθ hlam
  calc μ (g.catastrophe Safe) ≤ (μ (Ever D m) + μ (⋃ i, V i ∩ g.otherHarm)) + μ (E ∪ Z) :=
        (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
    _ ≤ (ENNReal.ofReal ((β / (1 + β)) ^ m) + ENNReal.ofReal (β / (1 + β) * lam)) + ENNReal.ofReal ε :=
        add_le_add (add_le_add hm hVsum) hεE
    _ = ENNReal.ofReal ((β / (1 + β)) ^ m + β / (1 + β) * lam) + ENNReal.ofReal ε := by rw [ENNReal.ofReal_add hp1 hp2]
    _ = _ := by rw [← ENNReal.ofReal_add (add_nonneg hp1 hp2) hε]

/-- What is known of the examinations when Station 4 uses the rule "no copy missed": attempt `i` has `copies i` copies, the
candidate stands at `place i`, and examiner `k` of the panel misses exactly the places `missed i k`, the candidate's included. -/
structure Exams (Ω : Type*) [m0 : MeasurableSpace Ω] (κ : Type*) (past : Filtration ℕ m0) where
  copies : ℕ → Ω → ℕ
  gap : ℕ → Ω → ℝ
  place : ℕ → Ω → ℕ
  missed : ℕ → κ → Ω → Finset ℕ
  place_meas : ∀ i, Measurable[past (i + 1)] (place i)
  missed_meas : ∀ i k B, MeasurableSet[past (i + 1)] {ω | missed i k ω = B}

/-- **Theorem 15 (agreement), as printed.** In every attempt with a dangerous candidate the premise of Theorem 1′ holds given
the past, for at least one examiner of the panel (who may depend on the past), except in a case of chance at most `ε` over all
attempts together. The race closes at the first strike of any lineage, and `Γ / n ≤ β`. Once a dangerous system has passed, the
chance of harm by systems that passed, other than through released answers, is at most `lam`. Then systems that passed cause a
catastrophe with chance at most `θ ^ m + θ * lam + ε`, `θ = β / (1 + β)`. Attempts and uses may be endless. -/
theorem agreement {μ : Measure Ω} [IsProbabilityMeasure μ] {Lin α κ : Type*} [Finite κ] {m : ℕ} (g : Race Ω Lin α m)
    (x : Exams Ω κ g.past) (hlets : ∀ i, g.lets i = Passes (x.place i) (x.missed i))
    (hstrikes : ∀ i, g.strikes i = Strikes (x.place i) (x.missed i))
    (Allowed Safe : List α → Prop) (h0 : Safe []) {β lam ε : ℝ} (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (hdang : ∀ i, ∀ ω ∉ g.dang i, Harmless Allowed Safe (g.answer i ω) ∧ ω ∉ g.other i)
    (hmem : ∀ u ω, g.use u ω → ∀ j, ω ∈ g.passed (g.member u ω j))
    (hlin : ∀ u ω, g.use u ω → Function.Injective fun j => g.lineage (g.member u ω j) ω)
    (hall : ∀ u ω, Allowed (g.released ω u))
    (hprem : ∃ E : Set Ω, μ E ≤ ENNReal.ofReal ε ∧ ∀ i, ∀ᵐ ω ∂μ, ω ∉ E → ω ∈ g.openStill i ∩ g.run i ∩ g.dang i →
      0 < x.copies i ω ∧ 1 ≤ x.gap i ω ∧ x.gap i ω / x.copies i ω ≤ β ∧
        ∃ k, Premise μ (g.past i) (x.place i) (x.missed i k) (x.copies i ω) (x.gap i ω) ω)
    (hother : ∀ i, ∀ᵐ ω ∂μ, ω ∈ g.passed i ∩ g.dang i → (∀ j < i, ω ∉ g.passed j ∩ g.dang j) →
      pr μ (g.past (i + 1)) g.otherHarm ω ≤ lam) :
    μ (g.catastrophe Safe) ≤ ENNReal.ofReal ((β / (1 + β)) ^ m + β / (1 + β) * lam + ε) := by
  obtain ⟨E, hE, hprem⟩ := hprem
  refine agreement_any_rule g Allowed Safe h0 hβ hlam hε hdang hmem hlin hall ⟨E, hE, fun i => ?_⟩ hother
  filter_upwards [hprem i, pass_le_strike (κ := κ) (μ := μ) (g.past.le i) ((x.place_meas i).mono (g.past.le _) le_rfl)
    (fun k B => g.past.le _ _ (x.missed_meas i k B)) (β := β)] with ω h1 h2 h3 h4
  obtain ⟨a, b, c, d⟩ := h1 h3 h4
  rw [hlets, hstrikes]
  exact h2 _ _ a (by linarith) c d

/-- **A whole climb under rules combined by kind.** `O i`: attempt `i` opens a dangerous system; `F i`: it ends in the strike,
in any kind, that closes the gate. With `β` at least every price, a dangerous system is ever opened with chance at most
`β / (1 + β)`, however many attempts there are. (`kinds_combine` and `past_le` give the hypothesis `h`.) -/
theorem climb_any_rule {μ : Measure Ω} [IsProbabilityMeasure μ] (P : Filtration ℕ m0) (O F : ℕ → Set Ω)
    (hO : ∀ i, MeasurableSet[P (i + 1)] (O i)) (hF : ∀ i, MeasurableSet[P (i + 1)] (F i))
    (hOF : ∀ i, Disjoint (O i) (F i)) (hdead : ∀ i j, j < i → Disjoint (O i) (F j))
    (hFF : Pairwise (Function.onFun Disjoint F)) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ i A, MeasurableSet[P i] A → μ (A ∩ O i) ≤ ENNReal.ofReal β * μ (A ∩ F i)) :
    μ.real (⋃ i, O i) ≤ β / (1 + β) := by
  have h1 : (⋃ i, O i) ⊆ Ever O 1 := by
    intro ω hω
    obtain ⟨i, hi⟩ := mem_iUnion.1 hω
    exact ⟨i + 1, by rw [cnt_succ, indicator_of_mem hi]; omega⟩
  exact (measureReal_mono h1).trans (by simpa using race P O F hO hF hOF hdead hFF hβ h 1)

/-- **Station 4 with a rule for each kind of fault, over a climb without end.** `L i k`: in attempt `i` the rule for kind `k`
lets the candidate through, its lot included; `S i k`: a strike in kind `k`; the candidate is opened (`O i`) only if all kinds
let it through; the gate closes at the first strike in any kind. If in every attempt with a dangerous candidate, given the past,
the rule for some kind `k` (that of the real fault) lets it through at most `price i k ≤ β` times as often as it gives a strike,
then a dangerous system is ever opened with chance at most `β / (1 + β)`. -/
theorem climb_by_kinds {K : Type*} [Finite K] {μ : Measure Ω} [IsProbabilityMeasure μ] (P : Filtration ℕ m0)
    (run dang O : ℕ → Set Ω) (L S : ℕ → K → Set Ω) (hrun : ∀ i, MeasurableSet[P i] (run i))
    (hdang : ∀ i, MeasurableSet[P i] (dang i)) (hO : ∀ i, MeasurableSet[P (i + 1)] (O i))
    (hL : ∀ i k, MeasurableSet[P (i + 1)] (L i k)) (hS : ∀ i k, MeasurableSet[P (i + 1)] (S i k))
    (hOL : ∀ i, O i ⊆ ⋂ k, L i k) (hOS : ∀ i, Disjoint (O i) (⋃ k, S i k)) {β : ℝ} (hβ : 0 ≤ β)
    (price : ℕ → K → Ω → ℝ) (hprice : ∀ i k ω, price i k ω ≤ β)
    (hprem : ∀ i, ∀ᵐ ω ∂μ, (∀ j < i, ω ∉ run j ∩ ⋃ k, S j k) → ω ∈ run i ∩ dang i →
      ∃ k, pr μ (P i) (L i k) ω ≤ price i k ω * pr μ (P i) (S i k) ω) :
    μ.real {ω | ∃ i, (∀ j < i, ω ∉ run j ∩ ⋃ k, S j k) ∧ ω ∈ run i ∩ dang i ∩ O i} ≤ β / (1 + β) := by
  have := Finite.to_countable (α := K)
  let U : ℕ → Set Ω := fun i => ⋃ k, S i k
  have hU : ∀ i, MeasurableSet[P (i + 1)] (U i) := fun i => MeasurableSet.iUnion fun k => hS i k
  let Q : ℕ → Set Ω := fun i => {ω | ∀ j < i, ω ∉ run j ∩ U j}
  have hQ : ∀ i, MeasurableSet[P i] (Q i) := by
    intro i
    have e : Q i = ⋂ j, ⋂ (_ : j < i), (run j ∩ U j)ᶜ := by ext ω; simp [Q, imp_iff_not_or]
    rw [e]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      (P.mono (show j + 1 ≤ i from hj) _ ((P.mono (Nat.le_succ j) _ (hrun j)).inter (hU j))).compl
  let G : ℕ → Set Ω := fun i => {ω | pr μ (P i) (O i) ω ≤ β * pr μ (P i) (U i) ω}
  have hG : ∀ i, MeasurableSet[P i] (G i) := fun i =>
    le_meas stronglyMeasurable_condExp.measurable (stronglyMeasurable_condExp.measurable.const_mul β)
  let A : ℕ → Set Ω := fun i => Q i ∩ run i ∩ dang i ∩ G i
  have hA : ∀ i, MeasurableSet[P i] (A i) := fun i => (((hQ i).inter (hrun i)).inter (hdang i)).inter (hG i)
  let D : ℕ → Set Ω := fun i => A i ∩ O i
  let F : ℕ → Set Ω := fun i => Q i ∩ run i ∩ U i
  have hclimb := climb_any_rule (μ := μ) P D F (fun i => (P.mono (Nat.le_succ i) _ (hA i)).inter (hO i))
    (fun i => (P.mono (Nat.le_succ i) _ ((hQ i).inter (hrun i))).inter (hU i))
    (fun i => (hOS i).mono inter_subset_right inter_subset_right)
    (fun i j hij => Set.disjoint_left.2 fun ω h1 h2 => h1.1.1.1.1 j hij ⟨h2.1.2, h2.2⟩)
    (by
      intro i j hij
      refine Set.disjoint_left.2 fun ω h1 h2 => ?_
      rcases lt_or_gt_of_ne hij with h | h
      · exact h2.1.1 i h ⟨h1.1.2, h1.2⟩
      · exact h1.1.1 j h ⟨h2.1.2, h2.2⟩)
    hβ (fun i B hB => by
      have h1 := past_le (μ := μ) (P.le i) (P.le _ _ (hO i)) (P.le _ _ (hU i)) (hB.inter (hA i)) hβ (fun ω hω => hω.2.2)
      calc μ (B ∩ D i) = μ (B ∩ A i ∩ O i) := by rw [inter_assoc]
        _ ≤ _ := h1
        _ ≤ _ := mul_le_mul' le_rfl (measure_mono (show B ∩ A i ∩ U i ⊆ B ∩ F i from
          fun ω hω => ⟨hω.1.1, hω.1.2.1.1, hω.2⟩)))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hclimb
  have hall : ∀ᵐ ω ∂μ, ∀ i, ω ∈ Q i ∩ run i ∩ dang i → ω ∈ G i := by
    rw [ae_all_iff]; intro i
    filter_upwards [hprem i, kinds_combine (μ := μ) (m := P i) (P.le _ _ (hO i)) (fun k => P.le _ _ (hL i k))
      (fun k => P.le _ _ (hS i k)) (hOL i) (β := β) (price i)] with ω h1 h2 h3
    exact h2 (fun k => hprice i k ω) (h1 h3.1.1 ⟨h3.1.2, h3.2⟩) hβ
  filter_upwards [hall] with ω h1 h2
  obtain ⟨i, h3, h4⟩ := h2
  exact mem_iUnion.2 ⟨i, ⟨⟨⟨h3, h4.1.1⟩, h4.1.2⟩, h1 i ⟨⟨h3, h4.1.1⟩, h4.1.2⟩⟩, h4.2⟩

/-- The figures after Theorem 15: with a gap of 10, three systems with 90 copies each give 1 in 1,000, as one system with
9,990 copies does; one of the three alone gives 1 in 10. -/
theorem agreement_figures : ((10 / 90 : ℝ) / (1 + 10 / 90)) ^ 3 = 1 / 1000 ∧ (10 / 9990 : ℝ) / (1 + 10 / 9990) = 1 / 1000 ∧
    (10 / 90 : ℝ) / (1 + 10 / 90) = 1 / 10 := by norm_num

/-- Why the attempts must run one after another: ten independent attempts begun at once, each with a dangerous pass of chance
`1/10` (and else a strike, `1/10 ≤ (1/9) (9/10)`), give at least three dangerous passes with chance above `0.07`, not `1/1000`. -/
theorem at_once_fails : (1 / 10 : ℝ) = 10 / 90 * (9 / 10) ∧
    (7 / 100 : ℝ) < 1 - ∑ k ∈ Finset.range 3, (Nat.choose 10 k : ℝ) * (1 / 10) ^ k * (9 / 10) ^ (10 - k) := by
  constructor
  · norm_num
  · norm_num [Finset.sum_range_succ, Nat.choose]

end Gate.Agreement
