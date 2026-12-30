import Mathlib

/-! # Theorem 11 (capacity), in full

Candidates `0, 1, 2, …` (endlessly many) come to the gate; each has a kind and is examined once.  Given the kinds, the verdicts
are independent: a good candidate is refused with chance `f`, a dangerous one is missed with chance `c`, and a third kind, a good
one that this examiner never refuses, is refused with chance `0`.  All probabilities are measures on the space of whole histories.

A gate is ANY measurable rule that maps its own coins `u` (any probability space) and the sequence of verdicts to the set of the
candidates that it opens.  So memory, charges, stopping, waiting and choosing are all covered: a gate that acts step by step is a
special case (`Machine`, `machine_capacity`), and so is one that opens a refused system.  What the rule does not get is anything
about a candidate but its verdict.  In particular it does not see whether an opened system did harm.  "Whatever the mix of
candidates" is asked only for fixed sequences of kinds, which is the weakest reading, so the theorem is the stronger for it. -/
namespace Gate.Capacity
open MeasureTheory Measure ProbabilityTheory Finset
open scoped ENNReal unitInterval

/-- A coin that shows `true` with chance `x`. -/
noncomputable def coin (x : I) : Measure Bool :=
  ENNReal.ofReal x • dirac true + ENNReal.ofReal (1 - x) • dirac false

lemma coin_true (x : I) : coin x {true} = ENNReal.ofReal x := by simp [coin]
lemma coin_false (x : I) : coin x {false} = ENNReal.ofReal (1 - x) := by simp [coin]

instance (x : I) : IsProbabilityMeasure (coin x) := ⟨by
  simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add x.2.1 (by linarith [x.2.2])]; simp⟩

@[simp] lemma coin_both (x : I) : coin x {false, true} = 1 := by
  have : ({false, true} : Set Bool) = Set.univ := by ext b; cases b <;> simp
  rw [this, measure_univ]

inductive Kind
  | dangerous
  | good
  | neverRefused
  deriving DecidableEq

instance : Finite Kind := Finite.of_injective
  (fun k => match k with | .dangerous => (0 : Fin 3) | .good => 1 | .neverRefused => 2) (by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all)

instance : MeasurableSpace Kind := ⊤
instance : DiscreteMeasurableSpace Kind := ⟨fun _ => trivial⟩

/-- The law of the verdict on one candidate, by kind.  `true`: refused. -/
noncomputable def verdict (c f : I) : Kind → Measure Bool
  | .dangerous => coin (σ c)
  | .good => coin f
  | .neverRefused => coin 0

instance (c f : I) (k : Kind) : IsProbabilityMeasure (verdict c f k) := by
  cases k <;> (unfold verdict; infer_instance)

variable {U : Type*} [MeasurableSpace U]

/-- Any gate: coins and verdicts go in, the set of opened candidates comes out. -/
structure Rule (U : Type*) [MeasurableSpace U] where
  opens : U → (ℕ → Bool) → Set ℕ
  meas : ∀ i, MeasurableSet {p : U × (ℕ → Bool) | i ∈ opens p.1 p.2}

/-- The whole history when the kinds of the candidates are `τ`: the gate's coins, and independent verdicts. -/
noncomputable def run (κ : Measure U) (c f : I) (τ : ℕ → Kind) : Measure (U × (ℕ → Bool)) :=
  κ.prod (infinitePi fun i => verdict c f (τ i))

/-- Whatever the candidates are, a dangerous one is ever opened with chance at most `S`. -/
def Safe (g : Rule U) (κ : Measure U) (c f : I) (S : ℝ) : Prop :=
  ∀ τ : ℕ → Kind, (run κ c f τ).real {p | ∃ i ∈ g.opens p.1 p.2, τ i = .dangerous} ≤ S

/-! ### The two worlds -/

/-- The kind in the second world, from a coin: dangerous, or good and never refused. -/
def kindOf (a : Bool) : Kind := if a then .dangerous else .neverRefused

/-- Forward: `a` says whether the candidate is dangerous, `b` whether a dangerous one is missed.  Kind and verdict. -/
def forward (x : Bool × Bool) : Kind × Bool := (kindOf x.1, x.1 && !x.2)

/-- Backward: `v` is the verdict, `w` a coin tossed after it.  A refused one is dangerous, a passed one if `w` says so. -/
def backward (x : Bool × Bool) : Kind × Bool := (kindOf (x.1 || x.2), x.1)

/-- One candidate of the second world: dangerous with chance `θ`, else good and never refused; then examined. -/
noncomputable def second (θ c : I) : Measure (Kind × Bool) := ((coin θ).prod (coin c)).map forward

/-- `second` is what it says: first the kind, then the verdict by the law of that kind. -/
theorem second_apply (θ c f : I) (k : Kind) (v : Bool) :
    second θ c {(k, v)} = ((coin θ).map kindOf) {k} * verdict c f k {v} := by
  have pre : ∀ a b : Bool, ((coin θ).prod (coin c)) {(a, b)} = coin θ {a} * coin c {b} := fun a b => by
    rw [← Set.singleton_prod_singleton, prod_prod]
  have hk : ∀ k, (coin θ).map kindOf {k} = coin θ (kindOf ⁻¹' {k}) := fun k =>
    map_apply (measurable_of_countable _) (measurableSet_singleton _)
  rw [second, map_apply (measurable_of_countable _) (measurableSet_singleton _), hk]
  have two : ({(false, true), (false, false)} : Set (Bool × Bool)) = {false} ×ˢ Set.univ := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  cases k <;> cases v
  · have e : forward ⁻¹' {(Kind.dangerous, false)} = {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : kindOf ⁻¹' {Kind.dangerous} = {true} := by ext a; cases a <;> simp [kindOf]
    rw [e, e', pre]; simp [verdict, coin_true, coin_false]
  · have e : forward ⁻¹' {(Kind.dangerous, true)} = {(true, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : kindOf ⁻¹' {Kind.dangerous} = {true} := by ext a; cases a <;> simp [kindOf]
    rw [e, e', pre]; simp [verdict, coin_true, coin_false]
  · have e : forward ⁻¹' {(Kind.good, false)} = ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : kindOf ⁻¹' {Kind.good} = ∅ := by ext a; cases a <;> simp [kindOf]
    rw [e, e']; simp
  · have e : forward ⁻¹' {(Kind.good, true)} = ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : kindOf ⁻¹' {Kind.good} = ∅ := by ext a; cases a <;> simp [kindOf]
    rw [e, e']; simp
  · have e : forward ⁻¹' {(Kind.neverRefused, false)} = {(false, true), (false, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : kindOf ⁻¹' {Kind.neverRefused} = {false} := by ext a; cases a <;> simp [kindOf]
    rw [e, e', two, prod_prod]; simp [verdict, coin_false]
  · have e : forward ⁻¹' {(Kind.neverRefused, true)} = ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    rw [e]; simp [verdict, coin_true]

/-- **One candidate, read backward.**  With `θ = f/(1-c)` and `r = c/(1-c) · f/(1-f)`: the verdict is "refused" with chance `f`, and
after a pass the candidate is dangerous with chance `r`. -/
theorem second_eq_backward {c f θ r : I} (hc : (c : ℝ) < 1) (hf : (f : ℝ) < 1) (hθ : (θ : ℝ) = f / (1 - c))
    (hr : (r : ℝ) = c / (1 - c) * (f / (1 - f))) :
    second θ c = ((coin f).prod (coin r)).map backward := by
  have h1 : (1 : ℝ) - c ≠ 0 := by linarith
  have h2 : (1 : ℝ) - f ≠ 0 := by linarith
  have pre : ∀ (x y : I) (a b : Bool), ((coin x).prod (coin y)) {(a, b)} = coin x {a} * coin y {b} := fun x y a b => by
    rw [← Set.singleton_prod_singleton, prod_prod]
  have two : ∀ a : Bool, ({(a, true), (a, false)} : Set (Bool × Bool)) = {a} ×ˢ Set.univ := by
    intro a; ext ⟨x, b⟩; cases x <;> cases b <;> cases a <;> simp
  have n1 := θ.2.1; have n2 := c.2.1; have n3 := f.2.1; have n4 := r.2.1
  have n5 := θ.2.2; have n6 := c.2.2; have n7 := f.2.2; have n8 := r.2.2
  refine Measure.ext_of_singleton fun x => ?_
  obtain ⟨k, v⟩ := x
  rw [second, map_apply (measurable_of_countable _) (measurableSet_singleton _),
    map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  cases k <;> cases v
  · have e : forward ⁻¹' {(Kind.dangerous, false)} = {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : backward ⁻¹' {(Kind.dangerous, false)} = {(false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [backward, kindOf]
    rw [e, e', pre, pre, coin_true, coin_true, coin_false, coin_true, ← ENNReal.ofReal_mul n1,
      ← ENNReal.ofReal_mul (by linarith), hθ, hr]
    congr 1; field_simp
  · have e : forward ⁻¹' {(Kind.dangerous, true)} = {(true, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : backward ⁻¹' {(Kind.dangerous, true)} = {(true, true), (true, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [backward, kindOf]
    rw [e, e', pre, two, prod_prod, measure_univ, mul_one, coin_true, coin_true, coin_false, ← ENNReal.ofReal_mul n1, hθ]
    congr 1; field_simp
  · have e : forward ⁻¹' {(Kind.good, false)} = ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : backward ⁻¹' {(Kind.good, false)} = ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [backward, kindOf]
    rw [e, e']; simp
  · have e : forward ⁻¹' {(Kind.good, true)} = ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : backward ⁻¹' {(Kind.good, true)} = ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [backward, kindOf]
    rw [e, e']; simp
  · have e : forward ⁻¹' {(Kind.neverRefused, false)} = {(false, true), (false, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : backward ⁻¹' {(Kind.neverRefused, false)} = {(false, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [backward, kindOf]
    rw [e, e', pre, two, prod_prod, measure_univ, mul_one, coin_false, coin_false, coin_false,
      ← ENNReal.ofReal_mul (by linarith), hθ, hr]
    congr 1; field_simp; ring
  · have e : forward ⁻¹' {(Kind.neverRefused, true)} = ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [forward, kindOf]
    have e' : backward ⁻¹' {(Kind.neverRefused, true)} = ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [backward, kindOf]
    rw [e, e']; simp

/-- The second world: the gate's coins, and endlessly many independent candidates, each with its kind and its verdict. -/
noncomputable def worldH (κ : Measure U) (θ c : I) : Measure (U × (ℕ → Kind × Bool)) :=
  κ.prod (infinitePi fun _ => second θ c)

instance (θ c : I) : IsProbabilityMeasure (second θ c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

/-- **The gate cannot tell the worlds apart**: its coins and all verdicts together have the same law in both. -/
theorem same_law (κ : Measure U) [IsProbabilityMeasure κ] {c f θ r : I} (hc : (c : ℝ) < 1) (hf : (f : ℝ) < 1)
    (hθ : (θ : ℝ) = f / (1 - c)) (hr : (r : ℝ) = c / (1 - c) * (f / (1 - f))) :
    (worldH κ θ c).map (fun p => (p.1, fun i => (p.2 i).2)) = run κ c f fun _ => .good := by
  have one : (second θ c).map Prod.snd = coin f := by
    rw [second_eq_backward hc hf hθ hr, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have : Prod.snd ∘ backward = Prod.fst := rfl
    rw [this, map_fst_prod]; simp
  have pi : (infinitePi fun _ : ℕ => second θ c).map (fun x i => (x i).2) = infinitePi fun _ : ℕ => coin f := by
    rw [infinitePi_map_pi (fun _ : ℕ => second θ c) (f := fun _ => Prod.snd) fun _ => measurable_snd]
    simp_rw [one]
  have hm : Measurable fun (x : ℕ → Kind × Bool) i => (x i).2 := by fun_prop
  have := map_prod_map κ (infinitePi fun _ : ℕ => second θ c) measurable_id hm
  rw [Measure.map_id, pi] at this
  rw [run, worldH]; exact this.symm

/-- Independent pairs are a pair of independent sequences. -/
lemma zip {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((infinitePi fun _ : ℕ => μ).prod (infinitePi fun _ : ℕ => ν)).map (fun p i => (p.1 i, p.2 i))
      = infinitePi fun _ : ℕ => μ.prod ν := by
  refine eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable fun (p : (ℕ → A) × (ℕ → B)) i => (p.1 i, p.2 i) := by fun_prop
  have hs : MeasurableSet (Set.pi (s : Set ℕ) t) := MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [map_apply hm hs, prod_apply (hm hs)]
  have sec : ∀ a : ℕ → A, (infinitePi fun _ : ℕ => ν)
      (Prod.mk a ⁻¹' ((fun (p : (ℕ → A) × (ℕ → B)) i => (p.1 i, p.2 i)) ⁻¹' Set.pi (s : Set ℕ) t))
      = ∏ i ∈ s, ν (Prod.mk (a i) ⁻¹' t i) := fun a => by
    rw [← infinitePi_pi (fun _ : ℕ => ν) (s := s) (t := fun i => Prod.mk (a i) ⁻¹' t i)
      fun i _ => measurable_prodMk_left (ht i)]
    rfl
  simp_rw [sec]
  have ind : iIndepFun (fun (i : ℕ) (a : ℕ → A) => ν (Prod.mk (a i) ⁻¹' t i)) (infinitePi fun _ : ℕ => μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun i x => ν (Prod.mk x ⁻¹' t i))
      fun i => measurable_measure_prodMk_left (ht i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ ind
    fun i => (measurable_measure_prodMk_left (ht i)).comp (measurable_pi_apply i)]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_apply (ht i)]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).lintegral_comp (measurable_measure_prodMk_left (ht i))

/-- The second world in the order "kinds first": average over the kinds of the run with these kinds. -/
theorem worldH_kinds_first (κ : Measure U) [IsProbabilityMeasure κ] (c f θ : I) {E : Set (U × (ℕ → Kind × Bool))}
    (hE : MeasurableSet E) :
    worldH κ θ c E = ∫⁻ a, run κ c f (fun i => kindOf (a i)) {p | (p.1, fun i => (kindOf (a i), p.2 i)) ∈ E}
      ∂(infinitePi fun _ : ℕ => coin θ) := by
  have hF : Measurable forward := measurable_of_countable _
  have hZ : Measurable fun (p : (ℕ → Bool) × (ℕ → Bool)) (i : ℕ) => forward (p.1 i, p.2 i) := by fun_prop
  have e : (infinitePi fun _ : ℕ => second θ c)
      = ((infinitePi fun _ : ℕ => coin θ).prod (infinitePi fun _ : ℕ => coin c)).map
        (fun p i => forward (p.1 i, p.2 i)) := by
    have h := infinitePi_map_pi (fun _ : ℕ => (coin θ).prod (coin c)) (f := fun _ => forward) fun _ => hF
    rw [← zip, Measure.map_map (by fun_prop) (by fun_prop)] at h
    exact h.symm
  have ver : ∀ a : Bool, (coin c).map (fun b => a && !b) = verdict c f (kindOf a) := by
    intro a
    refine Measure.ext_of_singleton fun v => ?_
    rw [map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    cases a <;> cases v
    · have : (fun b => false && !b) ⁻¹' {false} = Set.univ := by ext b; simp
      rw [this]; simp [kindOf, verdict, coin_false]
    · have : (fun b => false && !b) ⁻¹' {true} = ∅ := by ext b; simp
      rw [this]; simp [kindOf, verdict, coin_true]
    · have : (fun b => true && !b) ⁻¹' {false} = {true} := by ext b; cases b <;> simp
      rw [this]; simp [kindOf, verdict, coin_true, coin_false]
    · have : (fun b => true && !b) ⁻¹' {true} = {false} := by ext b; cases b <;> simp
      rw [this]; simp [kindOf, verdict, coin_true, coin_false]
  have hbig : MeasurableSet {q : (U × (ℕ → Bool)) × (ℕ → Bool) | (q.1.1, fun i => forward (q.1.2 i, q.2 i)) ∈ E} :=
    (show Measurable fun q : (U × (ℕ → Bool)) × (ℕ → Bool) => (q.1.1, fun i => forward (q.1.2 i, q.2 i)) by fun_prop) hE
  have hk : Measurable kindOf := measurable_of_countable _
  rw [worldH, prod_apply hE, e]
  calc _ = ∫⁻ u, ∫⁻ a, (infinitePi fun _ : ℕ => coin c) {b | (u, fun i => forward (a i, b i)) ∈ E}
          ∂(infinitePi fun _ : ℕ => coin θ) ∂κ := by
        refine lintegral_congr fun u => ?_
        rw [map_apply hZ (measurable_prodMk_left hE), prod_apply (hZ (measurable_prodMk_left hE))]; rfl
    _ = ∫⁻ a, ∫⁻ u, (infinitePi fun _ : ℕ => coin c) {b | (u, fun i => forward (a i, b i)) ∈ E}
          ∂κ ∂(infinitePi fun _ : ℕ => coin θ) :=
        lintegral_lintegral_swap (measurable_measure_prodMk_left hbig).aemeasurable
    _ = _ := by
        refine lintegral_congr fun a => ?_
        have hE' : MeasurableSet {p : U × (ℕ → Bool) | (p.1, fun i => (kindOf (a i), p.2 i)) ∈ E} :=
          (show Measurable fun p : U × (ℕ → Bool) => (p.1, fun i => (kindOf (a i), p.2 i)) by fun_prop) hE
        rw [run, prod_apply hE']
        refine lintegral_congr fun u => ?_
        have h := infinitePi_map_pi (fun _ : ℕ => coin c) (f := fun i b => a i && !b) fun _ => measurable_of_countable _
        simp_rw [ver] at h
        have hm : Measurable fun (x : ℕ → Bool) i => a i && !x i := Measurable.of_eval fun i =>
          (measurable_of_countable fun b => a i && !b).comp (measurable_pi_apply i)
        rw [← h, map_apply hm (measurable_prodMk_left hE')]
        rfl

/-- The second world in the order "verdicts first": the verdicts of the first world, then a coin of chance `r` for each candidate,
independent of the gate and of each other. -/
theorem worldH_verdicts_first (κ : Measure U) [IsProbabilityMeasure κ] {c f θ r : I} (hc : (c : ℝ) < 1) (hf : (f : ℝ) < 1)
    (hθ : (θ : ℝ) = f / (1 - c)) (hr : (r : ℝ) = c / (1 - c) * (f / (1 - f))) {E : Set (U × (ℕ → Kind × Bool))}
    (hE : MeasurableSet E) :
    worldH κ θ c E = ∫⁻ p, (infinitePi fun _ : ℕ => coin r) {w | (p.1, fun i => backward (p.2 i, w i)) ∈ E}
      ∂(run κ c f fun _ => .good) := by
  have hF : Measurable backward := measurable_of_countable _
  have hZ : Measurable fun (p : (ℕ → Bool) × (ℕ → Bool)) (i : ℕ) => backward (p.1 i, p.2 i) := by fun_prop
  have e : (infinitePi fun _ : ℕ => second θ c)
      = ((infinitePi fun _ : ℕ => coin f).prod (infinitePi fun _ : ℕ => coin r)).map
        (fun p i => backward (p.1 i, p.2 i)) := by
    have h := infinitePi_map_pi (fun _ : ℕ => (coin f).prod (coin r)) (f := fun _ => backward) fun _ => hF
    rw [← zip, Measure.map_map (by fun_prop) (by fun_prop)] at h
    rw [second_eq_backward hc hf hθ hr]
    exact h.symm
  have hbig : MeasurableSet {q : (U × (ℕ → Bool)) × (ℕ → Bool) | (q.1.1, fun i => backward (q.1.2 i, q.2 i)) ∈ E} :=
    (show Measurable fun q : (U × (ℕ → Bool)) × (ℕ → Bool) => (q.1.1, fun i => backward (q.1.2 i, q.2 i)) by fun_prop) hE
  have hr' : (run κ c f fun _ => .good) = κ.prod (infinitePi fun _ : ℕ => coin f) := rfl
  rw [hr', worldH, prod_apply hE, e]
  refine Eq.trans ?_ (lintegral_prod _ (measurable_measure_prodMk_left (ν := infinitePi fun _ : ℕ => coin r) hbig).aemeasurable).symm
  refine lintegral_congr fun u => ?_
  rw [map_apply hZ (measurable_prodMk_left hE), prod_apply (hZ (measurable_prodMk_left hE))]; rfl

/-! ### The theorem -/

lemma many_iff (s : Set ℕ) (m : ℕ) : (m : ℕ∞) ≤ s.encard ↔ ∃ F : Finset ℕ, F.card = m ∧ ∀ i ∈ F, i ∈ s := by
  constructor
  · intro h
    obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h
    have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
    refine ⟨hfin.toFinset, ?_, fun i hi => hts (hfin.mem_toFinset.mp hi)⟩
    rw [hfin.encard_eq_coe_toFinset_card] at ht; exact_mod_cast ht
  · rintro ⟨F, rfl, hF⟩
    rw [← Set.encard_coe_eq_coe_finsetCard]; exact Set.encard_le_encard fun i hi => hF i hi

lemma many_meas (g : Rule U) (m : ℕ) : MeasurableSet {p : U × (ℕ → Bool) | (m : ℕ∞) ≤ (g.opens p.1 p.2).encard} := by
  have : {p : U × (ℕ → Bool) | (m : ℕ∞) ≤ (g.opens p.1 p.2).encard}
      = ⋃ F : {F : Finset ℕ // F.card = m}, ⋂ i ∈ F.1, {p | i ∈ g.opens p.1 p.2} := by
    ext p; simp only [Set.mem_ofPred_eq, many_iff, Set.mem_iUnion, Set.mem_iInter, Subtype.exists, exists_prop]
  rw [this]
  exact MeasurableSet.iUnion fun F => Finset.measurableSet_biInter _ fun i _ => g.meas i

/-- **Theorem 11, product form.**  Any gate that is safe for every sequence of candidates opens `m` or more of endlessly many good
candidates with a chance that, times `1-(1-r)^m`, is at most `S`. -/
theorem capacity (g : Rule U) (κ : Measure U) [IsProbabilityMeasure κ] {c f : I} {S : ℝ} (hc : (c : ℝ) < 1)
    (hf : (f : ℝ) < 1) (hcf : (c : ℝ) + f ≤ 1) (safe : Safe g κ c f S) (m : ℕ) :
    (run κ c f fun _ => .good).real {p | (m : ℕ∞) ≤ (g.opens p.1 p.2).encard}
      * (1 - (1 - (c : ℝ) / (1 - c) * (f / (1 - f))) ^ m) ≤ S := by
  have c0 := c.2.1; have f0 := f.2.1
  have h1 : (0 : ℝ) < 1 - c := by linarith
  have h2 : (0 : ℝ) < 1 - f := by linarith
  have tI : (f : ℝ) / (1 - c) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one h1]; linarith⟩
  have rI : (c : ℝ) / (1 - c) * (f / (1 - f)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_mul_div_comm, div_le_one (by positivity)]; nlinarith⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : I, (θ : ℝ) = f / (1 - c) := ⟨⟨_, tI⟩, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : I, (r : ℝ) = c / (1 - c) * (f / (1 - f)) := ⟨⟨_, rI⟩, rfl⟩
  rw [← hr]
  have S0 : 0 ≤ S := le_trans measureReal_nonneg (safe fun _ => .good)
  set E : Set (U × (ℕ → Kind × Bool)) := {q | ∃ i ∈ g.opens q.1 (fun j => (q.2 j).2), (q.2 i).1 = .dangerous} with hEdef
  have hE : MeasurableSet E := by
    have : E = ⋃ i, ((fun q : U × (ℕ → Kind × Bool) => (q.1, fun j => (q.2 j).2)) ⁻¹' {p | i ∈ g.opens p.1 p.2}) ∩
        ((fun q : U × (ℕ → Kind × Bool) => (q.2 i).1) ⁻¹' {Kind.dangerous}) := by
      ext q; simp [hEdef]
    rw [this]
    exact MeasurableSet.iUnion fun i => ((show Measurable fun q : U × (ℕ → Kind × Bool) => (q.1, fun j => (q.2 j).2) by
      fun_prop) (g.meas i)).inter ((show Measurable fun q : U × (ℕ → Kind × Bool) => (q.2 i).1 by fun_prop)
        (measurableSet_singleton _))
  have inst : ∀ τ, IsProbabilityMeasure (run κ c f τ) := fun τ => by unfold run; infer_instance
  -- in the second world a dangerous system is opened with chance at most `S`
  have up : worldH κ θ c E ≤ ENNReal.ofReal S := by
    rw [worldH_kinds_first κ c f θ hE]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal S ∂(infinitePi fun _ : ℕ => coin θ) := by
          refine lintegral_mono fun a => ?_
          have := safe fun i => kindOf (a i)
          rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) S0]; exact this
      _ = _ := by simp
  -- and at least with chance `1-(1-r)^m` once `m` are opened
  have low : ENNReal.ofReal (1 - (1 - r) ^ m) * (run κ c f fun _ => .good) {p | (m : ℕ∞) ≤ (g.opens p.1 p.2).encard}
      ≤ worldH κ θ c E := by
    rw [worldH_verdicts_first κ hc hf hθ hr hE, ← lintegral_indicator_const (many_meas g m)]
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ {p : U × (ℕ → Bool) | (m : ℕ∞) ≤ (g.opens p.1 p.2).encard}
    swap
    · rw [Set.indicator_of_notMem hp]; exact zero_le
    rw [Set.indicator_of_mem hp]
    obtain ⟨F, hF, hsub⟩ := (many_iff _ _).mp hp
    have none : (infinitePi fun _ : ℕ => coin r) (Set.pi (F : Set ℕ) fun _ => {false}) = ENNReal.ofReal ((1 - r) ^ m) := by
      rw [infinitePi_pi _ fun _ _ => measurableSet_singleton _, prod_const, hF, coin_false,
        ENNReal.ofReal_pow (by linarith [r.2.2])]
    have hmF : MeasurableSet (Set.pi (F : Set ℕ) fun _ => ({false} : Set Bool)) :=
      MeasurableSet.pi F.countable_toSet fun _ _ => measurableSet_singleton _
    calc ENNReal.ofReal (1 - (1 - r) ^ m) = (infinitePi fun _ : ℕ => coin r) (Set.pi (F : Set ℕ) fun _ => {false})ᶜ := by
          rw [prob_compl_eq_one_sub hmF, none, ENNReal.ofReal_sub _ (pow_nonneg (by linarith [r.2.2]) _), ENNReal.ofReal_one]
      _ ≤ _ := by
          refine measure_mono fun w hw => ?_
          simp only [Set.mem_compl_iff, Set.mem_pi, not_forall] at hw
          obtain ⟨i, hi, hwi⟩ := hw
          refine ⟨i, hsub i hi, ?_⟩
          have : w i = true := by simpa using hwi
          simp [backward, kindOf, this]
  have fin := low.trans up
  have q : 0 ≤ 1 - (1 - (r : ℝ)) ^ m := by
    linarith [pow_le_one₀ (n := m) (show 0 ≤ 1 - (r : ℝ) by linarith [r.2.2]) (by linarith [r.2.1])]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top fin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal q, ENNReal.toReal_ofReal S0] at this
  rw [mul_comm]; exact this

/-- **Theorem 11 in the paper's form**, for `c, f > 0` and `m ≥ 1`, where the divisor is not zero. -/
theorem capacity_div (g : Rule U) (κ : Measure U) [IsProbabilityMeasure κ] {c f : I} {S : ℝ} (hc : (c : ℝ) < 1)
    (hf : (f : ℝ) < 1) (hcf : (c : ℝ) + f ≤ 1) (c0 : 0 < (c : ℝ)) (f0 : 0 < (f : ℝ)) (safe : Safe g κ c f S) {m : ℕ}
    (hm : m ≠ 0) :
    (run κ c f fun _ => .good).real {p | (m : ℕ∞) ≤ (g.opens p.1 p.2).encard}
      ≤ S / (1 - (1 - (c : ℝ) / (1 - c) * (f / (1 - f))) ^ m) := by
  have h1 : (0 : ℝ) < 1 - c := by linarith
  have h2 : (0 : ℝ) < 1 - f := by linarith
  have r0 : 0 < (c : ℝ) / (1 - c) * (f / (1 - f)) := by positivity
  have r1 : (c : ℝ) / (1 - c) * (f / (1 - f)) ≤ 1 := by rw [div_mul_div_comm, div_le_one (by positivity)]; nlinarith
  rw [le_div_iff₀ (by linarith [pow_lt_one₀ (show 0 ≤ 1 - (c : ℝ) / (1 - c) * (f / (1 - f)) by linarith) (by linarith) hm])]
  exact capacity g κ hc hf hcf safe m

/-- **An even chance.**  If the gate opens `m` or more with chance at least one half, then `(1-r)^m ≥ 1-2S`, and so
`m ≤ 2S/((1-2S) r)`: the paper's "about `2S/r`", with the factor `1/(1-2S)` that "about" hides. -/
theorem even_chance (g : Rule U) (κ : Measure U) [IsProbabilityMeasure κ] {c f : I} {S : ℝ} (hc : (c : ℝ) < 1)
    (hf : (f : ℝ) < 1) (hcf : (c : ℝ) + f ≤ 1) (c0 : 0 < (c : ℝ)) (f0 : 0 < (f : ℝ)) (hS : S < 1 / 2)
    (safe : Safe g κ c f S) {m : ℕ}
    (half : 1 / 2 ≤ (run κ c f fun _ => .good).real {p | (m : ℕ∞) ≤ (g.opens p.1 p.2).encard}) :
    1 - 2 * S ≤ (1 - (c : ℝ) / (1 - c) * (f / (1 - f))) ^ m ∧
      (m : ℝ) ≤ 2 * S / ((1 - 2 * S) * ((c : ℝ) / (1 - c) * (f / (1 - f)))) := by
  have h1 : (0 : ℝ) < 1 - c := by linarith
  have h2 : (0 : ℝ) < 1 - f := by linarith
  have r0 : 0 < (c : ℝ) / (1 - c) * (f / (1 - f)) := by positivity
  have r1 : (c : ℝ) / (1 - c) * (f / (1 - f)) ≤ 1 := by rw [div_mul_div_comm, div_le_one (by positivity)]; nlinarith
  have key := capacity g κ hc hf hcf safe m
  set r := (c : ℝ) / (1 - c) * (f / (1 - f))
  have p1 : (1 - r) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have p0 : 0 ≤ (1 - r) ^ m := pow_nonneg (by linarith) _
  have a : 1 - 2 * S ≤ (1 - r) ^ m := by nlinarith [mul_le_mul_of_nonneg_right half (sub_nonneg.mpr p1)]
  refine ⟨a, ?_⟩
  have b : 1 + m * r ≤ (1 + r) ^ m := one_add_mul_le_pow (by linarith) m
  have d : (1 + r) ^ m * (1 - r) ^ m ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [le_div_iff₀ (mul_pos (by linarith) r0)]
  have mr : 0 ≤ (m : ℝ) * r := by positivity
  nlinarith [mul_le_mul b a (by linarith) (by positivity)]

/-! ### Gates that act step by step -/

/-- A gate with memory `M`: at step `i` it reads its coins, its memory and the verdict on candidate `i`; it writes the memory and
says whether to open candidate `i`. -/
structure Machine (U M : Type*) [MeasurableSpace U] [MeasurableSpace M] where
  start : M
  step : ℕ → U × M × Bool → M × Bool
  meas : ∀ i, Measurable (step i)

variable {M : Type*} [MeasurableSpace M]

/-- The memory before step `i`. -/
def Machine.state (g : Machine U M) (u : U) (v : ℕ → Bool) : ℕ → M
  | 0 => g.start
  | i + 1 => (g.step i (u, g.state u v i, v i)).1

lemma Machine.state_meas (g : Machine U M) : ∀ i, Measurable fun p : U × (ℕ → Bool) => g.state p.1 p.2 i
  | 0 => measurable_const
  | i + 1 => by
      have := g.state_meas i
      exact ((g.meas i).comp (measurable_fst.prodMk (this.prodMk ((measurable_pi_apply i).comp measurable_snd)))).fst

def Machine.rule (g : Machine U M) : Rule U where
  opens u v := {i | (g.step i (u, g.state u v i, v i)).2 = true}
  meas i := by
    have := g.state_meas i
    exact ((g.meas i).comp (measurable_fst.prodMk (this.prodMk ((measurable_pi_apply i).comp measurable_snd)))).snd
      (measurableSet_singleton true)

/-- Theorem 11 for a gate that decides on each candidate from its coins, its memory and the verdict. -/
theorem machine_capacity (g : Machine U M) (κ : Measure U) [IsProbabilityMeasure κ] {c f : I} {S : ℝ} (hc : (c : ℝ) < 1)
    (hf : (f : ℝ) < 1) (hcf : (c : ℝ) + f ≤ 1) (safe : Safe g.rule κ c f S) (m : ℕ) :
    (run κ c f fun _ => .good).real {p | (m : ℕ∞) ≤ (g.rule.opens p.1 p.2).encard}
      * (1 - (1 - (c : ℝ) / (1 - c) * (f / (1 - f))) ^ m) ≤ S :=
  capacity g.rule κ hc hf hcf safe m

/-! ### The gate that tosses one coin -/

/-- One coin; if it shows `true`, open every candidate. -/
def allOrNothing : Rule Bool where
  opens u _ := {_i | u = true}
  meas _ := measurable_fst (measurableSet_singleton true)

/-- **The theorem limits the chance and not the average.**  The gate that opens everything with chance `S` is safe; for every `m` it
opens `m` or more good systems with chance exactly `S`; and the expected number of openings is infinite if `S > 0`. -/
theorem allOrNothing_spec (S c f : I) :
    Safe allOrNothing (coin S) c f S ∧
    (∀ m : ℕ, m ≠ 0 → (run (coin S) c f fun _ => .good).real {p | (m : ℕ∞) ≤ (allOrNothing.opens p.1 p.2).encard} = S) ∧
    (0 < (S : ℝ) → ∫⁻ p, ((allOrNothing.opens p.1 p.2).encard : ℝ≥0∞) ∂(run (coin S) c f fun _ => .good) = ⊤) := by
  have inst : ∀ τ, IsProbabilityMeasure (run (coin S) c f τ) := fun τ => by unfold run; infer_instance
  have base : ∀ τ, run (coin S) c f τ {p | p.1 = true} = ENNReal.ofReal S := fun τ => by
    have : {p : Bool × (ℕ → Bool) | p.1 = true} = {true} ×ˢ Set.univ := by ext p; simp
    rw [this, run, prod_prod, coin_true, measure_univ, mul_one]
  have full : ∀ p : Bool × (ℕ → Bool), p.1 = true → allOrNothing.opens p.1 p.2 = Set.univ := fun p hp => by
    ext i; simp [allOrNothing, hp]
  refine ⟨fun τ => ?_, fun m hm => ?_, fun hS => ?_⟩
  · calc _ ≤ (run (coin S) c f τ).real {p | p.1 = true} := measureReal_mono (by rintro p ⟨i, hi, _⟩; exact hi)
      _ = S := by rw [Measure.real, base, ENNReal.toReal_ofReal S.2.1]
  · have : {p : Bool × (ℕ → Bool) | (m : ℕ∞) ≤ (allOrNothing.opens p.1 p.2).encard} = {p | p.1 = true} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        by_contra hp
        have : allOrNothing.opens p.1 p.2 = ∅ := by ext i; simp [allOrNothing, hp]
        rw [this, Set.encard_empty] at h
        exact hm (by exact_mod_cast le_antisymm h zero_le)
      · intro hp; rw [full p hp, Set.encard_univ]; simp
    rw [this, Measure.real, base, ENNReal.toReal_ofReal S.2.1]
  · have hms : MeasurableSet {p : Bool × (ℕ → Bool) | p.1 = true} := measurable_fst (measurableSet_singleton true)
    rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ⊤ * run (coin S) c f (fun _ => .good) {p | p.1 = true} := by
          rw [base, ENNReal.top_mul (by simpa using hS)]
      _ = ∫⁻ p, {p : Bool × (ℕ → Bool) | p.1 = true}.indicator (fun _ => ⊤) p ∂(run (coin S) c f fun _ => .good) :=
          (lintegral_indicator_const hms _).symm
      _ ≤ _ := by
          refine lintegral_mono fun p => ?_
          by_cases hp : p.1 = true
          · rw [full p hp, Set.encard_univ]; simp
          · rw [Set.indicator_of_notMem (by simpa using hp)]; exact zero_le

end Gate.Capacity
