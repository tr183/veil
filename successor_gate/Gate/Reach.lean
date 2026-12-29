import Mathlib
/-! The frontier moves exactly as far as checking outruns making. -/
open Filter Topology
namespace Gate.Reach
variable {F : Type*} [DecidableEq F]

/-- `v y` is the strongest candidate that outsiders of strength `y` can examine. Lineage `f` may make a model of
strength `x` only if `x ≤ v (M g)` for some other lineage `g`. -/
inductive Step (v : ℝ → ℝ) (M : F → ℝ) : (F → ℝ) → Prop
  | make (f : F) (x : ℝ) (g : F) (hg : g ≠ f) (hx : x ≤ v (M g)) :
      Step v M (Function.update M f (max (M f) x))

theorem step_le {v : ℝ → ℝ} (hv : Monotone v) {T T' : ℝ} (h1 : T ≤ T') (h2 : v T ≤ T') {M M' : F → ℝ}
    (h : Step v M M') (hT : ∀ f, M f ≤ T) : ∀ f, M' f ≤ T' := by
  cases h with
  | make f x g hg hx =>
    intro k
    by_cases hk : k = f
    · subst hk; rw [Function.update_self]
      exact max_le ((hT k).trans h1) (hx.trans ((hv (hT g)).trans h2))
    · rw [Function.update_of_ne hk]; exact (hT k).trans h1

/-- **(a) The ceiling.** Where checking does not outrun making, `v T ≤ T`, nothing permitted ever passes `T`. -/
theorem ceiling {v : ℝ → ℝ} (hv : Monotone v) {T : ℝ} (h : v T ≤ T) {M M' : F → ℝ}
    (hr : Relation.ReflTransGen (Step v) M M') (hT : ∀ f, M f ≤ T) : ∀ f, M' f ≤ T := by
  induction hr with
  | refl => exact hT
  | tail _ hs ih => exact step_le hv le_rfl h hs ih

/-- `n` permitted steps. -/
inductive Steps (v : ℝ → ℝ) : ℕ → (F → ℝ) → (F → ℝ) → Prop
  | zero (M : F → ℝ) : Steps v 0 M M
  | succ {n : ℕ} {M A M' : F → ℝ} (h : Steps v n M A) (s : Step v A M') : Steps v (n + 1) M M'

/-- **(c) The price.** After `n` steps nothing passes `v` applied `n` times to the first frontier. If each step costs
at least `c` out of `S`, then `n ≤ S / c`. -/
theorem after_steps {v : ℝ → ℝ} (hv : Monotone v) (hup : ∀ y, y ≤ v y) {n : ℕ} {M M' : F → ℝ}
    (h : Steps v n M M') {T : ℝ} (hT : ∀ f, M f ≤ T) : ∀ f, M' f ≤ v^[n] T := by
  induction h with
  | zero M => simpa using hT
  | succ _ s ih =>
    rw [Function.iterate_succ_apply']
    exact step_le hv (hup _) le_rfl s (ih hT)

theorem iterate_passes {v : ℝ → ℝ} {T₀ T : ℝ} (h0 : T₀ < T) (hc : ContinuousOn v (Set.Icc T₀ T))
    (hup : ∀ y ∈ Set.Icc T₀ T, y < v y) : ∃ n, T < v^[n] T₀ := by
  by_contra hno
  push Not at hno
  have hin : ∀ n, v^[n] T₀ ∈ Set.Icc T₀ T := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, h0.le⟩
    | succ n ih =>
      refine ⟨?_, hno _⟩
      rw [Function.iterate_succ_apply']
      exact ih.1.trans (hup _ ih).le
  have hmono : Monotone fun n => v^[n] T₀ := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']; exact (hup _ (hin n)).le
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun n => v^[n] T₀) atTop (𝓝 L) :=
    ⟨_, tendsto_atTop_ciSup hmono ⟨T, by rintro _ ⟨n, rfl⟩; exact hno n⟩⟩
  have hLin : L ∈ Set.Icc T₀ T := isClosed_Icc.mem_of_tendsto hL (Eventually.of_forall hin)
  have h1 : Tendsto (fun n => v (v^[n] T₀)) atTop (𝓝 (v L)) :=
    (hc L hLin).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hL, Eventually.of_forall hin⟩)
  have h2 : Tendsto (fun n => v (v^[n] T₀)) atTop (𝓝 L) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr hL
    simpa only [Function.iterate_succ_apply'] using this
  exact (hup L hLin).ne (tendsto_nhds_unique h2 h1)

/-- **(b) The climb.** Where checking outruns making all the way, `y < v y` on `[T₀, T]`, two lineages taking turns
pass `T` in finitely many steps. -/
theorem climb {v : ℝ → ℝ} (hv : Monotone v) {T₀ T : ℝ} (h0 : T₀ < T)
    (hc : ContinuousOn v (Set.Icc T₀ T)) (hup : ∀ y ∈ Set.Icc T₀ T, y < v y) (f g : F) (hfg : f ≠ g)
    (M : F → ℝ) (hM : T₀ ≤ M f) : ∃ M', Relation.ReflTransGen (Step v) M M' ∧ ∃ k, T < M' k := by
  have key : ∀ n, ∃ M' : F → ℝ, Relation.ReflTransGen (Step v) M M' ∧
      (v^[n] T₀ ≤ M' f ∨ v^[n] T₀ ≤ M' g) := by
    intro n
    induction n with
    | zero => exact ⟨M, .refl, Or.inl hM⟩
    | succ n ih =>
      obtain ⟨A, hA, hk⟩ := ih
      rw [Function.iterate_succ_apply']
      rcases hk with hk | hk
      · refine ⟨_, hA.tail (Step.make g (v (A f)) f hfg le_rfl), Or.inr ?_⟩
        rw [Function.update_self]; exact (hv hk).trans (le_max_right _ _)
      · refine ⟨_, hA.tail (Step.make f (v (A g)) g hfg.symm le_rfl), Or.inl ?_⟩
        rw [Function.update_self]; exact (hv hk).trans (le_max_right _ _)
  obtain ⟨n, hn⟩ := iterate_passes h0 hc hup
  obtain ⟨M', h, hk | hk⟩ := key n
  · exact ⟨M', h, f, hn.trans_le hk⟩
  · exact ⟨M', h, g, hn.trans_le hk⟩

end Gate.Reach
