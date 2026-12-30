import Mathlib
/-! The strict rule: a candidate needs an outside family at least as capable. -/
namespace Gate.Frontier
variable {F : Type*} [DecidableEq F]

/-- `M f` is the strength of the strongest model family `f` has made. Under the strict rule family `f`
may make a model of strength `x` only if some other family has made one at least as strong. -/
inductive Step (M : F → ℝ) : (F → ℝ) → Prop
  | make (f : F) (x : ℝ) (g : F) (hg : g ≠ f) (hx : x ≤ M g) :
      Step M (Function.update M f (max (M f) x))

/-- Any number of permitted steps. -/
abbrev Reach (M M' : F → ℝ) : Prop := Relation.ReflTransGen Step M M'

theorem step_le {M M' : F → ℝ} (h : Step M M') {T : ℝ} (hT : ∀ f, M f ≤ T) : ∀ f, M' f ≤ T := by
  cases h with
  | make f x g hg hx =>
    intro k
    by_cases hk : k = f
    · subst hk; simpa using ⟨hT k, hx.trans (hT g)⟩
    · simpa [Function.update_of_ne hk] using hT k

theorem step_mono {M M' : F → ℝ} (h : Step M M') : ∀ f, M f ≤ M' f := by
  cases h with
  | make f x g hg hx =>
    intro k
    by_cases hk : k = f
    · subst hk; simp
    · simp [Function.update_of_ne hk]

/-- **The frontier never moves.** Whatever is made, in whatever order, nothing exceeds the strongest
model of the first day. -/
theorem frontier_fixed {M M' : F → ℝ} (h : Reach M M') {T : ℝ} (hT : ∀ f, M f ≤ T) :
    ∀ f, M' f ≤ T := by
  induction h with
  | refl => exact hT
  | tail _ hs ih => exact step_le hs ih

theorem reach_mono {M M' : F → ℝ} (h : Reach M M') : ∀ f, M f ≤ M' f := by
  induction h with
  | refl => intro f; exact le_rfl
  | tail _ hs ih => intro f; exact (ih f).trans (step_mono hs f)

/-- The strongest family cannot improve at all. -/
theorem leader_fixed {M M' : F → ℝ} (h : Reach M M') (l : F) (hl : ∀ f, M f ≤ M l) :
    M' l = M l :=
  le_antisymm (frontier_fixed h hl l) (reach_mono h l)

/-- Every other family can catch up, and no further. -/
theorem others_catch_up (M : F → ℝ) (l f : F) (hf : f ≠ l) (hl : ∀ g, M g ≤ M l) :
    (∃ M', Reach M M' ∧ M' f = M l) ∧ ∀ M', Reach M M' → M' f ≤ M l := by
  refine ⟨⟨_, Relation.ReflTransGen.single (Step.make f (M l) l hf.symm le_rfl), ?_⟩,
    fun M' h => frontier_fixed h hl f⟩
  simp [hl f]

/-- The weaker rule: an outside family's evidence is accepted up to `δ` beyond its own strength. -/
inductive StepBy (δ : ℝ) (M : F → ℝ) : (F → ℝ) → Prop
  | make (f : F) (x : ℝ) (g : F) (hg : g ≠ f) (hx : x ≤ M g + δ) :
      StepBy δ M (Function.update M f (max (M f) x))

theorem stepBy_mono {δ : ℝ} {M M' : F → ℝ} (h : StepBy δ M M') : ∀ f, M f ≤ M' f := by
  cases h with
  | make f x g hg hx =>
    intro k
    by_cases hk : k = f
    · subst hk; simp
    · simp [Function.update_of_ne hk]

/-- **The leader waits.** A family that has improved at all is at most `δ` ahead of some other family. -/
theorem leader_waits {δ : ℝ} {M M' : F → ℝ} (h : Relation.ReflTransGen (StepBy δ) M M') :
    ∀ f, M' f ≤ M f ∨ ∃ g, g ≠ f ∧ M' f ≤ M' g + δ := by
  induction h with
  | refl => intro f; exact Or.inl le_rfl
  | @tail A B _ hs ih =>
    have mono := stepBy_mono hs
    cases hs with
    | make f x g hg hx =>
      intro k
      have old : A k ≤ M k ∨ ∃ g', g' ≠ k ∧ A k ≤ Function.update A f (max (A f) x) g' + δ := by
        rcases ih k with h1 | ⟨g', h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨g', h2, by linarith [mono g']⟩
      by_cases hk : k = f
      · subst hk
        rw [Function.update_self]
        rcases le_total (A k) x with hx' | hx'
        · rw [max_eq_right hx']
          have mg := mono g
          rw [max_eq_right hx'] at mg
          exact Or.inr ⟨g, hg, by linarith⟩
        · rw [max_eq_left hx']
          rcases old with h1 | ⟨g', h2, h3⟩
          · exact Or.inl h1
          · rw [max_eq_left hx'] at h3; exact Or.inr ⟨g', h2, h3⟩
      · rw [Function.update_of_ne hk]; exact old

/-- Each step moves the frontier by at most `δ`. -/
theorem frontier_step {δ : ℝ} (hδ : 0 ≤ δ) {M M' : F → ℝ} (h : StepBy δ M M') {T : ℝ}
    (hT : ∀ f, M f ≤ T) : ∀ f, M' f ≤ T + δ := by
  cases h with
  | make f x g hg hx =>
    intro k
    by_cases hk : k = f
    · subst hk; rw [Function.update_self]
      exact max_le (by linarith [hT k]) (by linarith [hT g])
    · rw [Function.update_of_ne hk]; linarith [hT k]

end Gate.Frontier
