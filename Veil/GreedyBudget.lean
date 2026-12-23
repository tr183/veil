/- veil: release 57, the greedy choice within a budget (Proposition 10.29(c)). PROOFS, 23 December 2026.
The statements are those of statements/GreedyBudget_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`. -/
import Mathlib
import Veil.AdviseProps

/-!
# Veil.GreedyBudget: what a greedy choice of safeguards removes within a budget (Proposition 10.29(c))

Safeguards are on or off, and `f I` is what the set `I` of them is worth: in Section 5, `removed Φ I = Φ ∅ − Φ I`, the
bound removed, for the bound `Φ I` with `I` installed. `c x > 0` is the cost of `x`, costs add, and `B` is the budget.

1. `removed_submodular_iff`: the bound removed is submodular exactly when every two safeguards are substitutes,
   whatever else is installed.
2. The greedy choice as a program runs it. `Run`: at each step the most gain per unit of cost among the safeguards
   that still fit, ties broken in any way. `run_exists`, `run_affordable`: it ends, within the budget. `Pass`,
   `pass_is_run`: one pass that drops what does not fit, as Khuller, Moss, and Naor state it, ends where a run ends.
3. `greedy_or_single`: the better of the greedy choice and the best single safeguard is worth at least `(1 − 1/e)/2`
   of what any set within the budget is worth; `greedy_plus_single`, the two together at least `1 − 1/e` of it, or the
   greedy choice alone all of it.
4. `best_completion_of_three`: the best of the greedy completions of every set of at most three is worth at least `1 −
   1/e` of it. `completions_of_k`: of every set of at most `k`, at least `min(1 − 1/k, 1 − 1/e)`; so pairs already
   give a half, `best_completion_of_two`.
5. The bound: `greedy_removes` and `completions_remove`, for safeguards that are substitutes and never raise the
   bound. `productRoute_substitutes`: so it is on every route of terms that must all fail together, each at the best
   certificate installed for it; `substitutes_sum`: and on sums of such routes.

Premises: every two safeguards are substitutes in every context (or `f` is submodular); no safeguard raises the bound;
every cost is above `0`. The argument is that of the works the paper cites, with one lemma, `run_core`, behind both
guarantees: up to the first step at which the best that the comparison set has left no longer fits, each unit of cost
closes its share of the gap. Not here: that no program of polynomial length does better than `1 − 1/e`; safeguards at
several levels; the count of steps. Controls: `Veil.GreedyBudgetControls`. -/

open Finset

namespace Veil.GreedyBudget

/-! ## 1. The bound removed, and safeguards that are substitutes -/

section Sets
variable {ι : Type*} [DecidableEq ι]

/-- (definition) What the safeguard `x` adds to a set `A` that is installed. -/
def gain (f : Finset ι → ℝ) (A : Finset ι) (x : ι) : ℝ := f (insert x A) - f A

/-- (definition) A set function is submodular. -/
def Submodular (f : Finset ι → ℝ) : Prop := ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- (definition) **Every two safeguards are substitutes, whatever else is installed (Proposition 10.29).** `Φ I` is the
bound with the set `I` installed. The mixed difference of any two others is at least `0`: each makes the other worth
less. -/
def Substitutes (Φ : Finset ι → ℝ) : Prop :=
  ∀ (I : Finset ι) (x y : ι), x ∉ I → y ∉ I → x ≠ y →
    0 ≤ Φ I - Φ (insert x I) - Φ (insert y I) + Φ (insert x (insert y I))

/-- (definition) The bound removed by the set `I`. -/
def removed (Φ : Finset ι → ℝ) (I : Finset ι) : ℝ := Φ ∅ - Φ I

/-- (helper) Under submodularity the gain of `x` falls as others are installed. -/
theorem gain_antitone {f : Finset ι → ℝ} (hf : Submodular f) {A B : Finset ι} (hAB : A ⊆ B) {x : ι} (hx : x ∉ B) :
    gain f B x ≤ gain f A x := by
  have h1 := hf (insert x A) B
  have h2 : insert x A ∪ B = insert x B := by rw [insert_union, union_eq_right.mpr hAB]
  have h3 : insert x A ∩ B = A := by rw [insert_inter_of_notMem hx, inter_eq_left.mpr hAB]
  rw [h2, h3] at h1
  unfold gain; linarith

/-- (helper) Installing a set adds at most the sum of its gains. -/
theorem union_le_gains {f : Finset ι → ℝ} (hf : Submodular f) (G T : Finset ι) (hT : Disjoint G T) :
    f (G ∪ T) - f G ≤ ∑ o ∈ T, gain f G o := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert o T ho ih =>
    have h1 : Disjoint G T := hT.mono_right (subset_insert o T)
    have h2 : o ∉ G := fun h => (disjoint_left.mp hT h) (mem_insert_self o T)
    have h3 := gain_antitone hf (A := G) (B := G ∪ T) subset_union_left (x := o) (by simp [h2, ho])
    rw [sum_insert ho, union_insert]
    have h4 := ih h1
    unfold gain at h3 ⊢
    unfold gain at h4
    linarith

/-- (helper) Pairwise substitutes: the gain of `x` falls as a whole set is added. -/
theorem removed_gain_antitone {Φ : Finset ι → ℝ} (h : Substitutes Φ) {A B : Finset ι} (hAB : A ⊆ B) {x : ι}
    (hx : x ∉ B) : gain (removed Φ) B x ≤ gain (removed Φ) A x := by
  obtain ⟨T, hT, rfl⟩ : ∃ T, Disjoint A T ∧ B = A ∪ T := ⟨B \ A, disjoint_sdiff, (union_sdiff_of_subset hAB).symm⟩
  clear hAB
  induction T using Finset.induction_on with
  | empty => simp
  | insert o T ho ih =>
    have h1 : Disjoint A T := hT.mono_right (subset_insert o T)
    have h2 : o ∉ A := fun h => (disjoint_left.mp hT h) (mem_insert_self o T)
    rw [union_insert] at hx ⊢
    have h3 : x ∉ A ∪ T := fun h => hx (mem_insert_of_mem h)
    have h4 : x ≠ o := fun h => hx (h ▸ mem_insert_self _ _)
    refine le_trans ?_ (ih h1 h3)
    have h5 := h (A ∪ T) x o h3 (by simp [h2, ho]) h4
    unfold gain removed; linarith

/-- **Substitutes are submodularity (Proposition 10.29(c)).** With safeguards on or off, the bound removed is a
submodular function of the set installed exactly when every two safeguards are substitutes, whatever else is
installed. -/
theorem removed_submodular_iff (Φ : Finset ι → ℝ) : Submodular (removed Φ) ↔ Substitutes Φ := by
  constructor
  · intro h I x y hx hy hxy
    have h1 := gain_antitone h (A := I) (B := insert y I) (subset_insert y I) (x := x) (by simp [hx, hxy])
    unfold gain removed at h1; linarith
  · intro h A B
    -- add the elements of `A \ B` one by one, to `A ∩ B` and to `B`
    have key : ∀ T : Finset ι, Disjoint T B → ∀ C ⊆ B,
        removed Φ (T ∪ B) - removed Φ B ≤ removed Φ (T ∪ C) - removed Φ C := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ C _; simp
      | insert o T ho ih =>
        intro hT C hC
        have h1 : Disjoint T B := hT.mono_left (subset_insert o T)
        have h2 : o ∉ B := disjoint_left.mp hT (mem_insert_self o T)
        have h3 := ih h1 C hC
        have h4 := removed_gain_antitone h (A := T ∪ C) (B := T ∪ B) (union_subset_union_right hC) (x := o)
          (by simp [h2, ho])
        rw [insert_union, insert_union]
        unfold gain at h4
        linarith
    have h1 := key (A \ B) sdiff_disjoint (A ∩ B) inter_subset_right
    rw [sdiff_union_self_eq_union, sdiff_union_inter] at h1
    linarith

end Sets

/-! ## 2. The greedy choice as a run -/

section Greedy
variable {ι : Type*} [DecidableEq ι]

/-- (definition) The cost of a set of safeguards. -/
def cost (c : ι → ℝ) (A : Finset ι) : ℝ := ∑ x ∈ A, c x

/-- (definition) **The greedy choice, as a program runs it (Proposition 10.29(c)).** `Run f c B G G'`: from the set `G`
installed the program ends at `G'`. While some safeguard that is not installed still fits the budget `B`, it takes one
with the most gain per unit of cost among those that fit, ties broken in any way; what no longer fits is skipped. It
stops when nothing fits; it may also stop when nothing that fits gains anything. -/
inductive Run (f : Finset ι → ℝ) (c : ι → ℝ) (B : ℝ) : Finset ι → Finset ι → Prop
  /-- nothing that fits gains anything; in particular, nothing fits -/
  | stop {G : Finset ι} (h : ∀ x ∉ G, cost c G + c x ≤ B → gain f G x ≤ 0) : Run f c B G G
  /-- take a safeguard with the most gain per unit of cost among those that fit -/
  | take {G G' : Finset ι} (x : ι) (hx : x ∉ G) (hfit : cost c G + c x ≤ B)
      (hbest : ∀ y ∉ G, cost c G + c y ≤ B → gain f G y / c y ≤ gain f G x / c x) (h : Run f c B (insert x G) G') :
      Run f c B G G'

/-- (helper) A run only adds. -/
theorem run_subset {f : Finset ι → ℝ} {c : ι → ℝ} {B : ℝ} {G G' : Finset ι} (h : Run f c B G G') : G ⊆ G' := by
  induction h with
  | stop _ => exact Subset.rfl
  | take x _ _ _ _ ih => exact (subset_insert x _).trans ih

/-- **A run stays within the budget.** -/
theorem run_affordable {f : Finset ι → ℝ} {c : ι → ℝ} {B : ℝ} {G G' : Finset ι} (h : Run f c B G G')
    (hG : cost c G ≤ B) : cost c G' ≤ B := by
  induction h with
  | stop _ => exact hG
  | take x hx hfit _ _ ih => exact ih (by unfold cost at hfit ⊢; rw [sum_insert hx]; linarith)

/-- **A run exists from every start,** and ends where nothing more fits, when there are finitely many safeguards. -/
theorem run_exists [Fintype ι] (f : Finset ι → ℝ) (c : ι → ℝ) (B : ℝ) (G : Finset ι) :
    ∃ G', Run f c B G G' ∧ ∀ x ∉ G', B < cost c G' + c x := by
  induction hn : (univ \ G).card using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases h : ∃ x, x ∉ G ∧ cost c G + c x ≤ B
    · obtain ⟨x0, h0, h1⟩ := h
      obtain ⟨x, hx, hmax⟩ := exists_max_image (univ.filter fun x => x ∉ G ∧ cost c G + c x ≤ B)
        (fun x => gain f G x / c x) ⟨x0, by simp [h0, h1]⟩
      obtain ⟨hxG, hfit⟩ := (mem_filter.mp hx).2
      have h2 : (univ \ insert x G).card < n := by
        rw [← hn]
        refine card_lt_card ((ssubset_iff_of_subset (sdiff_subset_sdiff Subset.rfl (subset_insert x G))).mpr
          ⟨x, ?_, ?_⟩)
        · simp [hxG]
        · simp
      obtain ⟨G', h3, h4⟩ := ih _ h2 (insert x G) rfl
      exact ⟨G', .take x hxG hfit (fun y hy h5 => hmax y (by simp [hy, h5])) h3, h4⟩
    · push Not at h
      exact ⟨G, .stop fun x hx h1 => absurd h1 (not_le.mpr (h x hx)), h⟩

/-- (definition) The same choice in the form of one pass (Khuller, Moss, and Naor 1999): `U` is what has not been looked
at. The program takes the safeguard of `U` with the most gain per unit of cost, installs it if it fits, and drops it if
not. -/
inductive Pass (f : Finset ι → ℝ) (c : ι → ℝ) (B : ℝ) : Finset ι → Finset ι → Finset ι → Prop
  /-- everything has been looked at -/
  | done {G : Finset ι} : Pass f c B G ∅ G
  /-- the best of `U` fits and is installed -/
  | take {G U G' : Finset ι} (x : ι) (hx : x ∈ U) (hbest : ∀ y ∈ U, gain f G y / c y ≤ gain f G x / c x)
      (hfit : cost c G + c x ≤ B) (h : Pass f c B (insert x G) (U.erase x) G') : Pass f c B G U G'
  /-- the best of `U` does not fit and is dropped -/
  | skip {G U G' : Finset ι} (x : ι) (hx : x ∈ U) (hbest : ∀ y ∈ U, gain f G y / c y ≤ gain f G x / c x)
      (hfit : B < cost c G + c x) (h : Pass f c B G (U.erase x) G') : Pass f c B G U G'

/-- **One pass is a run.** With costs at least `0`, whatever one pass over all safeguards ends at, a run ends at too. So
what is proved of every run holds of both programs. -/
theorem pass_is_run [Fintype ι] {f : Finset ι → ℝ} {c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) {B : ℝ} {G G' : Finset ι}
    (h : Pass f c B G (univ \ G) G') : Run f c B G G' := by
  have key : ∀ {G U G' : Finset ι}, Pass f c B G U G' → Disjoint G U → (∀ y, y ∉ G → y ∉ U → B < cost c G + c y) →
      Run f c B G G' := by
    intro G U G' h
    induction h with
    | done => exact fun _ h2 => .stop fun x hx h3 => absurd h3 (not_le.mpr (h2 x hx (notMem_empty x)))
    | @take G U G' x hx hbest hfit _ ih =>
      intro h1 h2
      have hxG : x ∉ G := fun h => disjoint_left.mp h1 h hx
      refine .take x hxG hfit (fun y hy h3 => ?_) (ih ?_ fun y hy1 hy2 => ?_)
      · by_cases hyU : y ∈ U
        · exact hbest y hyU
        · exact absurd h3 (not_le.mpr (h2 y hy hyU))
      · rw [disjoint_left]
        intro y hy1 hy2
        obtain ⟨hyx, hyU⟩ := mem_erase.mp hy2
        rcases mem_insert.mp hy1 with h3 | h3
        · exact hyx h3
        · exact disjoint_left.mp h1 h3 hyU
      · have h3 : y ≠ x := fun h => hy1 (h ▸ mem_insert_self _ _)
        have h4 := h2 y (fun h => hy1 (mem_insert_of_mem h)) fun h => hy2 (mem_erase.mpr ⟨h3, h⟩)
        have h5 : cost c (insert x G) = c x + cost c G := sum_insert hxG
        rw [h5]; linarith [hc x]
    | @skip G U G' x hx _ hfit _ ih =>
      intro h1 h2
      refine ih (h1.mono_right (erase_subset x U)) fun y hy1 hy2 => ?_
      by_cases h3 : y = x
      · rw [h3]; exact hfit
      · exact h2 y hy1 fun h => hy2 (mem_erase.mpr ⟨h3, h⟩)
  exact key h disjoint_sdiff fun y hy h1 => absurd (mem_sdiff.mpr ⟨mem_univ y, hy⟩) h1

/-- (helper) One step with the most gain per unit of cost of all that an affordable set `O` has left closes at least the
share `c_x/B'` of the way to `f O`, with `B'` a budget that covers what `O` has left. -/
theorem best_step {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) {c : ι → ℝ}
    (hc : ∀ x, 0 < c x) {B' : ℝ} (hB : 0 < B') {O G : Finset ι} (hO : cost c (O \ G) ≤ B') {x : ι}
    (hbest : ∀ o ∈ O \ G, gain f G o / c o ≤ gain f G x / c x) (h0 : 0 ≤ f O - f G) :
    f O - f (insert x G) ≤ Real.exp (-(c x / B')) * (f O - f G) := by
  have hg : 0 ≤ gain f G x := by
    have := hmono G (insert x G) (subset_insert x G)
    unfold gain; linarith
  have h1 : f O - f G ≤ ∑ o ∈ O \ G, gain f G o := by
    have h2 := union_le_gains hf G (O \ G) disjoint_sdiff
    have h3 := hmono O (G ∪ O \ G) (by rw [union_sdiff_self_eq_union]; exact subset_union_right)
    linarith
  have h2 : ∑ o ∈ O \ G, gain f G o ≤ gain f G x / c x * B' := by
    calc ∑ o ∈ O \ G, gain f G o ≤ ∑ o ∈ O \ G, gain f G x / c x * c o :=
          sum_le_sum fun o ho => (div_le_iff₀ (hc o)).mp (hbest o ho)
      _ = gain f G x / c x * cost c (O \ G) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hO (div_nonneg hg (hc x).le)
  have h3 : c x / B' * (f O - f G) ≤ gain f G x := by
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (div_nonneg (hc x).le hB.le)
    refine h4.trans (le_of_eq ?_)
    have := (hc x).ne'; have := hB.ne'
    field_simp
  have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(c x / B'))) h0
  unfold gain at h3
  linarith

/-- (helper) **The one argument behind both guarantees.** From a set `S`, with `O` affordable together with it, a run
ends at least at `f O`, or some safeguard `o` of `O` closes the gap: what the run removes, plus what `o` adds to `S`,
is at least `f S + (1 − 1/e)(f O − f S)`. -/
theorem run_core {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) {c : ι → ℝ}
    (hc : ∀ x, 0 < c x) {B : ℝ} {O S : Finset ι} (hO : cost c S + cost c (O \ S) ≤ B) {G G' : Finset ι}
    (h : Run f c B G G') (hSG : S ⊆ G)
    (hinv : f O - f G ≤ Real.exp (-((cost c G - cost c S) / (B - cost c S))) * (f O - f S)) :
    f O ≤ f G' ∨ ∃ o ∈ O \ S, f S + (1 - Real.exp (-1)) * (f O - f S) ≤ f G' + gain f S o := by
  -- what `O` has left at `G` fits the budget that `S` leaves
  have hleft : ∀ {G : Finset ι}, S ⊆ G → cost c (O \ G) ≤ B - cost c S := fun {G} hG => by
    have : cost c (O \ G) ≤ cost c (O \ S) :=
      sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff Subset.rfl hG) fun x _ _ => (hc x).le
    linarith
  -- the best of what `O` has left does not fit: the gap is closed
  have hclose : ∀ {G G' : Finset ι}, S ⊆ G → f G ≤ f G' → 0 ≤ f O - f G →
      f O - f G ≤ Real.exp (-((cost c G - cost c S) / (B - cost c S))) * (f O - f S) → ∀ o ∈ O \ G,
      (∀ y ∈ O \ G, gain f G y / c y ≤ gain f G o / c o) → B < cost c G + c o →
      ∃ o ∈ O \ S, f S + (1 - Real.exp (-1)) * (f O - f S) ≤ f G' + gain f S o := by
    intro G G' hG hGG' h0 hinv o ho hbest hno
    have hoG : o ∉ G := (mem_sdiff.mp ho).2
    have hB : 0 < B - cost c S := by
      have h1 : c o ≤ cost c (O \ G) := single_le_sum (fun x _ => (hc x).le) ho
      linarith [hleft hG, hc o]
    refine ⟨o, sdiff_subset_sdiff Subset.rfl hG ho, ?_⟩
    have h1 := best_step hf hmono hc hB (hleft hG) hbest h0
    have h2 := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (-(c o / (B - cost c S)))).le
    rw [← mul_assoc, ← Real.exp_add] at h2
    have hS0 : 0 ≤ f O - f S := by linarith [hmono S G hG]
    have h3 : Real.exp (-(c o / (B - cost c S)) + -((cost c G - cost c S) / (B - cost c S))) ≤ Real.exp (-1) := by
      refine Real.exp_le_exp.mpr ?_
      have h4 : 1 ≤ (c o + (cost c G - cost c S)) / (B - cost c S) := by
        rw [le_div_iff₀ hB]; linarith
      rw [add_div] at h4; linarith
    have h5 := mul_le_mul_of_nonneg_right h3 hS0
    have h6 := gain_antitone hf hG hoG
    unfold gain at h6 ⊢
    linarith
  -- the best of what is left exists
  have hbestO : ∀ {G : Finset ι}, (O \ G).Nonempty → ∃ o ∈ O \ G, ∀ y ∈ O \ G, gain f G y / c y ≤ gain f G o / c o :=
    fun hne => exists_max_image _ _ hne
  have hdone : ∀ {G G' : Finset ι}, f G ≤ f G' → O \ G = ∅ → f O ≤ f G' := fun hG h1 =>
    (hmono _ _ (sdiff_eq_empty_iff_subset.mp h1)).trans hG
  induction h with
  | @stop G hstop =>
    rcases lt_or_ge (f O - f G) 0 with h0 | h0
    · left; linarith
    rcases (O \ G).eq_empty_or_nonempty with h1 | h1
    · exact Or.inl (hdone le_rfl h1)
    obtain ⟨o, ho, hbest⟩ := hbestO h1
    by_cases hfit : cost c G + c o ≤ B
    · -- the best that is left fits and gains nothing, so `O` has nothing left to gain
      left
      have h2 := hstop o (mem_sdiff.mp ho).2 hfit
      have h3 : ∀ y ∈ O \ G, gain f G y ≤ 0 := fun y hy => by
        have h4 := (hbest y hy).trans (div_nonpos_of_nonpos_of_nonneg h2 (hc o).le)
        rwa [div_le_iff₀ (hc y), zero_mul] at h4
      have h4 := union_le_gains hf G (O \ G) disjoint_sdiff
      have h5 := hmono O (G ∪ O \ G) (by rw [union_sdiff_self_eq_union]; exact subset_union_right)
      linarith [sum_nonpos h3]
    · exact Or.inr (hclose hSG le_rfl h0 hinv o ho hbest (not_le.mp hfit))
  | @take G G' x hx hfit hbestx hrun ih =>
    have hGG' : f G ≤ f G' := hmono _ _ ((subset_insert x G).trans (run_subset hrun))
    rcases lt_or_ge (f O - f G) 0 with h0 | h0
    · left; linarith
    rcases (O \ G).eq_empty_or_nonempty with h1 | h1
    · exact Or.inl (hdone hGG' h1)
    obtain ⟨o, ho, hbest⟩ := hbestO h1
    by_cases hfito : cost c G + c o ≤ B
    · -- `x` is at least as good as the best that `O` has left
      have hB : 0 < B - cost c S := by
        have h2 : c o ≤ cost c (O \ G) := single_le_sum (fun x _ => (hc x).le) ho
        linarith [hleft hSG, hc o]
      have h2 := best_step hf hmono hc hB (hleft hSG) (x := x)
        (fun y hy => (hbest y hy).trans (hbestx o (mem_sdiff.mp ho).2 hfito)) h0
      refine ih (hSG.trans (subset_insert x G)) (h2.trans ?_)
      refine (mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← mul_assoc, ← Real.exp_add]
      have h3 : cost c (insert x G) = c x + cost c G := sum_insert hx
      rw [h3]
      congr 2
      ring
    · exact Or.inr (hclose hSG hGG' h0 hinv o ho hbest (not_le.mp hfito))

/-- (helper) The same from the start of the run. -/
theorem run_from {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) {c : ι → ℝ}
    (hc : ∀ x, 0 < c x) {B : ℝ} {O S G' : Finset ι} (hO : cost c S + cost c (O \ S) ≤ B) (h : Run f c B S G') :
    f O ≤ f G' ∨ ∃ o ∈ O \ S, f S + (1 - Real.exp (-1)) * (f O - f S) ≤ f G' + gain f S o := by
  exact run_core hf hmono hc hO h Subset.rfl (by simp)

/-! ## 3. Greedy against the best single safeguard -/

/-- (helper) `1 − 1/e` is a share between `0` and `1`. -/
theorem share_mem : 0 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 1 := by
  have h : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  exact ⟨by linarith, by linarith [Real.exp_pos (-1)]⟩

/-- **Greedy and the best single safeguard together (Proposition 10.29(c)).** Let `f` be submodular, never fall as a
safeguard is added, and be `0` where none is installed, and let every cost be above `0`. Let a run from nothing end at
`G`, and let no single safeguard that fits the budget be worth more than `best`. Then for every set `O` within the
budget, `G` is worth at least `f O`, or `G` and `best` add up to at least `(1 − 1/e) f O`. -/
theorem greedy_plus_single {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) (h0 : f ∅ = 0)
    {c : ι → ℝ} (hc : ∀ x, 0 < c x) {B : ℝ} {G : Finset ι} (hG : Run f c B ∅ G) {best : ℝ}
    (hbest : ∀ x, c x ≤ B → f {x} ≤ best) (O : Finset ι) (hO : cost c O ≤ B) :
    f O ≤ f G ∨ (1 - Real.exp (-1)) * f O ≤ f G + best := by
  refine (run_from hf hmono hc (O := O) (by simpa [cost] using hO) hG).imp_right fun ⟨o, ho, h1⟩ => ?_
  have ho' : o ∈ O := (mem_sdiff.mp ho).1
  have h2 : c o ≤ B := (single_le_sum (fun x _ => (hc x).le) ho').trans hO
  have h3 := hbest o h2
  unfold gain at h1
  rw [h0, insert_empty_eq] at h1
  linarith

/-- **The better of the greedy choice and the best single safeguard (Proposition 10.29(c)).** In the same setting it
is worth at least `(1 − 1/e)/2` of what any set within the budget is worth. (Khuller, Moss, and Naor 1999, for
coverage; Krause and Guestrin 2005.) -/
theorem greedy_or_single {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) (h0 : f ∅ = 0)
    {c : ι → ℝ} (hc : ∀ x, 0 < c x) {B : ℝ} {G : Finset ι} (hG : Run f c B ∅ G) {best : ℝ}
    (hbest : ∀ x, c x ≤ B → f {x} ≤ best) (O : Finset ι) (hO : cost c O ≤ B) :
    (1 - Real.exp (-1)) / 2 * f O ≤ max (f G) best := by
  have hO0 : 0 ≤ f O := h0 ▸ hmono ∅ O (empty_subset O)
  have h1 := le_max_left (f G) best
  have h2 := le_max_right (f G) best
  have h3 := share_mem
  rcases greedy_plus_single hf hmono h0 hc hG hbest O hO with h | h
  · have h4 : (1 - Real.exp (-1)) / 2 * f O ≤ 1 * f O := mul_le_mul_of_nonneg_right (by linarith) hO0
    linarith
  · linarith

/-! ## 4. The greedy completions of every small set -/

/-- (helper) Of a set with at least `k` elements, `k` of them, each taken where it adds the most, leave no other that
adds more than `1/k` of what they are worth together. -/
theorem first_k {f : Finset ι → ℝ} (hf : Submodular f) (O : Finset ι) (k : ℕ) (hk : k ≤ O.card) :
    ∃ S ⊆ O, S.card = k ∧ ∀ y ∈ O \ S, k * gain f S y ≤ f S - f ∅ := by
  induction k with
  | zero => exact ⟨∅, empty_subset O, rfl, fun y _ => by simp⟩
  | succ k ih =>
    obtain ⟨S, hS, hcard, h1⟩ := ih (by omega)
    have hne : (O \ S).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hS]; omega
    obtain ⟨z, hz, hmax⟩ := exists_max_image (O \ S) (fun y => gain f S y) hne
    obtain ⟨hzO, hzS⟩ := mem_sdiff.mp hz
    refine ⟨insert z S, insert_subset hzO hS, by rw [card_insert_of_notMem hzS, hcard], fun y hy => ?_⟩
    obtain ⟨hyO, hyS⟩ := mem_sdiff.mp hy
    have hy' : y ∈ O \ S := mem_sdiff.mpr ⟨hyO, fun h => hyS (mem_insert_of_mem h)⟩
    have h2 := gain_antitone hf (subset_insert z S) hyS
    have h3 := hmax y hy'
    have h4 := h1 y hy'
    have h5 : (k : ℝ) * gain f (insert z S) y ≤ k * gain f S y := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
    have h6 : gain f S z = f (insert z S) - f S := rfl
    push_cast
    linarith

/-- **The greedy completions of every set of at most `k` (Proposition 10.29(c), after Sviridenko 2004).** In the
setting of `greedy_plus_single`, for `k ≥ 1` and any set `O` within the budget there is a set `S` of at most `k` of
its safeguards that every run from `S`, ties broken in any way, completes to at least `min(1 − 1/k, 1 − 1/e)` of `f
O`. -/
theorem completions_of_k {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) (h0 : f ∅ = 0)
    {c : ι → ℝ} (hc : ∀ x, 0 < c x) {B : ℝ} {k : ℕ} (hk : 1 ≤ k) (O : Finset ι) (hO : cost c O ≤ B) :
    ∃ S ⊆ O, S.card ≤ k ∧ cost c S ≤ B ∧
      ∀ G, Run f c B S G → min (1 - 1 / (k : ℝ)) (1 - Real.exp (-1)) * f O ≤ f G := by
  have hO0 : 0 ≤ f O := h0 ▸ hmono ∅ O (empty_subset O)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs := share_mem
  have hr1 := min_le_left (1 - 1 / (k : ℝ)) (1 - Real.exp (-1))
  have hr2 := min_le_right (1 - 1 / (k : ℝ)) (1 - Real.exp (-1))
  set r := min (1 - 1 / (k : ℝ)) (1 - Real.exp (-1))
  have hall : ∀ G, f O ≤ f G → r * f O ≤ f G := fun G h => by
    have := mul_le_mul_of_nonneg_right (show r ≤ 1 by linarith) hO0
    linarith
  rcases le_total O.card k with h | h
  · exact ⟨O, Subset.rfl, h, hO, fun G hG => hall G (hmono O G (run_subset hG))⟩
  · obtain ⟨S, hS, hcard, h1⟩ := first_k hf O k h
    have hcost : cost c S + cost c (O \ S) = cost c O := by
      unfold cost; rw [add_comm]; exact sum_sdiff hS
    have hS' : cost c S ≤ B := by
      have : 0 ≤ cost c (O \ S) := sum_nonneg fun x _ => (hc x).le
      linarith
    refine ⟨S, hS, hcard.le, hS', fun G hG => ?_⟩
    rcases run_from hf hmono hc (O := O) (by linarith) hG with h2 | ⟨o, ho, h2⟩
    · exact hall G h2
    · have h3 : gain f S o ≤ 1 / k * f S := by
        have h4 := h1 o ho
        rw [h0, sub_zero] at h4
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hk0]; linarith
      have hS0 : 0 ≤ f S := h0 ▸ hmono ∅ S (empty_subset S)
      have h5 := mul_le_mul_of_nonneg_right hr1 hS0
      have h6 := mul_le_mul_of_nonneg_right hr2 (sub_nonneg.mpr (hmono S O hS))
      nlinarith

/-- **The best of the greedy completions of every set of at most three (Proposition 10.29(c); Sviridenko 2004).** In
the setting of `greedy_plus_single`, let `comp S` be where a run from `S` ends, for every `S` of at most three
safeguards within the budget, and let none of these be worth more than `best`. Then `best` is at least `1 − 1/e` of
what any set within the budget is worth. -/
theorem best_completion_of_three {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B)
    (h0 : f ∅ = 0) {c : ι → ℝ} (hc : ∀ x, 0 < c x) {B : ℝ} (comp : Finset ι → Finset ι)
    (hcomp : ∀ S, S.card ≤ 3 → cost c S ≤ B → Run f c B S (comp S)) {best : ℝ}
    (hbest : ∀ S, S.card ≤ 3 → cost c S ≤ B → f (comp S) ≤ best) (O : Finset ι) (hO : cost c O ≤ B) :
    (1 - Real.exp (-1)) * f O ≤ best := by
  obtain ⟨S, _, h1, h2, h3⟩ := completions_of_k hf hmono h0 hc (k := 3) (by norm_num) O hO
  have h4 : min (1 - 1 / ((3 : ℕ) : ℝ)) (1 - Real.exp (-1)) = 1 - Real.exp (-1) := by
    refine min_eq_right ?_
    have h5 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have h6 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos 1) h5
    push_cast; linarith
  have h5 := h3 _ (hcomp S h1 h2)
  rw [h4] at h5
  exact h5.trans (hbest S h1 h2)

/-- **Pairs already give a half (beside Proposition 10.29(c)).** The best of the greedy completions of every set of at
most two is at least half of what any set within the budget is worth, more than the `(1 − 1/e)/2` of
`greedy_or_single`. -/
theorem best_completion_of_two {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B)
    (h0 : f ∅ = 0) {c : ι → ℝ} (hc : ∀ x, 0 < c x) {B : ℝ} (comp : Finset ι → Finset ι)
    (hcomp : ∀ S, S.card ≤ 2 → cost c S ≤ B → Run f c B S (comp S)) {best : ℝ}
    (hbest : ∀ S, S.card ≤ 2 → cost c S ≤ B → f (comp S) ≤ best) (O : Finset ι) (hO : cost c O ≤ B) :
    1 / 2 * f O ≤ best := by
  obtain ⟨S, _, h1, h2, h3⟩ := completions_of_k hf hmono h0 hc (k := 2) (by norm_num) O hO
  have h4 : min (1 - 1 / ((2 : ℕ) : ℝ)) (1 - Real.exp (-1)) = 1 / 2 := by
    have h6 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le)
    rw [min_eq_left (by push_cast; linarith)]; norm_num
  have h5 := h3 _ (hcomp S h1 h2)
  rw [h4] at h5
  exact h5.trans (hbest S h1 h2)

/-! ## 5. The bound removed by safeguards that are substitutes -/

/-- (helper) What the premises on the bound give for the bound removed. -/
theorem removed_facts {Φ : Finset ι → ℝ} (hsub : Substitutes Φ) (hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A) :
    Submodular (removed Φ) ∧ (∀ A B, A ⊆ B → removed Φ A ≤ removed Φ B) ∧ removed Φ ∅ = 0 := by
  exact ⟨(removed_submodular_iff Φ).mpr hsub, fun A B h => sub_le_sub_left (hΦ A B h) _, sub_self _⟩

/-- **Proposition 10.29(c), the greedy choice and the best single safeguard.** Let safeguards be on or off, each at a
cost above `0`. Let `Φ I` be the bound with the set `I` installed; let every two safeguards be substitutes, whatever
else is installed; and let no safeguard raise the bound. Let the greedy choice, by bound removed per unit of cost, end
at `G`, and let `s` be a single safeguard within the budget of least bound. Then the better of `G` and `{s}` removes
at least `(1 − 1/e)/2` of the bound that any configuration `O` within the budget removes. -/
theorem greedy_removes {Φ : Finset ι → ℝ} (hsub : Substitutes Φ) (hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A) {c : ι → ℝ}
    (hc : ∀ x, 0 < c x) {B : ℝ} {G : Finset ι} (hG : Run (removed Φ) c B ∅ G) {s : ι}
    (hs : ∀ x, c x ≤ B → Φ {s} ≤ Φ {x}) (O : Finset ι) (hO : cost c O ≤ B) :
    (1 - Real.exp (-1)) / 2 * (Φ ∅ - Φ O) ≤ Φ ∅ - min (Φ G) (Φ {s}) := by
  obtain ⟨h1, h2, h3⟩ := removed_facts hsub hΦ
  have h4 := greedy_or_single h1 h2 h3 hc hG (best := removed Φ {s}) (fun x hx => sub_le_sub_left (hs x hx) _) O hO
  refine h4.trans (le_of_eq ?_)
  unfold removed
  rw [max_sub_sub_left]

/-- **Proposition 10.29(c), the greedy completions of every set of at most three.** In the setting of
`greedy_removes`, the completion of least bound removes at least `1 − 1/e` of the bound that any configuration within
the budget removes. -/
theorem completions_remove {Φ : Finset ι → ℝ} (hsub : Substitutes Φ) (hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A) {c : ι → ℝ}
    (hc : ∀ x, 0 < c x) {B : ℝ} (comp : Finset ι → Finset ι)
    (hcomp : ∀ S, S.card ≤ 3 → cost c S ≤ B → Run (removed Φ) c B S (comp S)) {least : ℝ}
    (hleast : ∀ S, S.card ≤ 3 → cost c S ≤ B → least ≤ Φ (comp S)) (O : Finset ι) (hO : cost c O ≤ B) :
    (1 - Real.exp (-1)) * (Φ ∅ - Φ O) ≤ Φ ∅ - least := by
  obtain ⟨h1, h2, h3⟩ := removed_facts hsub hΦ
  exact best_completion_of_three h1 h2 h3 hc comp hcomp (fun S hS hS' => sub_le_sub_left (hleast S hS hS') _) O hO

/-- **Bounds that add up over routes keep the sign (Proposition 10.29).** A sum of bounds, one for each route, with
weights at least `0`, keeps the safeguards substitutes if they are for each route. -/
theorem substitutes_sum {R : Type*} (routes : Finset R) (w : R → ℝ) (hw : ∀ r ∈ routes, 0 ≤ w r) (Φ : R → Finset ι → ℝ)
    (h : ∀ r ∈ routes, Substitutes (Φ r)) : Substitutes fun I => ∑ r ∈ routes, w r * Φ r I := by
  intro I x y hx hy hxy
  dsimp only
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_nonneg fun r hr => ?_
  have h1 := mul_nonneg (hw r hr) (h r hr I x y hx hy hxy)
  linarith

/-- (definition) **A route of terms that must all fail together,** each at the best certificate installed for it: with
nothing installed the term `t` stands at `base t`; the safeguard `x` acts on the term `on x`, which it certifies at `v
x`. -/
noncomputable def productRoute {T : Type*} [Fintype T] [DecidableEq T] (base : T → ℝ) (on : ι → T) (v : ι → ℝ)
    (I : Finset ι) : ℝ := ∏ t, (I.filter fun x => on x = t).fold min (base t) v

/-- (helper) Installing `x` moves its own term only, to the better of the two certificates. -/
theorem term_insert {T : Type*} [DecidableEq T] (base : T → ℝ) (on : ι → T) (v : ι → ℝ) (I : Finset ι) {x : ι}
    (hx : x ∉ I) (t : T) : ((insert x I).filter fun x => on x = t).fold min (base t) v =
      if on x = t then min (v x) ((I.filter fun x => on x = t).fold min (base t) v) else
        (I.filter fun x => on x = t).fold min (base t) v := by
  rw [filter_insert]
  split_ifs with h
  · rw [fold_insert (by simp [hx])]
  · rfl

/-- **Safeguards on a route of terms that must all fail together are substitutes, and none raises the bound (Proposition
10.29(a) and (c)).** So `greedy_removes` and `completions_remove` hold of every such route, and of sums of them. -/
theorem productRoute_substitutes {T : Type*} [Fintype T] [DecidableEq T] (base : T → ℝ) (on : ι → T) (v : ι → ℝ)
    (hb : ∀ t, 0 ≤ base t) (hv : ∀ x, 0 ≤ v x) :
    Substitutes (productRoute base on v) ∧ ∀ A B, A ⊆ B → productRoute base on v B ≤ productRoute base on v A := by
  set a : Finset ι → T → ℝ := fun I t => (I.filter fun x => on x = t).fold min (base t) v with ha
  have h0 : ∀ I t, 0 ≤ a I t := fun I t => by
    simp only [ha]; rw [le_fold_min]; exact ⟨hb t, fun x _ => hv x⟩
  have hins : ∀ I x, x ∉ I → ∀ t, a (insert x I) t = if on x = t then min (v x) (a I t) else a I t :=
    fun I x hx t => term_insert base on v I hx t
  have hstep : ∀ I x, x ∉ I → productRoute base on v (insert x I) =
      min (v x) (a I (on x)) * ∏ t ∈ univ.erase (on x), a I t := fun I x hx => by
    show ∏ t, a (insert x I) t = _
    rw [← mul_prod_erase univ _ (mem_univ (on x)), hins I x hx, ite_eq_left rfl]
    congr 1
    exact prod_congr rfl fun t ht => by rw [hins I x hx, ite_eq_right (ne_of_mem_erase ht).symm]
  constructor
  · intro I x y hx hy hxy
    have hx' : x ∉ insert y I := by simp [hx, hxy]
    have e0 : productRoute base on v I = a I (on x) * ∏ t ∈ univ.erase (on x), a I t :=
      (mul_prod_erase univ _ (mem_univ (on x))).symm
    rw [hstep _ x hx', hstep I x hx, e0]
    by_cases h : on x = on y
    · -- two certificates of one term
      have e1 : productRoute base on v (insert y I) = min (v y) (a I (on x)) * ∏ t ∈ univ.erase (on x), a I t := by
        rw [hstep I y hy, h]
      have e2 : ∏ t ∈ univ.erase (on x), a (insert y I) t = ∏ t ∈ univ.erase (on x), a I t :=
        prod_congr rfl fun t ht => by rw [hins I y hy, ite_eq_right (h ▸ (ne_of_mem_erase ht).symm)]
      rw [e1, e2, hins I y hy, ite_eq_left h.symm]
      have hP : 0 ≤ ∏ t ∈ univ.erase (on x), a I t := prod_nonneg fun t _ => h0 I t
      have h1 : 0 ≤ a I (on x) - min (v x) (a I (on x)) - min (v y) (a I (on x)) +
          min (v x) (min (v y) (a I (on x))) := by
        have := AdviseProps.cross_min (F := fun z => min z (a I (on x))) (fun _ _ h => min_le_min h le_rfl)
          (a := max (a I (on x)) (v x)) (a' := v x) (b := max (a I (on x)) (v y)) (b' := v y)
          (le_max_right _ _) (le_max_right _ _)
        have e3 : min (min (max (a I (on x)) (v x)) (max (a I (on x)) (v y))) (a I (on x)) = a I (on x) :=
          min_eq_right (le_min (le_max_left _ _) (le_max_left _ _))
        have e4 : min (min (v x) (max (a I (on x)) (v y))) (a I (on x)) = min (v x) (a I (on x)) := by
          rw [min_assoc, min_eq_right (le_max_left _ _)]
        have e5 : min (min (max (a I (on x)) (v x)) (v y)) (a I (on x)) = min (v y) (a I (on x)) := by
          rw [min_comm (max _ _), min_assoc, min_eq_right (le_max_left _ _)]
        rw [e3, e4, e5, min_assoc] at this
        exact this
      have h2 := mul_nonneg h1 hP
      linarith
    · -- two terms of the route
      have hyx : on y ∈ univ.erase (on x) := mem_erase.mpr ⟨fun h' => h h'.symm, mem_univ _⟩
      have hxy' : on x ∈ univ.erase (on y) := mem_erase.mpr ⟨h, mem_univ _⟩
      set Z := ∏ t ∈ (univ.erase (on x)).erase (on y), a I t with hZ
      have hZ0 : 0 ≤ Z := prod_nonneg fun t _ => h0 I t
      have e1 : ∏ t ∈ univ.erase (on x), a I t = a I (on y) * Z := (mul_prod_erase _ _ hyx).symm
      have e2 : productRoute base on v (insert y I) = min (v y) (a I (on y)) * (a I (on x) * Z) := by
        rw [hstep I y hy, ← mul_prod_erase _ _ hxy', erase_right_comm]
      have e3 : ∏ t ∈ univ.erase (on x), a (insert y I) t = min (v y) (a I (on y)) * Z := by
        rw [← mul_prod_erase _ _ hyx, hins I y hy, ite_eq_left rfl]
        congr 1
        refine prod_congr rfl fun t ht => ?_
        rw [hins I y hy, ite_eq_right (ne_of_mem_erase ht).symm]
      have e4 : a (insert y I) (on x) = a I (on x) := by
        rw [hins I y hy, ite_eq_right fun h' => h h'.symm]
      rw [e1, e2, e3, e4]
      have h1 := AdviseProps.substitutes_of_mul hZ0 (min_le_right (v x) (a I (on x))) (min_le_right (v y) (a I (on y)))
      linarith
  · intro A B hAB
    refine prod_le_prod₀ (fun t _ => h0 B t) fun t _ => ?_
    show a B t ≤ a A t
    simp only [ha]
    rw [le_fold_min]
    refine ⟨fold_min_le (b := base t) (base t) |>.mpr (Or.inl le_rfl), fun x hx => ?_⟩
    exact fold_min_le (v x) |>.mpr (Or.inr ⟨x, filter_subset_filter _ hAB hx, le_rfl⟩)

end Greedy

end Veil.GreedyBudget
