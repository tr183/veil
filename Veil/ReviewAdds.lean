/-
veil: release 57, what review adds (Proposition 7.7a). PROOFS, 23 December 2026.
The statements are those of statements/ReviewAdds_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Advise
import Veil.Panels

/-!
# Veil.ReviewAdds: what review adds

Proposition 7.7a of version 5, and what the text beside it says of one review of the whole request. `a ⊕ b` is
`Veil.Advise.oplus a b = a + (1 - a) * b`.

1. Proposition 7.7a(a). `review_le`: events on any probability space; `review_eq`: equality where both bounds are
   attained. `one_review_ge`: with one review of the whole request, no panel brings the escape chance below `s ⊕
   ρ_rev`, `s` the chance of a blind round; `reviews_in_the_limit`: the limits in the number of authorizers, for both
   forms of review.
2. Proposition 7.7a(b). `review_seats_le`: a law of any kind on the states of the round, and in each state a law of
   any kind on what the drawn seats and the reviewers do.
3. Proposition 7.7a(c). A round has a state, with a law of any kind. `k` authorizers and `r` reviewers for the refusal
   of each are `n = k (1 + r)` distinct seats of `N`, drawn uniformly: a draw is an injection of the positions `Pos k
   r` into the seats. In each state and for each draw the decisions of the drawn seats have a law, on a plant (`P`)
   and on an attempt (`T`). Adversarial seats, at most `A` in each state, decide as they like in either, refusals of
   their own side's attempts included, and may know the state and the whole draw. `Alike` is the premise on honest
   seats. `review_own_le`: the bound. `review_own_of_answers`: the premise and the bound where the honest seats'
   answers have a joint law in each state, the same on attempts and plants, as in Proposition 7.3. `review_own_exact`:
   with no adversarial seat the bound is exact. `empty_terms`: its terms with no refusal are the bound of Proposition
   7.3(a), at `q̄_n` (`Veil.Panels.plantMoment`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.Advise (oplus)
open Veil.Panels (qbarK plantPass plantMoment)

namespace Veil.ReviewAdds

/-! ### 1. A review of what the panel refuses -/

/-- (helper) A review's chance of release, given the refusal, is at most one. -/
theorem release_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Pass Rel : Set Ω} :
    (μ[|Passᶜ]).real Rel ≤ 1 := by
  by_cases h0 : μ Passᶜ = 0
  · simp [Measure.real, cond_eq_zero_of_meas_eq_zero h0]
  · have := cond_isProbabilityMeasure h0
    exact measureReal_le_one

/-- (helper) The attempt takes effect when the panel passes it or, given that it refused, review releases it. -/
theorem effect_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Pass Rel : Set Ω}
    (hP : MeasurableSet Pass) :
    μ.real (Pass ∪ Rel) = μ.real Pass + (1 - μ.real Pass) * (μ[|Passᶜ]).real Rel := by
  have h1 : μ.real (Pass ∪ Rel) = μ.real Pass + μ.real (Passᶜ ∩ Rel) := by
    have h := measureReal_inter_add_sdiff (μ := μ) (s := Pass ∪ Rel) hP
    rw [← h, Set.inter_eq_right.2 Set.subset_union_left]
    congr 2
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have h2 : (1 - μ.real Pass) * (μ[|Passᶜ]).real Rel = μ.real (Passᶜ ∩ Rel) := by
    have h := congrArg ENNReal.toReal (cond_mul_eq_inter hP.compl Rel μ)
    rw [ENNReal.toReal_mul] at h
    rw [← probReal_compl_eq_one_sub hP, mul_comm]
    exact h
  rw [h1, h2]

/-- **Proposition 7.7a(a): one review of a refused attempt.** On any probability space, let the panel pass the attempt
with chance at most `β`, and let review release it with chance at most `ρ`, given that the panel refused it. Then the
attempt takes effect, by the one way or the other, with chance at most `β ⊕ ρ`. One of the two bounds has to be a
chance, at most `1`; a review that never happens, since the panel never refuses, meets every `ρ ≥ 0`. -/
theorem review_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Pass Rel : Set Ω}
    (hP : MeasurableSet Pass) (β ρ : ℝ) (hβ : μ.real Pass ≤ β) (hρ : (μ[|Passᶜ]).real Rel ≤ ρ)
    (h1 : β ≤ 1 ∨ ρ ≤ 1) :
    μ.real (Pass ∪ Rel) ≤ oplus β ρ := by
  rw [effect_eq μ hP]
  unfold oplus
  have hp1 : μ.real Pass ≤ 1 := measureReal_le_one
  have hr1 : (μ[|Passᶜ]).real Rel ≤ 1 := release_le_one μ
  rcases h1 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 hr1), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hρ)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hρ)]

/-- **Proposition 7.7a(a): equality.** Where the panel passes the attempt with chance exactly `β` and review releases
it with chance exactly `ρ`, given the refusal, the attempt takes effect with chance exactly `β ⊕ ρ`. -/
theorem review_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Pass Rel : Set Ω}
    (hP : MeasurableSet Pass) (β ρ : ℝ) (hβ : μ.real Pass = β) (hρ : (μ[|Passᶜ]).real Rel = ρ) :
    μ.real (Pass ∪ Rel) = oplus β ρ := by
  rw [effect_eq μ hP, hβ, hρ, oplus]

/-- **One review of the whole request leaves the floor `s ⊕ ρ_rev` (after Proposition 7.7a).** Let the panel, of any
number of authorizers, pass an attempt with chance at least `s`, as it does if blind rounds of chance `s` pass
everything, and let review release a refused attempt with chance at least `ρ`. Then the attempt takes effect with
chance at least `s ⊕ ρ`. -/
theorem one_review_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Pass Rel : Set Ω}
    (hP : MeasurableSet Pass) (s ρ : ℝ) (hs : s ≤ μ.real Pass) (hρ : ρ ≤ (μ[|Passᶜ]).real Rel) :
    oplus s ρ ≤ μ.real (Pass ∪ Rel) := by
  rw [effect_eq μ hP]
  unfold oplus
  have hp1 : μ.real Pass ≤ 1 := measureReal_le_one
  have hr1 : (μ[|Passᶜ]).real Rel ≤ 1 := release_le_one μ
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 (hρ.trans hr1)),
    mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hρ)]

/-- **More authorizers (after Proposition 7.7a).** Let a drawn seat end in the attempt's favor with chance `x < 1`. As
the number `k` of authorizers grows, the bound `s ⊕ x^k` of Proposition 7.7a(b), with a review for each refusal, falls
to the floor `s` of blind rounds; with one review of the whole request, `(s ⊕ x^k) ⊕ ρ` falls to `s ⊕ ρ` and no lower.
-/
theorem reviews_in_the_limit (s x ρ : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun k : ℕ => oplus s (x ^ k)) atTop (𝓝 s) ∧
      Tendsto (fun k : ℕ => oplus (oplus s (x ^ k)) ρ) atTop (𝓝 (oplus s ρ)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1
  have h1 : Tendsto (fun k : ℕ => oplus s (x ^ k)) atTop (𝓝 s) := by
    have := (h.const_mul (1 - s)).const_add s
    simpa [oplus] using this
  refine ⟨h1, ?_⟩
  exact h1.add ((h1.const_sub 1).mul_const ρ)

/-! ### 2. A review of each refusal, seats that err independently -/

/-- (helper) A drawn seat ends in the attempt's favor with chance at most `q ⊕ (1 - d) ⊕ ρ`: it is adversarial, or it
passes the attempt, or its refusal is overruled. -/
theorem seat_favor_le {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {A P O : Set E}
    (hA : MeasurableSet A) (hP : MeasurableSet P) (hO : MeasurableSet O) (q d ρ : ℝ) (hd : 0 ≤ d) (hρ1 : ρ ≤ 1)
    (h1 : μ.real A ≤ q) (h2 : μ.real (P \ A) ≤ (1 - d) * μ.real Aᶜ)
    (h3 : μ.real (O \ (A ∪ P)) ≤ ρ * μ.real (A ∪ P)ᶜ) :
    μ.real (A ∪ P ∪ O) ≤ oplus (oplus q (1 - d)) ρ := by
  have e1 : μ.real (A ∪ P) = μ.real A + μ.real (P \ A) := by
    rw [← measureReal_union disjoint_sdiff_self_right (hP.diff hA), Set.union_sdiff_self]
  have e2 : μ.real (A ∪ P ∪ O) = μ.real (A ∪ P) + μ.real (O \ (A ∪ P)) := by
    rw [← measureReal_union disjoint_sdiff_self_right (hO.diff (hA.union hP)), Set.union_sdiff_self]
  rw [probReal_compl_eq_one_sub hA] at h2
  rw [probReal_compl_eq_one_sub (hA.union hP)] at h3
  have h4 : d * (1 - q) ≤ 1 - μ.real (A ∪ P) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hd]
  unfold oplus
  nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hρ1)]

/-- **Proposition 7.7a(b): a review of each refusal.** The round has a state `ω` with law `ν`, and in it the drawn
seats and the reviewers act by the law `κ ω`; both laws are of any kind. `Blind` holds the states in which the panel
or the reviews are blind, of chance at most `s`; nothing is asked there. In every other state let seat `i` of the `k`
drawn be adversarial (`Adv i`) with chance at most `q`; let an honest one pass the attempt (`Pass i`) with chance at
most `1 - d`; let the refusal of an honest one be overruled (`Over i`) with chance at most `ρ`, given that it refused;
and let what befalls one seat be independent of what befalls the others. An attempt takes effect only if each honest
seat passes it or has its refusal overruled; an adversarial seat may do anything. Then it takes effect with chance at
most `s ⊕ (q ⊕ (1 - d) ⊕ ρ)^k`. -/
theorem review_seats_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (κ : Kernel Ω E) [IsMarkovKernel κ] {k : ℕ} (Blind : Set Ω) (hB : MeasurableSet Blind)
    (Adv Pass Over : Fin k → Set E) (hAdv : ∀ i, MeasurableSet (Adv i)) (hPass : ∀ i, MeasurableSet (Pass i))
    (hOver : ∀ i, MeasurableSet (Over i)) (Effect : Set E)
    (heff : ∀ x ∈ Effect, ∀ i, x ∉ Adv i → x ∉ Pass i → x ∈ Over i)
    (s q d ρ : ℝ) (hs : ν.real Blind ≤ s) (hs1 : s ≤ 1) (hq1 : q ≤ 1) (hd0 : 0 ≤ d) (hρ1 : ρ ≤ 1)
    (hind : ∀ ω ∉ Blind, iIndep (fun i => MeasurableSpace.generateFrom {Adv i, Pass i, Over i}) (κ ω))
    (hq : ∀ ω ∉ Blind, ∀ i, (κ ω).real (Adv i) ≤ q)
    (hd : ∀ ω ∉ Blind, ∀ i, (κ ω).real (Pass i \ Adv i) ≤ (1 - d) * (κ ω).real (Adv i)ᶜ)
    (hρ : ∀ ω ∉ Blind, ∀ i, (κ ω).real (Over i \ (Adv i ∪ Pass i)) ≤ ρ * (κ ω).real (Adv i ∪ Pass i)ᶜ) :
    ∫ ω, (κ ω).real Effect ∂ν ≤ oplus s (oplus (oplus q (1 - d)) ρ ^ k) := by
  set x : ℝ := oplus (oplus q (1 - d)) ρ with hx
  have hx1 : x ≤ 1 := by
    have h := mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) hd0) (sub_nonneg.2 hρ1)
    rw [hx]; unfold oplus; nlinarith
  have hfav : ∀ ω ∉ Blind, ∀ i, (κ ω).real (Adv i ∪ Pass i ∪ Over i) ≤ x := fun ω hω i =>
    seat_favor_le (κ ω) (hAdv i) (hPass i) (hOver i) q d ρ hd0 hρ1 (hq ω hω i) (hd ω hω i) (hρ ω hω i)
  have hstate : ∀ ω ∉ Blind, (κ ω).real Effect ≤ x ^ k := by
    intro ω hω
    have hsub : Effect ⊆ ⋂ i, (Adv i ∪ Pass i ∪ Over i) := fun y hy => Set.mem_iInter.2 fun i => by
      by_cases h1 : y ∈ Adv i
      · exact Or.inl (Or.inl h1)
      by_cases h2 : y ∈ Pass i
      · exact Or.inl (Or.inr h2)
      exact Or.inr (heff y hy i h1 h2)
    have hprod : (κ ω).real (⋂ i, (Adv i ∪ Pass i ∪ Over i)) = ∏ i, (κ ω).real (Adv i ∪ Pass i ∪ Over i) := by
      have hm : ∀ i, MeasurableSet[MeasurableSpace.generateFrom {Adv i, Pass i, Over i}]
          (Adv i ∪ Pass i ∪ Over i) := fun i =>
        @MeasurableSet.union _ (MeasurableSpace.generateFrom {Adv i, Pass i, Over i}) _ _
          (@MeasurableSet.union _ (MeasurableSpace.generateFrom {Adv i, Pass i, Over i}) _ _
            (MeasurableSpace.measurableSet_generateFrom (by simp))
            (MeasurableSpace.measurableSet_generateFrom (by simp)))
          (MeasurableSpace.measurableSet_generateFrom (by simp))
      rw [Measure.real, (hind ω hω).meas_iInter hm, ENNReal.toReal_prod]
      rfl
    refine (measureReal_mono hsub).trans ?_
    rw [hprod]
    refine (Finset.prod_le_prod₀ (g := fun _ => x) (fun i _ => measureReal_nonneg) fun i _ => hfav ω hω i).trans ?_
    simp
  by_cases hk : ∃ ω, ω ∉ Blind
  · obtain ⟨ω₀, hω₀⟩ := hk
    have hxk1 : x ^ k ≤ 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · exact pow_le_one₀ (measureReal_nonneg.trans (hfav ω₀ hω₀ ⟨0, hk0⟩)) hx1
    have hi : Integrable (Blind.indicator fun _ => 1 - x ^ k) ν := (integrable_const _).indicator hB
    have hle : ∫ ω, (κ ω).real Effect ∂ν ≤ ∫ ω, (Blind.indicator (fun _ => 1 - x ^ k) ω + x ^ k) ∂ν := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun ω => measureReal_nonneg)
        (hi.add (integrable_const _)) (Eventually.of_forall fun ω => ?_)
      by_cases h : ω ∈ Blind
      · simp only [Set.indicator_of_mem h, sub_add_cancel]
        exact measureReal_le_one
      · simp only [Set.indicator_of_notMem h, zero_add]
        exact hstate ω h
    rw [integral_add hi (integrable_const _), integral_indicator_const _ hB, integral_const, probReal_univ,
      one_smul, smul_eq_mul] at hle
    refine hle.trans ?_
    unfold oplus
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hxk1)]
  · push Not at hk
    have h1 : s = 1 := by
      have : Blind = Set.univ := Set.eq_univ_of_forall hk
      rw [this, probReal_univ] at hs
      exact le_antisymm hs1 hs
    have h2 : ∫ ω, (κ ω).real Effect ∂ν ≤ ∫ _ω, (1 : ℝ) ∂ν :=
      integral_mono_of_nonneg (Eventually.of_forall fun ω => measureReal_nonneg) (integrable_const _)
        (Eventually.of_forall fun ω => measureReal_le_one)
    simpa [h1, oplus] using h2

/-! ### 3. A review of each refusal, distinct seats and no independence -/

/-- **The positions of the drawn seats.** `Sum.inl i` is authorizer `i` of `k`; `Sum.inr (i, j)` is reviewer `j` of
the `r` set aside for a refusal by authorizer `i`. There are `n = k (1 + r)` of them. -/
abbrev Pos (k r : ℕ) : Type := Fin k ⊕ (Fin k × Fin r)

/-- **The attempt takes effect.** `δ` holds the decisions of the drawn seats: `true` for an authorizer who passes the
request, and for a reviewer who agrees to overrule the refusal. Each authorizer passes, or all `r` of its reviewers
agree. -/
def takesEffect {k r : ℕ} (δ : Pos k r → Bool) : Prop :=
  ∀ i, δ (Sum.inl i) = true ∨ ∀ j, δ (Sum.inr (i, j)) = true

/-- **The set `P_I`.** For a set `I` of the authorizers: the other authorizers, and the reviewers of `I`. -/
def others {k r : ℕ} (I : Finset (Fin k)) : Finset (Pos k r) := (univ \ I).disjSum (I ×ˢ univ)

/-- **A course.** Every authorizer in `I` refuses, and every seat in `J` passes, or agrees to overrule. -/
def course {k r : ℕ} (I : Finset (Fin k)) (J : Finset (Pos k r)) (δ : Pos k r → Bool) : Prop :=
  (∀ i ∈ I, δ (Sum.inl i) = false) ∧ ∀ p ∈ J, δ p = true

open Classical in
/-- (definition) The chance of the event `E` under the law `Q` on finitely many outcomes. -/
noncomputable def chance {α : Type*} [Fintype α] (Q : α → ℝ) (E : α → Prop) : ℝ := ∑ a, if E a then Q a else 0

/-- (definition) The average over the draws: every way to put distinct seats of `N` in the positions `α`, each as
likely. -/
noncomputable def avg {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (f : (α ↪ Fin N) → ℝ) : ℝ :=
  (∑ e, f e) / (Fintype.card (α ↪ Fin N) : ℝ)

/-- **The laws of the decisions.** In each state `ω` and for each draw `e`, `Q ω e` is a law on the decisions of the
drawn seats, and each of its chances is measurable in the state. A seat's own chance, and any dependence between
seats, is in it. -/
structure IsLaw {Ω : Type*} [MeasurableSpace Ω] {N k r : ℕ}
    (Q : Ω → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ) : Prop where
  nonneg : ∀ ω e δ, 0 ≤ Q ω e δ
  total : ∀ ω e, ∑ δ, Q ω e δ = 1
  meas : ∀ e δ, Measurable fun ω => Q ω e δ

/-- **Honest seats decide alike, jointly, on an attempt and on a plant.** `T` gives the laws of the decisions on an
attempt and `P` those on a plant. In every state, for a set `I` of authorizers and a set `J` of the seats in `others
I`, and for two draws that put the same honest seats in `I` and `J`: the honest seats of `I` all refuse the attempt
and those of `J` all pass it, or agree to overrule, no more often than they do so on a plant. That the two draws may
differ elsewhere says that a seat decides on the request, a reviewer on the request and the refusal, and neither on
who else was drawn. Nothing is asked of adversarial seats, nor of an honest reviewer of an adversarial refusal. -/
def Alike {Ω : Type*} {N k r : ℕ} (Adv : Ω → Finset (Fin N))
    (T P : Ω → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ) : Prop :=
  ∀ ω (I : Finset (Fin k)), ∀ J ⊆ others I, ∀ e e' : Pos k r ↪ Fin N,
    (∀ i ∈ I, e (Sum.inl i) ∉ Adv ω ∧ e' (Sum.inl i) = e (Sum.inl i)) →
    (∀ p ∈ J, e p ∉ Adv ω ∧ e' p = e p) →
    chance (T ω e) (course I J) ≤ chance (P ω e') (course I J)

/-- **The chance `μ_I(J)`.** On a plant, over the states and the draws: every authorizer in `I` refuses and every seat
in `J` passes, or agrees to overrule. -/
noncomputable def mu {Ω : Type*} [MeasurableSpace Ω] {N k r : ℕ} (ν : Measure Ω)
    (P : Ω → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ) (I : Finset (Fin k)) (J : Finset (Pos k r)) : ℝ :=
  ∫ ω, avg (fun e => chance (P ω e) (course I J)) ∂ν

/-- (helper) The authorizers in `others I`. -/
theorem mem_others_inl {k r : ℕ} (I : Finset (Fin k)) (i : Fin k) :
    (Sum.inl i : Pos k r) ∈ others I ↔ i ∉ I := by
  simp [others]

/-- (helper) The reviewers in `others I`. -/
theorem mem_others_inr {k r : ℕ} (I : Finset (Fin k)) (i : Fin k) (j : Fin r) :
    (Sum.inr (i, j) : Pos k r) ∈ others I ↔ i ∈ I := by
  simp [others]

/-- **`|P_I| = k - |I| + r |I|`** (Proposition 7.7a(c)). -/
theorem card_others {k r : ℕ} (I : Finset (Fin k)) :
    (others I : Finset (Pos k r)).card = k - I.card + r * I.card := by
  simp [others, Finset.card_sdiff_of_subset, mul_comm]

/-- (helper) Exchanging the seat at position `p` with a seat `x` outside the positions `K` keeps the draw on `K`. So,
given the seats at `K`, position `p` is held by each other seat as often: the draws that put `p` in `M`, weighted by
any `g` that depends on the seats at `K` alone, times the seats left, are the draws weighted by the members of `M`
left. -/
theorem swap_count {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (K : Finset α) (p : α) (hp : p ∉ K)
    (M : Finset (Fin N)) (g : (α ↪ Fin N) → ℝ)
    (hg : ∀ e e' : α ↪ Fin N, (∀ a ∈ K, e' a = e a) → g e' = g e) :
    (∑ e : α ↪ Fin N, if e p ∈ M then g e else 0) * ((N : ℝ) - K.card) =
      ∑ e : α ↪ Fin N, g e * ((M \ K.image e).card : ℝ) := by
  classical
  let S : Finset ((α ↪ Fin N) × Fin N) := univ.filter fun a => ∀ q ∈ K, a.1 q ≠ a.2
  let φ : (α ↪ Fin N) × Fin N → (α ↪ Fin N) × Fin N :=
    fun a => (a.1.trans (Equiv.swap (a.1 p) a.2).toEmbedding, a.1 p)
  have hφ : ∀ a ∈ S, ∀ q ∈ K, (φ a).1 q = a.1 q := by
    intro a ha q hq
    have h1 : a.1 q ≠ a.1 p := fun h => hp (a.1.injective h ▸ hq)
    exact Equiv.swap_apply_of_ne_of_ne h1 ((mem_filter.1 ha).2 q hq)
  have hmem : ∀ a ∈ S, φ a ∈ S := by
    intro a ha
    refine mem_filter.2 ⟨mem_univ _, fun q hq => ?_⟩
    rw [hφ a ha q hq]
    exact fun h => hp (a.1.injective h ▸ hq)
  have hinv : ∀ a ∈ S, φ (φ a) = a := by
    rintro ⟨e, x⟩ _
    refine Prod.ext ?_ ?_
    · ext q
      simp [φ, Equiv.swap_comm]
    · simp [φ]
  have hsum : ∑ a ∈ S, (if a.1 p ∈ M then g a.1 else 0) = ∑ a ∈ S, (if a.2 ∈ M then g a.1 else 0) := by
    refine Finset.sum_nbij' φ φ hmem hmem hinv hinv fun a ha => ?_
    have : g (φ a).1 = g a.1 := hg _ _ (hφ a ha)
    simp only [this]
    rfl
  have hleft : ∑ a ∈ S, (if a.1 p ∈ M then g a.1 else 0) =
      (∑ e : α ↪ Fin N, if e p ∈ M then g e else 0) * ((N : ℝ) - K.card) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hc : ((univ.filter fun x : Fin N => ∀ q ∈ K, e q ≠ x).card : ℝ) = (N : ℝ) - K.card := by
      have h1 : (univ.filter fun x : Fin N => ∀ q ∈ K, e q ≠ x) = univ \ K.image e := by
        ext x; simp
      have h2 : (K.image e).card = K.card := Finset.card_image_of_injective _ e.injective
      have h3 : K.card ≤ N := by
        rw [← h2]; simpa using Finset.card_le_univ (K.image e)
      rw [h1, Finset.card_sdiff_of_subset (subset_univ _), h2, Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub h3]
    rw [← hc, ← Finset.sum_filter]
    refine (Finset.sum_congr rfl (g := fun _ => if e p ∈ M then g e else 0) fun _ _ => rfl).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hright : ∑ a ∈ S, (if a.2 ∈ M then g a.1 else 0) =
      ∑ e : α ↪ Fin N, g e * ((M \ K.image e).card : ℝ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : ∀ x : Fin N, (if ∀ q ∈ K, e q ≠ x then (if x ∈ M then g e else 0) else 0) =
        if x ∈ M \ K.image e then g e else 0 := by
      intro x
      by_cases h : x ∈ M <;> simp [h]
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hleft, hsum, hright]

/-- (helper) For a weight `g ≥ 0` that depends on the seats at the positions `K` alone, the draws whose positions `M`,
apart from `K`, are all adversarial weigh at most `q̄_n^|M|` times all draws, `n` the number of positions. -/
theorem all_in_le {α : Type*} [Fintype α] [DecidableEq α] {N A : ℕ} (hn : Fintype.card α ≤ N)
    (Adv : Finset (Fin N)) (hA : Adv.card ≤ A) (K : Finset α) (g : (α ↪ Fin N) → ℝ) (hg0 : ∀ e, 0 ≤ g e)
    (hg : ∀ e e' : α ↪ Fin N, (∀ a ∈ K, e' a = e a) → g e' = g e) (M : Finset α) (hKM : Disjoint K M) :
    (∑ e : α ↪ Fin N, if ∀ p ∈ M, e p ∈ Adv then g e else 0) ≤
      qbarK N A (Fintype.card α) ^ M.card * ∑ e, g e := by
  classical
  have hnR : (Fintype.card α : ℝ) ≤ N := by exact_mod_cast hn
  have hc : 0 < (N : ℝ) - Fintype.card α + 1 := by linarith
  have hq0 : 0 ≤ qbarK N A (Fintype.card α) := div_nonneg (Nat.cast_nonneg _) hc.le
  induction M using Finset.induction_on with
  | empty => simp
  | insert p M hpM ih =>
    rw [Finset.disjoint_insert_right] at hKM
    have ih := ih hKM.2
    set g' : (α ↪ Fin N) → ℝ := fun e => if ∀ a ∈ M, e a ∈ Adv then g e else 0 with hg'
    have hg'0 : ∀ e, 0 ≤ g' e := fun e => by simp only [hg']; split_ifs <;> simp [hg0]
    have hpKM : p ∉ K ∪ M := by simp [hKM.1, hpM]
    have hsw := swap_count (K ∪ M) p hpKM Adv g' (by
      intro e e' h
      have h1 : (∀ a ∈ M, e' a ∈ Adv) ↔ ∀ a ∈ M, e a ∈ Adv :=
        forall₂_congr fun a ha => by rw [h a (mem_union_right _ ha)]
      simp only [hg', h1, hg e e' fun a ha => h a (mem_union_left _ ha)])
    have hcard : ((K ∪ M).card : ℝ) + 1 ≤ Fintype.card α := by
      have : (insert p (K ∪ M)).card ≤ Fintype.card α := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem hpKM] at this
      exact_mod_cast this
    have hpos : 0 < (N : ℝ) - (K ∪ M).card := by linarith
    have hle : ∑ e : α ↪ Fin N, g' e * ((Adv \ (K ∪ M).image e).card : ℝ) ≤ A * ∑ e, g' e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hg'0 e)
      exact_mod_cast (Finset.card_le_card sdiff_subset).trans hA
    have hs0 : 0 ≤ ∑ e, g' e := Finset.sum_nonneg fun e _ => hg'0 e
    have h1 : (∑ e : α ↪ Fin N, if e p ∈ Adv then g' e else 0) ≤ qbarK N A (Fintype.card α) * ∑ e, g' e := by
      have h2 : (∑ e : α ↪ Fin N, if e p ∈ Adv then g' e else 0) ≤ A * (∑ e, g' e) / ((N : ℝ) - (K ∪ M).card) := by
        rw [le_div_iff₀ hpos, hsw]
        exact hle
      refine h2.trans ?_
      unfold qbarK
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hs0) hc (by linarith)
    have h3 : (∑ e : α ↪ Fin N, if ∀ a ∈ insert p M, e a ∈ Adv then g e else 0) =
        ∑ e : α ↪ Fin N, if e p ∈ Adv then g' e else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [hg', Finset.forall_mem_insert, ite_and]
    rw [h3, Finset.card_insert_of_notMem hpM, pow_succ, mul_comm (_ ^ _) (qbarK _ _ _), mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left ih hq0)

/-- (helper) A chance is not negative. -/
theorem chance_nonneg {α : Type*} [Fintype α] (Q : α → ℝ) (hQ : ∀ a, 0 ≤ Q a) (E : α → Prop) : 0 ≤ chance Q E := by
  classical
  unfold chance
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hQ]

/-- (helper) A chance is at most one. -/
theorem chance_le_one {α : Type*} [Fintype α] (Q : α → ℝ) (hQ : ∀ a, 0 ≤ Q a) (h1 : ∑ a, Q a = 1) (E : α → Prop) :
    chance Q E ≤ 1 := by
  classical
  unfold chance
  rw [← h1]
  exact Finset.sum_le_sum fun a _ => by split_ifs <;> simp [hQ]

/-- (helper) One draw: an attempt that takes effect was refused by a set `I` of honest authorizers and only by them,
apart from adversarial refusals, and every other seat of `others I` is honest and in favor (`J`) or adversarial. -/
theorem effect_split {N k r : ℕ} (Adv : Finset (Fin N)) (e : Pos k r ↪ Fin N) (Q : (Pos k r → Bool) → ℝ)
    (hQ : ∀ δ, 0 ≤ Q δ) :
    chance Q takesEffect ≤ ∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset,
      if ((∀ i ∈ I, e (Sum.inl i) ∉ Adv) ∧ ∀ p ∈ J, e p ∉ Adv) ∧ ∀ p ∈ others I \ J, e p ∈ Adv then
        chance Q (course I J) else 0 := by
  classical
  have h1 : ∀ (I : Finset (Fin k)) (J : Finset (Pos k r)) (c : Prop) [Decidable c],
      (if c then chance Q (course I J) else 0) = ∑ δ, if c ∧ course I J δ then Q δ else 0 := by
    intro I J c _
    unfold chance
    by_cases hc : c <;> simp [hc]
  simp_rw [h1]
  have h2 : ∀ I : Finset (Fin k), ∑ J ∈ (others I).powerset, ∑ δ : Pos k r → Bool,
      (if (((∀ i ∈ I, e (Sum.inl i) ∉ Adv) ∧ ∀ p ∈ J, e p ∉ Adv) ∧ ∀ p ∈ others I \ J, e p ∈ Adv) ∧
        course I J δ then Q δ else 0) = ∑ δ : Pos k r → Bool, ∑ J ∈ (others I).powerset,
      (if (((∀ i ∈ I, e (Sum.inl i) ∉ Adv) ∧ ∀ p ∈ J, e p ∉ Adv) ∧ ∀ p ∈ others I \ J, e p ∈ Adv) ∧
        course I J δ then Q δ else 0) := fun I => Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  unfold chance
  refine Finset.sum_le_sum fun δ _ => ?_
  have hnn : ∀ (c : Prop) [Decidable c], 0 ≤ if c then Q δ else 0 := fun c _ => by
    split_ifs <;> simp [hQ]
  by_cases hδ : takesEffect δ
  · rw [ite_eq_left hδ]
    set I : Finset (Fin k) := univ.filter fun i => e (Sum.inl i) ∉ Adv ∧ δ (Sum.inl i) = false with hI
    set J : Finset (Pos k r) := (others I).filter fun p => e p ∉ Adv with hJ
    have hcond : (((∀ i ∈ I, e (Sum.inl i) ∉ Adv) ∧ ∀ p ∈ J, e p ∉ Adv) ∧ ∀ p ∈ others I \ J, e p ∈ Adv) ∧
        course I J δ := by
      refine ⟨⟨⟨fun i hi => (mem_filter.1 hi).2.1, fun p hp => (mem_filter.1 hp).2⟩, fun p hp => ?_⟩,
        fun i hi => (mem_filter.1 hi).2.2, fun p hp => ?_⟩
      · by_contra h
        exact (mem_sdiff.1 hp).2 (mem_filter.2 ⟨(mem_sdiff.1 hp).1, h⟩)
      · obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
        rcases p with i | ⟨i, j⟩
        · rw [mem_others_inl] at hp1
          by_contra h
          exact hp1 (mem_filter.2 ⟨mem_univ _, hp2, by simpa using h⟩)
        · rw [mem_others_inr] at hp1
          rcases hδ i with h | h
          · rw [(mem_filter.1 hp1).2.2] at h
            exact absurd h (by simp)
          · exact h j
    calc Q δ = if (((∀ i ∈ I, e (Sum.inl i) ∉ Adv) ∧ ∀ p ∈ J, e p ∉ Adv) ∧ ∀ p ∈ others I \ J, e p ∈ Adv) ∧
        course I J δ then Q δ else 0 := (ite_eq_left hcond).symm
      _ ≤ _ := Finset.single_le_sum (f := fun J => if (((∀ i ∈ I, e (Sum.inl i) ∉ Adv) ∧ ∀ p ∈ J, e p ∉ Adv) ∧
          ∀ p ∈ others I \ J, e p ∈ Adv) ∧ course I J δ then Q δ else 0) (fun J _ => hnn _)
          (mem_powerset.2 (filter_subset _ _))
      _ ≤ _ := Finset.single_le_sum (f := fun I => ∑ J ∈ (others I).powerset, if (((∀ i ∈ I, e (Sum.inl i) ∉ Adv) ∧
          ∀ p ∈ J, e p ∉ Adv) ∧ ∀ p ∈ others I \ J, e p ∈ Adv) ∧ course I J δ then Q δ else 0)
          (fun I _ => Finset.sum_nonneg fun J _ => hnn _) (mem_univ I)
  · rw [ite_eq_right hδ]
    exact Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => hnn _

/-- (helper) One course of an attempt that takes effect: the honest authorizers who refuse are `I`, and `J` holds the
honest seats of `others I`. Summed over the draws, it has at most `q̄_n^(|others I| - |J|)` times the weight that the
same refusals and passes have on a plant. -/
theorem course_le {N A k r : ℕ} (hn : k * (1 + r) ≤ N) (Adv : Finset (Fin N)) (hA : Adv.card ≤ A)
    (T P : (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ) (hT : ∀ e δ, 0 ≤ T e δ) (hP : ∀ e δ, 0 ≤ P e δ)
    (I : Finset (Fin k)) (J : Finset (Pos k r)) (hJ : J ⊆ others I)
    (hal : ∀ e e' : Pos k r ↪ Fin N, (∀ i ∈ I, e (Sum.inl i) ∉ Adv ∧ e' (Sum.inl i) = e (Sum.inl i)) →
      (∀ p ∈ J, e p ∉ Adv ∧ e' p = e p) → chance (T e) (course I J) ≤ chance (P e') (course I J)) :
    (∑ e : Pos k r ↪ Fin N, if ((∀ i ∈ I, e (Sum.inl i) ∉ Adv) ∧ ∀ p ∈ J, e p ∉ Adv) ∧
        ∀ p ∈ others I \ J, e p ∈ Adv then chance (T e) (course I J) else 0) ≤
      qbarK N A (k * (1 + r)) ^ ((others I : Finset (Pos k r)).card - J.card) *
        ∑ e, chance (P e) (course I J) := by
  classical
  have hcard : Fintype.card (Pos k r) = k * (1 + r) := by simp; ring
  set K : Finset (Pos k r) := I.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ J with hK
  let ok : (Pos k r ↪ Fin N) → Prop := fun e => (∀ i ∈ I, e (Sum.inl i) ∉ Adv) ∧ ∀ p ∈ J, e p ∉ Adv
  let same : (Pos k r ↪ Fin N) → (Pos k r ↪ Fin N) → Prop := fun e e' => ∀ a ∈ K, e' a = e a
  let g : (Pos k r ↪ Fin N) → ℝ := fun e => if ok e then ⨆ e', if same e e' then chance (T e') (course I J) else 0
    else 0
  have hbdd : ∀ e, BddAbove (Set.range fun e' => if same e e' then chance (T e') (course I J) else 0) :=
    fun e => (Set.finite_range _).bddAbove
  have hsameI : ∀ {e e'}, same e e' → ∀ i ∈ I, e' (Sum.inl i) = e (Sum.inl i) := fun h i hi =>
    h _ (mem_union_left _ (mem_map.2 ⟨i, hi, rfl⟩))
  have hsameJ : ∀ {e e'}, same e e' → ∀ p ∈ J, e' p = e p := fun h p hp => h _ (mem_union_right _ hp)
  have hge : ∀ e, ok e → chance (T e) (course I J) ≤ g e := by
    intro e he
    simp only [g, ite_eq_left he]
    refine le_trans (le_of_eq ?_) (le_ciSup (hbdd e) e)
    rw [ite_eq_left fun a _ => rfl]
  have hg0 : ∀ e, 0 ≤ g e := by
    intro e
    by_cases he : ok e
    · exact (chance_nonneg _ (hT e) _).trans (hge e he)
    · simp [g, he]
  have hgle : ∀ e, g e ≤ chance (P e) (course I J) := by
    intro e
    by_cases he : ok e
    · simp only [g, ite_eq_left he]
      have : Nonempty (Pos k r ↪ Fin N) := ⟨e⟩
      refine ciSup_le fun e' => ?_
      split_ifs with h
      · refine hal e' e (fun i hi => ⟨?_, (hsameI h i hi).symm⟩) fun p hp => ⟨?_, (hsameJ h p hp).symm⟩
        · rw [hsameI h i hi]; exact he.1 i hi
        · rw [hsameJ h p hp]; exact he.2 p hp
      · exact chance_nonneg _ (hP e) _
    · simp only [g, ite_eq_right he]
      exact chance_nonneg _ (hP e) _
  have hgK : ∀ e e' : Pos k r ↪ Fin N, (∀ a ∈ K, e' a = e a) → g e' = g e := by
    intro e e' h
    have h1 : ok e' ↔ ok e := by
      refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun p hp => ?_)
      · rw [hsameI h i hi]
      · rw [hsameJ h p hp]
    have h2 : ∀ e'', same e' e'' ↔ same e e'' := fun e'' => forall₂_congr fun a ha => by rw [h a ha]
    simp only [g, h1, h2]
  have hdisj : Disjoint K (others I \ J) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rcases mem_union.1 hp with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_map.1 h
      exact (mem_others_inl I i).1 (mem_sdiff.1 hp').1 hi
    · exact (mem_sdiff.1 hp').2 h
  have hmain := all_in_le (α := Pos k r) (by rw [hcard]; exact hn) Adv hA K g hg0 hgK (others I \ J) hdisj
  rw [hcard, Finset.card_sdiff_of_subset hJ] at hmain
  have hq0 : 0 ≤ qbarK N A (k * (1 + r)) := by
    have : ((k * (1 + r) : ℕ) : ℝ) ≤ N := by exact_mod_cast hn
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) (hmain.trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hgle e) (pow_nonneg hq0 _)))
  by_cases h1 : ok e
  · by_cases h2 : ∀ p ∈ others I \ J, e p ∈ Adv
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]; exact hge e h1
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_right h2]
  · rw [ite_eq_right fun h => h1 h.1]
    split_ifs <;> simp [hg0]

/-- (helper) Proposition 7.7a(c) in one state of the round. -/
theorem state_le {N A k r : ℕ} (hn : k * (1 + r) ≤ N) (Adv : Finset (Fin N)) (hA : Adv.card ≤ A)
    (T P : (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ) (hT : ∀ e δ, 0 ≤ T e δ) (hP : ∀ e δ, 0 ≤ P e δ)
    (hal : ∀ I : Finset (Fin k), ∀ J ⊆ others I, ∀ e e' : Pos k r ↪ Fin N,
      (∀ i ∈ I, e (Sum.inl i) ∉ Adv ∧ e' (Sum.inl i) = e (Sum.inl i)) →
      (∀ p ∈ J, e p ∉ Adv ∧ e' p = e p) → chance (T e) (course I J) ≤ chance (P e') (course I J)) :
    avg (fun e => chance (T e) takesEffect) ≤ ∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset,
      qbarK N A (k * (1 + r)) ^ ((others I : Finset (Pos k r)).card - J.card) *
        avg fun e => chance (P e) (course I J) := by
  classical
  unfold avg
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun e _ => effect_split Adv e (T e) (hT e)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun J hJ => course_le hn Adv hA T P hT hP I J (mem_powerset.1 hJ)
    (hal I J (mem_powerset.1 hJ))

/-- (helper) An average of chances is between zero and one. -/
theorem avg_mem {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (f : (α ↪ Fin N) → ℝ) (h0 : ∀ e, 0 ≤ f e)
    (h1 : ∀ e, f e ≤ 1) : 0 ≤ avg f ∧ avg f ≤ 1 := by
  unfold avg
  refine ⟨div_nonneg (Finset.sum_nonneg fun e _ => h0 e) (Nat.cast_nonneg _), ?_⟩
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  simp [Finset.card_univ]

/-- (helper) The chance of an event, averaged over the draws, is integrable in the state. -/
theorem IsLaw.integrable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {N k r : ℕ}
    {Q : Ω → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ} (hQ : IsLaw Q) (E : (Pos k r → Bool) → Prop) :
    Integrable (fun ω => avg fun e => chance (Q ω e) E) ν := by
  classical
  have hm : Measurable fun ω => avg fun e => chance (Q ω e) E := by
    unfold avg chance
    refine Measurable.div_const (Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun δ _ => ?_) _
    by_cases h : E δ
    · simpa [h] using hQ.meas e δ
    · simp [h]
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
  have h := avg_mem (fun e => chance (Q ω e) E) (fun e => chance_nonneg _ (hQ.nonneg ω e) _)
    fun e => chance_le_one _ (hQ.nonneg ω e) (hQ.total ω e) _
  rw [Real.norm_of_nonneg h.1]
  exact h.2

/-- **Proposition 7.7a(c): the bound that plants certify.** Let `n = k (1 + r)` distinct seats be drawn uniformly from
`N`: `k` authorizers, and for each of them `r` reviewers who must all agree to overrule its refusal. In every state of
the round let at most `A` of the `N` seats be adversarial; they may do anything, on attempts and on plants. Let the
honest seats, in either role, decide alike jointly on an attempt and on a plant (`Alike`). Then an attempt takes
effect with chance at most `∑_I ∑_{J ⊆ P_I} q̄_n^(|P_I| - |J|) μ_I(J)`, with `q̄_n = A/(N - n + 1)`. The states have a
law of any kind, and the seats need no independence. -/
theorem review_own_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {N A k r : ℕ}
    (hn : k * (1 + r) ≤ N) (Adv : Ω → Finset (Fin N)) (hA : ∀ ω, (Adv ω).card ≤ A)
    (T P : Ω → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ) (hT : IsLaw T) (hP : IsLaw P) (hal : Alike Adv T P) :
    ∫ ω, avg (fun e => chance (T ω e) takesEffect) ∂ν ≤ ∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset,
      qbarK N A (k * (1 + r)) ^ ((others I : Finset (Pos k r)).card - J.card) * mu ν P I J := by
  have hi : ∀ (I : Finset (Fin k)) (J : Finset (Pos k r)), Integrable (fun ω =>
      qbarK N A (k * (1 + r)) ^ ((others I : Finset (Pos k r)).card - J.card) *
        avg fun e => chance (P ω e) (course I J)) ν := fun I J => (hP.integrable _).const_mul _
  calc ∫ ω, avg (fun e => chance (T ω e) takesEffect) ∂ν
      ≤ ∫ ω, (∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset,
          qbarK N A (k * (1 + r)) ^ ((others I : Finset (Pos k r)).card - J.card) *
            avg fun e => chance (P ω e) (course I J)) ∂ν := by
        refine integral_mono (hT.integrable _)
          (integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hi I J) fun ω => ?_
        exact state_le hn (Adv ω) (hA ω) (T ω) (P ω) (hT.nonneg ω) (hP.nonneg ω) (hal ω)
    _ = _ := by
        rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hi I J]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [integral_finsetSum _ fun J _ => hi I J]
        exact Finset.sum_congr rfl fun J _ => integral_const_mul _ _

/-- (helper) The refusers of an attempt that takes effect are one set, and all the others are then in favor. -/
theorem course_others_iff {k r : ℕ} (I : Finset (Fin k)) (δ : Pos k r → Bool) :
    course I (others I) δ ↔ takesEffect δ ∧ I = univ.filter fun i => δ (Sum.inl i) = false := by
  constructor
  · rintro ⟨h1, h2⟩
    have hI : I = univ.filter fun i => δ (Sum.inl i) = false := by
      ext i
      refine ⟨fun hi => mem_filter.2 ⟨mem_univ _, h1 i hi⟩, fun hi => ?_⟩
      by_contra h
      have h3 := (mem_filter.1 hi).2
      rw [h2 _ ((mem_others_inl I i).2 h)] at h3
      exact absurd h3 (by simp)
    refine ⟨fun i => ?_, hI⟩
    by_cases hi : i ∈ I
    · exact Or.inr fun j => h2 _ ((mem_others_inr I i j).2 hi)
    · exact Or.inl (h2 _ ((mem_others_inl I i).2 hi))
  · rintro ⟨h1, h2⟩
    have hmem : ∀ i, i ∈ I ↔ δ (Sum.inl i) = false := fun i => by rw [h2]; simp
    refine ⟨fun i hi => (hmem i).1 hi, fun p hp => ?_⟩
    rcases p with i | ⟨i, j⟩
    · rw [mem_others_inl, hmem] at hp
      simpa using hp
    · rw [mem_others_inr, hmem] at hp
      rcases h1 i with h | h
      · rw [hp] at h; exact absurd h (by simp)
      · exact h j

/-- (helper) The chance of taking effect, by who refused. -/
theorem chance_effect_eq {k r : ℕ} (Q : (Pos k r → Bool) → ℝ) :
    chance Q takesEffect = ∑ I : Finset (Fin k), chance Q (course I (others I)) := by
  classical
  unfold chance
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => ?_
  simp_rw [course_others_iff]
  by_cases h : takesEffect δ
  · simp [h]
  · simp [h]

/-- **Proposition 7.7a(c) is exact with no adversarial seat** (the note to the proof). With `A = 0`, and honest seats
that decide on an attempt as they do on a plant, the bound of `review_own_le` is the chance itself. -/
theorem review_own_exact {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {N k r : ℕ}
    (T P : Ω → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ) (hP : IsLaw P)
    (hsame : ∀ ω e (I : Finset (Fin k)), chance (T ω e) (course I (others I)) = chance (P ω e) (course I (others I))) :
    ∫ ω, avg (fun e => chance (T ω e) takesEffect) ∂ν = ∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset,
      qbarK N 0 (k * (1 + r)) ^ ((others I : Finset (Pos k r)).card - J.card) * mu ν P I J := by
  classical
  have hq : qbarK N 0 (k * (1 + r)) = 0 := by simp [qbarK]
  have h1 : ∀ I : Finset (Fin k), ∑ J ∈ (others I).powerset,
      qbarK N 0 (k * (1 + r)) ^ ((others I : Finset (Pos k r)).card - J.card) * mu ν P I J = mu ν P I (others I) := by
    intro I
    rw [Finset.sum_eq_single (others I)]
    · simp
    · intro J hJ hne
      have hlt : J.card < (others I : Finset (Pos k r)).card :=
        Finset.card_lt_card (lt_of_le_of_ne (mem_powerset.1 hJ) hne)
      rw [hq, zero_pow (Nat.sub_pos_of_lt hlt).ne', zero_mul]
    · intro h; exact absurd (mem_powerset_self _) h
  simp_rw [h1, mu]
  rw [← integral_finsetSum _ fun I _ => hP.integrable _]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [chance_effect_eq, hsame, avg]
  rw [Finset.sum_comm, Finset.sum_div]

/-! ### 4. Seats that answer by a joint law in each state -/

/-- **The answers of the seats.** `σ.1 a`: seat `a`, drawn as an authorizer, passes the request. `σ.2 b a`: seat `b`,
drawn to review seat `a`'s refusal, agrees to overrule it. -/
abbrev Answers (N : ℕ) : Type := (Fin N → Bool) × (Fin N → Fin N → Bool)

/-- (definition) What honest seats answer of the request and of one another's refusals; the rest is blanked. -/
def honestPart {N : ℕ} (Adv : Finset (Fin N)) (σ : Answers N) : Answers N :=
  (fun a => if a ∈ Adv then false else σ.1 a, fun b a => if b ∈ Adv ∨ a ∈ Adv then false else σ.2 b a)

/-- **Honest seats decide as they answer.** `D e σ` holds the decisions of the drawn seats when the draw is `e` and
the answers are `σ`: an honest authorizer passes or refuses by its answer, and an honest reviewer of an honest seat's
refusal agrees or not by its answer. The other decisions are any function of the draw and of the answers. -/
def Follows {N k r : ℕ} (Adv : Finset (Fin N)) (D : (Pos k r ↪ Fin N) → Answers N → Pos k r → Bool) : Prop :=
  ∀ e σ, (∀ i, e (Sum.inl i) ∉ Adv → D e σ (Sum.inl i) = σ.1 (e (Sum.inl i))) ∧
    ∀ i j, e (Sum.inl i) ∉ Adv → e (Sum.inr (i, j)) ∉ Adv →
      D e σ (Sum.inr (i, j)) = σ.2 (e (Sum.inr (i, j))) (e (Sum.inl i))

/-- (definition) The law of the decisions `D σ` when the answers `σ` have the law `Q`. -/
noncomputable def decided {N k r : ℕ} (Q : Answers N → ℝ) (D : Answers N → Pos k r → Bool) (δ : Pos k r → Bool) : ℝ :=
  chance Q fun σ => D σ = δ

/-- (helper) A chance through a function of the outcome. -/
theorem chance_map {α β : Type*} [Fintype α] [Fintype β] (Q : α → ℝ) (f : α → β) (E : β → Prop) :
    chance (fun b => chance Q fun a => f a = b) E = chance Q fun a => E (f a) := by
  classical
  unfold chance
  have h : ∀ b, (if E b then ∑ a, (if f a = b then Q a else 0) else 0) =
      ∑ a, if f a = b then (if E (f a) then Q a else 0) else 0 := by
    intro b
    by_cases hb : E b
    · rw [ite_eq_left hb]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : f a = b
      · simp [ha, hb]
      · simp [ha]
    · rw [ite_eq_right hb]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      by_cases ha : f a = b
      · simp [ha, hb]
      · simp [ha]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

/-- (helper) Seats that answer by one joint law on attempts and on plants decide alike. -/
theorem alike_of_answers {Ω : Type*} {N k r : ℕ} (Adv : Ω → Finset (Fin N)) (QT QP : Ω → Answers N → ℝ)
    (DT DP : Ω → (Pos k r ↪ Fin N) → Answers N → Pos k r → Bool) (hDT : ∀ ω, Follows (Adv ω) (DT ω))
    (hDP : ∀ ω, Follows (Adv ω) (DP ω))
    (halike : ∀ ω τ, chance (QT ω) (fun σ => honestPart (Adv ω) σ = τ) =
      chance (QP ω) fun σ => honestPart (Adv ω) σ = τ) :
    Alike Adv (fun ω e => decided (QT ω) (DT ω e)) fun ω e => decided (QP ω) (DP ω e) := by
  intro ω I J hJ e e' hI hJe
  let val : Answers N → Pos k r → Bool := fun τ =>
    Sum.elim (fun i => τ.1 (e (Sum.inl i))) fun ij => τ.2 (e (Sum.inr ij)) (e (Sum.inl ij.1))
  have key : ∀ (D : (Pos k r ↪ Fin N) → Answers N → Pos k r → Bool) (f : Pos k r ↪ Fin N), Follows (Adv ω) D →
      (∀ i ∈ I, f (Sum.inl i) = e (Sum.inl i)) → (∀ p ∈ J, f p = e p) → ∀ σ,
      (course I J (D f σ) ↔ course I J (val (honestPart (Adv ω) σ))) := by
    intro D f hD hfI hfJ σ
    refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun p hp => ?_)
    · have h := (hI i hi).1
      rw [(hD f σ).1 i (by rw [hfI i hi]; exact h), hfI i hi]
      simp [val, honestPart, h]
    · have h := (hJe p hp).1
      rcases p with i | ⟨i, j⟩
      · rw [(hD f σ).1 i (by rw [hfJ _ hp]; exact h), hfJ _ hp]
        simp [val, honestPart, h]
      · have hi : i ∈ I := (mem_others_inr I i j).1 (hJ hp)
        have h' := (hI i hi).1
        rw [(hD f σ).2 i j (by rw [hfI i hi]; exact h') (by rw [hfJ _ hp]; exact h), hfJ _ hp, hfI i hi]
        simp [val, honestPart, h, h']
  have h2 : ∀ Q : Answers N → ℝ, chance Q (fun σ => course I J (val (honestPart (Adv ω) σ))) =
      chance (fun τ => chance Q fun σ => honestPart (Adv ω) σ = τ) fun τ => course I J (val τ) :=
    fun Q => (chance_map Q (honestPart (Adv ω)) fun τ => course I J (val τ)).symm
  refine le_of_eq ?_
  unfold decided
  rw [chance_map (QT ω) (DT ω e) (course I J), chance_map (QP ω) (DP ω e') (course I J)]
  simp_rw [key (DT ω) e (hDT ω) (fun i _ => rfl) fun p _ => rfl,
    key (DP ω) e' (hDP ω) (fun i hi => (hI i hi).2) fun p hp => (hJe p hp).2]
  rw [h2, h2]
  simp_rw [halike ω]

/-- (helper) The decisions have a law when the answers have one. -/
theorem isLaw_decided {Ω : Type*} [MeasurableSpace Ω] {N k r : ℕ} (Q : Ω → Answers N → ℝ)
    (D : Ω → (Pos k r ↪ Fin N) → Answers N → Pos k r → Bool) (h0 : ∀ ω σ, 0 ≤ Q ω σ) (h1 : ∀ ω, ∑ σ, Q ω σ = 1)
    (hm : ∀ σ, Measurable fun ω => Q ω σ) (hD : ∀ e σ, Measurable fun ω => D ω e σ) :
    IsLaw fun ω e => decided (Q ω) (D ω e) := by
  classical
  refine ⟨fun ω e δ => chance_nonneg _ (h0 ω) _, fun ω e => ?_, fun e δ => ?_⟩
  · have h := chance_map (Q ω) (D ω e) fun _ => True
    unfold decided
    simpa [chance, h1 ω] using h
  · unfold decided chance
    exact Finset.measurable_sum _ fun σ _ =>
      Measurable.ite (hD e σ (measurableSet_singleton δ)) (hm σ) measurable_const

/-- **Proposition 7.7a(c) where the seats answer by a joint law in each state,** as in Proposition 7.3. In state `ω`
the answers of all seats, as authorizers and as reviewers of one another's refusals, have the law `QT ω` on an attempt
and `QP ω` on a plant, any joint laws, and the draw is independent of them. The answers that honest seats give of the
request and of one another's refusals have the same joint law on both (`halike`). The drawn honest seats decide as
they answer (`Follows`); adversarial seats, and an honest reviewer of an adversarial refusal, decide by any function
of the state, the draw, and all the answers. Then the bound of `review_own_le` holds. -/
theorem review_own_of_answers {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {N A k r : ℕ}
    (hn : k * (1 + r) ≤ N) (Adv : Ω → Finset (Fin N)) (hA : ∀ ω, (Adv ω).card ≤ A) (QT QP : Ω → Answers N → ℝ)
    (hQT0 : ∀ ω σ, 0 ≤ QT ω σ) (hQT1 : ∀ ω, ∑ σ, QT ω σ = 1) (hQTm : ∀ σ, Measurable fun ω => QT ω σ)
    (hQP0 : ∀ ω σ, 0 ≤ QP ω σ) (hQP1 : ∀ ω, ∑ σ, QP ω σ = 1) (hQPm : ∀ σ, Measurable fun ω => QP ω σ)
    (halike : ∀ ω τ, chance (QT ω) (fun σ => honestPart (Adv ω) σ = τ) =
      chance (QP ω) fun σ => honestPart (Adv ω) σ = τ)
    (DT DP : Ω → (Pos k r ↪ Fin N) → Answers N → Pos k r → Bool) (hDTm : ∀ e σ, Measurable fun ω => DT ω e σ)
    (hDPm : ∀ e σ, Measurable fun ω => DP ω e σ) (hDT : ∀ ω, Follows (Adv ω) (DT ω))
    (hDP : ∀ ω, Follows (Adv ω) (DP ω)) :
    ∫ ω, avg (fun e => chance (decided (QT ω) (DT ω e)) takesEffect) ∂ν ≤
      ∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset,
        qbarK N A (k * (1 + r)) ^ ((others I : Finset (Pos k r)).card - J.card) *
          mu ν (fun ω e => decided (QP ω) (DP ω e)) I J := by
  exact review_own_le ν hn Adv hA _ _ (isLaw_decided QT DT hQT0 hQT1 hQTm hDTm)
    (isLaw_decided QP DP hQP0 hQP1 hQPm hDPm) (alike_of_answers Adv QT QP DT DP hDT hDP halike)

/-! ### 5. The terms with no refusal -/

/-- (helper) The share of the draws that put the positions `M` inside a set `S` of seats is `C(|S|, |M|)/C(N, |M|)`.
-/
theorem inside_count {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (hn : Fintype.card α ≤ N) (S : Finset (Fin N))
    (M : Finset α) :
    avg (fun e : α ↪ Fin N => if ∀ p ∈ M, e p ∈ S then (1 : ℝ) else 0) =
      (S.card.choose M.card : ℝ) / (N.choose M.card : ℝ) := by
  classical
  have hne : (0 : ℝ) < (Fintype.card (α ↪ Fin N) : ℝ) := by
    have : Nonempty (α ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
    exact_mod_cast Fintype.card_pos
  have hMN : ∀ M : Finset α, M.card ≤ N := fun M => (Finset.card_le_univ M).trans hn
  have key : ∀ M : Finset α, (∑ e : α ↪ Fin N, if ∀ p ∈ M, e p ∈ S then (1 : ℝ) else 0) *
      (N.descFactorial M.card : ℝ) = (Fintype.card (α ↪ Fin N) : ℝ) * (S.card.descFactorial M.card : ℝ) := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp [Finset.card_univ]
    | insert p M hpM ih =>
      have hsw := swap_count (N := N) M p hpM S (fun e => if ∀ q ∈ M, e q ∈ S then (1 : ℝ) else 0) (by
        intro e e' h
        have h1 : (∀ q ∈ M, e' q ∈ S) ↔ ∀ q ∈ M, e q ∈ S := forall₂_congr fun q hq => by rw [h q hq]
        simp only [h1])
      have h3 : (∑ e : α ↪ Fin N, if ∀ a ∈ insert p M, e a ∈ S then (1 : ℝ) else 0) =
          ∑ e : α ↪ Fin N, if e p ∈ S then (if ∀ q ∈ M, e q ∈ S then (1 : ℝ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Finset.forall_mem_insert, ite_and]
      have h4 : (∑ e : α ↪ Fin N, (if ∀ q ∈ M, e q ∈ S then (1 : ℝ) else 0) * ((S \ M.image e).card : ℝ)) =
          (∑ e : α ↪ Fin N, if ∀ q ∈ M, e q ∈ S then (1 : ℝ) else 0) * ((S.card - M.card : ℕ) : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : ∀ q ∈ M, e q ∈ S
        · have h5 : M.image e ⊆ S := fun x hx => by
            obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
            exact h q hq
          rw [Finset.card_sdiff_of_subset h5, Finset.card_image_of_injective _ e.injective]
        · simp [h]
      rw [Finset.card_insert_of_notMem hpM, h3, Nat.descFactorial_succ, Nat.descFactorial_succ]
      push_cast
      rw [Nat.cast_sub (hMN M)]
      calc _ = ((∑ e : α ↪ Fin N, if e p ∈ S then (if ∀ q ∈ M, e q ∈ S then (1 : ℝ) else 0) else 0) *
            ((N : ℝ) - M.card)) * (N.descFactorial M.card : ℝ) := by ring
        _ = ((∑ e : α ↪ Fin N, if ∀ q ∈ M, e q ∈ S then (1 : ℝ) else 0) * (N.descFactorial M.card : ℝ)) *
            ((S.card - M.card : ℕ) : ℝ) := by rw [hsw, h4]; ring
        _ = _ := by rw [ih]; ring
  have hC : (0 : ℝ) < (N.choose M.card : ℝ) := by exact_mod_cast Nat.choose_pos (hMN M)
  have hf : (0 : ℝ) < (M.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h := key M
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  unfold avg
  rw [div_eq_div_iff hne.ne' hC.ne']
  refine mul_left_cancel₀ hf.ne' ?_
  linear_combination h

/-- (helper) In one state: the chance that the authorizers at `J`, whoever is drawn, all pass a plant. -/
theorem avg_pass_eq {N k r : ℕ} (hn : Fintype.card (Pos k r) ≤ N) (Q : (Fin N → Bool) → ℝ) (J : Finset (Fin k)) :
    avg (fun e : Pos k r ↪ Fin N => chance Q fun σ => ∀ i ∈ J, σ (e (Sum.inl i)) = true) =
      (∑ S ∈ (univ : Finset (Fin N)).powersetCard J.card, plantPass Q S) / (N.choose J.card : ℝ) := by
  classical
  let ι : Fin k ↪ Pos k r := ⟨Sum.inl, Sum.inl_injective⟩
  have h1 : ∀ e : Pos k r ↪ Fin N, chance Q (fun σ => ∀ i ∈ J, σ (e (Sum.inl i)) = true) =
      ∑ σ, Q σ * (if ∀ p ∈ J.map ι, e p ∈ univ.filter (fun a => σ a = true) then (1 : ℝ) else 0) := by
    intro e
    unfold chance
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [ι]
  have h2 : ∑ S ∈ (univ : Finset (Fin N)).powersetCard J.card, plantPass Q S =
      ∑ σ, Q σ * ((univ.filter fun a => σ a = true).card.choose J.card : ℝ) := by
    unfold plantPass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, Veil.Panels.count_subsets]
  rw [h2, Finset.sum_div]
  have h3 : ∀ σ : Fin N → Bool, Q σ * ((univ.filter fun a => σ a = true).card.choose J.card : ℝ) /
      (N.choose J.card : ℝ) = Q σ * avg fun e : Pos k r ↪ Fin N =>
        if ∀ p ∈ J.map ι, e p ∈ univ.filter (fun a => σ a = true) then (1 : ℝ) else 0 := by
    intro σ
    rw [inside_count hn, Finset.card_map, mul_div_assoc]
  simp_rw [h3, h1]
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- **The terms of Proposition 7.7a(c) with no refusal are the bound of Proposition 7.3(a), at `q̄_n`** (after the
proposition). Let the states be finitely many, and let the authorizers answer a plant, whoever is drawn, as in
Proposition 7.3: in state `ω` the pattern of all seats' answers has the law `Q ω`. Then the terms with `I` empty are
`∑_j C(k, j) q̄^(k - j) π_j`, with `π_j` the moment of `Veil.Panels.draws_le`: the chance that `j` distinct seats all
pass a plant. This holds for any number in the place of `q̄`. -/
theorem empty_terms {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {N k r : ℕ} (hn : k * (1 + r) ≤ N) (q : ℝ)
    (P : Ω → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (hPQ : ∀ ω e (J : Finset (Fin k)), chance (P ω e) (fun δ => ∀ i ∈ J, δ (Sum.inl i) = true) =
      chance (Q ω) fun σ => ∀ i ∈ J, σ (e (Sum.inl i)) = true) :
    ∑ J ∈ (others (∅ : Finset (Fin k)) : Finset (Pos k r)).powerset,
        q ^ ((others (∅ : Finset (Fin k)) : Finset (Pos k r)).card - J.card) * mu ν P ∅ J =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * q ^ (k - j) * plantMoment N j (fun ω => ν.real {ω}) Q := by
  classical
  let ι : Fin k ↪ Pos k r := ⟨Sum.inl, Sum.inl_injective⟩
  have hcard : Fintype.card (Pos k r) ≤ N := by simp; linarith [mul_add k 1 r]
  have hO : (others (∅ : Finset (Fin k)) : Finset (Pos k r)) = univ.map ι := by
    ext p; rcases p with i | ⟨i, j⟩ <;> simp [others, ι]
  have hkO : (others (∅ : Finset (Fin k)) : Finset (Pos k r)).card = k := by rw [card_others]; simp
  have hmu : ∀ J : Finset (Fin k), mu ν P ∅ (J.map ι) = plantMoment N J.card (fun ω => ν.real {ω}) Q := by
    intro J
    unfold mu plantMoment
    rw [integral_fintype .of_finite]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [smul_eq_mul, ← avg_pass_eq hcard (Q ω) J]
    have h2 : (course ∅ (J.map ι) : (Pos k r → Bool) → Prop) = fun δ => ∀ i ∈ J, δ (Sum.inl i) = true := by
      funext δ; simp [course, ι]
    simp_rw [h2, hPQ ω _ J]
  rw [hkO]
  have h4 : ∑ J ∈ (others (∅ : Finset (Fin k)) : Finset (Pos k r)).powerset, q ^ (k - J.card) * mu ν P ∅ J =
      ∑ J ∈ (univ : Finset (Fin k)).powerset, q ^ (k - J.card) * plantMoment N J.card (fun ω => ν.real {ω}) Q := by
    symm
    refine Finset.sum_bij (fun J _ => J.map ι) (fun J _ => ?_) (fun J₁ _ J₂ _ h => Finset.map_injective ι h)
      (fun J hJ => ?_) fun J _ => ?_
    · rw [hO, mem_powerset]
      exact Finset.map_subset_map.2 (subset_univ J)
    · rw [hO, mem_powerset] at hJ
      obtain ⟨J', _, rfl⟩ := Finset.subset_map_iff.1 hJ
      exact ⟨J', mem_powerset.2 (subset_univ _), rfl⟩
    · rw [Finset.card_map, hmu]
  rw [h4, Finset.sum_powerset_apply_card (fun j => q ^ (k - j) * plantMoment N j (fun ω => ν.real {ω}) Q)]
  simp [mul_assoc]

end Veil.ReviewAdds
