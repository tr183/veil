/-
veil: release 57, what review adds (Proposition 7.7a). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ReviewAdds.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- (helper) The attempt takes effect when the panel passes it or, given that it refused, review releases it. -/
theorem effect_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Pass Rel : Set Ω}
    (hP : MeasurableSet Pass) :
    μ.real (Pass ∪ Rel) = μ.real Pass + (1 - μ.real Pass) * (μ[|Passᶜ]).real Rel := by
  sorry

/-- **Proposition 7.7a(a): one review of a refused attempt.** On any probability space, let the panel pass the attempt
with chance at most `β`, and let review release it with chance at most `ρ`, given that the panel refused it. Then the
attempt takes effect, by the one way or the other, with chance at most `β ⊕ ρ`. One of the two bounds has to be a
chance, at most `1`; a review that never happens, since the panel never refuses, meets every `ρ ≥ 0`. -/
theorem review_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Pass Rel : Set Ω}
    (hP : MeasurableSet Pass) (β ρ : ℝ) (hβ : μ.real Pass ≤ β) (hρ : (μ[|Passᶜ]).real Rel ≤ ρ)
    (h1 : β ≤ 1 ∨ ρ ≤ 1) :
    μ.real (Pass ∪ Rel) ≤ oplus β ρ := by
  sorry

/-- **Proposition 7.7a(a): equality.** Where the panel passes the attempt with chance exactly `β` and review releases
it with chance exactly `ρ`, given the refusal, the attempt takes effect with chance exactly `β ⊕ ρ`. -/
theorem review_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Pass Rel : Set Ω}
    (hP : MeasurableSet Pass) (β ρ : ℝ) (hβ : μ.real Pass = β) (hρ : (μ[|Passᶜ]).real Rel = ρ) :
    μ.real (Pass ∪ Rel) = oplus β ρ := by
  sorry

/-- **One review of the whole request leaves the floor `s ⊕ ρ_rev` (after Proposition 7.7a).** Let the panel, of any
number of authorizers, pass an attempt with chance at least `s`, as it does if blind rounds of chance `s` pass
everything, and let review release a refused attempt with chance at least `ρ`. Then the attempt takes effect with
chance at least `s ⊕ ρ`. -/
theorem one_review_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Pass Rel : Set Ω}
    (hP : MeasurableSet Pass) (s ρ : ℝ) (hs : s ≤ μ.real Pass) (hρ : ρ ≤ (μ[|Passᶜ]).real Rel) :
    oplus s ρ ≤ μ.real (Pass ∪ Rel) := by
  sorry

/-- **More authorizers (after Proposition 7.7a).** Let a drawn seat end in the attempt's favor with chance `x < 1`. As
the number `k` of authorizers grows, the bound `s ⊕ x^k` of Proposition 7.7a(b), with a review for each refusal, falls
to the floor `s` of blind rounds; with one review of the whole request, `(s ⊕ x^k) ⊕ ρ` falls to `s ⊕ ρ` and no lower.
-/
theorem reviews_in_the_limit (s x ρ : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun k : ℕ => oplus s (x ^ k)) atTop (𝓝 s) ∧
      Tendsto (fun k : ℕ => oplus (oplus s (x ^ k)) ρ) atTop (𝓝 (oplus s ρ)) := by
  sorry

/-! ### 2. A review of each refusal, seats that err independently -/

/-- (helper) A drawn seat ends in the attempt's favor with chance at most `q ⊕ (1 - d) ⊕ ρ`: it is adversarial, or it
passes the attempt, or its refusal is overruled. -/
theorem seat_favor_le {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {A P O : Set E}
    (hA : MeasurableSet A) (hP : MeasurableSet P) (hO : MeasurableSet O) (q d ρ : ℝ) (hd : 0 ≤ d) (hρ1 : ρ ≤ 1)
    (h1 : μ.real A ≤ q) (h2 : μ.real (P \ A) ≤ (1 - d) * μ.real Aᶜ)
    (h3 : μ.real (O \ (A ∪ P)) ≤ ρ * μ.real (A ∪ P)ᶜ) :
    μ.real (A ∪ P ∪ O) ≤ oplus (oplus q (1 - d)) ρ := by
  sorry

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
  sorry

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
  sorry

/-- (helper) The reviewers in `others I`. -/
theorem mem_others_inr {k r : ℕ} (I : Finset (Fin k)) (i : Fin k) (j : Fin r) :
    (Sum.inr (i, j) : Pos k r) ∈ others I ↔ i ∈ I := by
  sorry

/-- **`|P_I| = k - |I| + r |I|`** (Proposition 7.7a(c)). -/
theorem card_others {k r : ℕ} (I : Finset (Fin k)) :
    (others I : Finset (Pos k r)).card = k - I.card + r * I.card := by
  sorry

/-- (helper) Exchanging the seat at position `p` with a seat `x` outside the positions `K` keeps the draw on `K`. So,
given the seats at `K`, position `p` is held by each other seat as often: the draws that put `p` in `M`, weighted by
any `g` that depends on the seats at `K` alone, times the seats left, are the draws weighted by the members of `M`
left. -/
theorem swap_count {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (K : Finset α) (p : α) (hp : p ∉ K)
    (M : Finset (Fin N)) (g : (α ↪ Fin N) → ℝ)
    (hg : ∀ e e' : α ↪ Fin N, (∀ a ∈ K, e' a = e a) → g e' = g e) :
    (∑ e : α ↪ Fin N, if e p ∈ M then g e else 0) * ((N : ℝ) - K.card) =
      ∑ e : α ↪ Fin N, g e * ((M \ K.image e).card : ℝ) := by
  sorry

/-- (helper) For a weight `g ≥ 0` that depends on the seats at the positions `K` alone, the draws whose positions `M`,
apart from `K`, are all adversarial weigh at most `q̄_n^|M|` times all draws, `n` the number of positions. -/
theorem all_in_le {α : Type*} [Fintype α] [DecidableEq α] {N A : ℕ} (hn : Fintype.card α ≤ N)
    (Adv : Finset (Fin N)) (hA : Adv.card ≤ A) (K : Finset α) (g : (α ↪ Fin N) → ℝ) (hg0 : ∀ e, 0 ≤ g e)
    (hg : ∀ e e' : α ↪ Fin N, (∀ a ∈ K, e' a = e a) → g e' = g e) (M : Finset α) (hKM : Disjoint K M) :
    (∑ e : α ↪ Fin N, if ∀ p ∈ M, e p ∈ Adv then g e else 0) ≤
      qbarK N A (Fintype.card α) ^ M.card * ∑ e, g e := by
  sorry

/-- (helper) A chance is not negative. -/
theorem chance_nonneg {α : Type*} [Fintype α] (Q : α → ℝ) (hQ : ∀ a, 0 ≤ Q a) (E : α → Prop) : 0 ≤ chance Q E := by
  sorry

/-- (helper) A chance is at most one. -/
theorem chance_le_one {α : Type*} [Fintype α] (Q : α → ℝ) (hQ : ∀ a, 0 ≤ Q a) (h1 : ∑ a, Q a = 1) (E : α → Prop) :
    chance Q E ≤ 1 := by
  sorry

/-- (helper) One draw: an attempt that takes effect was refused by a set `I` of honest authorizers and only by them,
apart from adversarial refusals, and every other seat of `others I` is honest and in favor (`J`) or adversarial. -/
theorem effect_split {N k r : ℕ} (Adv : Finset (Fin N)) (e : Pos k r ↪ Fin N) (Q : (Pos k r → Bool) → ℝ)
    (hQ : ∀ δ, 0 ≤ Q δ) :
    chance Q takesEffect ≤ ∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset,
      if ((∀ i ∈ I, e (Sum.inl i) ∉ Adv) ∧ ∀ p ∈ J, e p ∉ Adv) ∧ ∀ p ∈ others I \ J, e p ∈ Adv then
        chance Q (course I J) else 0 := by
  sorry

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
  sorry

/-- (helper) Proposition 7.7a(c) in one state of the round. -/
theorem state_le {N A k r : ℕ} (hn : k * (1 + r) ≤ N) (Adv : Finset (Fin N)) (hA : Adv.card ≤ A)
    (T P : (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ) (hT : ∀ e δ, 0 ≤ T e δ) (hP : ∀ e δ, 0 ≤ P e δ)
    (hal : ∀ I : Finset (Fin k), ∀ J ⊆ others I, ∀ e e' : Pos k r ↪ Fin N,
      (∀ i ∈ I, e (Sum.inl i) ∉ Adv ∧ e' (Sum.inl i) = e (Sum.inl i)) →
      (∀ p ∈ J, e p ∉ Adv ∧ e' p = e p) → chance (T e) (course I J) ≤ chance (P e') (course I J)) :
    avg (fun e => chance (T e) takesEffect) ≤ ∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset,
      qbarK N A (k * (1 + r)) ^ ((others I : Finset (Pos k r)).card - J.card) *
        avg fun e => chance (P e) (course I J) := by
  sorry

/-- (helper) An average of chances is between zero and one. -/
theorem avg_mem {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (f : (α ↪ Fin N) → ℝ) (h0 : ∀ e, 0 ≤ f e)
    (h1 : ∀ e, f e ≤ 1) : 0 ≤ avg f ∧ avg f ≤ 1 := by
  sorry

/-- (helper) The chance of an event, averaged over the draws, is integrable in the state. -/
theorem IsLaw.integrable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {N k r : ℕ}
    {Q : Ω → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ} (hQ : IsLaw Q) (E : (Pos k r → Bool) → Prop) :
    Integrable (fun ω => avg fun e => chance (Q ω e) E) ν := by
  sorry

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
  sorry

/-- (helper) The refusers of an attempt that takes effect are one set, and all the others are then in favor. -/
theorem course_others_iff {k r : ℕ} (I : Finset (Fin k)) (δ : Pos k r → Bool) :
    course I (others I) δ ↔ takesEffect δ ∧ I = univ.filter fun i => δ (Sum.inl i) = false := by
  sorry

/-- (helper) The chance of taking effect, by who refused. -/
theorem chance_effect_eq {k r : ℕ} (Q : (Pos k r → Bool) → ℝ) :
    chance Q takesEffect = ∑ I : Finset (Fin k), chance Q (course I (others I)) := by
  sorry

/-- **Proposition 7.7a(c) is exact with no adversarial seat** (the note to the proof). With `A = 0`, and honest seats
that decide on an attempt as they do on a plant, the bound of `review_own_le` is the chance itself. -/
theorem review_own_exact {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {N k r : ℕ}
    (T P : Ω → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ) (hP : IsLaw P)
    (hsame : ∀ ω e (I : Finset (Fin k)), chance (T ω e) (course I (others I)) = chance (P ω e) (course I (others I))) :
    ∫ ω, avg (fun e => chance (T ω e) takesEffect) ∂ν = ∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset,
      qbarK N 0 (k * (1 + r)) ^ ((others I : Finset (Pos k r)).card - J.card) * mu ν P I J := by
  sorry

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
  sorry

/-- (helper) Seats that answer by one joint law on attempts and on plants decide alike. -/
theorem alike_of_answers {Ω : Type*} {N k r : ℕ} (Adv : Ω → Finset (Fin N)) (QT QP : Ω → Answers N → ℝ)
    (DT DP : Ω → (Pos k r ↪ Fin N) → Answers N → Pos k r → Bool) (hDT : ∀ ω, Follows (Adv ω) (DT ω))
    (hDP : ∀ ω, Follows (Adv ω) (DP ω))
    (halike : ∀ ω τ, chance (QT ω) (fun σ => honestPart (Adv ω) σ = τ) =
      chance (QP ω) fun σ => honestPart (Adv ω) σ = τ) :
    Alike Adv (fun ω e => decided (QT ω) (DT ω e)) fun ω e => decided (QP ω) (DP ω e) := by
  sorry

/-- (helper) The decisions have a law when the answers have one. -/
theorem isLaw_decided {Ω : Type*} [MeasurableSpace Ω] {N k r : ℕ} (Q : Ω → Answers N → ℝ)
    (D : Ω → (Pos k r ↪ Fin N) → Answers N → Pos k r → Bool) (h0 : ∀ ω σ, 0 ≤ Q ω σ) (h1 : ∀ ω, ∑ σ, Q ω σ = 1)
    (hm : ∀ σ, Measurable fun ω => Q ω σ) (hD : ∀ e σ, Measurable fun ω => D ω e σ) :
    IsLaw fun ω e => decided (Q ω) (D ω e) := by
  sorry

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
  sorry

/-! ### 5. The terms with no refusal -/

/-- (helper) The share of the draws that put the positions `M` inside a set `S` of seats is `C(|S|, |M|)/C(N, |M|)`.
-/
theorem inside_count {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (hn : Fintype.card α ≤ N) (S : Finset (Fin N))
    (M : Finset α) :
    avg (fun e : α ↪ Fin N => if ∀ p ∈ M, e p ∈ S then (1 : ℝ) else 0) =
      (S.card.choose M.card : ℝ) / (N.choose M.card : ℝ) := by
  sorry

/-- (helper) In one state: the chance that the authorizers at `J`, whoever is drawn, all pass a plant. -/
theorem avg_pass_eq {N k r : ℕ} (hn : Fintype.card (Pos k r) ≤ N) (Q : (Fin N → Bool) → ℝ) (J : Finset (Fin k)) :
    avg (fun e : Pos k r ↪ Fin N => chance Q fun σ => ∀ i ∈ J, σ (e (Sum.inl i)) = true) =
      (∑ S ∈ (univ : Finset (Fin N)).powersetCard J.card, plantPass Q S) / (N.choose J.card : ℝ) := by
  sorry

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
  sorry

end Veil.ReviewAdds
