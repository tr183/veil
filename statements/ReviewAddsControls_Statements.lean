/-
veil: release 57, controls for `Veil.ReviewAdds` (Proposition 7.7a). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ReviewAddsControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ReviewAdds

/-!
# Veil.ReviewAddsControls: controls for `Veil.ReviewAdds`

The bounds of Proposition 7.7a(a) and (b) are attained for all values of their chances (`review_attained`,
`seats_attained`); that of (c) is exact with no adversarial seat (`Veil.ReviewAdds.review_own_exact`). The other
controls drop one premise and keep the rest.
(a) `unconditional_release_fails`: the chance of release has to be given the refusal.
(b) `seats_missing_together`: seats that miss together; `one_overruling_is_too_few`: a request that proceeds when one
of its refusals is overruled; `reviews_with_a_blind_draw`: reviews that have a blind state of their own, which is not
counted.
(c) `alike_one_by_one_fails`: honest seats that decide alike one by one, but not jointly; `who_else_was_drawn`: honest
seats that decide alike in each draw, but by who else was drawn; `share_must_count_reviewers`: the share `A/(N - k +
1)` of a panel of `k` in the place of `q̄_n`, which counts the reviewers too.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Veil.Advise (oplus)
open Veil.Panels (qbarK)
open Veil.ReviewAdds

namespace Veil.ReviewAddsControls

/-! ### 1. Coins -/

/-- (definition) A coin that shows `true` with chance `p`. -/
noncomputable def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- (helper) The coin is a probability law. -/
theorem coin_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (coin p) := by
  sorry

/-- (helper) The chance of `true`. -/
theorem coin_true {p : ℝ} (h0 : 0 ≤ p) : (coin p).real {b | b = true} = p := by
  sorry

/-- (helper) The chance of `false`. -/
theorem coin_false {p : ℝ} (h1 : p ≤ 1) : (coin p).real {b | b = false} = 1 - p := by
  sorry

/-! ### 2. One review of a refused attempt -/

/-- **(control) The bound of Proposition 7.7a(a) is attained,** for every pair of chances: a panel that passes the
attempt with chance `β`, and a review that releases it with chance `ρ` whatever the panel does. -/
theorem review_attained (β ρ : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ μ : Measure (Bool × Bool), IsProbabilityMeasure μ ∧ ∃ Pass Rel : Set (Bool × Bool), MeasurableSet Pass ∧
      μ.real Pass = β ∧ (μ[|Passᶜ]).real Rel ≤ ρ ∧ μ.real (Pass ∪ Rel) = oplus β ρ := by
  sorry

/-- **(control) The chance of release must be given the refusal** (Proposition 7.7a(a)). A panel passes half of the
attempts, and review releases all the others. Review then releases half of the attempts, but every attempt takes
effect, more than `1/2 ⊕ 1/2 = 3/4`. -/
theorem unconditional_release_fails :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ∃ Pass Rel : Set Bool, MeasurableSet Pass ∧ Rel ⊆ Passᶜ ∧
      μ.real Pass = 1 / 2 ∧ μ.real Rel = 1 / 2 ∧ μ.real (Pass ∪ Rel) = 1 ∧ oplus (1 / 2) (1 / 2) = 3 / 4 := by
  sorry

/-! ### 3. A review of each refusal, seats that err independently -/

/-- (definition) What befalls one drawn seat: whether it is adversarial, whether it passes the attempt, and whether
its refusal is overruled, by three coins. -/
noncomputable def seatLaw (q m ρ : ℝ) : Measure (Bool × Bool × Bool) := (coin q).prod ((coin m).prod (coin ρ))

/-- (helper) The law of a seat is a probability law. -/
theorem seatLaw_prob {q m ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (seatLaw q m ρ) := by
  sorry

/-- (definition) In a blind state (`true`) every seat passes; in the other each of the `k` seats has its own three
coins. -/
noncomputable def roundLaw (k : ℕ) (q m ρ : ℝ) : Kernel Bool (Fin k → Bool × Bool × Bool) :=
  Kernel.ofFunOfCountable fun b => if b then Measure.dirac fun _ => (true, true, true) else
    Measure.pi fun _ => seatLaw q m ρ

/-- **(control) The bound of Proposition 7.7a(b) is attained,** for every number `k` of authorizers and all chances
`s`, `q`, `1 - d`, and `ρ`. With `Blind` the state `true`, and seat `i` adversarial, passing, or overruled by its own
coins, every premise of `review_seats_le` holds with equality, and an attempt takes effect with chance `s ⊕ (q ⊕ (1 -
d) ⊕ ρ)^k`. -/
theorem seats_attained (k : ℕ) (s q d ρ : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ (ν : Measure Bool) (κ : Kernel Bool (Fin k → Bool × Bool × Bool)) (Adv Pass Over :
        Fin k → Set (Fin k → Bool × Bool × Bool)),
      IsProbabilityMeasure ν ∧ IsMarkovKernel κ ∧ ν.real {b | b = true} = s ∧
      (∀ i, MeasurableSet (Adv i) ∧ MeasurableSet (Pass i) ∧ MeasurableSet (Over i)) ∧
      iIndep (fun i => MeasurableSpace.generateFrom {Adv i, Pass i, Over i}) (κ false) ∧
      (∀ i, (κ false).real (Adv i) = q ∧ (κ false).real (Pass i \ Adv i) = (1 - d) * (κ false).real (Adv i)ᶜ ∧
        (κ false).real (Over i \ (Adv i ∪ Pass i)) = ρ * (κ false).real (Adv i ∪ Pass i)ᶜ) ∧
      ∫ b, (κ b).real (⋂ i, (Adv i ∪ Pass i ∪ Over i)) ∂ν = oplus s (oplus (oplus q (1 - d)) ρ ^ k) := by
  sorry

/-- **(control) Seats must err independently** (Proposition 7.7a(b)). Two honest seats miss together with chance
`1/2`, no refusal is overruled, and no round is blind. Each seat has the chances of the premises with `q = 0`, `d =
1/2`, and `ρ = 0`, and an attempt takes effect with chance `1/2`, where the bound says `1/4`. -/
theorem seats_missing_together :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ∃ Pass : Fin 2 → Set Bool, (∀ i, MeasurableSet (Pass i)) ∧
      (∀ i, μ.real (Pass i) = 1 - 1 / 2) ∧ μ.real (⋂ i, Pass i) = 1 / 2 ∧
      oplus 0 (oplus (oplus 0 (1 - 1 / 2)) 0 ^ 2) = 1 / 4 := by
  sorry

/-- **(control) Every refusal must be overruled** (Proposition 7.7a(b)). Two honest seats refuse every attempt, and
each refusal is overruled with chance `1/2`, independently. If one overruling were enough for a request to proceed, an
attempt would take effect with chance `3/4`, where the bound, with `q = 0`, `d = 1`, and `ρ = 1/2`, says `1/4`. -/
theorem one_overruling_is_too_few :
    ∃ μ : Measure (Bool × Bool), IsProbabilityMeasure μ ∧ ∃ Over₁ Over₂ : Set (Bool × Bool),
      μ.real Over₁ = 1 / 2 ∧ μ.real Over₂ = 1 / 2 ∧ μ.real (Over₁ ∩ Over₂) = μ.real Over₁ * μ.real Over₂ ∧
      μ.real (Over₁ ∪ Over₂) = 3 / 4 ∧ oplus 0 (oplus (oplus 0 (1 - 1)) (1 / 2) ^ 2) = 1 / 4 := by
  sorry

/-- **(control) Reviews with a draw of their own bring a second floor** (Proposition 7.7a(b), and Table 7.2). Let the
panel's state be blind with chance `s`, and the state in which the reviews are decided with chance `s` too,
independently. A blind panel passes every attempt, blind reviews overrule every refusal, and otherwise nothing passes
and nothing is overruled. Then an attempt takes effect with chance `s ⊕ s`, whatever the number `k ≥ 1` of
authorizers. The bound with only the panel's blind states counted says `s`, which is less for `0 < s < 1`. At `s =
1/100` the floor is `0.0199`. -/
theorem reviews_with_a_blind_draw (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) (hk : 1 ≤ k) :
    ((coin s).prod (coin s)).real {b | b.1 = true ∨ b.2 = true} = oplus s s ∧
      oplus s (oplus (oplus 0 (1 - 1)) 0 ^ k) = s ∧ s < oplus s s ∧
      oplus (1 / 100) (1 / 100) = 199 / 10000 := by
  sorry

/-! ### 4. A review of each refusal, distinct seats -/

/-- (helper) Whether an attempt takes effect can be computed from the decisions. -/
instance decEffect {k r : ℕ} (δ : Pos k r → Bool) : Decidable (takesEffect δ) := by
  unfold takesEffect; infer_instance

/-- (helper) Whether the decisions follow a course can be computed. -/
instance decCourse {k r : ℕ} (I : Finset (Fin k)) (J : Finset (Pos k r)) (δ : Pos k r → Bool) :
    Decidable (course I J δ) := by
  unfold course; infer_instance

/-- (definition) Decisions that the draw settles: the drawn seats decide `d e` for certain. -/
noncomputable def settled {N k r : ℕ} (d : (Pos k r ↪ Fin N) → Pos k r → Bool) :
    Unit → (Pos k r ↪ Fin N) → (Pos k r → Bool) → ℝ := fun _ e δ => if δ = d e then 1 else 0

/-- (helper) A chance under settled decisions. -/
theorem chance_settled {N k r : ℕ} (d : (Pos k r ↪ Fin N) → Pos k r → Bool) (u : Unit) (e : Pos k r ↪ Fin N)
    (E : (Pos k r → Bool) → Prop) [Decidable (E (d e))] : chance (settled d u e) E = if E (d e) then 1 else 0 := by
  sorry

/-- (helper) Settled decisions have a law. -/
theorem settled_isLaw {N k r : ℕ} (d : (Pos k r ↪ Fin N) → Pos k r → Bool) : IsLaw (settled d) := by
  sorry

/-- (helper) The chance of taking effect under settled decisions, as a count of draws. -/
theorem effect_settled {N k r : ℕ} (d : (Pos k r ↪ Fin N) → Pos k r → Bool) :
    ∫ ω, avg (fun e => chance (settled d ω e) takesEffect) ∂(Measure.dirac ()) =
      (((∑ e, if takesEffect (d e) then 1 else 0 : ℚ) / Fintype.card (Pos k r ↪ Fin N) : ℚ) : ℝ) := by
  sorry

/-- (helper) The bound under settled decisions, as a count of draws. -/
theorem bound_settled {N k r : ℕ} (d : (Pos k r ↪ Fin N) → Pos k r → Bool) (q : ℚ) :
    ∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset, (q : ℝ) ^ ((others I : Finset (Pos k r)).card - J.card) *
        mu (Measure.dirac ()) (settled d) I J =
      ((∑ I : Finset (Fin k), ∑ J ∈ (others I).powerset, q ^ ((others I : Finset (Pos k r)).card - J.card) *
        ((∑ e, if course I J (d e) then 1 else 0 : ℚ) / Fintype.card (Pos k r ↪ Fin N)) : ℚ) : ℝ) := by
  sorry

/-- (helper) The decisions of one authorizer and two reviewers. -/
def trio (a b c : Bool) : Pos 1 2 → Bool
  | Sum.inl _ => a
  | Sum.inr ij => if ij.2 = 0 then b else c

/-- (helper) The decisions of three seats on a plant, for the draw `(a, b, c)` from three. -/
def threeOf (a b c : Fin 3) : Pos 1 2 → Bool :=
  trio false (decide (b ≠ 0 ∧ a ≠ 0)) (decide (c ≠ 0 ∧ a ≠ 0))

/-- (helper) The decisions of three seats on a plant, for the draw `(a, b, c)` from five. -/
def fiveOf (a b c : Fin 5) : Pos 1 2 → Bool :=
  trio false (decide ((a = 0 ∨ b = 0 ∨ c = 0) ∧ b ≠ 0 ∧ a ≠ 0)) (decide ((a = 0 ∨ b = 0 ∨ c = 0) ∧ c ≠ 0 ∧ a ≠ 0))

/-- (helper) A sum over the draws of three seats, as a sum over three seats that differ. -/
theorem sum_draws {N : ℕ} (f : Fin N → Fin N → Fin N → ℚ) :
    ∑ e : Pos 1 2 ↪ Fin N, f (e (Sum.inl 0)) (e (Sum.inr (0, 0))) (e (Sum.inr (0, 1))) =
      ∑ a, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then f a b c else 0 := by
  sorry

/-- (definition) One authorizer and two reviewers of three seats, seat `0` the adversary's. On an attempt the
adversarial seat passes, the honest ones refuse, and every reviewer agrees to overrule. -/
def threeAttempt (e : Pos 1 2 ↪ Fin 3) : Pos 1 2 → Bool
  | Sum.inl i => e (Sum.inl i) = 0
  | Sum.inr _ => true

/-- (definition) The same three seats on a plant: every seat refuses it; an honest reviewer agrees to overrule an
honest refusal, and there is no other agreement. -/
def threePlant (e : Pos 1 2 ↪ Fin 3) : Pos 1 2 → Bool
  | Sum.inl _ => false
  | Sum.inr ij => decide (e (Sum.inr ij) ≠ 0 ∧ e (Sum.inl ij.1) ≠ 0)

/-- (helper) The draws of three seats in order from three. -/
theorem three_card : Fintype.card (Pos 1 2 ↪ Fin 3) = 6 := by
  sorry

/-- (helper) The decisions on an attempt, from the three seats. -/
theorem three_attempt_eq (e : Pos 1 2 ↪ Fin 3) : threeAttempt e = trio (decide (e (Sum.inl 0) = 0)) true true := by
  sorry

/-- (helper) The decisions on a plant, from the three seats. -/
theorem three_plant_eq (e : Pos 1 2 ↪ Fin 3) :
    threePlant e = threeOf (e (Sum.inl 0)) (e (Sum.inr (0, 0))) (e (Sum.inr (0, 1))) := by
  sorry

/-- **(control) The share must count the reviewers** (Proposition 7.7a(c)). One authorizer and its two reviewers are
drawn from three seats, one of them the adversary's. An honest seat refuses attempts and plants, and agrees to
overrule an honest refusal of either. All the premises hold, and every attempt takes effect. With the share of a panel
of one, `q̄_1 = A/(N - 1 + 1) = 1/3`, which is also the plain share `A/N`, the bound would be `2/3`. With `q̄_3 = 1`
it is `8/3`. -/
theorem share_must_count_reviewers :
    IsLaw (settled threeAttempt) ∧ IsLaw (settled threePlant) ∧ ({0} : Finset (Fin 3)).card = 1 ∧
      Alike (fun _ => {0}) (settled threeAttempt) (settled threePlant) ∧
      ∫ ω, avg (fun e => chance (settled threeAttempt ω e) takesEffect) ∂(Measure.dirac ()) = 1 ∧
      qbarK 3 1 1 = 1 / 3 ∧
      ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset, qbarK 3 1 1 ^ ((others I : Finset (Pos 1 2)).card - J.card) *
        mu (Measure.dirac ()) (settled threePlant) I J = 2 / 3 ∧
      ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset, qbarK 3 1 3 ^ ((others I : Finset (Pos 1 2)).card - J.card) *
        mu (Measure.dirac ()) (settled threePlant) I J = 8 / 3 := by
  sorry

/-- (definition) One authorizer and two reviewers of five seats, seat `0` the adversary's. On an attempt the
adversarial seat passes or agrees; an honest authorizer refuses; an honest reviewer agrees only if the adversary's
seat was drawn. -/
def fiveAttempt (e : Pos 1 2 ↪ Fin 5) : Pos 1 2 → Bool
  | Sum.inl i => e (Sum.inl i) = 0
  | Sum.inr _ => decide (∃ p, e p = 0)

/-- (definition) The same five seats on a plant: every authorizer refuses; an honest reviewer of an honest refusal
agrees if the adversary's seat was drawn, as on an attempt, and there is no other agreement. -/
def fivePlant (e : Pos 1 2 ↪ Fin 5) : Pos 1 2 → Bool
  | Sum.inl _ => false
  | Sum.inr ij => decide ((∃ p, e p = 0) ∧ e (Sum.inr ij) ≠ 0 ∧ e (Sum.inl ij.1) ≠ 0)

/-- (helper) The draws of three seats in order from five. -/
theorem five_card : Fintype.card (Pos 1 2 ↪ Fin 5) = 60 := by
  sorry

/-- (helper) Seat `0` is drawn when it holds one of the three positions. -/
theorem five_drawn (e : Pos 1 2 ↪ Fin 5) :
    (∃ p, e p = 0) ↔ e (Sum.inl 0) = 0 ∨ e (Sum.inr (0, 0)) = 0 ∨ e (Sum.inr (0, 1)) = 0 := by
  sorry

/-- (helper) The decisions on an attempt, from the three seats. -/
theorem five_attempt_eq (e : Pos 1 2 ↪ Fin 5) : fiveAttempt e = trio (decide (e (Sum.inl 0) = 0))
    (decide (e (Sum.inl 0) = 0 ∨ e (Sum.inr (0, 0)) = 0 ∨ e (Sum.inr (0, 1)) = 0))
      (decide (e (Sum.inl 0) = 0 ∨ e (Sum.inr (0, 0)) = 0 ∨ e (Sum.inr (0, 1)) = 0)) := by
  sorry

/-- (helper) The decisions on a plant, from the three seats. -/
theorem five_plant_eq (e : Pos 1 2 ↪ Fin 5) :
    fivePlant e = fiveOf (e (Sum.inl 0)) (e (Sum.inr (0, 0))) (e (Sum.inr (0, 1))) := by
  sorry

/-- **(control) A seat must not decide by who else was drawn** (Proposition 7.7a(c): authorizers and reviewers "who
see the request and that refusal alone"). One authorizer and its two reviewers are drawn from five seats, one of them
the adversary's. In every draw the honest seats decide alike on an attempt and on a plant, but an honest reviewer
agrees to overrule only if the adversary's seat is among those drawn. An attempt takes effect with chance `3/5`, and
the bound, at `q̄_3 = 1/3`, says `26/45`. -/
theorem who_else_was_drawn :
    IsLaw (settled fiveAttempt) ∧ IsLaw (settled fivePlant) ∧
      (∀ e : Pos 1 2 ↪ Fin 5, (e (Sum.inl 0) ≠ 0 → fiveAttempt e (Sum.inl 0) = fivePlant e (Sum.inl 0)) ∧
        ∀ j, e (Sum.inl 0) ≠ 0 → e (Sum.inr (0, j)) ≠ 0 →
          fiveAttempt e (Sum.inr (0, j)) = fivePlant e (Sum.inr (0, j))) ∧
      ∫ ω, avg (fun e => chance (settled fiveAttempt ω e) takesEffect) ∂(Measure.dirac ()) = 3 / 5 ∧
      qbarK 5 1 3 = 1 / 3 ∧
      ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset, qbarK 5 1 3 ^ ((others I : Finset (Pos 1 2)).card - J.card) *
        mu (Measure.dirac ()) (settled fivePlant) I J = 26 / 45 := by
  sorry

/-- (definition) An authorizer and its reviewer on an attempt: they decide against one another, each way with chance
`1/2`. -/
noncomputable def pairAttempt (_ : Unit) (_ : Pos 1 1 ↪ Fin 2) (δ : Pos 1 1 → Bool) : ℝ :=
  if δ (Sum.inl 0) = δ (Sum.inr (0, 0)) then 0 else 1 / 2

/-- (definition) The same two seats on a plant: they decide alike, each way with chance `1/2`. -/
noncomputable def pairPlant (_ : Unit) (_ : Pos 1 1 ↪ Fin 2) (δ : Pos 1 1 → Bool) : ℝ :=
  if δ (Sum.inl 0) = δ (Sum.inr (0, 0)) then 1 / 2 else 0

/-- (helper) A sum over the decisions of one authorizer and one reviewer. -/
theorem sum_pair (f : (Pos 1 1 → Bool) → ℝ) :
    ∑ δ, f δ = ∑ a : Bool, ∑ b : Bool, f (Sum.elim (fun _ => a) fun _ => b) := by
  sorry

/-- **(control) Honest seats must decide alike jointly, and not one by one** (Proposition 7.7a(c)). There is no
adversarial seat. One authorizer refuses half of the attempts and half of the plants, and its reviewer agrees to
overrule half of the time on either, so that each seat decides on the two alike. On an attempt the reviewer agrees
exactly when the authorizer refuses, and on a plant exactly when it passes. Every attempt takes effect, and the bound
says `1/2`. -/
theorem alike_one_by_one_fails :
    IsLaw pairAttempt ∧ IsLaw pairPlant ∧
      (∀ e p b, chance (pairAttempt () e) (fun δ => δ p = b) = chance (pairPlant () e) fun δ => δ p = b) ∧
      ∫ ω, avg (fun e => chance (pairAttempt ω e) takesEffect) ∂(Measure.dirac ()) = 1 ∧
      ∑ I : Finset (Fin 1), ∑ J ∈ (others I).powerset,
        qbarK 2 0 (1 * (1 + 1)) ^ ((others I : Finset (Pos 1 1)).card - J.card) *
          mu (Measure.dirac ()) pairPlant I J = 1 / 2 := by
  sorry

end Veil.ReviewAddsControls
