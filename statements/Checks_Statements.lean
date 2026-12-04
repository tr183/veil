/-
veil: what checks can certify when the adversary's share is structural. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Checks.lean` repeats every definition and statement word for word.
Five groups. What planted items still certify when adversarial authorizers may treat plants as they like. A panel
that finds at a threshold, with no premise on how its judges' errors depend on each other. Lineages: work run on a
model that may itself be adversarial, whichever party runs it. Overshoot when an action's cost is known only after it
is admitted. Approximate mimicry. Chances are real numbers; expectations are written out as finite sums; no
probability theory is formalized.
-/
import Mathlib

open scoped BigOperators

namespace Veil

noncomputable section

/-- **One draw (C1).** A drawn authorizer is adversarial with chance `q' ≤ qbar` and otherwise honest. Honest, it
passes a deliberate attempt and a planted item alike with chance `θ`; adversarial, it passes every deliberate attempt
and passes a planted item with some chance `a ≥ 0` of its choosing. Its chance of passing the attempt is at most
`qbar` plus its chance of passing the plant. -/
theorem pass_le (q' qbar θ a : ℝ) (hq : q' ≤ qbar) (hq0 : 0 ≤ q') (ha : 0 ≤ a) :
    q' + (1 - q') * θ ≤ qbar + (q' * a + (1 - q') * θ) := by
  sorry

/-- **What plants certify (C1).** Round states `ω` of a finite space have weights `P ω ≥ 0`. In state `ω` each of `k`
authorizers, drawn independently given the state, passes a deliberate attempt with chance `θr ω` and a planted item
with chance `θp ω`, with `0 ≤ θr ω ≤ qbar + θp ω` (by `pass_le`). Then all `k` pass the attempt with chance (the
left side) at most `Σ_j C(k, j)·qbar^(k − j)·π_j`, where `π_j = Σ_ω P ω·θp ω ^ j` is the chance that `j` authorizers
all pass a plant. -/
theorem plants_certify {Ω : Type*} [Fintype Ω] (P θr θp : Ω → ℝ) (qbar : ℝ) (k : ℕ)
    (hP : ∀ ω, 0 ≤ P ω) (hq : 0 ≤ qbar) (hp : ∀ ω, 0 ≤ θp ω) (hr0 : ∀ ω, 0 ≤ θr ω)
    (hr : ∀ ω, θr ω ≤ qbar + θp ω) :
    ∑ ω, P ω * θr ω ^ k ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, P ω * θp ω ^ j := by
  sorry

/-- **The pair form (C1).** Under the premises of `plants_certify` with `θr ω ≤ 1`, for every `k ≥ 2` all `k` pass
the attempt with chance at most `qbar²·Σ P + 2·qbar·π₁ + π₂`. -/
theorem plants_pair {Ω : Type*} [Fintype Ω] (P θr θp : Ω → ℝ) (qbar : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hP : ∀ ω, 0 ≤ P ω) (hq : 0 ≤ qbar) (hp : ∀ ω, 0 ≤ θp ω) (hr0 : ∀ ω, 0 ≤ θr ω) (hr1 : ∀ ω, θr ω ≤ 1)
    (hr : ∀ ω, θr ω ≤ qbar + θp ω) :
    ∑ ω, P ω * θr ω ^ k ≤
      qbar ^ 2 * ∑ ω, P ω + 2 * qbar * ∑ ω, P ω * θp ω + ∑ ω, P ω * θp ω ^ 2 := by
  sorry

/-- **A threshold panel under any dependence (C2).** Outcomes `ω` of a finite space have weights `P ω ≥ 0`; `X ω`
counts the judges of a panel that vote wrongly. A panel that finds when at least `τ > 0` vote wrongly finds wrongly
with chance at most `E[X]/τ`, whatever the dependence between the judges (Markov's inequality). -/
theorem panel_markov {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (X : Ω → ℕ) (τ : ℕ) (hτ : 0 < τ)
    (hP : ∀ ω, 0 ≤ P ω) :
    ∑ ω, (if τ ≤ X ω then P ω else 0) ≤ (∑ ω, P ω * (X ω : ℝ)) / τ := by
  sorry

/-- **No routing does better than spreading (C3).** Parties `p` route their work among `L > 0` lineages,
`r p ℓ ≥ 0`. For every coalition of parties `A` there is a set `Λ` of exactly `mL ≤ L` lineages such that the work run
by `A` or on `Λ` is at least `Σ_{p∈A} E_p + (mL/L)·Σ_{p∉A} E_p`, with `E_p = Σ_ℓ r p ℓ` (multiplied through by
`L`). -/
theorem lineage_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (L mL : ℕ) (hL : 0 < L) (hmL : mL ≤ L)
    (r : ι → Fin L → ℝ) (hr : ∀ p ℓ, 0 ≤ r p ℓ) (A : Finset ι) :
    ∃ Λ : Finset (Fin L), Λ.card = mL ∧
      (L : ℝ) * ∑ p ∈ A, ∑ ℓ, r p ℓ + (mL : ℝ) * ∑ p ∈ Aᶜ, ∑ ℓ, r p ℓ ≤
        (L : ℝ) * ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0) := by
  sorry

/-- **And spreading attains it (C3).** If every party's work `E p ≥ 0` is spread evenly, `E p / L` on each of the
`L > 0` lineages, the work run by a coalition `A` of parties or on any set `Λ` of at most `mL` lineages is at most
`Σ_{p∈A} E_p + (mL/L)·Σ_{p∉A} E_p` (multiplied through by `L`). -/
theorem lineage_even {ι : Type*} [Fintype ι] [DecidableEq ι] (L mL : ℕ) (hL : 0 < L)
    (E : ι → ℝ) (hE : ∀ p, 0 ≤ E p) (A : Finset ι) (Λ : Finset (Fin L)) (hΛ : Λ.card ≤ mL) :
    (L : ℝ) * ∑ p, ∑ ℓ : Fin L, (if p ∈ A ∨ ℓ ∈ Λ then E p / L else 0) ≤
      (L : ℝ) * ∑ p ∈ A, E p + (mL : ℝ) * ∑ p ∈ Aᶜ, E p := by
  sorry

/-- **Overshoot (C4).** The actions `S` admitted under one decision each reserve at least `r > 0` of its budget `B`,
together at most `B`, and each costs at most `c ≥ 0`, its cost known only after it is admitted. Together they cost at
most `(c/r)·B`. -/
theorem overshoot_le {α : Type*} (S : Finset α) (res cost : α → ℝ) (r c B : ℝ) (hr : 0 < r) (hc : 0 ≤ c)
    (hres : ∀ i ∈ S, r ≤ res i) (hB : ∑ i ∈ S, res i ≤ B) (hcost : ∀ i ∈ S, cost i ≤ c) :
    ∑ i ∈ S, cost i ≤ c / r * B := by
  sorry

/-- **The overshoot is attained (C4).** Budget `B = 2`, least reservation `r = 1`, each action costing at most
`c = 5`: two actions, each reserving `1` and costing `5`, meet every premise of `overshoot_le` and cost `10 = (5/1)·2`,
its bound. -/
theorem overshoot_example :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 5 ∧ (∀ i ∈ Finset.range 2, (1 : ℝ) ≤ (fun _ => (1 : ℝ)) i) ∧
      (∑ i ∈ Finset.range 2, (fun _ => (1 : ℝ)) i) ≤ 2 ∧ (∀ i ∈ Finset.range 2, (fun _ => (5 : ℝ)) i ≤ 5) ∧
      (∑ i ∈ Finset.range 2, (fun _ => (5 : ℝ)) i) = 5 / 1 * 2 := by
  sorry

/-- **Approximate mimicry (C5).** Two laws `P` and `Q` on a finite space of histories with the same total mass (an
adversarial party's and an honest one's). For every test `T` (a set of histories on which a record is flagged), the
chance that `P` is flagged exceeds the chance that `Q` is flagged by at most the total variation distance
`(Σ_ω |P ω − Q ω|)/2`. -/
theorem mimicry_tv {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) (hPQ : ∑ ω, P ω = ∑ ω, Q ω) (T : Finset Ω) :
    ∑ ω ∈ T, P ω - ∑ ω ∈ T, Q ω ≤ (∑ ω, |P ω - Q ω|) / 2 := by
  sorry

end

end Veil
