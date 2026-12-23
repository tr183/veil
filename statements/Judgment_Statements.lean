/-
veil: release 56, judgments set wrong, outside terms raised on purpose, reviews against an adversary that chooses its
class, and the cap with injected input (Section 13). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/Judgment.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.TopSum
import Veil.Risk
import Veil.Round
import Veil.Rule
import Veil.WeighedAccount

/-!
# Veil.Judgment: attacks on what the regime takes as stated

1. Proposition 13.18, a judgment set wrong. The charge of a round is `Veil.hazard m c u e = c · Top_m(e) + Σ u_p e_p`,
   with `c = γ ῑ`. `top_scale`: the `m'` largest exposures are at most `m' / m` times the `m` largest. (a) `too_low`:
   the chance of a harm in the rounds considered is at most `κ (m' / m) L₀ + δ'`, on any probability space with a
   filtration, for plans, escape chances, and charges that adapt to the past, and for any set of rounds;
   `true_charge_le` a round, `true_charge_attained` its equality. (b) `too_high_bound`: the bound stands;
   `too_high_cap`: the common cap is at least `m / (κ m')` of the one at the true values, `too_high_cap_attained`: with
   no own hazard it is that.
2. Proposition 13.19, outside terms raised on purpose, for the adversary whose work runs where the plan puts it
   (`Veil.riskHazard`) and for the one that Section 10 assumes (`assumedHazard`), with the honest work that the checks
   refuse (`withRefusals`). (a) `route_is_served_planned`, `route_is_served_either`: every least plan serves the party
   in full; `served_for_the_route`: a party refused before, served after. (b) `keep_terms_planned`,
   `keep_terms_assumed`: what a plan kept at the earlier terms costs; `keep_terms_attained`: the bound is attained.
3. Proposition 13.6(3), the rule for an adversary that chooses its class: `worst_class_least`, `rule_stops`.
4. Proposition 13.15, the common cap at every escape chance of injected input: `injected_cap_iff`,
   `injected_cap_safe`, `injected_cap_second`, `worked_injected_cap`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

namespace Veil.Judgment

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### 1. A judgment set wrong (Proposition 13.18) -/

/-- **The `m'` largest exposures average no more than the `m` largest:** `m · Top_{m'}(e) ≤ m' · Top_m(e)` for
`m ≤ m' ≤ n`, whatever the signs of the exposures. -/
theorem top_scale (m m' : ℕ) (e : ι → ℝ) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι) :
    (m : ℝ) * Veil.topSum m' e ≤ m' * Veil.topSum m e := by
  sorry

/-- (helper) The sum of the largest exposures is not negative. -/
theorem top_nonneg (m : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) : 0 ≤ Veil.topSum m e := by
  sorry

/-- (helper) Counting more parties never lowers the sum, for exposures that are not negative. -/
theorem top_count_mono (k m : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (hk : k ≤ m) (hm : m ≤ Fintype.card ι) :
    Veil.topSum k e ≤ Veil.topSum m e := by
  sorry

/-- **(a), one round.** Let `m` parties be counted, `1 ≤ m`, and let the stated factor `c = γ ῑ` and the stated own
hazards `u` be too low by at most `κ`. If in truth at most `m'` parties are the adversary's, `m ≤ m' ≤ n`, the true
charge is at most `κ (m' / m)` times the stated one. -/
theorem true_charge_le (k m m' : ℕ) (κ c c' : ℝ) (u u' e : ι → ℝ) (hm0 : 1 ≤ m) (hm : m ≤ m')
    (hm' : m' ≤ Fintype.card ι) (hk : k ≤ m') (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hc' : c' ≤ κ * c) (hu : ∀ p, 0 ≤ u p)
    (hu' : ∀ p, u' p ≤ κ * u p) (he : ∀ p, 0 ≤ e p) :
    Veil.hazard k c' u' e ≤ κ * (m' / m) * Veil.hazard m c u e := by
  sorry

/-- **(a), one round, is attained.** Where all exposures are equal and no party has a hazard of its own, a potency `κ`
times the stated one with `m'` parties for `m` makes the true charge the stated one times `κ m' / m`. -/
theorem true_charge_attained (m m' : ℕ) (κ c x : ℝ) (hm0 : 1 ≤ m) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι) :
    Veil.hazard m' (κ * c) (fun _ : ι => 0) (fun _ => x) =
      κ * (m' / m) * Veil.hazard m c (fun _ : ι => 0) fun _ => x := by
  sorry

/-- **Proposition 13.18(a): a judgment set too low.** A probability space, what the bottleneck has observed by each
round, and any set `J` of rounds. In round `t` the plan is `e t`, the escape chance `ib t`, and the stated charge `γ
(ib t) Top_m(e t) + Σ u_p (e t)_p`; the stated charges of the rounds of `J` sum to at most `L₀` on every path. In truth
the potency `γ'` and the own hazards `u'` are at most `κ` times the stated ones, `k ≤ m'` parties are the adversary's,
and the certificates `G t` hold in all rounds of `J` but with chance at most `δ'`. Then the chance of a severe harm in
the rounds of `J` is at most `κ (m' / m) L₀ + δ'`. -/
theorem too_low {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (J : Set ℕ) [DecidablePred (· ∈ J)] (H G : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t))
    (hGm : ∀ t, MeasurableSet (G t)) (k m m' : ℕ) (hm0 : 1 ≤ m) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι) (hk : k ≤ m')
    (κ γ γ' L₀ δ' : ℝ) (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hγ' : γ' ≤ κ * γ) (u u' : ι → ℝ) (hu : ∀ p, 0 ≤ u p)
    (hu' : ∀ p, u' p ≤ κ * u p) (ib : ℕ → Ω → ℝ) (hib : ∀ t ω, 0 ≤ ib t ω) (e : ℕ → Ω → ι → ℝ)
    (he : ∀ t ω p, 0 ≤ e t ω p)
    (hcover : ∀ t ∈ J, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ Veil.hazard k (γ' * ib t ω) u' (e t ω))
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T with t ∈ J, Veil.hazard m (γ * ib t ω) u (e t ω) ≤ L₀)
    (hδ : μ (⋂ t ∈ J, G t)ᶜ ≤ ENNReal.ofReal δ') :
    μ (⋃ t ∈ J, H t) ≤ ENNReal.ofReal (κ * (m' / m) * L₀) + ENNReal.ofReal δ' := by
  sorry

/-- **(b), one round.** Stated values that are at least the true ones, with `m' ≥ m` parties counted where `m` are the
adversary's, charge at least the true hazard. -/
theorem stated_charge_ge (m m' : ℕ) (c c' : ℝ) (u u' e : ι → ℝ) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι)
    (hc : 0 ≤ c) (hc' : c ≤ c') (hu' : ∀ p, u p ≤ u' p) (he : ∀ p, 0 ≤ e p) :
    Veil.hazard m c u e ≤ Veil.hazard m' c' u' e := by
  sorry

/-- **Proposition 13.18(b): a judgment set too high, and the bound stands.** With the true charge below the stated one
in every round, the chance of a severe harm in the rounds of `J` is at most `L₀ + δ'`, as stated. -/
theorem too_high_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (J : Set ℕ) [DecidablePred (· ∈ J)] (H G : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t))
    (hGm : ∀ t, MeasurableSet (G t)) (m m' : ℕ) (hm : m ≤ m') (hm' : m' ≤ Fintype.card ι)
    (γ γ' L₀ δ' : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ γ') (u u' : ι → ℝ) (hu' : ∀ p, u p ≤ u' p) (ib : ℕ → Ω → ℝ)
    (hib : ∀ t ω, 0 ≤ ib t ω) (e : ℕ → Ω → ι → ℝ) (he : ∀ t ω p, 0 ≤ e t ω p)
    (hcover : ∀ t ∈ J, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ Veil.hazard m (γ * ib t ω) u (e t ω))
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T with t ∈ J, Veil.hazard m' (γ' * ib t ω) u' (e t ω) ≤ L₀)
    (hδ : μ (⋂ t ∈ J, G t)ᶜ ≤ ENNReal.ofReal δ') :
    μ (⋃ t ∈ J, H t) ≤ ENNReal.ofReal L₀ + ENNReal.ofReal δ' := by
  sorry

omit [DecidableEq ι] in
/-- **Proposition 13.18(b), the price.** Let the stated factor `c'` and own hazards `u'` be at most `κ` times the true
`c` and `u`, and let `m' ≥ m ≥ 1` parties be counted. The common cap `a / (c' m' + Σ u'_p)` is at least `m / (κ m')` of
the cap `a / (c m + Σ u_p)` that the true values would give. -/
theorem too_high_cap (m m' : ℕ) (κ a c c' : ℝ) (u u' : ι → ℝ) (hm0 : 1 ≤ m) (hm : m ≤ m') (hκ : 0 < κ) (ha : 0 ≤ a)
    (hc' : c' ≤ κ * c) (hu : ∀ p, 0 ≤ u p) (hu' : ∀ p, u' p ≤ κ * u p) (hden : 0 < c' * m' + ∑ p, u' p) :
    m / (κ * m') * (a / (c * m + ∑ p, u p)) ≤ a / (c' * m' + ∑ p, u' p) := by
  sorry

/-- **(b), the price, is attained** where no party has a hazard of its own and every value is stated at `κ` times the
truth. -/
theorem too_high_cap_attained (m m' : ℕ) (κ a c : ℝ) (hm0 : 1 ≤ m) (hm : m ≤ m') (hκ : 0 < κ) (hc : 0 < c) :
    a / (κ * c * m') = m / (κ * m') * (a / (c * m)) := by
  sorry

/-- **The worked figures.** A potency stated ten times too low, with twelve adversarial parties where six are counted,
turns the allowance `0.009` into `0.18`. Stated ten times too high, with the own hazards, it takes the common cap from
`0.290` to `0.029`. -/
theorem worked_judgment :
    (10 : ℝ) * ((12 : ℕ) / (6 : ℕ)) * (9 / 1000) = 18 / 100 ∧
    |(9 / 100000 : ℝ) / (6 * (1 / 1000) * (335 / 10000) + 109 / 1000000) - 290 / 1000| < 5 / 10000 ∧
    |(9 / 100000 : ℝ) / (10 * (6 * (1 / 1000) * (335 / 10000) + 109 / 1000000)) - 29 / 1000| < 5 / 100000 := by
  sorry

/-! ### 2. Outside terms raised on purpose (Proposition 13.19) -/

/-- (definition) `ũ_p = u_p + f̄_v (λ_p u°_p − u_p)⁺`: a party's own hazard for each unit served, with the share `fv`
of its honest work that the checks refuse and that then runs outside with chance `λ_p`. -/
noncomputable def withRefusals (fv : ℝ) (lam u uo : ι → ℝ) (p : ι) : ℝ :=
  u p + fv * max (lam p * uo p - u p) 0

/-- (definition) The total for the adversary that Section 10 assumes, which chooses its route and tries again: a unit
served goes unchecked with chance `ῑ ⊕ λ_p`, so its entry is `γ (λ_p D_p + ῑ (1 − λ_p) e_p)`. -/
noncomputable def assumedHazard (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : ℝ :=
  Veil.topSum m (fun p => g * (lam p * D p + ib * (1 - lam p) * e p)) +
    ∑ p, (u p * e p + lam p * uo p * (D p - e p))

/-- (definition) A plan within the demands `D` that no other such plan betters, for a total `T`. -/
def Least (T : (ι → ℝ) → ℝ) (D e : ι → ℝ) : Prop :=
  (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧ ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p ∧ e' p ≤ D p) → T e ≤ T e'

omit [DecidableEq ι] in
/-- **For the adversary whose work runs where the plan puts it,** the least plans are those of release 10. -/
theorem least_iff (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) :
    Least (Veil.riskHazard m g ib lam u uo D) D e ↔ Veil.Rule.LeastPlan m g ib lam u uo D e := by
  sorry

/-- **The two adversaries.** The entry of the one assumed is at least that of the other, by `γ λ_p (1 − ῑ)` a unit
served, which is what the checks stop and is tried again outside. At share `1` a unit served has the entry `γ` whatever
`ῑ` is. -/
theorem two_entries (g ib l D e : ℝ) :
    g * (l * D + ib * (1 - l) * e) = g * (ib * e + l * (D - e)) + g * (l * (1 - ib) * e) ∧
    g * (1 * D + ib * (1 - 1) * e) = g * D := by
  sorry

/-- (helper) If one entry rises by at most `r`, so does the sum of the `m` largest. -/
theorem top_one_entry (m : ℕ) (x x' : ι → ℝ) (q : ι) (r : ℝ) (hr : 0 ≤ r) (hq : x' q ≤ x q + r)
    (h : ∀ p, p ≠ q → x' p = x p) : Veil.topSum m x' ≤ Veil.topSum m x + r := by
  sorry

/-- (helper) A plan that serves `q` less than its demand is not least, if a unit more raises its entry by at most `r ≥
0` and lowers the own term by more. -/
theorem serve_full (m : ℕ) (D e own : ι → ℝ) (entry : ι → ℝ → ℝ) (T : (ι → ℝ) → ℝ) (C : ι → ℝ)
    (hT : ∀ e, T e = Veil.topSum m (fun p => entry p (e p)) + ∑ p, (C p + own p * e p)) (q : ι) (r : ℝ) (hr : 0 ≤ r)
    (hentry : ∀ x y, x ≤ y → entry q y ≤ entry q x + r * (y - x)) (hown : own q + r < 0) (h : Least T D e) :
    e q = D q := by
  sorry

/-- **Proposition 13.19(a), the first condition.** Against the adversary whose work runs where the plan puts it, and
where the checks do not refuse all honest work (`f̄_v < 1`): once `λ_q ≥ ῑ` and `λ_q u°_q > u_q`, every least plan
serves `q` in full. -/
theorem route_is_served_planned (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g) (hfv : fv < 1)
    (hlam : ib ≤ lam q) (hown : u q < lam q * uo q)
    (h : Least (Veil.riskHazard m g ib lam (withRefusals fv lam u uo) uo D) D e) : e q = D q := by
  sorry

/-- **Proposition 13.19(a), the second condition, against either adversary.** Once `λ_q u°_q − ũ_q > γ ῑ (1 − λ_q)`,
every least plan serves `q` in full, whichever of the two adversaries it is least against, and whatever share of honest
work the checks refuse. -/
theorem route_is_served_either (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g) (hib0 : 0 ≤ ib)
    (hib1 : ib ≤ 1) (hl0 : 0 ≤ lam q) (hl1 : lam q ≤ 1)
    (hown : g * ib * (1 - lam q) < lam q * uo q - withRefusals fv lam u uo q)
    (h : Least (Veil.riskHazard m g ib lam (withRefusals fv lam u uo) uo D) D e ∨
      Least (assumedHazard m g ib lam (withRefusals fv lam u uo) uo D) D e) : e q = D q := by
  sorry

/-- (helper) One party: the sum of the largest entry is the entry. -/
theorem one_party_totals (g ib l u uo D x : ℝ) :
    Veil.riskHazard 1 g ib (fun _ : Fin 1 => l) (fun _ => u) (fun _ => uo) (fun _ => D) (fun _ => x) =
      g * (ib * x + l * (D - x)) + (u * x + l * uo * (D - x)) ∧
    assumedHazard 1 g ib (fun _ : Fin 1 => l) (fun _ => u) (fun _ => uo) (fun _ => D) (fun _ => x) =
      g * (l * D + ib * (1 - l) * x) + (u * x + l * uo * (D - x)) := by
  sorry

/-- (helper) A plan for one party is one number. -/
theorem one_party_plan (e : Fin 1 → ℝ) : e = fun _ => e 0 := by
  sorry

/-- (helper) The least plans of one party whose total is a line. -/
theorem least_line (T : (Fin 1 → ℝ) → ℝ) (D A B : ℝ) (hD : 0 ≤ D) (hT : ∀ x : ℝ, T (fun _ => x) = A + B * x)
    (e : Fin 1 → ℝ) : (0 < B → (Least T (fun _ => D) e ↔ e 0 = 0)) ∧ (B < 0 → (Least T (fun _ => D) e ↔ e 0 = D)) ∧
      (B = 0 → (Least T (fun _ => D) e ↔ 0 ≤ e 0 ∧ e 0 ≤ D)) := by
  sorry

/-- **A route built to be served.** One party, `γ = 1`, `ῑ = 1/10`, no hazard inside, and a hazard of `1/2` a unit
outside. While its refused work cannot run outside (`λ = 0`), every least plan refuses it, against either adversary.
Once it has made its share `1`, every least plan serves it in full, against either adversary. -/
theorem served_for_the_route (l : ℝ) (e : Fin 1 → ℝ) :
    let T₁ := Veil.riskHazard 1 1 (1 / 10) (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 1 / 2) fun _ => 1
    let T₂ := assumedHazard 1 1 (1 / 10) (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 1 / 2) fun _ => 1
    (l = 0 → (Least T₁ (fun _ => 1) e ↔ e 0 = 0) ∧ (Least T₂ (fun _ => 1) e ↔ e 0 = 0)) ∧
      (l = 1 → (Least T₁ (fun _ => 1) e ↔ e 0 = 1) ∧ (Least T₂ (fun _ => 1) e ↔ e 0 = 1)) := by
  sorry

/-- (helper) The own term rises, for each party, by at least nothing and at most the rise of `λ u°` times
`D_p − (1 − f̄_v) e_p`. -/
theorem own_rise (fv u w w' D x : ℝ) (hfv : 0 ≤ fv) (hw : w ≤ w') (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    0 ≤ (u + fv * max (w' - u) 0) * x + w' * (D - x) - ((u + fv * max (w - u) 0) * x + w * (D - x)) ∧
    (u + fv * max (w' - u) 0) * x + w' * (D - x) - ((u + fv * max (w - u) 0) * x + w * (D - x)) ≤
      (w' - w) * (D - (1 - fv) * x) := by
  sorry

omit [DecidableEq ι] in
/-- (helper) The own terms of all parties, where only those of `S` rise. -/
theorem own_sum (fv : ℝ) (lam lam' u uo uo' D e : ι → ℝ) (S : Finset ι) (hfv : 0 ≤ fv)
    (hw : ∀ p, lam p * uo p ≤ lam' p * uo' p) (hS : ∀ p, p ∉ S → lam' p = lam p ∧ uo' p = uo p)
    (he : ∀ p, 0 ≤ e p ∧ e p ≤ D p) :
    ∑ p, (withRefusals fv lam' u uo' p * e p + lam' p * uo' p * (D p - e p)) ≤
      ∑ p, (withRefusals fv lam u uo p * e p + lam p * uo p * (D p - e p)) +
        ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p) := by
  sorry

/-- (helper) The sum of the largest entries is subadditive, with a common factor. -/
theorem top_rise (m : ℕ) (g : ℝ) (hg : 0 ≤ g) (x x' d : ι → ℝ) (h : ∀ p, x' p ≤ x p + g * d p) :
    Veil.topSum m x' ≤ Veil.topSum m x + g * Veil.topSum m d := by
  sorry

/-- **Proposition 13.19(b): the price of keeping the earlier terms, against the adversary whose work runs where the
plan puts it.** The parties of `S` raise their outside terms from `(λ⁰, u⁰)` to `(λ', u')`, each at least as large, and
the other parties' stay. A plan `e` that is least at the earlier terms has, at the new ones, a total above that of
every plan, so above the least, by at most `γ Top_m((λ' − λ⁰) ∘ (D − e)) + Σ_{p ∈ S} (λ'_p u'_p − λ⁰_p u⁰_p) (D_p − (1
− f̄_v) e_p)`. -/
theorem keep_terms_planned (m : ℕ) (g ib fv : ℝ) (lam lam' u uo uo' D e : ι → ℝ) (S : Finset ι) (hg : 0 ≤ g)
    (hfv : 0 ≤ fv) (hl0 : ∀ p, 0 ≤ lam p) (hl : ∀ p, lam p ≤ lam' p) (ho0 : ∀ p, 0 ≤ uo p) (ho : ∀ p, uo p ≤ uo' p)
    (hS : ∀ p, p ∉ S → lam' p = lam p ∧ uo' p = uo p)
    (h : Least (Veil.riskHazard m g ib lam (withRefusals fv lam u uo) uo D) D e) (e' : ι → ℝ)
    (he' : ∀ p, 0 ≤ e' p ∧ e' p ≤ D p) :
    Veil.riskHazard m g ib lam' (withRefusals fv lam' u uo') uo' D e ≤
      Veil.riskHazard m g ib lam' (withRefusals fv lam' u uo') uo' D e' +
        (g * Veil.topSum m (fun p => (lam' p - lam p) * (D p - e p)) +
          ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p)) := by
  sorry

/-- **Proposition 13.19(b), against the adversary that Section 10 assumes.** The same, with `D` in place of `D − e` in
the first term; the proof gives it with the smaller `D − ῑ e`. -/
theorem keep_terms_assumed (m : ℕ) (g ib fv : ℝ) (lam lam' u uo uo' D e : ι → ℝ) (S : Finset ι) (hg : 0 ≤ g)
    (hib0 : 0 ≤ ib) (hib1 : ib ≤ 1) (hfv : 0 ≤ fv) (hl0 : ∀ p, 0 ≤ lam p) (hl : ∀ p, lam p ≤ lam' p)
    (ho0 : ∀ p, 0 ≤ uo p) (ho : ∀ p, uo p ≤ uo' p) (hS : ∀ p, p ∉ S → lam' p = lam p ∧ uo' p = uo p)
    (h : Least (assumedHazard m g ib lam (withRefusals fv lam u uo) uo D) D e) (e' : ι → ℝ)
    (he' : ∀ p, 0 ≤ e' p ∧ e' p ≤ D p) :
    assumedHazard m g ib lam' (withRefusals fv lam' u uo') uo' D e ≤
      assumedHazard m g ib lam' (withRefusals fv lam' u uo') uo' D e' +
        (g * Veil.topSum m (fun p => (lam' p - lam p) * (D p - ib * e p)) +
          ∑ p ∈ S, (lam' p * uo' p - lam p * uo p) * (D p - (1 - fv) * e p)) ∧
    Veil.topSum m (fun p => (lam' p - lam p) * (D p - ib * e p)) ≤ Veil.topSum m fun p => (lam' p - lam p) * D p := by
  sorry

/-- **The price is attained, against either adversary.** One party with unit demand, refused at the earlier terms, where
every plan is least. Where it raises its share from `ῑ` to `1` with no own hazard, the plan kept costs `γ (1 − ῑ)` more
than the least against the adversary whose work runs where the plan puts it. Where it raises its hazard outside from
`0` to `w` at a fixed share `l`, at `γ = 0`, the plan kept costs `l w` more, against the adversary assumed. Each is the
bound of (b). -/
theorem keep_terms_attained (g ib l w : ℝ) :
    (Least (Veil.riskHazard 1 g ib (fun _ : Fin 1 => ib) (fun _ => 0) (fun _ => 0) fun _ => 1) (fun _ => 1)
        (fun _ => 0) ∧
      Veil.riskHazard 1 g ib (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) =
        Veil.riskHazard 1 g ib (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) +
          g * Veil.topSum 1 (fun _ : Fin 1 => (1 - ib) * (1 - 0))) ∧
    (Least (assumedHazard 1 0 ib (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) fun _ => 1) (fun _ => 1) (fun _ => 0) ∧
      assumedHazard 1 0 ib (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => w) (fun _ => 1) (fun _ => 0) =
        assumedHazard 1 0 ib (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => w) (fun _ => 1) (fun _ => 1) +
          ∑ _p ∈ ({0} : Finset (Fin 1)), (l * w - l * 0) * (1 - (1 - 0) * 0)) := by
  sorry

/-! ### 3. Reviews against an adversary that chooses its class (Proposition 13.6, part 3) -/

section Reviews

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- (definition) The seat-time that an allocation of reviews takes: `Σ_j ω_j k_j`. -/
def cost (ω : J → ℝ) (k : J → ℕ) : ℝ := ∑ j, ω j * k j

/-- (definition) Class `j` is a worst class under `k`: no `X_i ῑ_i(k_i)` is larger than its own. -/
def Worst (X : J → ℝ) (ib : J → ℕ → ℝ) (k : J → ℕ) (j : J) : Prop :=
  ∀ i, X i * ib i (k i) ≤ X j * ib j (k j)

/-- (definition) The rule: start with no review, and give each next review to a worst class, as long as it fits in `K`.
Ties are broken in any way. `Given X ib ω K k` says that the rule can reach the allocation `k`. -/
inductive Given (X : J → ℝ) (ib : J → ℕ → ℝ) (ω : J → ℝ) (K : ℝ) : (J → ℕ) → Prop
  | start : Given X ib ω K fun _ => 0
  | next (k : J → ℕ) (j : J) (hk : Given X ib ω K k) (hj : Worst X ib k j) (hfit : cost ω k + ω j ≤ K) :
      Given X ib ω K (Function.update k j (k j + 1))

/-- (definition) The rule stops at `k`: the next review of the worst class that it picks does not fit. -/
def Stops (X : J → ℝ) (ib : J → ℕ → ℝ) (ω : J → ℝ) (K : ℝ) (k : J → ℕ) : Prop :=
  ∃ j, Worst X ib k j ∧ K < cost ω k + ω j

/-- (helper) One more review of class `j` costs `ω_j`. -/
theorem cost_next (ω : J → ℝ) (k : J → ℕ) (j : J) : cost ω (Function.update k j (k j + 1)) = cost ω k + ω j := by
  sorry

/-- (helper) Every review went to a class that was then at least as bad as any class is now. -/
theorem given_reviews (X : J → ℝ) (hX : ∀ j, 0 ≤ X j) (ib : J → ℕ → ℝ) (hib : ∀ j, Antitone (ib j)) (ω : J → ℝ) (K : ℝ)
    (k : J → ℕ) (h : Given X ib ω K k) : ∀ i, ∀ n < k i, ∀ l, X l * ib l (k l) ≤ X i * ib i n := by
  sorry

/-- **Proposition 13.6(3): the rule finds the least worst class.** Let no `ῑ_j` rise with the number of reviews, and
let the exposures `X_j` and the times `ω_j` be nonnegative, equal or not. Where the rule stops, no allocation within
`K` has a smaller worst class: for every `k'` with `Σ ω_j k'_j ≤ K`, some class is at least as bad under `k'` as every
class is under `k`. -/
theorem worst_class_least (X : J → ℝ) (hX : ∀ j, 0 ≤ X j) (ib : J → ℕ → ℝ) (hib : ∀ j, Antitone (ib j)) (ω : J → ℝ)
    (hω : ∀ j, 0 ≤ ω j) (K : ℝ) (k : J → ℕ) (h : Given X ib ω K k) (hs : Stops X ib ω K k) (k' : J → ℕ)
    (hk' : cost ω k' ≤ K) : ∃ i, ∀ l, X l * ib l (k l) ≤ X i * ib i (k' i) := by
  sorry

/-- (helper) What the rule gives fits in `K`. -/
theorem given_fits (X : J → ℝ) (ib : J → ℕ → ℝ) (ω : J → ℝ) (K : ℝ) (hK : 0 ≤ K) (k : J → ℕ) (h : Given X ib ω K k) :
    cost ω k ≤ K := by
  sorry

/-- **The rule stops,** within `K`, if every review takes some time and there is a class. -/
theorem rule_stops [Nonempty J] (X : J → ℝ) (ib : J → ℕ → ℝ) (ω : J → ℝ) (hω : ∀ j, 0 < ω j) (K : ℝ) (hK : 0 ≤ K) :
    ∃ k, Given X ib ω K k ∧ Stops X ib ω K k ∧ cost ω k ≤ K := by
  sorry

end Reviews

/-! ### 4. The common cap with injected input (Proposition 13.15) -/

/-- **Proposition 13.15, at every escape chance of injected input.** A share `φ` of each party's exposure reads input
the adversary can reach and carries the charge `c_I`, besides the charges of the round. At a common level `θ` the
certified hazard is `θ (c m + c_I φ n + U)`, which is within the allotment `a` exactly when `θ ≤ a / (c m + c_I φ n +
U)`. No premise relates `c_I` to `c`. -/
theorem injected_cap_iff (m : ℕ) (c cI φ a θ : ℝ) (u : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hden : 0 < c * m + cI * φ * Fintype.card ι + ∑ p, u p) :
    Veil.hazard m c u (fun _ => θ) + cI * ∑ _p : ι, φ * θ = θ * (c * m + cI * φ * Fintype.card ι + ∑ p, u p) ∧
    (Veil.hazard m c u (fun _ => θ) + cI * ∑ _p : ι, φ * θ ≤ a ↔
      θ ≤ a / (c * m + cI * φ * Fintype.card ι + ∑ p, u p)) := by
  sorry

/-- **Every plan under the cap is safe:** if no party is served more than `a / (c m + c_I φ n + U)`, whatever the
demands, the certified hazard of the round, injected input included, is within `a`. -/
theorem injected_cap_safe (m : ℕ) (c cI φ a : ℝ) (u e : ι → ℝ) (hm : m ≤ Fintype.card ι) (hc : 0 ≤ c) (hcI : 0 ≤ cI)
    (hφ : 0 ≤ φ) (hu : ∀ p, 0 ≤ u p) (hden : 0 < c * m + cI * φ * Fintype.card ι + ∑ p, u p)
    (he : ∀ p, e p ≤ a / (c * m + cI * φ * Fintype.card ι + ∑ p, u p)) :
    Veil.hazard m c u e + cI * ∑ p, φ * e p ≤ a := by
  sorry

omit [DecidableEq ι] in
/-- **The second cap,** `a / (c (m + φ n) + U)`, which needs no value of `c_I`, is no larger if `c_I ≤ c`. -/
theorem injected_cap_second (m : ℕ) (c cI φ a : ℝ) (u : ι → ℝ) (ha : 0 ≤ a) (hφ : 0 ≤ φ) (hcI : cI ≤ c)
    (hden : 0 < c * m + cI * φ * Fintype.card ι + ∑ p, u p) :
    a / (c * (m + φ * Fintype.card ι) + ∑ p, u p) ≤ a / (c * m + cI * φ * Fintype.card ι + ∑ p, u p) := by
  sorry

/-- **Nothing certified about injected input.** In the round of Section 10, with an escape chance of `1` for injected
input, `c_I = γ = 1/1000`, and a tenth of all exposure that reads it, the common cap falls from `0.290` to `0.0087`. -/
theorem worked_injected_cap :
    |(9 / 100000 : ℝ) / (1 / 1000 * (335 / 10000) * 6 + 1 / 1000 * (1 / 10) * 100 + 109 / 1000000) - 87 / 10000| <
      5 / 100000 := by
  sorry

end Veil.Judgment
