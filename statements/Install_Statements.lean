/-
veil: Propositions 10.9, 10.10 and 10.16 and the installation text of Section 10. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Install.lean` repeats every definition and statement word for word.
It imports Mathlib only: `topSum` repeats the definition of `Veil.topSum` (`Veil.TopSum`) and `riskHazard` that of
`Veil.riskHazard` (`Veil.Risk`), so that the file stands alone; `botSum` and `riskHazard2` are new.
The model (Section 10, Propositions 10.7 and 10.9). Parties `p : ι`, demands `D p`, the adversary holds `m` of them. A
plan `0 ≤ e ≤ D` has worst-case total hazard `riskHazard m g ib lam u uo D e`: potency `g`, escape chance `ib`, share
`lam p` of refused work that runs elsewhere unchecked, own hazards `u p` inside and `uo p` elsewhere. With separate
shares, `riskHazard2` puts the adversary's share `lamA` in the first term and the honest share `lamH` in the second. An
installation changes the inputs; each design then takes its own least plan. Serve all: `A = H(D)`. Refuse all:
`R = H(0)`.
-/
import Mathlib

open scoped BigOperators
open Filter Topology

namespace Veil.Install

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sum of the `m` largest entries (as `Veil.topSum`). -/
noncomputable def topSum (m : ℕ) (e : ι → ℝ) : ℝ :=
  if h : ((Finset.univ : Finset ι).powersetCard m).Nonempty then
    ((Finset.univ : Finset ι).powersetCard m).sup' h (fun A => ∑ p ∈ A, e p)
  else 0

/-- The sum of the `m` smallest entries. -/
noncomputable def botSum (m : ℕ) (e : ι → ℝ) : ℝ :=
  if h : ((Finset.univ : Finset ι).powersetCard m).Nonempty then
    ((Finset.univ : Finset ι).powersetCard m).inf' h (fun A => ∑ p ∈ A, e p)
  else 0

/-- Proposition 10.7's worst-case total hazard (as `Veil.riskHazard`). -/
noncomputable def riskHazard (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : ℝ :=
  topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) + ∑ p, (u p * e p + lam p * uo p * (D p - e p))

/-- The worst-case total hazard with separate outside shares (Section 10, "Which installation"): the adversary's
share `lamA` in the first term, the honest share `lamH` in the second. -/
noncomputable def riskHazard2 (m : ℕ) (g ib : ℝ) (lamA lamH u uo D e : ι → ℝ) : ℝ :=
  topSum m (fun p => g * (ib * e p + lamA p * (D p - e p))) + ∑ p, (u p * e p + lamH p * uo p * (D p - e p))

/-! ## Helper facts about the top and bottom sums -/

/-- Adding a constant to every entry adds `m` times it to the top sum. -/
theorem topSum_add_const (m : ℕ) (hm : m ≤ Fintype.card ι) (c : ℝ) (v : ι → ℝ) :
    topSum m (fun p => c + v p) = m * c + topSum m v := by
  sorry

/-- The top sum of the negated entries is minus the bottom sum. -/
theorem topSum_neg (m : ℕ) (v : ι → ℝ) : topSum m (fun p => -v p) = -botSum m v := by
  sorry

/-- The `m` largest entries average at least the mean: `m · Σ v ≤ n · topSum m v`. -/
theorem card_mul_topSum_ge (m : ℕ) (hm : m ≤ Fintype.card ι) (v : ι → ℝ) :
    (m : ℝ) * ∑ p, v p ≤ (Fintype.card ι : ℝ) * topSum m v := by
  sorry

/-- The `m` smallest entries average at most the mean: `n · botSum m v ≤ m · Σ v`. -/
theorem card_mul_botSum_le (m : ℕ) (hm : m ≤ Fintype.card ι) (v : ι → ℝ) :
    (Fintype.card ι : ℝ) * botSum m v ≤ (m : ℝ) * ∑ p, v p := by
  sorry

/-- The bottom sum as a largest value over a level `θ`: `botSum m x = max_θ (m θ − Σ (θ − x p)⁺)`. -/
theorem botSum_eq_sup_theta (m : ℕ) (hm : m ≤ Fintype.card ι) (x : ι → ℝ) :
    (∀ θ : ℝ, (m : ℝ) * θ - ∑ p, max (θ - x p) 0 ≤ botSum m x) ∧
    ∃ θ : ℝ, (m : ℝ) * θ - ∑ p, max (θ - x p) 0 = botSum m x := by
  sorry

/-! ## Proposition 10.9: the least hazard with unit demands and common outside shares -/

/-- **Proposition 10.9(a) (`λ_A ≤ ib`).** With unit demands and common shares, `λ_A` at most the escape chance, the
hazard is `m g λ_A` plus Proposition 10.6's total hazard with deliberate charge `g (ib − λ_A)` and outside hazard
`λ_H uo p`, that is `λ_H Σ uo + g (ib − λ_A) Top_m(e) + Σ (u p − λ_H uo p) e p`: the least plan has that
proposition's three tiers. -/
theorem riskHazard_unit_tight (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH : ℝ) (u uo e : ι → ℝ)
    (hg : 0 ≤ g) (hle : lamA ≤ ib) :
    riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
      m * g * lamA + lamH * ∑ p, uo p + (g * (ib - lamA) * topSum m e + ∑ p, (u p - lamH * uo p) * e p) := by
  sorry

/-- **Proposition 10.9(b), first step (`ib < λ_A`).** With unit demands and common shares, the adversary's term
becomes `m g λ_A − g (λ_A − ib) · botSum m e`: the adversary sits among the parties served least. -/
theorem riskHazard_unit_leaky (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH : ℝ) (u uo e : ι → ℝ)
    (hg : 0 ≤ g) (hlt : ib < lamA) :
    riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
      m * g * lamA + lamH * ∑ p, uo p - g * (lamA - ib) * botSum m e + ∑ p, (u p - lamH * uo p) * e p := by
  sorry

open Classical in
/-- **Proposition 10.9(b), closed form, one share.** Unit demands, a common `lam > ib` (`λ_A = λ_H = lam`). Write `a p = u p − lam·uo p` (a party's
own net hazard inside), `gg = g (lam − ib)` (what serving one adversarial unit saves), `bad` the parties with
`a p ≥ gg`, and `S = gg (m − |bad|) − Σ_{0 < a p < gg} a p`. The least hazard is
`m g lam + lam Σ uo + Σ_{a p ≤ 0} a p − max 0 S`, attained by serving in full every party with `a p ≤ 0` and, when
`S > 0`, every party with `a p < gg`, and refusing the rest. -/
theorem least_unit_leaky (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lam : ℝ) (u uo : ι → ℝ)
    (hg : 0 ≤ g) (hlt : ib < lam) :
    let a : ι → ℝ := fun p => u p - lam * uo p
    let gg : ℝ := g * (lam - ib)
    let bad : Finset ι := Finset.univ.filter (fun p => gg ≤ a p)
    let mid : Finset ι := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
    let neg : Finset ι := Finset.univ.filter (fun p => a p ≤ 0)
    let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
    let val : ℝ := m * g * lam + lam * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
    (∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
        val ≤ riskHazard m g ib (fun _ => lam) u uo (fun _ => 1) e) ∧
    riskHazard m g ib (fun _ => lam) u uo (fun _ => 1)
        (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val := by
  sorry

/-- **Proposition 10.9(c), the averaging bound.** Equal records `u0`, `uo0`, unit demands and common shares: for
every plan (no bounds on `e` are needed), `n · H(e) ≥ (n − E) R + E A`, with `E = Σ e`, `A = m g ib + n u0` (serve
all) and `R = m g λ_A + λ_H n uo0` (refuse all). -/
theorem riskHazard_avg (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH u0 uo0 : ℝ) (hg : 0 ≤ g) (e : ι → ℝ) :
    ((Fintype.card ι : ℝ) - ∑ p, e p) * (m * g * lamA + lamH * ((Fintype.card ι : ℝ) * uo0)) +
        (∑ p, e p) * (m * g * ib + (Fintype.card ι : ℝ) * u0) ≤
      (Fintype.card ι : ℝ) *
        riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **Proposition 10.9(c), equality on constant plans.** Serving every party the same share `x` has hazard
`(1 − x) R + x A`, with `R = m g λ_A + λ_H n uo0` and `A = m g ib + n u0`; at `x = 1` and `x = 0` the bound of
`least_sym2` is attained. -/
theorem riskHazard_const (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH u0 uo0 x : ℝ) :
    riskHazard2 (ι := ι) m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1)
        (fun _ => x) =
      (1 - x) * (m * g * lamA + lamH * ((Fintype.card ι : ℝ) * uo0)) +
        x * (m * g * ib + (Fintype.card ι : ℝ) * u0) := by
  sorry

/-- **Proposition 10.9(c), one share: the least hazard is at least `min A R`** (attainment is `riskHazard_const`). With
at least one party, no plan with `0 ≤ e ≤ 1` does better than the better of serving all and refusing all. -/
theorem least_sym (m : ℕ) (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) (g ib lam u0 uo0 : ℝ) (hg : 0 ≤ g)
    (e : ι → ℝ) (he0 : ∀ p, 0 ≤ e p) (he1 : ∀ p, e p ≤ 1) :
    min (m * g * ib + (Fintype.card ι : ℝ) * u0) (lam * (m * g + (Fintype.card ι : ℝ) * uo0)) ≤
      riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-! ## Proposition 10.10: coverage or checks -/

/-- **Proposition 10.10(a), the order of two designs.** Design V bought the coverage (`RV ≤ RC`), design C more checks
(`AC ≤ AV`); each takes its least plan, `min A R`. V is strictly safer exactly when its refusal beats both of C's plans,
and C exactly when its service beats both of V's. -/
theorem install_order (AV AC RV RC : ℝ) (hA : AC ≤ AV) (hR : RV ≤ RC) :
    (min AV RV < min AC RC ↔ RV < AC ∧ RV < RC) ∧ (min AC RC < min AV RV ↔ AC < RV ∧ AC < AV) := by
  sorry

/-- **Proposition 10.10(a), the switch.** With `m g + n uo > 0`, the coverage's refusal beats the checks' service
exactly when the outside share after the coverage is below Proposition 10.7(d)'s switch evaluated at the escape chance
the checks reach. -/
theorem coverage_switch_iff (mg nu nuo lamV ibC : ℝ) (hpos : 0 < mg + nuo) :
    lamV * (mg + nuo) < mg * ibC + nu ↔ lamV < (mg * ibC + nu) / (mg + nuo) := by
  sorry

/-- **Proposition 10.10(b), no split.** If the serve hazard `A` rises with the escape chance and the refuse hazard `R`
with the outside share, then over any set of achievable pairs the better pure corner (least `ib`, least `lam`) is at
least as safe as every pair. With equal records the paper concludes that spending the whole budget on one channel is
optimal; that pure-end step is the paper's, and `Veil.InstallControls.no_split_attained` states it with the pure designs
as witnesses. -/
theorem no_split (A R : ℝ → ℝ) (hA : Monotone A) (hR : Monotone R) (S : Set (ℝ × ℝ)) (i0 l0 : ℝ)
    (hi : ∀ x ∈ S, i0 ≤ x.1) (hl : ∀ x ∈ S, l0 ≤ x.2) :
    ∀ x ∈ S, min (A i0) (R l0) ≤ min (A x.1) (R x.2) := by
  sorry

/-- **Proposition 10.10(c), coverage that beats every number of authorizers.** If the coverage's refusal is safer than
serving at the common-cause floor `s`, it is safer than serving at every escape chance `ib ≥ s`, which is every escape
chance any number of authorizers reaches (Proposition 7.1). -/
theorem veto_beats_every_check (mg nu nuo lamV s ib : ℝ) (hmg : 0 ≤ mg) (hs : s ≤ ib)
    (hV : lamV * (mg + nuo) < mg * s + nu) :
    lamV * (mg + nuo) < mg * ib + nu := by
  sorry

/-- **Proposition 10.10(c), the coverage's equivalent escape chance.** With `m g > 0`, the coverage's refusal beats
serving at `ib` exactly when `ib` is above `ιV = lamV + (lamV·Uo − U)/(m g)`. -/
theorem veto_equiv_iota (mg U Uo lamV ib : ℝ) (hmg : 0 < mg) :
    lamV * (mg + Uo) < mg * ib + U ↔ lamV + (lamV * Uo - U) / mg < ib := by
  sorry

/-- **Proposition 10.10(c), the coverage's worth in authorizers.** With `ib_k = s + (1 − s) ρ^k` (Section 7), the escape
chance of `k` authorizers is above `ιV ∈ (s, 1)` exactly when `k < log((ιV − s)/(1 − s)) / log ρ`: the coverage is worth
the number of authorizers Proposition 7.1 asks for to reach the target `ιV`. -/
theorem veto_worth_authorizers (s ρ ιV : ℝ) (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hι0 : s < ιV) (hι1 : ιV < 1) :
    ιV < s + (1 - s) * ρ ^ k ↔ (k : ℝ) < Real.log ((ιV - s) / (1 - s)) / Real.log ρ := by
  sorry

/-! ## Partial coverage (Section 10, after Proposition 10.10) -/

/-- **Partial coverage leaves the deliberate floor.** If the routes of an `m`-set `T` of parties stay at the outside
share `lam0`, every plan's deliberate term is at least `g · min(ib, lam0) · Σ_{p ∈ T} D p`. With unit demands and
`lam0 ≥ ib` that is `m g ib`, the floor with no coverage at all: coverage that leaves `m` parties uncovered does not
lower the adversary's worst case, and only the covered parties' own terms gain. -/
theorem partial_veto_floor (m : ℕ) (g ib lam0 : ℝ) (lam D e : ι → ℝ) (T : Finset ι) (hT : T.card = m)
    (hg : 0 ≤ g) (hlam : ∀ p ∈ T, lam p = lam0) (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  sorry

/-! ## No floor on service (Section 10): what a hard service floor would change -/

/-- **A service floor, the bound.** Any plan that serves every party at least the share `φ` of its demand has hazard at least `φ` times
the hazard of serving all: under a service floor the serve channel's hazard cannot be refused away. -/
theorem service_floor_ge (m : ℕ) (g ib φ : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hφ : 0 ≤ φ)
    (hlam : ∀ p, 0 ≤ lam p) (hu : ∀ p, 0 ≤ u p) (huo : ∀ p, 0 ≤ uo p) (hD : ∀ p, 0 ≤ D p)
    (hlo : ∀ p, φ * D p ≤ e p) (hhi : ∀ p, e p ≤ D p) :
    φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **A service floor, the least.** Equal records and unit demands: under a floor `φ ∈ [0, 1]` the least hazard is
`min(A, (1 − φ) R + φ A)`. -/
theorem least_sym_floor (m : ℕ) (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) (g ib lam u0 uo0 φ : ℝ)
    (hg : 0 ≤ g) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (e : ι → ℝ) (hlo : ∀ p, φ ≤ e p) (hhi : ∀ p, e p ≤ 1) :
    min (m * g * ib + (Fintype.card ι : ℝ) * u0)
        ((1 - φ) * (lam * (m * g + (Fintype.card ι : ℝ) * uo0)) + φ * (m * g * ib + (Fintype.card ι : ℝ) * u0)) ≤
      riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **A service floor, the threshold at which it changes the build.** If design C serves all and the coverage design's
refusal is safer than its own service (`RV < AV`), the coverage design is strictly safer under the floor `φ` exactly
when `φ < (AC − RV)/(AV − RV)`. -/
theorem service_threshold (AV AC RV φ : ℝ) (h : RV < AV) :
    (1 - φ) * RV + φ * AV < AC ↔ φ < (AC - RV) / (AV - RV) := by
  sorry

/-! ## The stakes (Section 10, "Risk aversion"), and which positions change the build -/

/-- **The stakes threshold (Section 10, "Risk aversion"; exact form of `Veil.stakes_bound`).** A plan with chance `P` and work `B` is worth
strictly more than one with `P'` and `B'`, valued at `(1 − P)(V + B)`, exactly when `(1 − P)(B' − B) < (P' − P)(V + B')`. -/
theorem stakes_threshold_iff (V B B' P P' : ℝ) :
    (1 - P') * (V + B') < (1 - P) * (V + B) ↔ (1 - P) * (B' - B) < (P' - P) * (V + B') := by
  sorry

/-- **Positions 2 and 3 decide only ties (Section 10, "No floor on service").** Under a lexicographic order whose first key is the least hazard,
a second key (the floor, the weight `ϖ`, the wrongful-finding rate, total work) changes which of two designs is
preferred only if their least hazards are equal. -/
theorem lex_second_key_only_ties {X : Type} (h k₁ k₂ : X → ℝ) (x y : X) (hxy : h x < h y) :
    toLex (h x, k₁ x) < toLex (h y, k₁ y) ∧ toLex (h x, k₂ x) < toLex (h y, k₂ y) := by
  sorry

/-! ## An unbounded horizon: Proposition 10.8's paragraph, Proposition 8.3(a) and Proposition 10.16 -/

/-- **The least of two channels (Section 10, after Proposition 10.8).** If either channel's hazard is summable,
the least of the two is. -/
theorem summable_min (A R : ℕ → ℝ) (hA : ∀ t, 0 ≤ A t) (hR : ∀ t, 0 ≤ R t) (h : Summable A ∨ Summable R) :
    Summable (fun t => min (A t) (R t)) := by
  sorry

/-- **A service floor shuts the coverage out (Section 10, "No floor on service").** If every round's hazard is at least
`φ > 0` times the serve channel's and the serve channel's hazard is not summable, the hazard is not summable: no
coverage honors the contract under a permanent service floor. -/
theorem floor_needs_serve_channel (H A : ℕ → ℝ) (φ : ℝ) (hφ : 0 < φ) (hA : ∀ t, 0 ≤ A t)
    (hH : ∀ t, φ * A t ≤ H t) (hnot : ¬ Summable A) : ¬ Summable H := by
  sorry

/-- **Proposition 8.3(a), the least valid bound from a clean record.** For `0 < d < 1` and exposure `E > 0`, if a reported bound
`b` must cover every rate `u ∈ [0, 1)` under which a clean record of `E` units is likelier than `d`, then
`b ≥ 1 − d^(1/E)`. -/
theorem valid_bound_ge (d E b : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hE : 0 < E)
    (hvalid : ∀ u : ℝ, 0 ≤ u → u < 1 → d < (1 - u) ^ E → u ≤ b) :
    1 - d ^ (1 / E) ≤ b := by
  sorry

/-- **Proposition 8.3(a), its size.** `1 − d^(1/E) ≥ log(1/d) / (E + log(1/d))`. -/
theorem clean_record_bound (d E : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hE : 0 < E) :
    Real.log (1 / d) / (E + Real.log (1 / d)) ≤ 1 - d ^ (1 / E) := by
  sorry

/-- **Abel–Dini (the proof of Proposition 10.16(a)).** For nonnegative uses `a t` whose partial sums have no bound and any `c > 0`, the series
`Σ a t / (c + a 0 + … + a t)` diverges. -/
theorem abel_dini (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ t, 0 ≤ a t)
    (hunb : ∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), a i) :
    ¬ Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  sorry

/-- **Abel–Dini, the converse.** If the total use is bounded, the series converges. -/
theorem summable_of_bounded_use (a : ℕ → ℝ) (c B : ℝ) (hc : 0 < c) (ha : ∀ t, 0 ≤ a t)
    (hB : ∀ t, ∑ i ∈ Finset.range (t + 1), a i ≤ B) :
    Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  sorry

/-- **Proposition 10.16(a), evidence must outgrow use.** A quantity charged `e t` units of exposure in round `t` at a
certified rate `ubar t`, where the rate is at least `min(u0, L/(L + E0 + K·S_t))` with `S_t` the exposure so far and
`L = ln(1/δ_c)` (by Proposition 8.3(a), a lower bound on the least that a clean record of `E0 + K·S_t` units of
evidence allows), accrues a certified total whose sum diverges whenever
its total exposure does. So a certificate summable over an unbounded horizon needs evidence that is not `O(use)`:
plants for the blind-round floor (Section 10, "The confidence level"), planted situations for records (supplement Section S10),
and, for the honest outside share, evidence other than the refusals it is charged on. -/
theorem evidence_must_outgrow_use (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ) (hu0 : 0 < u0) (hL : 0 < L) (hE0 : 0 ≤ E0)
    (hK : 0 < K) (he : ∀ t, 0 ≤ e t)
    (hbound : ∀ t, min u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t)
    (hunb : ∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), e i) :
    ¬ Summable (fun t => e t * ubar t) := by
  sorry

/-- **Proposition 10.16(a), the other half.** If the total exposure is finite and the certified rate is at most the
no-record value `u0`, the certified total is finite, at most `u0` times the total exposure. -/
theorem certified_total_summable (e ubar : ℕ → ℝ) (u0 : ℝ) (he : ∀ t, 0 ≤ e t) (hu : ∀ t, 0 ≤ ubar t)
    (hle : ∀ t, ubar t ≤ u0) (hsum : Summable e) :
    Summable (fun t => e t * ubar t) ∧ ∑' t, e t * ubar t ≤ u0 * ∑' t, e t := by
  sorry

/-- **Proposition 10.16(b), evidence that outgrows use suffices.** If round `t` charges `xs t ∈ [0, x]` units at a
rate at most `L/(n0 (t + 1)^2)` (plants or audits growing quadratically), the certified total is at most
`x L ζ(2)/n0`. -/
theorem quadratic_evidence_summable (x L n0 : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L) (hn0 : 0 < n0) (xs r : ℕ → ℝ)
    (hxs0 : ∀ t, 0 ≤ xs t) (hxs : ∀ t, xs t ≤ x)
    (hr0 : ∀ t, 0 ≤ r t) (hr : ∀ t, r t ≤ L / (n0 * ((t : ℝ) + 1) ^ 2)) :
    Summable (fun t => xs t * r t) ∧ ∑' t, xs t * r t ≤ x * L * (Real.pi ^ 2 / 6) / n0 := by
  sorry

/-- **Negative control.** Without the hypothesis that use is unbounded, `abel_dini` fails: a single unit of use gives a
finite sum. -/
theorem abel_dini_needs_unbounded :
    Summable (fun t : ℕ => (if t = 0 then (1 : ℝ) else 0) /
      (1 + ∑ i ∈ Finset.range (t + 1), (if i = 0 then (1 : ℝ) else 0))) := by
  sorry

/-! ## Separate outside shares (`λ_A` and `λ_H`)

The paper (Section 10, "Who runs refused work, and on what", and "Which installation") separates the adversary's
share `λ_A`, a capability, from the honest parties' `λ_H`, a behavior. `riskHazard2` (above) puts `lamA` in the
adversary's term and `lamH` in the own term; with `lamA = lamH` it is `riskHazard`. Proposition 10.9(a), (b) and (c)
are stated with separate shares (`riskHazard_unit_tight`, `riskHazard_unit_leaky`, `riskHazard_avg`,
`riskHazard_const`, and `least_sym2`, `least_unit_leaky2` below); `least_sym` and `least_unit_leaky` are their
one-share forms. -/

theorem riskHazard2_same (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) :
    riskHazard2 m g ib lam lam u uo D e = riskHazard m g ib lam u uo D e := by
  sorry

/-- **Proposition 10.9(c): the least hazard is at least `min A R`** (attainment is `riskHazard_const`). Equal records
and unit demands: no plan in the box does better than `min(m g ib + n u0, m g λ_A + λ_H n uo0)`. -/
theorem least_sym2 (m : ℕ) (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) (g ib lamA lamH u0 uo0 : ℝ)
    (hg : 0 ≤ g) (e : ι → ℝ) (he0 : ∀ p, 0 ≤ e p) (he1 : ∀ p, e p ≤ 1) :
    min (m * g * ib + (Fintype.card ι : ℝ) * u0) (m * g * lamA + lamH * ((Fintype.card ι : ℝ) * uo0)) ≤
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

open Classical in
/-- **Proposition 10.9(b), closed form.** As `least_unit_leaky`, with `a p = u p − λ_H uo p`, `gg = g (λ_A − ib)`. -/
theorem least_unit_leaky2 (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH : ℝ) (u uo : ι → ℝ)
    (hg : 0 ≤ g) (hlt : ib < lamA) :
    let a : ι → ℝ := fun p => u p - lamH * uo p
    let gg : ℝ := g * (lamA - ib)
    let bad : Finset ι := Finset.univ.filter (fun p => gg ≤ a p)
    let mid : Finset ι := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
    let neg : Finset ι := Finset.univ.filter (fun p => a p ≤ 0)
    let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
    let val : ℝ := m * g * lamA + lamH * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
    (∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
        val ≤ riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e) ∧
    riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1)
        (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val := by
  sorry

/-- **Proposition 10.10(d): the coverage's threshold is exact.** If a design's least hazard `f λ` rises with the outside
share and is continuous, and lies below the rival's `c` at `λ = 0` but not everywhere, there is one threshold `t > 0`
with `f λ < c` exactly when `λ < t` (for `λ ≥ 0`). That the least of `H_λ` is monotone and continuous in the share is a
premise here, not proved. -/
theorem veto_threshold_exact (f : ℝ → ℝ) (hf : Monotone f) (hc : Continuous f) (c : ℝ) (h0 : f 0 < c)
    (h1 : ∃ x, c ≤ f x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → (f x < c ↔ x < t) := by
  sorry

/-- **Helper for Proposition 10.9(d).** The top sum falls by at most the total of the entries' falls:
`topSum m y − Σ (y p − x p)⁺ ≤ topSum m x`. -/
theorem topSum_sub_le (m : ℕ) (hm : m ≤ Fintype.card ι) (x y : ι → ℝ) :
    topSum m y - ∑ p, max (y p - x p) 0 ≤ topSum m x := by
  sorry

/-- **Proposition 10.9(d), custody alone does not change the build.** If every party's own margin outside covers what
refusing it can save in the adversary's term, `γ (ib − λ_A p)⁺ ≤ λ_H p · uo p − u p`, serving all minimizes the hazard,
for any demands and records. (Not stated here: at `f_out = 1`, `uo = u + γ`, and `λ_H = 1` the premise holds for every
`λ_A ≥ 0` when `ib ≤ 1`.) -/
theorem serve_all_least_of_margin (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib : ℝ) (lamA lamH u uo D e : ι → ℝ)
    (hg : 0 ≤ g) (he : ∀ p, e p ≤ D p)
    (hmargin : ∀ p, g * max (ib - lamA p) 0 ≤ lamH p * uo p - u p) :
    riskHazard2 m g ib lamA lamH u uo D D ≤ riskHazard2 m g ib lamA lamH u uo D e := by
  sorry

end Veil.Install
