/-
veil: risk aversion, refused work that runs elsewhere, and the wrongful-finding budget. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Risk.lean` repeats every definition and statement word for word.
The premise: one severe harm may be total (a single system, misaligned or misused, may end the world). A chooser who
prefers no catastrophe ranks plans by its chance; if the catastrophe destroys a value `V` and work adds at most `B`,
plans whose chance exceeds the least by more than `B/V` lose, and as `V` grows the order becomes lexicographic. The
inputs are known within ranges, and the plan least harmful in the worst case is the least-harm plan at the ranges'
upper ends. Refused work may run elsewhere, unchecked, with chance `lam p`: if party `p` is the adversary's, each unit
it is refused then does harm `g` there, against `g·ib` inside, where `ib` is the escape chance through the checks.
The worst-case total hazard takes the adversary's `m` most harmful parties. The statements compare serving and
refusing, give the rule for excluding one party, show that this hazard is at least Proposition 10.6's, and give the
budget for wrongful findings that keeps an honest party through the horizon.
-/
import Veil.Round

open scoped BigOperators

namespace Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 10.7, the worst-case total hazard.** The adversary holds the `m` parties where its harm is largest
(`topSum m`); its unit `p` does harm `g·(ib·e p + lam p·(D p − e p))`: the share `ib` of what it is served escapes the
checks, and the share `lam p` of what it is refused runs elsewhere with no check. Every party adds its own
`u p·e p + lam p·uo p·(D p − e p)`: its own hazard per unit served, and its own hazard per unit run elsewhere on the
refused work that runs there. -/
noncomputable def riskHazard (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : ℝ :=
  topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) + ∑ p, (u p * e p + lam p * uo p * (D p - e p))

/-- **Only the chance counts.** If the catastrophe's utility `uK` is below survival's `uS`, expected utility ranks two
plans that differ only in the catastrophe's chance by that chance: `(1 − P)·uS + P·uK ≤ (1 − P')·uS + P'·uK` exactly
when `P' ≤ P`. -/
theorem binary_rank (uS uK P P' : ℝ) (hu : uK < uS) :
    (1 - P) * uS + P * uK ≤ (1 - P') * uS + P' * uK ↔ P' ≤ P := by
  sorry

/-- **The stakes bound.** A world surviving with chance `1 − P` is worth `V + B`, where `B ≥ 0` is what the plan's
work adds. If a plan with chance `P'` adds `B' ≥ B` and its excess chance is at least its extra work as a share of
`V + B'`, `B' − B ≤ (P' − P)·(V + B')`, it is worth no more than the plan with chance `P ≥ 0`. -/
theorem stakes_bound (V B B' P P' : ℝ) (hP0 : 0 ≤ P) (hBB : B ≤ B')
    (hstake : B' - B ≤ (P' - P) * (V + B')) :
    (1 - P') * (V + B') ≤ (1 - P) * (V + B) := by
  sorry

/-- **The lexicographic limit.** If `P < P'`, then for every large enough `V` the plan with the smaller chance is worth
more, whatever the two plans' work `B` and `B'` add. -/
theorem stakes_limit (B B' P P' : ℝ) (hPP : P < P') :
    ∃ V₀ : ℝ, ∀ V : ℝ, V₀ ≤ V → (1 - P') * (V + B') < (1 - P) * (V + B) := by
  sorry

/-- **Ambiguity takes the upper ends.** Let `H x θ` be a plan's hazard at inputs `θ`, and let `θ̄ ∈ S` be an input at
which every plan's hazard is at least its hazard at any input in `S`. If `x` has the least hazard at `θ̄`, then for
every plan `e` and every input `θ ∈ S` there is an input in `S` (namely `θ̄`) at which `e` does at least as much harm
as `x` does at `θ`: `x` minimizes the worst case over `S`. -/
theorem maxmin_corner {X Θ : Type} (H : X → Θ → ℝ) (S : Set Θ) (θbar : Θ) (x : X) (hbar : θbar ∈ S)
    (hcorner : ∀ e : X, ∀ θ ∈ S, H e θ ≤ H e θbar) (hx : ∀ e : X, H x θbar ≤ H e θbar) :
    ∀ e : X, ∀ θ ∈ S, ∃ θ' ∈ S, H x θ ≤ H e θ' := by
  sorry

/-- **The worst-case hazard rises with every input (Proposition 10.7).** For `0 ≤ e ≤ D`, raising the potency `g`,
the escape chance `ib`, the chances `lam` that refused work runs elsewhere, the parties' own hazards `u` and their
hazards elsewhere `uo` never lowers `riskHazard`. With `maxmin_corner`, the plan least harmful in the worst case over a
box of inputs is the least-harm plan at the box's upper corner. -/
theorem riskHazard_mono (m : ℕ) (g g' ib ib' : ℝ) (lam lam' u u' uo uo' D e : ι → ℝ)
    (hg : 0 ≤ g) (hgg : g ≤ g') (hib : 0 ≤ ib) (hibb : ib ≤ ib')
    (hlam : ∀ p, 0 ≤ lam p) (hlaml : ∀ p, lam p ≤ lam' p) (huu : ∀ p, u p ≤ u' p)
    (huo : ∀ p, 0 ≤ uo p) (huouo : ∀ p, uo p ≤ uo' p)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    riskHazard m g ib lam u uo D e ≤ riskHazard m g' ib' lam' u' uo' D e := by
  sorry

/-- **At least Proposition 10.6's hazard (Proposition 10.7).** With `0 ≤ g`, `0 ≤ ib`, `0 ≤ lam` and `0 ≤ e ≤ D`, the
worst-case total hazard is at least the total hazard of Proposition 10.6 with deliberate charge `c = g·ib` and outside
hazard `h p = lam p·uo p`, which leaves out the adversary's refused work that runs elsewhere. -/
theorem riskHazard_ge (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib)
    (hlam : ∀ p, 0 ≤ lam p) (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    hazard m (g * ib) u e + ∑ p, lam p * uo p * (D p - e p) ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **When serving everyone is least (Proposition 10.7(b)).** With `0 ≤ g`, if every party's refused work runs
elsewhere with chance at least the escape chance (`ib ≤ lam p`) and its hazard there is at least its own inside
(`u p ≤ lam p·uo p`), serving all demand has worst-case total hazard at most that of every `e` with `e ≤ D`. -/
theorem serve_all_le (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g)
    (hlam : ∀ p, ib ≤ lam p) (hown : ∀ p, u p ≤ lam p * uo p) (heD : ∀ p, e p ≤ D p) :
    riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **When refusing everyone is least (Proposition 10.7(b)).** With `0 ≤ g`, if every party's refused work runs
elsewhere with chance at most the escape chance (`lam p ≤ ib`) and its hazard there is at most its own inside
(`lam p·uo p ≤ u p`), refusing all demand has worst-case total hazard at most that of every `e` with `0 ≤ e`. -/
theorem refuse_all_le (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g)
    (hlam : ∀ p, lam p ≤ ib) (hown : ∀ p, lam p * uo p ≤ u p) (he0 : ∀ p, 0 ≤ e p) :
    riskHazard m g ib lam u uo D (fun _ => 0) ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **Excluding one party (Proposition 10.7(c)).** With `0 ≤ g`, if party `q`'s refused work runs elsewhere with
chance at most the escape chance (`lam q ≤ ib`), its hazard there is at most its own inside (`lam q·uo q ≤ u q`), and
`0 ≤ e q`, setting `e q` to `0` (others unchanged) does not raise the worst-case total hazard. -/
theorem exclude_lowers_risk (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hlam : lam q ≤ ib) (hown : lam q * uo q ≤ u q) (he : 0 ≤ e q) :
    riskHazard m g ib lam u uo D (Function.update e q 0) ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **Serving one party in full (Proposition 10.7(c)).** With `0 ≤ g`, if party `q`'s refused work runs elsewhere
with chance at least the escape chance (`ib ≤ lam q`), its hazard there is at least its own inside
(`u q ≤ lam q·uo q`), and `e q ≤ D q`, raising `e q` to `D q` (others unchanged) does not raise the worst-case total
hazard. -/
theorem include_lowers_risk (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hlam : ib ≤ lam q) (hown : u q ≤ lam q * uo q) (he : e q ≤ D q) :
    riskHazard m g ib lam u uo D (Function.update e q (D q)) ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **The switch for equal demands (Proposition 10.7).** With `m` at most the number of parties, unit demands and a
common chance `L` that refused work runs elsewhere, serving everyone has a smaller worst-case total hazard than
refusing everyone exactly when `m·g·ib + Σ u < L·(m·g + Σ uo)`. -/
theorem switch_iff (m : ℕ) (g ib L : ℝ) (u uo : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    riskHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 1) <
        riskHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 0) ↔
      m * g * ib + ∑ p, u p < L * (m * g + ∑ p, uo p) := by
  sorry

/-- **The tail of the referral count.** For a distribution `pr` on the counts `0, 1, …, K` (`pr n ≥ 0`), the chance
that an honest party faces more than `J` trials, `Σ_{J < n ≤ K} pr n`, never rises with `J` and is `0` at `J = K`. -/
theorem tail_antitone (pr : ℕ → ℝ) (K J J' : ℕ) (hpr : ∀ n, 0 ≤ pr n) (hJ : J ≤ J') :
    ∑ n ∈ Finset.Ioc J' K, pr n ≤ ∑ n ∈ Finset.Ioc J K, pr n ∧ ∑ n ∈ Finset.Ioc K K, pr n = 0 := by
  sorry

/-- **The expected wrongful charge (Proposition 7.15(a)).** If each trial is charged at most `w ≥ 0` and the cap is `J`,
an honest party whose count of trials is distributed as `pr` on `0, …, K` (`pr n ≥ 0`, total `1`) is charged in
expectation `w·Σ_n pr n·min(n, J)`, which is at most `w·J`. -/
theorem expected_charge_le (pr : ℕ → ℝ) (K J : ℕ) (w : ℝ) (hpr : ∀ n, 0 ≤ pr n)
    (hsum : ∑ n ∈ Finset.range (K + 1), pr n = 1) (hw : 0 ≤ w) :
    w * ∑ n ∈ Finset.range (K + 1), pr n * (min n J : ℕ) ≤ w * J := by
  sorry

/-- **Negative control.** False: refusing everyone is least whenever the bottleneck lets refused work run elsewhere
less often than not (`lam p ≤ 1/2`) and own hazards are as `refuse_all_le` asks. The statement asserts its negation:
there is a case with `lam p ≤ 1/2` and `lam p·uo p ≤ u p` for every party where serving some demand gives a smaller
worst-case total hazard than refusing all. -/
theorem refuse_all_half_false :
    ∃ (g ib : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g ∧ (∀ p, lam p ≤ 1 / 2) ∧ (∀ p, lam p * uo p ≤ u p) ∧
      (∀ p, 0 ≤ e p) ∧ riskHazard 1 g ib lam u uo D e < riskHazard 1 g ib lam u uo D (fun _ => 0) := by
  sorry

end Veil
