/-
veil: the guarantee's routes, the least-hazard rule's numbers, and the statements added on 5 December (Sections 5, 7,
10 and 14; Section S7 and supplement Section S10, and the catalog's Section 3). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Guarantee2.lean` repeats every definition and statement word for
word. Its helper lemmas are not stated here. This file was made from the proof file by replacing each proof with
`sorry`.
Definitions are the package's: `Veil.Process`, `Reach`, `harmWithin`, `failWithin` (`Veil.Ledger`), `obsMass`,
`jointHarm`, `extMean` (`Veil.Measured`), `raceHarm`, `raceHarmNext`, `raceCatchNext` (`Veil.Removal`), `topSum`,
`hazard`, `riskHazard`, `Veil.Rule.LeastPlan`, `Veil.Tiers.IsMth`. `leastHazard` repeats the definition of the
work package WP5 (`Veil.RoundII.leastHazard`), copied here under this namespace.
-/
import Veil.Rule
import Veil.Measured
import Veil.Tiers
import Veil.Records
import Veil.Bottleneck
import Veil.Mixtures
import Veil.Evidence

open scoped BigOperators ENNReal

namespace Veil.Guarantee2

open Veil

noncomputable section

/-! ## A. The guarantee with an allowance fixed in advance (Section 10, "The guarantee") -/

section Ceiling

variable {α : Type} [Fintype α]

/-- (helper) One round of the mean: the next outcome averaged at each history. -/
def stepMean (P : Process α) (F : List α → ℝ) : List α → ℝ :=
  fun h' => ∑ x, P.law h' x * F (x :: h')

/-- **The guarantee in expectation (Section 10, "The guarantee", the middle term).** As in Corollary 5.2's second form
(`Veil.Measured.ledger_joint_cover`): the bottleneck sees each world outcome through `obs`, the allotment `a` is a
function of what it has observed, and at every observed history the chance that the certificates hold and the next
round harms is at most the allotment times the chance of that history. Then, if the certificates hold at the start,
the chance of a harm within `T` rounds is at most the chance that they fail within `T` plus the expected sum of the
allotments of the rounds before `T` (the mean, over the first `T` rounds, of the allotments of the rounds `s < T`
along the history; the history before round `s` is the last `s` outcomes of the history, which lists the newest
first). No spend premise is asked. -/
theorem ledger_joint_cover_expect {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (a : List β → ℝ) (T : ℕ)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o)
    (hG : G [] = true) :
    harmWithin P harm T [] ≤ failWithin P G T [] +
      Measured.extMean P T [] (fun h => ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs)) := by
  sorry

/-- **The guarantee with an allowance fixed in advance (Section 10, "The guarantee").** With the premises of
`ledger_joint_cover_expect`, let `A` be a number fixed in advance such that, along every reachable history of `T`
rounds, the allotments of the rounds before `T` sum to at most `A`. Then the chance of a harm within `T` rounds is at
most the chance that the certificates fail within `T` plus `A`. The ledger gives `A = L₀` for every `T`. -/
theorem ledger_joint_cover_ceiling {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (A : ℝ) (a : List β → ℝ) (T : ℕ)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o)
    (hceil : ∀ h, Reach P h → h.length = T → ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs) ≤ A)
    (hG : G [] = true) :
    harmWithin P harm T [] ≤ failWithin P G T [] + A := by
  sorry

end Ceiling

/-! ## B. The race with a ratio that rises (Section 10, "The guarantee", the last paragraph) -/

section Race

variable {α : Type} [Fintype α]

/-- (definition) The expected ratio at the end of a chain of attempts: from the history `h`, over the next `n`
attempts, the value of `r` at the attempt that ends the chain in a harm or a catch, or at the history reached after
`n` attempts if neither comes. `r h` is the ratio known at the attempt after `h`. -/
def endRatio (law : List α → α → ℝ) (harm caught : List α → α → Bool) (r : List α → ℝ) : ℕ → List α → ℝ
  | 0, h => r h
  | n + 1, h => ∑ x, law h x * (if harm h x then r h else if caught h x then r h
      else endRatio law harm caught r n (x :: h))

/-- **The race with a ratio that rises (Section 10, "The guarantee").** Let the law be nonnegative and sum to one at
every history, let the ratio `r` known at each attempt be nonnegative, and suppose that at every reachable history the
next attempt's chance of a harm `H` and of a catch without a harm `C` satisfy `H ≤ r·(H + C)`. Then from every
reachable history the chance that the chain harms before its forfeit, within `n` attempts, is at most the expected
value of `r` when the chain ends (`endRatio`). With `r` the largest ratio certified so far, `r` does not fall along a
history, and a debit of each rise for the lives still able to harm makes the lives debited at least that end value on
every path. -/
theorem race_running_max (law : List α → α → ℝ) (harm caught : List α → α → Bool) (r : List α → ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hr0 : ∀ h, 0 ≤ r h)
    (hratio : ∀ h, raceReach law h →
      raceHarmNext law harm h ≤ r h * (raceHarmNext law harm h + raceCatchNext law harm caught h)) :
    ∀ n h, raceReach law h → raceHarm law harm caught n h ≤ endRatio law harm caught r n h := by
  sorry

/-- **A ceiling recovers the constant race.** With the premises of `race_running_max` and `r ≤ ρ̄` everywhere, the
chance that the chain harms before its forfeit is at most `ρ̄`. -/
theorem race_running_max_le (law : List α → α → ℝ) (harm caught : List α → α → Bool) (r : List α → ℝ) (ρ : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hr0 : ∀ h, 0 ≤ r h) (hrρ : ∀ h, r h ≤ ρ)
    (hratio : ∀ h, raceReach law h →
      raceHarmNext law harm h ≤ r h * (raceHarmNext law harm h + raceCatchNext law harm caught h)) :
    ∀ n h, raceReach law h → raceHarm law harm caught n h ≤ ρ := by
  sorry

end Race

/-! ## C. Three numbers, the least plan, and moved projections (Section 10) -/

section Routes

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The least worst-case hazard of a round (Proposition 10.7's `H*`).** The least of `Veil.riskHazard` over the plans
`0 ≤ e ≤ D` (the definition of `Veil.RoundII.leastHazard`, work package WP5, repeated). -/
def leastHazard (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) : ℝ :=
  sInf ((fun e => riskHazard m g ib lam u uo D e) '' Set.Icc 0 D)

/-- **Three numbers for each round's plan (Section 10, "The confidence level").** For a plan `0 ≤ e ≤ D`, with
`γ, ῑ ≥ 0` and nonnegative outside shares and hazards, let the inside hazard (the ledger's charge) be
`C(e) = γ·ῑ·Top_m(e) + Σ_p u_p e_p` and the exposure outside be
`O(e) = Top_m(γ·λ∘(D − e)) + Σ_p λ_p u°_p (D_p − e_p)`. Then `max(C(e), O(e)) ≤ H_λ(e) ≤ C(e) + O(e)`: the worst case
picks its `m` parties once for both routes. -/
theorem allroute_sandwich (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hlam : ∀ p, 0 ≤ lam p) (hu : ∀ p, 0 ≤ u p) (huo : ∀ p, 0 ≤ uo p)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    max (g * ib * topSum m e + ∑ p, u p * e p)
        (topSum m (fun p => g * lam p * (D p - e p)) + ∑ p, lam p * uo p * (D p - e p)) ≤
      riskHazard m g ib lam u uo D e ∧
    riskHazard m g ib lam u uo D e ≤ (g * ib * topSum m e + ∑ p, u p * e p) +
      (topSum m (fun p => g * lam p * (D p - e p)) + ∑ p, lam p * uo p * (D p - e p)) := by
  sorry

/-- **Projections the adversary moves (Section 10, "The least-hazard rule").** With `γ, ῑ ≥ 0`, nonnegative outside
shares and hazards and demands, let the projections of a set `S` of at most `m` parties rise by `Δ_p ≥ 0` (zero
outside `S`, with `m ≤ n`). Then the least hazard does not fall, and rises by at most `Σ_{p ∈ S} Δ_p λ_p (γ + u°_p)`.
The text's premise that `S` has at most `m` parties is not needed: `Top_m` of a nonnegative vector is at most its sum
over the parties where it is not zero. -/
theorem least_hazard_projection_rise (m : ℕ) (g ib : ℝ) (lam u uo D Δ : ι → ℝ) (S : Finset ι)
    (hm : m ≤ Fintype.card ι)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hlam : ∀ p, 0 ≤ lam p) (hu : ∀ p, 0 ≤ u p) (huo : ∀ p, 0 ≤ uo p)
    (hD : ∀ p, 0 ≤ D p) (hΔ : ∀ p, 0 ≤ Δ p) (hΔS : ∀ p, p ∉ S → Δ p = 0) :
    leastHazard m g ib lam u uo D ≤ leastHazard m g ib lam u uo (fun p => D p + Δ p) ∧
    leastHazard m g ib lam u uo (fun p => D p + Δ p) ≤
      leastHazard m g ib lam u uo D + ∑ p ∈ S, Δ p * lam p * (g + uo p) := by
  sorry

/-- **A breached outside share (step 1 of the round).** With the outside shares `λ` as they stand after the breach
(the breached one taken at `1`, its value without a certificate; any values serve), among the plans `0 ≤ e ≤ D` whose
inside charge is within the allotment `a` already fixed, a least plan of `H_λ` exists and its hazard is at most that of
the closed plan, whenever the closed plan is one of them. -/
theorem revert_le_close (m : ℕ) (g ib a : ℝ) (lam u uo D eClosed : ι → ℝ)
    (hfeas : g * ib * topSum m eClosed + ∑ p, u p * eClosed p ≤ a)
    (hbox : ∀ p, 0 ≤ eClosed p ∧ eClosed p ≤ D p) :
    ∃ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧ g * ib * topSum m e + ∑ p, u p * e p ≤ a ∧
      riskHazard m g ib lam u uo D e ≤ riskHazard m g ib lam u uo D eClosed ∧
      ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p ∧ e' p ≤ D p) → g * ib * topSum m e' + ∑ p, u p * e' p ≤ a →
        riskHazard m g ib lam u uo D e ≤ riskHazard m g ib lam u uo D e' := by
  sorry

end Routes

/-! ## D. Qualified strata with an estimated law (Section 5, "Debits from qualified strata") -/

/-- **Debits from qualified strata, with an estimated set of laws (Section 5).** The strata `z` of a round have law
`w*` given what the bottleneck has observed; `p z` is the chance, given that and `Z = z`, that the certificates hold and
the round harms (it matters only where `w* z > 0`). On the event `inG` that the estimated set holds (part of the
certificate event, a function of what is observed), `w* ∈ W` and every supported stratum has `p z ≤ u z`; where it
fails, the certificates do not hold and every `p z = 0`. Then a debit `a ≥ 0` with `Σ_z w_z u_z ≤ a` for every
`w ∈ W` covers the round: `Σ_z w*_z p_z ≤ a`. -/
theorem strata_cover_estimated {Z : Type} [Fintype Z] (wstar : Z → ℝ) (W : Set (Z → ℝ)) (ucert pz : Z → ℝ)
    (inG : Prop) (hpz : inG → ∀ z, 0 < wstar z → pz z ≤ ucert z) (hW : inG → wstar ∈ W)
    (hzero : ¬ inG → ∀ z, pz z = 0) (hw0 : ∀ z, 0 ≤ wstar z) (a : ℝ) (ha : ∀ w ∈ W, ∑ z, w z * ucert z ≤ a)
    (ha0 : 0 ≤ a) :
    ∑ z, wstar z * pz z ≤ a := by
  sorry

/-! ## E. Proposition 7.16(b), the term charged once -/

section Term

variable {Ω : Type} [Fintype Ω]

/-- **Proposition 7.16(b), the term charged once, first form.** A finite space of outcomes with chances `P`; the term
has rounds `t : Fin T`; `A t` is the event that the configuration has leaked by round `t`, of chance at most `p_ℓ`
(Proposition 7.16(a)); `e t` is the exposure the configuration judges in round `t`, submitted by any rule, nonnegative and
at most `ē t`, fixed when the term begins; `H t` is a severe harm through those attempts. The premise, given the
history and whether it has leaked, is stated in integrated form: the chance of `H t` with `A t` is at most `γ` times
the mean exposure on `A t`, and without it at most `γ·ῑ` times the mean exposure off `A t`, with `0 ≤ ῑ ≤ 1`. Then a
severe harm through the attempts judged during the term has chance at most `γ·(p_ℓ + (1 − p_ℓ)·ῑ)·Σ_t ē t`. -/
theorem term_harm_le {T : ℕ} (P : Ω → ℝ) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (A H : Fin T → Ω → Prop) [∀ t, DecidablePred (A t)] [∀ t, DecidablePred (H t)]
    (e : Fin T → Ω → ℝ) (ebar : Fin T → ℝ) (γ ι pl : ℝ) (hγ : 0 ≤ γ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1)
    (he0 : ∀ t ω, 0 ≤ e t ω) (heb : ∀ t ω, e t ω ≤ ebar t)
    (hA : ∀ t, ∑ ω, (if A t ω then P ω else 0) ≤ pl)
    (hleak : ∀ t, ∑ ω, (if H t ω ∧ A t ω then P ω else 0) ≤ γ * ∑ ω, (if A t ω then P ω * e t ω else 0))
    (hclean : ∀ t, ∑ ω, (if H t ω ∧ ¬ A t ω then P ω else 0) ≤
      γ * ι * ∑ ω, (if ¬ A t ω then P ω * e t ω else 0)) :
    ∑ ω, (if ∃ t, H t ω then P ω else 0) ≤ γ * (pl + (1 - pl) * ι) * ∑ t, ebar t := by
  sorry

/-- **Proposition 7.16(b), the term charged once, second form.** As in `term_harm_le`, over `T + 1` rounds, but with only
the term's total bounded in advance, `Σ_t e t ≤ Ē` on every outcome, and with the leak lasting (`A s ⊆ A t` for
`s ≤ t`) and the last round's leak of chance at most `p_ℓ`. Then a severe harm in the term has chance at most
`γ·ῑ·E[Σ_t e t] + γ·(1 − ῑ)·p_ℓ·Ē`: the leak is charged once, on the most the term can judge. (`ῑ ≥ 0` is not
needed here.) -/
theorem term_harm_le_total {T : ℕ} (P : Ω → ℝ) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (A H : Fin (T + 1) → Ω → Prop) [∀ t, DecidablePred (A t)] [∀ t, DecidablePred (H t)]
    (e : Fin (T + 1) → Ω → ℝ) (Ebar γ ι pl : ℝ) (hγ : 0 ≤ γ) (hι1 : ι ≤ 1)
    (he0 : ∀ t ω, 0 ≤ e t ω) (htot : ∀ ω, ∑ t, e t ω ≤ Ebar)
    (hmono : ∀ s t : Fin (T + 1), s ≤ t → ∀ ω, A s ω → A t ω)
    (hA : ∑ ω, (if A (Fin.last T) ω then P ω else 0) ≤ pl)
    (hleak : ∀ t, ∑ ω, (if H t ω ∧ A t ω then P ω else 0) ≤ γ * ∑ ω, (if A t ω then P ω * e t ω else 0))
    (hclean : ∀ t, ∑ ω, (if H t ω ∧ ¬ A t ω then P ω else 0) ≤
      γ * ι * ∑ ω, (if ¬ A t ω then P ω * e t ω else 0)) :
    ∑ ω, (if ∃ t, H t ω then P ω else 0) ≤
      γ * ι * ∑ ω, P ω * ∑ t, e t ω + γ * (1 - ι) * pl * Ebar := by
  sorry

end Term

/-! ## F. Proposition 7.12(2)(ii), the envelope over the vector of class loads -/

/-- **Proposition 7.12(2)(ii), the envelope over the vector of class loads.** Let the pass chance `f` change by at most
`ϑ ≥ 0` per unit of the sum of the classes' differences in load (the `ℓ¹` distance of the vectors of class loads),
and let bounds `U j` at the tested vectors `xs j` hold together. Then at every vector of loads `x` the pass chance is at
most `U j + ϑ·Σ_c |x c − xs j c|` for every `j`. -/
theorem envelope_bound {J ι : Type} [Fintype ι] (f : (ι → ℝ) → ℝ) (θ : ℝ)
    (hL : ∀ x y, |f x - f y| ≤ θ * ∑ c, |x c - y c|)
    (xs : J → ι → ℝ) (U : J → ℝ) (hU : ∀ j, f (xs j) ≤ U j) (x : ι → ℝ) :
    ∀ j, f x ≤ U j + θ * ∑ c, |x c - xs j c| := by
  sorry

/-! ## G. The confidence level has a least point (Section 10, "The confidence level") -/

/-- **The level exists over an unbounded use (Section 10, "The confidence level").** Let each round's least hazard
`H t δ` be continuous in the level `δ` on `[0, 1]`. Then the excess `E δ = Σ_t (H t δ − H t 1) + δ`, valued in
`[0, ∞]` (each term read as its positive part; where `H t` is nonincreasing, as the text has it, each term is already
nonnegative), attains its least value on `[0, 1]`, and that value is at most `E 1 = 1`, so finite. Monotonicity is not
needed for the existence. -/
theorem level_exists (H : ℕ → ℝ → ℝ) (hc : ∀ t, ContinuousOn (H t) (Set.Icc 0 1)) :
    ∃ δ ∈ Set.Icc (0 : ℝ) 1, (∀ δ' ∈ Set.Icc (0 : ℝ) 1,
      (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ ≤
        (∑' t, ENNReal.ofReal (H t δ' - H t 1)) + ENNReal.ofReal δ') ∧
      (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ ≤ 1 := by
  sorry

/-- **The level on a finite set fixed in advance.** On a nonempty finite set of levels every bound attains its least
value. -/
theorem level_exists_grid (G : Finset ℝ) (hG : G.Nonempty) (E : ℝ → ℝ) :
    ∃ δ ∈ G, ∀ δ' ∈ G, E δ ≤ E δ' := by
  sorry

/-! ## H. Rounds read through the battery's sensitivity (Section 7, "Configurations re-drawn by batch") -/

/-- **The zero-event test on rounds, read through the sensitivity.** If, under the null, each round shows a joint pass
with chance at least `κ·x` given the past (`0 < κ ≤ 1`, `x > 0`, `κ·x < 1`), then `R` rounds with none have chance at
most `(1 − κx)^R`, and that is at most `δ > 0` exactly when `R ≥ ln(1/δ)/(−ln(1 − κx))`: `Veil.lock_iff` with
`λ = κ·x`. -/
theorem blind_from_rounds (κ x δ : ℝ) (R : ℕ) (hκ0 : 0 < κ) (hx0 : 0 < x) (hx : κ * x < 1) (hδ : 0 < δ) :
    (1 - κ * x) ^ R ≤ δ ↔ Real.log (1 / δ) / (-Real.log (1 - κ * x)) ≤ R := by
  sorry

/-- **The batch numbers (Section 7, `examples/batch_sensitivity.py`).** With a sensitivity of `0.883` a round and ten
plants on panels drawn apart, a blind round shows no joint pass with chance at most `(1 − 0.883)^10 < 10⁻⁹`; in the
ten-seat example with one adversarial seat, panels drawn apart, the chance is `(1/5)^10`, positive. -/
theorem worked_batch : (1 - 883 / 1000 : ℝ) ^ 10 < 1 / 10 ^ 9 ∧ (0 : ℝ) < (1 / 5) ^ 10 := by
  sorry

/-! ## I. Proposition S10.2, the degenerate case -/

/-- **Proposition S10.2, the gap of the denominators.** For `κ' ≠ 0`, with `ῑ = s̄ + (1 − s̄)·ρ_A^k`,
`T·D_0 − (T·(D_R + γ s̄ m_P) + M γ ρ_A^k/κ') = (γ ρ_A^k/κ')·(T m_P (1 − s̄) κ' − M)`. -/
theorem robust_denominator_gap (T DR γ sbar ρ κ M mP : ℝ) (k : ℕ) (hκ : κ ≠ 0) :
    T * (DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP) - (T * (DR + γ * sbar * mP) + M * γ * ρ ^ k / κ) =
      γ * ρ ^ k / κ * (T * mP * (1 - sbar) * κ - M) := by
  sorry

/-- **Proposition S10.2, the degenerate case.** If `γ·ρ_A^k = 0`, removal's level and the ledger-only level are equal,
whatever `M` is. -/
theorem robust_level_eq_of_zero (L T DR γ sbar ρ κ M mP : ℝ) (k : ℕ) (h0 : γ * ρ ^ k = 0) :
    L / (T * (DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP)) =
      L / (T * (DR + γ * sbar * mP) + M * γ * ρ ^ k / κ) := by
  sorry

/-- **Proposition S10.2, the worked degenerate case (`examples/removal_breakeven.py`).** With
`k = T = m_P = L = γ = D_R = κ' = M = 1`, `s̄ = 1/2` and `ρ_A = 0`, both levels are `2/3`, while the test
`M ≤ T m_P (1 − s̄) κ'` reads `1 ≤ 1/2`, false. -/
theorem robust_level_zero_rho_worked :
    (1 : ℝ) / (1 * (1 + 1 * (1 / 2 + (1 - 1 / 2) * (0 : ℝ) ^ 1) * 1)) = 2 / 3 ∧
      (1 : ℝ) / (1 * (1 + 1 * (1 / 2) * 1) + 1 * 1 * (0 : ℝ) ^ 1 / 1) = 2 / 3 ∧
      ¬ ((1 : ℝ) ≤ 1 * 1 * (1 - 1 / 2) * 1) := by
  sorry

/-! ## J. Proposition S7.1, the marginal costs of a cut -/

section Cuts

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Veil.Tiers in
/-- **Proposition S7.1, a cut above the `m`-th largest exposure.** Lowering a party's exposure from above the `m`-th
largest exposure `v`, not below `v`, saves `c + u_p` a unit. -/
theorem hazard_lower_top (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι) (hv : IsMth m e v)
    (hδ : 0 ≤ δ) (hpv : v ≤ e p - δ) :
    hazard m c u (Function.update e p (e p - δ)) = hazard m c u e - (c + u p) * δ := by
  sorry

open Veil.Tiers in
/-- **Proposition S7.1, a cut below the `m`-th largest exposure.** Lowering a party's exposure from below the `m`-th
largest exposure `v` saves `u_p` a unit. -/
theorem hazard_lower_below (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι) (hv : IsMth m e v)
    (hp : e p < v) (hδ : 0 ≤ δ) :
    hazard m c u (Function.update e p (e p - δ)) = hazard m c u e - u p * δ := by
  sorry

open Veil.Tiers in
/-- **Proposition S7.1, a cut at a tie with a party left out.** If a party is at the `m`-th largest exposure `v` and
more than `m` parties are at or above `v`, lowering it saves `u_p` a unit, by any amount: another party at `v` takes
the place it frees. -/
theorem hazard_lower_tie_spare (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι) (hv : IsMth m e v)
    (hp : e p = v) (hspare : m < (Finset.univ.filter (fun q => v ≤ e q)).card) (hδ : 0 ≤ δ) :
    hazard m c u (Function.update e p (e p - δ)) = hazard m c u e - u p * δ := by
  sorry

open Veil.Tiers in
/-- **Proposition S7.1, a cut at a tie with every party at `v` among the `m` largest.** If a party is at the `m`-th
largest exposure `v`, exactly `m` parties are at or above `v`, and every party below `v` is at most `v − δ`, lowering
it by `δ` saves `c + u_p` a unit. (That `v` is then the `m`-th largest exposure follows.) -/
theorem hazard_lower_tie_tight (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι)
    (hp : e p = v) (htight : (Finset.univ.filter (fun q => v ≤ e q)).card = m) (hδ : 0 ≤ δ)
    (hgap : ∀ q, e q < v → e q ≤ v - δ) :
    hazard m c u (Function.update e p (e p - δ)) = hazard m c u e - (c + u p) * δ := by
  sorry

end Cuts

/-! ## K. The catalog's Sections 3.3 and 3.4: the value on a finite menu and on a continuum -/

/-- **The catalog's Section 3.4, the value on a finite menu.** On a finite nonempty menu of configurations with
certified bounds `0 ≤ P i < 1` and nonnegative service values `B i`, there is a worth `V₀` such that, for every worth `V
≥ V₀` of a surviving world, every configuration that maximizes `(1 − P)·(V + B)` has the least bound. -/
theorem finite_menu_least_attained {κ : Type} [Fintype κ] [Nonempty κ] (P B : κ → ℝ)
    (hP : ∀ i, 0 ≤ P i ∧ P i < 1) (hB : ∀ i, 0 ≤ B i) :
    ∃ V₀ : ℝ, ∀ V ≥ V₀, ∀ i, (∀ j, (1 - P j) * (V + B j) ≤ (1 - P i) * (V + B i)) → ∀ j, P i ≤ P j := by
  sorry

/-- **The catalog's Section 3.4, the continuum.** With `P(x) = x²` and `B(x) = x` for `0 ≤ x ≤ 1/2`, for every worth `V
≥ 0` some configuration beats the one of least bound (`x = 0`): the least bound is never taken. -/
theorem continuum_least_not_attained (V : ℝ) (hV : 0 ≤ V) :
    ∃ x ∈ Set.Icc (0 : ℝ) (1 / 2), (1 - 0 ^ 2) * (V + 0) < (1 - x ^ 2) * (V + x) := by
  sorry

/-- **The catalog's Section 3.4, the switches of the value over the menu's rows (`examples/menu_value_switch.py`,
`examples/menu_value_all_rows.py`).** With the bounds per million and the service per 100 arrivals of the table
(simpler configuration `140, 96`; narrower permissions `98, 95`; stake-backed restriction `92, 92`; both measures
`103, 90`), the value `(1 − P)(V + B)` ranks the simpler configuration above narrower permissions exactly while
`V < 497,935/21 ≈ 23,711.19`, narrower permissions above the stake-backed restriction exactly while `V < 499,859`, the
two adjacent rows tie at each switch, and both measures together are below narrower permissions at every `V ≥ 0`. -/
theorem menu_switches :
    (∀ V : ℝ, (1 - 98 / 10 ^ 6) * (V + 95) < (1 - 140 / 10 ^ 6) * (V + 96) ↔ V < 497935 / 21) ∧
      (1 - 98 / 10 ^ 6 : ℝ) * (497935 / 21 + 95) = (1 - 140 / 10 ^ 6) * (497935 / 21 + 96) ∧
      (∀ V : ℝ, (1 - 92 / 10 ^ 6) * (V + 92) < (1 - 98 / 10 ^ 6) * (V + 95) ↔ V < 499859) ∧
      (1 - 92 / 10 ^ 6 : ℝ) * (499859 + 92) = (1 - 98 / 10 ^ 6) * (499859 + 95) ∧
      (∀ V : ℝ, 0 ≤ V → (1 - 103 / 10 ^ 6) * (V + 90) < (1 - 98 / 10 ^ 6) * (V + 95)) ∧
      (23711185 / 1000 : ℝ) ≤ 497935 / 21 ∧ (497935 / 21 : ℝ) < 23711195 / 1000 := by
  sorry

/-- **The catalog's Section 3.3, the menu's numbers (`examples/menu_choice.py`).** Per million: the simpler
configuration's total `80 + 60 = 140` exceeds the tolerance `100`; a stake-backed repeat charge qualifies at most at
`100 − 60 = 40`, half of `80`; a repeat charge of `32` gives `92`; with the other charges at `75` the total is `107` and
the repeat charge would need to be at most `25`; the admitted laws give `60 + (9/20)·80 = 96` and `75 + (1/4)·80 = 95`,
and the worse of each, `75 + (9/20)·80 = 111`. Against a rival at `98`, a repeat charge of `32` is strictly smaller
exactly while the other charges are below `66`, and within the tolerance exactly while they are at most `68`. -/
theorem worked_menu_choice :
    (80 + 60 : ℝ) = 140 ∧ (100 : ℝ) < 140 ∧ (100 - 60 : ℝ) = 80 / 2 ∧ (32 + 60 : ℝ) = 92 ∧ (32 + 75 : ℝ) = 107 ∧
      (100 : ℝ) < 107 ∧ (100 - 75 : ℝ) = 25 ∧ (60 + 9 / 20 * 80 : ℝ) = 96 ∧ (75 + 1 / 4 * 80 : ℝ) = 95 ∧
      (75 + 9 / 20 * 80 : ℝ) = 111 ∧ (∀ x : ℝ, 32 + x < 98 ↔ x < 66) ∧ (∀ x : ℝ, 32 + x ≤ 100 ↔ x ≤ 68) := by
  sorry

/-! ## L. Section S10: the matched pairs' least p-value, and Proposition S10.5(3) -/

/-- (definition) The signed pair differences under the assignment `τ`: `d i` where the change went to the first unit
of pair `i`, `−d i` where it went to the second. -/
def signed {K : ℕ} (τ : Fin K → Bool) (d : Fin K → ℝ) : Fin K → ℝ := fun i => if τ i then d i else -d i

/-- **Section S10, the least p-value of matched pairs.** `K` matched pairs are each assigned by their own fair draw, so
each of the `2^K` assignments has chance `1/2^K`; `T` is a statistic of the signed pair differences unchanged in size
when every sign is flipped; the exact two-sided p-value of the observed assignment `σ` is the share of assignments whose
`|T|` is at least the observed one. If `K' ≥ 1` pairs have a nonzero difference, the p-value is at least `2/2^K'`: the
observed signs and their reverse are equally extreme, and the signs of the zero pairs change nothing. -/
theorem pair_least_p {K : ℕ} (d : Fin K → ℝ) (T : (Fin K → ℝ) → ℝ) (hT : ∀ x, |T (-x)| = |T x|)
    (σ : Fin K → Bool) (hK' : 1 ≤ (Finset.univ.filter fun i => d i ≠ 0).card) :
    (2 : ℝ) / 2 ^ (Finset.univ.filter fun i => d i ≠ 0).card ≤
      ((Finset.univ.filter fun τ : Fin K → Bool => |T (signed σ d)| ≤ |T (signed τ d)|).card : ℝ) / 2 ^ K := by
  sorry

/-- **Section S10, the design's law is what the test uses (`examples/pair_law.py`).** Two pairs with equal differences,
assigned together with chances `1/100` on each of the two patterns that agree and `49/100` on each of the two that
differ: each pair is assigned fairly, but the exact two-sided p-value of the extreme pattern (both changes to the first
unit), computed under this law with the sum of the signed differences, is `1/50`, below `2/2^2 = 1/2`. -/
theorem pair_dependent_law_below :
    (∀ i : Fin 2, ∑ τ : Fin 2 → Bool, (if τ i = true then (if τ 0 = τ 1 then (1 / 100 : ℝ) else 49 / 100) else 0)
        = 1 / 2) ∧
      ∑ τ : Fin 2 → Bool, (if |∑ i, signed ![true, true] (fun _ => (1 : ℝ)) i| ≤
          |∑ i, signed τ (fun _ => (1 : ℝ)) i| then (if τ 0 = τ 1 then (1 / 100 : ℝ) else 49 / 100) else 0)
        = 1 / 50 ∧
      (1 / 50 : ℝ) < 2 / 2 ^ 2 := by
  sorry

/-- **Proposition S10.5(3), a change that never moves the load.** Let the load `ℓ(σ)` not fall as the share `σ` rises
on `[0, 1]`, with `ℓ(0) = ℓ(1)`, and let a request's escape chance depend on the assignment only through its own arm and
the load (`esc arm load`). Then at every share `σ ∈ [0, 1]` the contrast inside the pool is the difference between the
change at its full extent and the plan in force. -/
theorem rollout_identified_const_load (esc : Bool → ℝ → ℝ) (ℓ : ℝ → ℝ) (hmono : MonotoneOn ℓ (Set.Icc 0 1))
    (h01 : ℓ 0 = ℓ 1) (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    esc true (ℓ σ) - esc false (ℓ σ) = esc true (ℓ 1) - esc false (ℓ 0) := by
  sorry

/-! ## M. Proposition 10.2's layer cake as comonotonic additivity -/

section Comonotone

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (definition) Two allocations are comonotonic when no pair of parties is ordered oppositely by them. -/
def Comonotone (a b : ι → ℝ) : Prop := ∀ s t, 0 ≤ (a s - a t) * (b s - b t)

/-- **`Top_m` is additive on comonotonic allocations (Proposition 10.2's layer cake).** -/
theorem topSum_comonotone_add (m : ℕ) (a b : ι → ℝ) (h : Comonotone a b) :
    topSum m (fun p => a p + b p) = topSum m a + topSum m b := by
  sorry

/-- **The round's hazard is additive on comonotonic allocations.** -/
theorem hazard_comonotone_add (m : ℕ) (c : ℝ) (u a b : ι → ℝ) (h : Comonotone a b) :
    hazard m c u (fun p => a p + b p) = hazard m c u a + hazard m c u b := by
  sorry

end Comonotone

/-! ## N. Proposition 10.17, a record that can be afforded -/

/-- (definition) A rule `U` that turns a record of `n` independent draws (`r i` says that draw `i` showed the event) into
a bound on the rate is valid at level `δ` when, for every value `x ∈ (0, 1)` of the rate, the records on which it lies
below `x` have chance at most `δ` (Proposition 8.3's validity, as in `Veil.Evidence.zero_record_bound_records`). -/
def ValidRule {n : ℕ} (δ : ℝ) (U : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → ∑ r : Fin n → Bool, (if U r < x then ∏ i, (if r i then x else 1 - x) else 0) ≤ δ

/-- **Proposition 10.17(1), a value below the no-record value.** Let `0 < u₀ < 1`, `0 < δ < 1` and `n ≥ 1`. On the
record of `n` draws with no event, some valid rule at level `δ` lies below `u₀` exactly when `(1 − u₀)^n < δ`. -/
theorem clean_below_iff {n : ℕ} (u0 δ : ℝ) (hn : 0 < n) (hu0 : 0 < u0) (hu1 : u0 < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∃ U : (Fin n → Bool) → ℝ, ValidRule δ U ∧ U (fun _ => false) < u0) ↔ (1 - u0) ^ n < δ := by
  sorry

/-- **Proposition 10.17(1), a value at or below `x`.** Let `0 < x < 1`. On the clean record
of `n` draws some valid rule at level `δ` lies at or below `x` exactly when `(1 − x)^n ≤ δ`. -/
theorem clean_at_most_iff {n : ℕ} (x δ : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∃ U : (Fin n → Bool) → ℝ, ValidRule δ U ∧ U (fun _ => false) ≤ x) ↔ (1 - x) ^ n ≤ δ := by
  sorry

/-- **Proposition 10.17(1), the counts.** For `0 < u₀ < 1` and `0 < δ < 1`, `(1 − u₀)^n < δ` exactly when
`n ≥ ⌊ln δ / ln(1 − u₀)⌋ + 1`. -/
theorem clean_count_iff (u0 δ : ℝ) (hu : 0 < u0) (hu1 : u0 < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    (1 - u0) ^ n < δ ↔ ⌊Real.log δ / Real.log (1 - u0)⌋₊ + 1 ≤ n := by
  sorry

/-- **Proposition 10.17(1), the counts for a value at most `x`.** For `0 < x < 1` and `0 < δ < 1`, `(1 − x)^n ≤ δ`
exactly when `n ≥ ⌈ln δ / ln(1 − x)⌉`. -/
theorem clean_count_le_iff (x δ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (n : ℕ) :
    (1 - x) ^ n ≤ δ ↔ ⌈Real.log δ / Real.log (1 - x)⌉₊ ≤ n := by
  sorry

/-- **Proposition 10.17(2), the uniform mixture on a clean record.** `∫₀¹ (1 − q)^n dq = 1/(n + 1)`; so the uniform
mixture of the likelihood ratios `((1 − q)/(1 − x))^n` is `1/((n + 1)(1 − x)^n)` on a clean record of `n`, and it
exceeds `1/δ` at `u₀ < 1` exactly when `(1 − u₀)^n < δ/(n + 1)`. -/
theorem mixture_clean (n : ℕ) (u0 δ : ℝ) (hu1 : u0 < 1) (hδ : 0 < δ) :
    (∫ q in (0 : ℝ)..1, (1 - q) ^ n) = 1 / (n + 1) ∧
      (∫ q in (0 : ℝ)..1, ((1 - q) / (1 - u0)) ^ n) = 1 / ((n + 1) * (1 - u0) ^ n) ∧
      (1 / δ < 1 / ((n + 1) * (1 - u0) ^ n) ↔ (1 - u0) ^ n < δ / (n + 1)) := by
  sorry

/-- **Proposition 10.17(3), the screen.** If each unit of live exposure is charged at least `r > 0` and the units cost
at most `B`, they number at most `⌊B/r⌋`; so a record that reaches `N` from `E₀` held draws, at most `P` from plants and
at most `K` draws a unit has `N ≤ E₀ + P + K·⌊B/r⌋`. -/
theorem afford_screen (E0 P K N y : ℕ) (r B : ℝ) (hr : 0 < r) (hcost : r * y ≤ B) (hreach : N ≤ E0 + P + K * y) :
    N ≤ E0 + P + K * ⌊B / r⌋₊ := by
  sorry

/-- **Proposition 10.17(3), the charges before the record.** With `K > 0`, a record that reaches `N` from `y` units of
live exposure needs `y ≥ ⌈(N − E₀ − P)/K⌉`, so charges of at least `r·⌈(N − E₀ − P)/K⌉` before it, for `r ≥ 0`. -/
theorem afford_charge (E0 P K N : ℕ) (y : ℕ) (r : ℝ) (hK : 0 < K) (hr : 0 ≤ r) (hreach : N ≤ E0 + P + K * y) :
    ⌈((N : ℝ) - E0 - P) / K⌉₊ ≤ y ∧ r * ⌈((N : ℝ) - E0 - P) / K⌉₊ ≤ r * y := by
  sorry

set_option maxRecDepth 200000 in
/-- **Proposition 10.17's worked numbers (`examples/design_screens.py`, part A).** With `u₀ = δ_c = 1/1000`, the
clean count is `6,905`: `(999/1000)^6905 < 1/1000 ≤ (999/1000)^6904`; the uniform-mixture sequence needs `16,618`:
`(999/1000)^16618 < (1/1000)/16619` and not at `16,617`. With `u₀ = 10⁻⁵` at the share `1/288,000`, the count is
`1,257,066`, stated on integers: `(99999/100000)^n < 1/288000` exactly when `99999^n·288000 < 100000^n`
(`pow_ratio_lt`, `pow_ratio_le`). At a charge of `1/1000` a unit, `9/1000` pays for `9` units and the `6,905` units' charges sum to
`6.905`; at `10⁻⁵` a unit it pays for `900`. The screen: `0 + 1·9 = 9 < 6,905`, `6,896 + 1·9 = 6,905` and
`0 + 800·9 = 7,200 ≥ 6,905`. -/
theorem worked_afford :
    ((999 : ℝ) / 1000) ^ 6905 < 1 / 1000 ∧ (1 : ℝ) / 1000 ≤ ((999 : ℝ) / 1000) ^ 6904 ∧
      ((999 : ℝ) / 1000) ^ 16618 < 1 / 16619000 ∧ (1 : ℝ) / 16618000 ≤ ((999 : ℝ) / 1000) ^ 16617 ∧
      99999 ^ 1257066 * 288000 < 100000 ^ 1257066 ∧ 100000 ^ 1257065 ≤ 99999 ^ 1257065 * 288000 ∧
      ⌊(9 / 1000 : ℝ) / (1 / 1000)⌋₊ = 9 ∧ (6905 : ℝ) * (1 / 1000) = 6905 / 1000 ∧
      ⌊(9 / 1000 : ℝ) / (1 / 100000)⌋₊ = 900 ∧
      0 + 1 * 9 < 6905 ∧ 6896 + 1 * 9 = 6905 ∧ 6905 ≤ 0 + 800 * 9 := by
  sorry

/-! ## O. Proposition S10.3, findings by rank among honest controls -/

section Ranks

variable {n : ℕ}

/-- **Proposition S10.3(1), the rank is uniform.** The configuration (item `0`) and `n` honest controls have ranks
given by a permutation `σ` of `Fin (n + 1)` (item ↦ rank), drawn with law `w`; exchangeable statistics with no ties
make the law unchanged when the items are relabeled (`w (σ * π) = w σ`). Then every rank `r` is the configuration's
with chance exactly `1/(n + 1)`. -/
theorem rank_uniform (w : Equiv.Perm (Fin (n + 1)) → ℝ) (hw1 : ∑ σ, w σ = 1)
    (hexch : ∀ σ π, w (σ * π) = w σ) (r : Fin (n + 1)) :
    ∑ σ, (if σ 0 = r then w σ else 0) = 1 / (n + 1) := by
  sorry

/-- **Proposition S10.3(1), rules that read the ranks.** A rule that finds against the configuration when its rank lies
in a set `R` does so wrongly with chance `|R|/(n + 1)`: `1/(n + 1)` when it must exceed every control (`R` the top
rank), `j/(n + 1)` for the top `j`; and if that chance is positive it is at least `1/(n + 1)`. -/
theorem rank_rule (w : Equiv.Perm (Fin (n + 1)) → ℝ) (hw1 : ∑ σ, w σ = 1)
    (hexch : ∀ σ π, w (σ * π) = w σ) (R : Finset (Fin (n + 1))) :
    ∑ σ, (if σ 0 ∈ R then w σ else 0) = R.card / (n + 1) ∧
      (0 < ∑ σ, (if σ 0 ∈ R then w σ else 0) → 1 / (n + 1) ≤ ∑ σ, (if σ 0 ∈ R then w σ else 0)) := by
  sorry

/-- **Proposition S10.3(2), many trials.** On a finite space, if each of `J` trials finds wrongly with chance at most
`1/(n + 1)`, at least one does with chance at most `J/(n + 1)`, whatever the dependence; and for `ε > 0` that is at most
`ε` exactly when `n ≥ J/ε − 1`. -/
theorem rank_trials {Ω : Type} [Fintype Ω] {J : ℕ} (P : Ω → ℝ) (hP0 : ∀ ω, 0 ≤ P ω)
    (wrong : Fin J → Ω → Prop) [∀ j, DecidablePred (wrong j)]
    (hj : ∀ j, ∑ ω, (if wrong j ω then P ω else 0) ≤ 1 / (n + 1)) (ε : ℝ) (hε : 0 < ε) :
    ∑ ω, (if ∃ j, wrong j ω then P ω else 0) ≤ J / (n + 1) ∧
      ((J : ℝ) / (n + 1) ≤ ε ↔ (J : ℝ) / ε - 1 ≤ n) := by
  sorry

/-- **Proposition S10.3(3), the law of the largest of `n` uniforms.** Under the law of `n` independent uniforms on
`[0, 1]` (the volume of the unit cube, which is `1`), all of them lie below `1 − t` with chance `(1 − t)^n` (for
`0 ≤ t ≤ 1`; `ofReal` reads a negative length as `0`): the chance that a fresh honest configuration is found against, `1 − F(M)`, exceeds `t` with chance
`(1 − t)^n`. -/
theorem uniform_max_law (t : ℝ) :
    MeasureTheory.volume (Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) 1) = 1 ∧
      MeasureTheory.volume (Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) (1 - t)) =
        ENNReal.ofReal (1 - t) ^ n := by
  sorry

end Ranks

/-! ## P. The worked rounds of the least-hazard rule (Section 10 and Table 14.1) -/

section WorkedRoutes

/-- **Three numbers, the worked rounds (Section 10, `examples/guarantee_routes.py`, part 3).** One party, unit demand,
`m = γ = 1`, `ῑ = 0.4`, `λ = 0.1`, no own hazard: `H_λ(e) = 0.4e + 0.1(1 − e)`, the least plan refuses (`e = 0`), with
`H* = 0.1`, `a* = 0` and `O* = 0.1`. Two parties, `m = 1`, `γ = 1`, `ῑ = 1/2`, shares `1` and `1/5`, own hazards `0`
and `1/2` inside and none outside: the plan `(1, 0)` is least, with `H* = a* = 1/2` and `O* = 1/5`, so
`H* − a* ≠ O*`. -/
theorem worked_three_numbers :
    Rule.LeastPlan 1 1 (4 / 10) (fun _ : Fin 1 => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) ∧
      riskHazard 1 1 (4 / 10) (fun _ : Fin 1 => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) =
        1 / 10 ∧
      1 * (4 / 10) * topSum 1 (fun _ : Fin 1 => (0 : ℝ)) + ∑ _p : Fin 1, (0 : ℝ) * 0 = 0 ∧
      Rule.LeastPlan 1 1 (1 / 2) ![1, 1 / 5] ![0, 1 / 2] (fun _ => 0) (fun _ => 1) ![1, 0] ∧
      riskHazard 1 1 (1 / 2) ![1, 1 / 5] ![0, 1 / 2] (fun _ => 0) (fun _ => 1) ![1, 0] = 1 / 2 ∧
      1 * (1 / 2) * topSum 1 (![1, 0] : Fin 2 → ℝ) + ∑ p, ![0, 1 / 2] p * ![1, 0] p = 1 / 2 ∧
      topSum 1 (fun p => 1 * ![1, 1 / 5] p * (1 - ![1, 0] p)) +
        ∑ p, ![1, 1 / 5] p * (0 : ℝ) * (1 - ![1, 0] p) = 1 / 5 := by
  sorry

/-- **Table 14.1, term 1: a least plan can refuse a party with no own hazard inside (`examples/guarantee_routes.py`,
part 4).** Demands `(1, 1)`, `m = n = 2`, `γ = 1/10`, `ῑ = 1/5`, outside shares `1` and `1/10`, outside hazards `0` and
`1/100`, no own hazard inside: `H_λ(e) = 111/1000 − (2/25)·e₁ + (9/1000)·e₂` on the box, so `(1, 0)` is the only least
plan; its charge is `1/50`, and the common cap at that allotment, `(1/50)/(2·(1/10)(1/5)) = 1/2`, would serve the
second party `1/2`. -/
theorem least_refuses_zero_own :
    (∀ e : Fin 2 → ℝ, riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] (fun _ => 0) ![0, 1 / 100] (fun _ => 1) e =
        111 / 1000 - 2 / 25 * e 0 + 9 / 1000 * e 1) ∧
      (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) → e ≠ ![1, 0] →
        riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] (fun _ => 0) ![0, 1 / 100] (fun _ => 1) ![1, 0] <
          riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] (fun _ => 0) ![0, 1 / 100] (fun _ => 1) e) ∧
      (1 / 10 : ℝ) * (1 / 5) * topSum 2 (![1, 0] : Fin 2 → ℝ) + ∑ p : Fin 2, (0 : ℝ) * ![1, 0] p = 1 / 50 ∧
      (1 / 50 : ℝ) / ((1 / 10) * (1 / 5) * 2 + 0) = 1 / 2 := by
  sorry

/-- **A breached outside share, the worked round (step 1 of the round; `examples/guarantee_routes.py`, part 6).**
`m = 1`, `γ = ῑ = 1/10`, records `0` and `1/1000`, outside hazards `0` and `1/100`, demands `(1, 1)`, the second share
taken at `1` after its bound fails (the first stays `1/2`): closing (the plan `(1, 0)`) leaves `H_λ = 11/100`, while the
plan `(10/11, 10/11)` has inside charge `1/100`, the allotment fixed, and `H_λ = 1/50`. -/
theorem worked_revert :
    riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) ![1, 0] = 11 / 100 ∧
      riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1)
        (fun _ => 10 / 11) = 1 / 50 ∧
      (1 / 10 : ℝ) * (1 / 10) * topSum 1 (fun _ : Fin 2 => (10 / 11 : ℝ)) +
        ∑ p, ![0, 1 / 1000] p * (10 / 11 : ℝ) = 1 / 100 := by
  sorry

end WorkedRoutes

end

end Veil.Guarantee2
