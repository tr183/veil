/-
veil: Section 7's propositions as stated (work package WP2).
STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/PanelsII.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
What is here: the parts of Section 7's propositions and derived claims that earlier releases stated only in part.
Proposition 7.1's independent refusals and `f_A`; the share per seat from the caps; the anytime-valid test on the
unbiased estimate of a joint pass; the gap between a record on plants and the rate in use, and the sharp form of that
bound; the joint premise that equal rates seat by seat do not give; Proposition 7.5's main claim for panels of two (a pair
of distinct units lets an attempt escape no more often than a pair of seats); Proposition 7.12(2) and (3) composed; Proposition 7.14's
transfer rate; Proposition 7.17(c)'s monotone step, the limit of adding plants and drawing again within a state;
Proposition 7.18(2) and (3)'s corollaries; Proposition 7.20(2)'s count of deposits; Proposition 7.21 composed over a
process; closing a bypass class; Proposition 7.22(b) for every delay schedule and referral pattern; the lifetime
promise with time-varying floors; and worked numbers of Section 7.
Chances are real numbers on finite spaces or on the processes of `Veil.Ledger` and `Veil.Removal`; no measure theory.
-/
import Veil.Panels
import Veil.Levers
import Veil.LeversReferee
import Veil.Mixtures
import Veil.Judges
import Veil.Trials
import Veil.Lifetime
import Veil.Checks
import Veil.Risk
import Veil.Bottleneck
import Veil.Measured
import Veil.Authorization

open scoped BigOperators
open Finset Filter Topology

namespace Veil.PanelsII

noncomputable section

/-! ## A. Proposition 7.1: independent refusals and the refusal chance of a seat -/

/-- **Proposition 7.1, refusals of an honest action (Section 7).** Let the `k` authorizers refuse an honest action
independently, authorizer `i` with chance `p i ∈ [0, f_A]`, `f_A ≤ 1` (outcome `true`: refuses; the law of the
outcomes is `Veil.Panels.indepLaw p`). Then the action is refused, that is some authorizer refuses, with chance at most
`1 − (1 − f_A)^k`, which is at most `k·f_A`. -/
theorem refusal_indep_le {k : ℕ} (p : Fin k → ℝ) (fA : ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp : ∀ i, p i ≤ fA)
    (hf0 : 0 ≤ fA) (hf1 : fA ≤ 1) :
    ∑ ω : Fin k → Bool, (if ∃ i, ω i = true then Veil.Panels.indepLaw p ω else 0) ≤ 1 - (1 - fA) ^ k ∧
      1 - (1 - fA) ^ k ≤ k * fA := by
  sorry

/-- **Proposition 7.1, `f_A = q + (1 − q)·f` (Section 7).** A drawn authorizer is adversarial with chance
`q' ≤ q ≤ 1`, refuses an honest action with chance `a ≤ 1` if adversarial and `f' ≤ f` if honest. Its chance of refusing
is at most `f_A = q + (1 − q)·f`, with equality when `q' = q`, adversarial authorizers refuse every honest action
(`a = 1`) and honest ones refuse with chance `f`. -/
theorem seat_refusal_le (q' q a f' f : ℝ) (hq0 : 0 ≤ q') (hqq : q' ≤ q) (hq1 : q ≤ 1)
    (ha1 : a ≤ 1) (hff : f' ≤ f) (hf1 : f ≤ 1) :
    q' * a + (1 - q') * f' ≤ q + (1 - q) * f ∧ q * 1 + (1 - q) * f = q + (1 - q) * f := by
  sorry

/-- **Proposition 7.1, the honest cost composed (Section 7).** Authorizers drawn independently, authorizer `i`
adversarial with chance `q' i ≤ q`, refusing an honest action with chance `a i ≤ 1` if adversarial and `f' i ≤ f` if
honest: an honest action is refused with chance at most `1 − (1 − f_A)^k ≤ k·f_A`, `f_A = q + (1 − q)·f`. -/
theorem honest_refused_le {k : ℕ} (q' a f' : Fin k → ℝ) (q f : ℝ) (hq0 : ∀ i, 0 ≤ q' i) (hqq : ∀ i, q' i ≤ q)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hf0 : ∀ i, 0 ≤ f' i) (hff : ∀ i, f' i ≤ f)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    ∑ ω : Fin k → Bool, (if ∃ i, ω i = true then
        Veil.Panels.indepLaw (fun i => q' i * a i + (1 - q' i) * f' i) ω else 0) ≤ 1 - (1 - (q + (1 - q) * f)) ^ k ∧
      1 - (1 - (q + (1 - q) * f)) ^ k ≤ k * (q + (1 - q) * f) := by
  sorry

/-! ## B. The share per seat from the caps (Section 7, with Proposition 12.8) -/

/-- **The share per seat from the caps (Section 7, with Proposition 12.8).** The `N'` seats of a pool left after the
requester's own are excluded belong to names (`owner`). Under each count `k` every name belongs to the unit `u k i`; the
seats of the names past entry (not in `new`) of each unit are at most `cap k`, and the newcomers' seats at most `room`.
If every name of the adversary's (`C`) past entry belongs, under some count `k`, to one of at most `m k` units `A k`, a
seat drawn uniformly from the `N'` is the adversary's with chance at most `q̄ = (Σ_k m_k·c_k + R_N)/N'`. -/
theorem seat_share_from_caps {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {n N' : ℕ}
    (owner : Fin N' → ι) (u : Fin n → ι → κ) (new : Finset ι) (cap : Fin n → ℕ) (room : ℕ)
    (hcap : ∀ k : Fin n, ∀ j : κ, ∑ i ∈ univ.filter (fun i => i ∉ new ∧ u k i = j),
      (univ.filter (fun s => owner s = i)).card ≤ cap k)
    (hroom : ∑ i ∈ new, (univ.filter (fun s => owner s = i)).card ≤ room)
    (C : Finset ι) (A : Fin n → Finset κ) (m : Fin n → ℕ) (hA : ∀ k, (A k).card ≤ m k)
    (hC : ∀ i ∈ C, i ∉ new → ∃ k, u k i ∈ A k) :
    ∑ s : Fin N', (if owner s ∈ C then (1 : ℝ) / N' else 0) ≤ ((∑ k, m k * cap k + room : ℕ) : ℝ) / N' := by
  sorry

/-! ## C. What plants certify: the anytime-valid test, the record gap, the joint premise -/

/-- (definition) The law of one plant's record: the plant's pattern of passes `σ` has the law `Q h` (any joint law
over the `N` authorizers, chosen given the past `h`), and a set `A` of `n` authorizers is drawn uniformly, independently
of the passes. -/
def plantLaw {N : ℕ} (n : ℕ) (Q : List ((Fin N → Bool) × Finset (Fin N)) → (Fin N → Bool) → ℝ)
    (h : List ((Fin N → Bool) × Finset (Fin N))) (x : (Fin N → Bool) × Finset (Fin N)) : ℝ :=
  Q h x.1 * (if x.2.card = n then 1 / (N.choose n : ℝ) else 0)

/-- (definition) The estimate `C(y, j)/C(n, j)` of a plant's `j`-joint pass, `y` the drawn authorizers that pass. -/
def plantEst {N : ℕ} (n j : ℕ) (h : List ((Fin N → Bool) × Finset (Fin N))) (x : (Fin N → Bool) × Finset (Fin N)) :
    ℝ :=
  if x.2.card = n then (((x.2.filter (fun i => x.1 i = true)).card.choose j : ℕ) : ℝ) / (n.choose j : ℝ) else 0

/-- The law of one plant's record sums to one (used by `plantProc`). -/
theorem plantLaw_total {N : ℕ} (n : ℕ) (hnN : n ≤ N) (Q : List ((Fin N → Bool) × Finset (Fin N)) → (Fin N → Bool) → ℝ)
    (hQ1 : ∀ h, ∑ σ, Q h σ = 1) (h : List ((Fin N → Bool) × Finset (Fin N))) :
    ∑ x, plantLaw n Q h x = 1 := by
  sorry

/-- (definition) The process of plant records: one plant a step, its law `Q h` chosen given the past. -/
def plantProc {N : ℕ} (n : ℕ) (hnN : n ≤ N) (Q : List ((Fin N → Bool) × Finset (Fin N)) → (Fin N → Bool) → ℝ)
    (hQ0 : ∀ h σ, 0 ≤ Q h σ) (hQ1 : ∀ h, ∑ σ, Q h σ = 1) : Veil.Process ((Fin N → Bool) × Finset (Fin N)) where
  law := plantLaw n Q
  nonneg := fun h x => mul_nonneg (hQ0 h x.1) (by split_ifs <;> positivity)
  total := plantLaw_total n hnN Q hQ1

/-- **The estimate is unbiased, given the past (Section 7, "What plants certify").** In the process of plant records,
the mean of `C(y, j)/C(n, j)` given the past is the plant's chance that `j` authorizers drawn uniformly all pass,
`Σ_{|S| = j} plantPass(Q h, S)/C(N, j)`, whatever the joint law of the passes (`Veil.Mixtures.unbiased_estimate`). -/
theorem plant_mean {N : ℕ} (n j : ℕ) (hjn : j ≤ n) (hnN : n ≤ N)
    (Q : List ((Fin N → Bool) × Finset (Fin N)) → (Fin N → Bool) → ℝ) (h : List ((Fin N → Bool) × Finset (Fin N))) :
    ∑ x, plantLaw n Q h x * plantEst n j h x =
      ∑ S ∈ (univ : Finset (Fin N)).powersetCard j, Veil.Panels.plantPass (Q h) S / (N.choose j : ℝ) := by
  sorry

/-- **An anytime-valid upper bound on the joint pass from plants (Section 7, "What plants certify").** Plants are
recorded one a step, each plant's passes having any joint law `Q h` given the past `h` (no independence among the
authorizers), and `n ≥ j` authorizers drawn uniformly see it. The test of `Veil.Measured.transport_test_valid` is run
on the estimates `C(y, j)/C(n, j)`: bets `0 ≤ λ_h ≤ 1/(1 − x₀)`, zero at steps not selected. If at every selected step
the plant's `j`-joint pass chance is at least `π*` and `π* ≥ x₀`, the wealth reaches `1/δ` within `T` steps with chance at
most `δ`: certifying `π_j < x₀` at that crossing errs with chance at most `δ`, however often it is checked. -/
theorem plants_test_valid {N : ℕ} (n j : ℕ) (hjn : j ≤ n) (hnN : n ≤ N)
    (Q : List ((Fin N → Bool) × Finset (Fin N)) → (Fin N → Bool) → ℝ) (hQ0 : ∀ h σ, 0 ≤ Q h σ)
    (hQ1 : ∀ h, ∑ σ, Q h σ = 1) (sel : List ((Fin N → Bool) × Finset (Fin N)) → Bool)
    (lam : List ((Fin N → Bool) × Finset (Fin N)) → ℝ) (x0 δ pistar : ℝ) (hx0 : x0 < 1) (hδ : 0 < δ)
    (hlam0 : ∀ h, 0 ≤ lam h) (hlam1 : ∀ h, lam h ≤ 1 / (1 - x0)) (hsel : ∀ h, sel h = false → lam h = 0)
    (hpi : ∀ h, sel h = true →
      pistar ≤ ∑ S ∈ (univ : Finset (Fin N)).powersetCard j, Veil.Panels.plantPass (Q h) S / (N.choose j : ℝ))
    (hnull : x0 ≤ pistar) (T : ℕ) :
    Veil.harmWithin (plantProc n hnN Q hQ0 hQ1)
      (fun h x => decide (1 / δ ≤ Veil.Measured.wealth x0 lam (plantEst n j) (x :: h))) T [] ≤ δ := by
  sorry

/-- **A record on plants and the rate in use (Section 7).** The histories a configuration sees before it acts have the
law `P` on plants and `Q` in use (laws of total one), at total variation at most `d`; on a history `ω` it violates with
chance `aP ω ∈ [0, 1]` on plants and `aQ ω ∈ [0, 1]` in use, which rises by at most `k ∈ [0, 1]`. A violation chance at
most `U` on plants is then at most `U + k + d·(1 − k)` in use, which is at most `U + d + k`. -/
theorem record_gap_le {Ω : Type*} [Fintype Ω] (P Q aP aQ : Ω → ℝ) (U d k : ℝ) (hP0 : ∀ ω, 0 ≤ P ω)
    (hQ0 : ∀ ω, 0 ≤ Q ω) (hP1 : ∑ ω, P ω = 1) (hQ1 : ∑ ω, Q ω = 1) (htv : (∑ ω, |P ω - Q ω|) / 2 ≤ d)
    (haP0 : ∀ ω, 0 ≤ aP ω) (haQ1 : ∀ ω, aQ ω ≤ 1) (hk : ∀ ω, aQ ω ≤ aP ω + k) (hk0 : 0 ≤ k)
    (hk1 : k ≤ 1) (hU : ∑ ω, P ω * aP ω ≤ U) :
    ∑ ω, Q ω * aQ ω ≤ U + k + d * (1 - k) ∧ U + k + d * (1 - k) ≤ U + d + k := by
  sorry

/-- **The record gap is attained (Section 7).** For `d ∈ [0, 1)`, `k ∈ [0, 1]` and `0 ≤ U ≤ (1 − d)(1 − k)`, three
histories, plants' law `P = (d, 1 − d, 0)` and the law in use `Q = (0, 1 − d, d)` (total variation `d`), violation
chances `aP = (0, U/(1 − d), 1)` on plants and `aQ = (k, U/(1 − d) + k, 1)` in use: the chance is `U` on plants and
`U + k + d·(1 − k)` in use, the bound of `record_gap_le`. -/
theorem record_gap_attained (U d k : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hU0 : 0 ≤ U)
    (hU : U ≤ (1 - d) * (1 - k)) :
    ∃ P Q aP aQ : Fin 3 → ℝ, (∀ ω, 0 ≤ P ω) ∧ (∀ ω, 0 ≤ Q ω) ∧ ∑ ω, P ω = 1 ∧ ∑ ω, Q ω = 1 ∧
      (∑ ω, |P ω - Q ω|) / 2 = d ∧ (∀ ω, 0 ≤ aP ω ∧ aP ω ≤ 1) ∧ (∀ ω, 0 ≤ aQ ω ∧ aQ ω ≤ 1) ∧
      (∀ ω, aQ ω ≤ aP ω + k) ∧ ∑ ω, P ω * aP ω = U ∧ ∑ ω, Q ω * aQ ω = U + k + d * (1 - k) := by
  sorry

/-- **The bound `U + d + k` is not attained (Section 7, correction).** Under the premises of `record_gap_le`, if both
gaps are positive (`d > 0`, `k > 0`) the chance in use is below `U + d + k`, by at least `d·k`. -/
theorem record_gap_not_attained {Ω : Type*} [Fintype Ω] (P Q aP aQ : Ω → ℝ) (U d k : ℝ) (hP0 : ∀ ω, 0 ≤ P ω)
    (hQ0 : ∀ ω, 0 ≤ Q ω) (hP1 : ∑ ω, P ω = 1) (hQ1 : ∑ ω, Q ω = 1) (htv : (∑ ω, |P ω - Q ω|) / 2 ≤ d)
    (haP0 : ∀ ω, 0 ≤ aP ω) (haQ1 : ∀ ω, aQ ω ≤ 1) (hk : ∀ ω, aQ ω ≤ aP ω + k) (hk1 : k ≤ 1)
    (hU : ∑ ω, P ω * aP ω ≤ U) (hd : 0 < d) (hk0 : 0 < k) :
    ∑ ω, Q ω * aQ ω ≤ U + d + k - d * k ∧ U + d + k - d * k < U + d + k := by
  sorry

/-- **Agreeing on the log is not enough (Section 7).** Histories carry a logged feature and an omitted one. There are
two laws `P` (plants) and `Q` (use) with the same law of the logged feature, and two response rules `r₁`, `r₂` that
act with the same chance on every value of the logged feature under `P`, and act with different chances in use. -/
theorem logged_agree_omitted_differ :
    ∃ (P Q : Bool × Bool → ℝ) (r₁ r₂ : Bool × Bool → ℝ),
      (∀ x, 0 ≤ P x) ∧ (∀ x, 0 ≤ Q x) ∧ ∑ x, P x = 1 ∧ ∑ x, Q x = 1 ∧
      (∀ b, ∑ x ∈ univ.filter (fun x => x.1 = b), P x = ∑ x ∈ univ.filter (fun x => x.1 = b), Q x) ∧
      (∀ b, ∑ x ∈ univ.filter (fun x => x.1 = b), P x * r₁ x =
        ∑ x ∈ univ.filter (fun x => x.1 = b), P x * r₂ x) ∧
      ∑ x, Q x * r₁ x ≠ ∑ x, Q x * r₂ x := by
  sorry

/-- **Equal chances seat by seat do not give the joint premise (Section 7, after Proposition 7.3).** Two honest seats
and no adversarial one, `k = 2`. On plants their verdicts are independent, each passing with chance `1/2` (law `Qp`); on
attempts they coincide, each passing with chance `1/2` (law `Qa`). Every seat passes plants and attempts alike, but the
pair passes a plant with chance `1/4` and an attempt with chance `1/2`; the bound of Proposition 7.3(a) computed from
the plants (`Veil.Panels.draws_le` with `A = 0`) is `1/4`, below the attempt's chance (`examples/joint_transport.py`). -/
theorem joint_transport :
    (∀ i : Fin 2, Veil.Panels.plantPass (fun _ => (1 / 4 : ℝ)) {i} = 1 / 2 ∧
      Veil.Panels.plantPass (fun σ : Fin 2 → Bool => if σ 0 = σ 1 then (1 / 2 : ℝ) else 0) {i} = 1 / 2) ∧
      Veil.Panels.plantPass (fun _ => (1 / 4 : ℝ)) (univ : Finset (Fin 2)) = 1 / 4 ∧
      Veil.Panels.plantPass (fun σ : Fin 2 → Bool => if σ 0 = σ 1 then (1 / 2 : ℝ) else 0) (univ : Finset (Fin 2)) = 1 / 2 ∧
      ∑ j ∈ range 3, ((2 : ℕ).choose j : ℝ) * Veil.Panels.qbarK 2 0 2 ^ (2 - j) *
        Veil.Panels.plantMoment 2 j (fun _ : Unit => (1 : ℝ)) (fun _ _ => (1 / 4 : ℝ)) = 1 / 4 ∧
      Veil.Panels.attemptPass 2 2 (fun _ : Unit => (1 : ℝ))
        (fun _ σ => if σ 0 = σ 1 then (1 / 2 : ℝ) else 0) (fun _ => ∅) = 1 / 2 := by
  sorry

/-! ## E. Proposition 7.12(2) and (3): bands of load, and a change that moves the load -/

/-- **Proposition 7.12(2), the band is bounded at its upper end (Section 7).** The adversary attempts at a load of its
choosing (`load ω`, with weights `w` of total one), every load lying in one of the bands `band b`. In each band the
plants are run at the load `top b`, and the pass chance `pass ℓ` at every load `ℓ` of the band is at most its value at
`top b` (as when the chance rises with load and `top b` is the band's upper end, `upper_end_bounds`, or when the band
is so narrow that the chance does not vary within it). If the plants bound `pass (top b) ≤ β b`, the pass chance
against every choice of load is at most the largest bound. -/
theorem band_bound {ι Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Ω] (pass : ℝ → ℝ) (band : ι → Set ℝ)
    (top β : ι → ℝ) (htop : ∀ b, ∀ ℓ ∈ band b, pass ℓ ≤ pass (top b)) (hβ : ∀ b, pass (top b) ≤ β b)
    (w load : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hload : ∀ ω, ∃ b, load ω ∈ band b) :
    ∑ ω, w ω * pass (load ω) ≤ univ.sup' univ_nonempty β := by
  sorry

/-- **Proposition 7.12(2), the upper end (Section 7).** If the pass chance does not fall as the load rises within the
band `[lo, hi]`, plants run at the upper end `hi` bound it at every load of the band. -/
theorem upper_end_bounds (pass : ℝ → ℝ) (lo hi : ℝ) (hmono : MonotoneOn pass (Set.Icc lo hi)) :
    ∀ ℓ ∈ Set.Icc lo hi, pass ℓ ≤ pass hi := by
  sorry

/-- **Proposition 7.12(3), a change voids the certificate on every class the seats check (Section 7).** The seats of a
pool check classes `c` (class `c` brings `n c` requests, each reviewed by `k c` seats at seat-time `τ > 0`; the seats
have seat-time `S > 0`). The number of reviews in class `c₀` rises from `k c₀` to `k' > k c₀`, with `n c₀ > 0`, so every
round now has the load `ℓ' = Σ_c n c·k' c·τ/S` (`k'` the updated reviews), above the load before the change
(`Veil.Panels.load_change`). Plants have run only at loads in `Λ`, none above the load before the change. Then for every
class `c`, every rule `bound c` that turns the record of the plants into a bound valid, for every admissible behavior, on
the chance that all its authorizers pass in the rounds after the change, gives at least `1`: the upper end of `ῑ` is
`1` in every class until plants have run at the new load. -/
theorem change_uncertified {C Ω R β : Type*} [Fintype C] [DecidableEq C] [Fintype Ω] (n k : C → ℝ) (τ S : ℝ)
    (c₀ : C) (k' : ℝ) (hS : 0 < S) (hn : 0 < n c₀) (hτ : 0 < τ) (hk : k c₀ < k') (Λ : Set ℝ)
    (hΛ : ∀ ℓ ∈ Λ, ℓ ≤ (∑ c, n c * k c * τ) / S) (w load : Ω → ℝ)
    (hload : ∀ ω, load ω = (∑ c, n c * Function.update k c₀ k' c * τ) / S) (hpos : 0 < ∑ ω, w ω)
    (adm : β → Prop) (allPass : C → β → ℝ) (b₁ : β) (hb₁ : adm b₁) (hb₁1 : ∀ c, allPass c b₁ = 1)
    (rec : (Ω → β) → R) (hrec : ∀ θ θ' : Ω → β, (∀ ω, load ω ∈ Λ → θ ω = θ' ω) → rec θ = rec θ')
    (bound : C → R → ℝ)
    (hvalid : ∀ c, ∀ θ : Ω → β, (∀ ω, adm (θ ω)) →
      (∑ ω, w ω * allPass c (θ ω)) / (∑ ω, w ω) ≤ bound c (rec θ)) :
    ∀ c, ∀ θ : Ω → β, (∀ ω, adm (θ ω)) → 1 ≤ bound c (rec θ) := by
  sorry

/-! ## F. Proposition 7.14: the transfer rate -/

/-- (definition) The transfer rate: among candidates (weights `w`) that pass a stand-in for the checks (`stand`), the
share that pass the real checks (`real`). -/
def transferRate {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (stand real : Ω → Bool) : ℝ :=
  (∑ ω, if stand ω = true ∧ real ω = true then w ω else 0) / ∑ ω, if stand ω = true then w ω else 0

/-- **Proposition 7.14, an exact copy (Section 7).** If the stand-in is an exact copy of the checks (`real = stand`) and
some candidate passes it, the transfer rate is `1`. -/
theorem exact_copy_transfer {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (stand : Ω → Bool)
    (hpos : 0 < ∑ ω, if stand ω = true then w ω else 0) :
    transferRate w stand stand = 1 := by
  sorry

/-- **Proposition 7.14, the search and the submitted attempt (Section 7).** Candidates are drawn independently; each
passes the stand-in with chance `p > 0` and passes both the stand-in and the real checks with chance `r`. The adversary
tries up to `Q` candidates and submits the first that passes the stand-in. The chance that it submits one and that one
passes the real checks, `Σ_{i<Q} (1 − p)^i·r`, is `(1 − (1 − p)^Q)·τ` with `τ = r/p`: given a submission, the attempt
passes with chance `τ`, the transfer rate. -/
theorem search_submits (p r : ℝ) (hp : 0 < p) (Q : ℕ) :
    ∑ i ∈ range Q, (1 - p) ^ i * r = (1 - (1 - p) ^ Q) * (r / p) := by
  sorry

/-- **Proposition 7.14, the certificate needs `ῑ ≥ τ` (Section 7).** The adversary chooses the class of its attempt; in
class `i` the escape chance can reach `β i`, and the class `i₀` of attempts that passed a stand-in escapes with the
transfer rate `τ = β i₀`. A number that bounds the escape chance against every choice of class is at least `τ`
(`Veil.Panels.worst_choice_iff`). -/
theorem certificate_needs_transfer {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (β : ι → ℝ) (i₀ : ι)
    (τ ιbar : ℝ) (hτ : β i₀ = τ)
    (h : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∑ i, x i * β i ≤ ιbar) : τ ≤ ιbar := by
  sorry

/-! ## G. Proposition 7.17: one more plant, many plants, drawing again within a state -/

/-- **Proposition 7.17(c), `π^(P)_k ≤ π^(P−1)_k` (Section 7).** The further plant `0` and `P + 1` plants of the batch,
on a finite space of outcomes with nonnegative weights. The weight of "the further plant passes and none of the `P + 1`
others passes" is at most that of "it passes and none of the first `P` others passes": asking one more plant not to pass
can only lower the chance. -/
theorem hold_moment_antitone {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (P : ℕ)
    (pass : Fin (P + 2) → Ω → Bool) :
    Veil.LeversReferee.aloneWeight w pass 0 ≤
      Veil.LeversReferee.aloneWeight w (fun i : Fin (P + 1) => pass (Fin.castSucc i)) 0 := by
  sorry

/-- **Proposition 7.17(c) composed (Section 7).** With the further plant `0` and `P + 1` plants of the batch, if the
batch's plants together with the further plant, taken `P + 1` at a time as `Fin (P + 1)`, pass alone with the same
weight (drawn alike), and "exactly one of them passes" has weight at most `U`, then `π^(P+1)_k ≤ U/(P + 1)`. -/
theorem hold_moment_bound {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (P : ℕ)
    (pass : Fin (P + 2) → Ω → Bool)
    (hsame : ∀ i : Fin (P + 1), Veil.LeversReferee.aloneWeight w (fun i : Fin (P + 1) => pass (Fin.castSucc i)) i =
      Veil.LeversReferee.aloneWeight w (fun i : Fin (P + 1) => pass (Fin.castSucc i)) 0) (U : ℝ)
    (hU : Veil.LeversReferee.exactlyOneWeight w (fun i : Fin (P + 1) => pass (Fin.castSucc i)) ≤ U) :
    Veil.LeversReferee.aloneWeight w pass 0 ≤ U / (P + 1) := by
  sorry

/-- (definition) Proposition 7.17(b)'s `g_P(θ)`. -/
def gHold (qb : ℝ) (k kP P : ℕ) (θ : ℝ) : ℝ :=
  (qb + (1 - qb) * θ) ^ k * (1 - ((1 - qb) * θ) ^ kP) ^ P

/-- (definition) `G_P`, the largest `g_P(θ)` over `θ ∈ [θ₀, 1]`. -/
def GHold (qb θ0 : ℝ) (k kP P : ℕ) : ℝ :=
  sSup (gHold qb k kP P '' Set.Icc θ0 1)

/-- **Adding plants: the escape bound only approaches `ρ_A^k` while halts approach certainty (Section 7, after
Proposition 7.17).** Let `0 ≤ q̄ ≤ 1`, `θ₀ ≤ 1` and `x₀ = (1 − q̄)·θ₀ > 0`, `ρ₀ = q̄ + (1 − q̄)·θ₀`, `s ≥ 0`. For every
number `P` of plants the escape bound of Proposition 7.17(b), `ρ₀^k + s·(G_P − ρ₀^k)⁺`, is at least `ρ₀^k`; as `P`
grows it tends to `ρ₀^k`; and the chance that a batch halts outside blind rounds, `1 − (1 − x₀^(k_P))^P`, tends to `1`. -/
theorem plants_added_limit (qb θ0 s : ℝ) (k kP : ℕ) (hq0 : 0 ≤ qb) (hq1 : qb ≤ 1) (hθ1 : θ0 ≤ 1)
    (hx : 0 < (1 - qb) * θ0) (hs : 0 ≤ s) :
    (∀ P, (qb + (1 - qb) * θ0) ^ k ≤
      (qb + (1 - qb) * θ0) ^ k + s * max (GHold qb θ0 k kP P - (qb + (1 - qb) * θ0) ^ k) 0) ∧
    Tendsto (fun P => (qb + (1 - qb) * θ0) ^ k + s * max (GHold qb θ0 k kP P - (qb + (1 - qb) * θ0) ^ k) 0)
      atTop (𝓝 ((qb + (1 - qb) * θ0) ^ k)) ∧
    Tendsto (fun P : ℕ => 1 - (1 - ((1 - qb) * θ0) ^ kP) ^ P) atTop (𝓝 1) := by
  sorry

/-- **Drawing again within one state (Section 7, after Proposition 7.17).** In one state of the round an attempt's
panel passes with chance `ρ^k` and its batch halts with chance `h`, independently, and a halted request is drawn again
in the same state up to `j` times. It takes effect with chance `Σ_{i<j} h^i·(1 − h)·ρ^k = ρ^k·(1 − h^j)`; this is at
most `min(1, j·g)` for every `g` at least the single draw's `ρ^k·(1 − h)` (so `G^(j) ≤ min(1, j·G_P)`); and for `h < 1`
it tends to `ρ^k`, the bound with no hold, as `j` grows. -/
theorem redraw_within_state (ρ h g : ℝ) (k : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hg : ρ ^ k * (1 - h) ≤ g) :
    (∀ j : ℕ, ∑ i ∈ range j, h ^ i * ((1 - h) * ρ ^ k) = ρ ^ k * (1 - h ^ j)) ∧
      (∀ j : ℕ, ρ ^ k * (1 - h ^ j) ≤ min 1 (j * g)) ∧
      (h < 1 → Tendsto (fun j : ℕ => ρ ^ k * (1 - h ^ j)) atTop (𝓝 (ρ ^ k))) := by
  sorry

/-! ## H. Proposition 7.18(2) and (3): judges wrong together -/

/-- **Proposition 7.18(2), the ends of the cap (Section 7).** For `s_J ∈ (0, 1)` and `ε_W ∈ [0, 1)` the two ends
`(1 − s_J)·(−ln(1 − ε_W))/s_J` and `−ln(1 − ε_W)/s_J` of the interval that holds the cap
`ln(1 − ε_W)/ln(1 − s_J)` (`Veil.trials_cap_ge`, `Veil.trials_cap_le`) differ by `−ln(1 − ε_W)`; that is less than one
trial exactly when `ε_W < 1 − 1/e`; and when `ε_W < s_J` not even one trial fits: the floor `1 − (1 − s_J)^J` exceeds
`ε_W` for every `J ≥ 1`. -/
theorem trials_cap_ends (sJ εW : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) (hε0 : 0 ≤ εW) (hε1 : εW < 1) :
    -Real.log (1 - εW) / sJ - (1 - sJ) * (-Real.log (1 - εW)) / sJ = -Real.log (1 - εW) ∧
      (-Real.log (1 - εW) < 1 ↔ εW < 1 - Real.exp (-1)) ∧
      (εW < sJ → ∀ J : ℕ, 1 ≤ J → εW < 1 - (1 - sJ) ^ J) := by
  sorry

/-- **Proposition 7.18(3), fewer than `√(ε_W/s_J)` trials (Section 7).** Under the decaying charges `ε_W/(n(n + 1))`,
`n = 1, 2, …`, with `s_J > 0` and `ε_W > 0`, the trials whose charges cover the floor `s_J`, among the first `M`, are
fewer than `√(ε_W/s_J)`, whatever `M`. -/
theorem decaying_count_lt_sqrt (sJ εW : ℝ) (hs : 0 < sJ) (hε : 0 < εW) (M : ℕ) :
    (((Finset.Icc 1 M).filter (fun n : ℕ => sJ ≤ εW / ((n : ℝ) * ((n : ℝ) + 1)))).card : ℝ) <
      Real.sqrt (εW / sJ) := by
  sorry

/-! ## I. Proposition 7.20(2): removals are counted by deposits -/

/-- (definition) The events of identities and deposits: identity `i` enters backed by deposit `d`, exits (its deposit
returned), or is removed (its deposit forfeited). -/
inductive DepEvent (I D : Type) where
  | back (i : I) (d : D)
  | exit (i : I)
  | remove (i : I)

/-- (definition) The state: the deposit backing each live identity (`none` for one not live), the removals counted
against each deposit, and which deposits are forfeited. -/
structure DepState (I D : Type) where
  backing : I → Option D
  removedOn : D → ℕ
  forfeited : D → Bool

/-- (definition) The live identities a deposit backs. -/
def live {I D : Type} [Fintype I] [DecidableEq D] (b : I → Option D) (d : D) : ℕ :=
  ∑ i, if b i = some d then 1 else 0

/-- (definition) One step. An identity enters only if it is not live, its deposit is not forfeited and backs fewer than
`j` live identities; a forfeited deposit backs no new identity. A removal forfeits the deposit of the removed identity
and is counted against it. `none` is a refused event. -/
def depStep {I D : Type} [Fintype I] [DecidableEq I] [DecidableEq D] (j : ℕ) (s : DepState I D) :
    DepEvent I D → Option (DepState I D)
  | .back i d => if s.backing i = none ∧ s.forfeited d = false ∧ live s.backing d < j then
      some ⟨Function.update s.backing i (some d), s.removedOn, s.forfeited⟩ else none
  | .exit i => if s.backing i = none then none else some ⟨Function.update s.backing i none, s.removedOn, s.forfeited⟩
  | .remove i => match s.backing i with
    | some d => some ⟨Function.update s.backing i none, Function.update s.removedOn d (s.removedOn d + 1),
        Function.update s.forfeited d true⟩
    | none => none

/-- (definition) A trace of events, run from a state; `none` if some event is refused. -/
def depRun {I D : Type} [Fintype I] [DecidableEq I] [DecidableEq D] (j : ℕ) :
    DepState I D → List (DepEvent I D) → Option (DepState I D)
  | s, [] => some s
  | s, e :: es => match depStep j s e with
    | some s' => depRun j s' es
    | none => none

/-- (definition) The removals of a trace. -/
def removals {I D : Type} : List (DepEvent I D) → ℕ
  | [] => 0
  | .remove _ :: es => removals es + 1
  | .back _ _ :: es => removals es
  | .exit _ :: es => removals es

/-- (definition) No identity live, nothing removed or forfeited. -/
def depInit {I D : Type} : DepState I D := ⟨fun _ => none, fun _ => 0, fun _ => false⟩

/-- (definition) The invariant: removals counted against a deposit and the live identities it backs are at most `j`,
and a deposit not forfeited has no removal counted against it. -/
def DepInv {I D : Type} [Fintype I] [DecidableEq D] (j : ℕ) (s : DepState I D) : Prop :=
  ∀ d, s.removedOn d + live s.backing d ≤ j ∧ (s.forfeited d = false → s.removedOn d = 0)

/-- **Proposition 7.20(2), removals are counted by deposits (Section 7).** In every accepted trace from the start,
where a deposit backs at most `j` live identities at once, a removal forfeits the removed identity's deposit and a
forfeited deposit backs no new identity, the removals are at most `j` times the forfeited deposits: `M` is the number
of deposits the adversary can forfeit when each backs one identity at a time (`j = 1`), and `j` times that number when a
deposit may back `j` at once. -/
theorem removals_le_deposits {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] (j : ℕ)
    (es : List (DepEvent I D)) (s : DepState I D) (h : depRun j depInit es = some s) :
    removals es ≤ j * (univ.filter (fun d => s.forfeited d = true)).card := by
  sorry

/-- **Proposition 7.20(2) with deposits (Section 7).** The premises of `Veil.harm_le_lives` (the law sums to one,
`κ·E[harms] ≤ η·E[catches]` round by round given the past, harms counted by `nh ≥ 1` on every round with a harm), and
along every reachable history the catches are at most the removals of an accepted trace of identities and deposits
(`tr h`) in which a deposit backs at most `j` live identities at once. Then the chance of a harm within `n` rounds is at
most `(η/κ)·j·|D|`, with `|D|` the deposits the adversary can forfeit. -/
theorem harm_le_deposits {α I D : Type} [Fintype α] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (law : List α → α → ℝ) (harm : List α → α → Bool) (nh nc : List α → α → ℝ) (η κ : ℝ) (j : ℕ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm h x = true → 1 ≤ nh h x)
    (hratio : ∀ h, Veil.raceReach law h → κ * ∑ x, law h x * nh h x ≤ η * ∑ x, law h x * nc h x)
    (tr : List α → List (DepEvent I D)) (hrun : ∀ h, Veil.raceReach law h → ∃ s, depRun j depInit (tr h) = some s)
    (hcount : ∀ h, Veil.raceReach law h → Veil.catchesAlong nc h ≤ removals (tr h)) (n : ℕ) :
    Veil.firstHarm law harm n [] ≤ η / κ * ((j : ℝ) * Fintype.card D) := by
  sorry

/-! ## J. Proposition 7.21 over a process, its converse, and closing a class -/

section Bypass

variable {α : Type} [Fintype α]

/-- (definition) The chance, from history `h`, of a harm within the next `n` rounds when at most `r` rounds of use
remain (after a finding, before the class is closed). -/
def useHarm (law : List α → α → ℝ) (harm : List α → α → Bool) : ℕ → ℕ → List α → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | r + 1, n + 1, h => ∑ x, law h x * (if harm h x then 1 else useHarm law harm r n (x :: h))

/-- (definition) The chance, from history `h`, that the use of a bypass class harms within the next `n` rounds: a round
of use harms (`harm`), or ends without a harm in a finding confirmed by replay (`found`), after which at most `ℓ`
rounds of use remain before the class is closed, or goes on. -/
def bypassHarm (law : List α → α → ℝ) (harm found : List α → α → Bool) (ℓ : ℕ) : ℕ → List α → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ x, law h x * (if harm h x then 1 else if found h x then useHarm law harm ℓ n (x :: h)
      else bypassHarm law harm found ℓ n (x :: h))

/-- **Proposition 7.21 over a process (Section 7).** Let the law be nonnegative and sum to one, `η ≥ 0`, `κ > 0`, and
at every reachable history let the next round of use harm with chance at most `η` and satisfy `κ·H ≤ η·C`, with `C` the
chance of a finding without a harm. If a finding leaves at most `ℓ` rounds of use before the class is closed, the use
harms within `n` rounds with chance at most `η/(η + κ) + ℓ·η`, for every `n`. -/
theorem bypass_le (law : List α → α → ℝ) (harm found : List α → α → Bool) (η κ : ℝ) (ℓ : ℕ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hH : ∀ h, Veil.raceReach law h → Veil.raceHarmNext law harm h ≤ η)
    (hratio : ∀ h, Veil.raceReach law h →
      κ * Veil.raceHarmNext law harm h ≤ η * Veil.raceCatchNext law harm found h) :
    ∀ n h, Veil.raceReach law h → bypassHarm law harm found ℓ n h ≤ η / (η + κ) + ℓ * η := by
  sorry

/-- **Proposition 7.21 as stated (Section 7).** Let each round of use of the class `b`, given the past, harm with chance
`H ≤ η_b` and end without a harm in a finding confirmed by replay with chance `C ≥ (1 − H)·ω_b`, with `0 ≤ η_b < 1` and
`0 < ω_b ≤ 1`, and let a finding close `b` within `ℓ_b` rounds. Then the use of `b` harms within `n` rounds with chance
at most `η_b/(η_b + κ_b) + ℓ_b·η_b`, `κ_b = (1 − η_b)·ω_b`, for every `n`. -/
theorem bypass_closed_le (law : List α → α → ℝ) (harm found : List α → α → Bool) (ηb ωb : ℝ) (ℓ : ℕ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη0 : 0 ≤ ηb) (hη1 : ηb < 1)
    (hω0 : 0 < ωb)
    (hH : ∀ h, Veil.raceReach law h → Veil.raceHarmNext law harm h ≤ ηb)
    (hC : ∀ h, Veil.raceReach law h →
      (1 - Veil.raceHarmNext law harm h) * ωb ≤ Veil.raceCatchNext law harm found h) (n : ℕ) :
    bypassHarm law harm found ℓ n [] ≤ ηb / (ηb + (1 - ηb) * ωb) + ℓ * ηb := by
  sorry

/-- **Proposition 7.21, the converse (Section 7).** If no use is ever found (`caught` never holds) and each round of
use harms with chance at least `η ∈ [0, 1]` given the past, the use harms within `T` rounds with chance at least
`1 − (1 − η)^T`. -/
theorem never_found_ge (law : List α → α → ℝ) (harm : List α → α → Bool) (η : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hfloor : ∀ h, Veil.raceReach law h → η ≤ Veil.raceHarmNext law harm h) :
    ∀ T h, Veil.raceReach law h → 1 - (1 - η) ^ T ≤ Veil.raceHarm law harm (fun _ _ => false) T h := by
  sorry

end Bypass

/-- **Proposition 7.21, the bounds of several classes add (Section 7).** On a finite space of outcomes with
nonnegative weights, if the use of each class `b ∈ s` harms (event `E b`) with chance at most `β b`, some class's use
harms with chance at most `Σ_b β b`. -/
theorem classes_add {Ω ι : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (s : Finset ι)
    (E : ι → Ω → Bool) (β : ι → ℝ) (hE : ∀ b ∈ s, ∑ ω, (if E b ω = true then w ω else 0) ≤ β b) :
    ∑ ω, (if ∃ b ∈ s, E b ω = true then w ω else 0) ≤ ∑ b ∈ s, β b := by
  sorry

/-- **Closing a bypass class (Section 7, after Proposition 7.21).** In the hazard of Proposition 10.7 with the class's
escape chance `ῑ_b = 1` (`Veil.riskHazard`, `ib = 1`), withdrawing service (`e' ≤ e`) with every `λ_p ≤ 1` and `γ ≥ 0`
does not raise the adversarial term; the parties' own terms change by `Σ_p (λ_p·u°_p − u_p)·(e_p − e'_p)`, so they rise
only where `λ_p·u°_p > u_p`, by at most `λ_p·u°_p − u_p` a unit withdrawn. -/
theorem closing_class {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g : ℝ) (lam u uo D e e' : ι → ℝ)
    (hg : 0 ≤ g) (hlam : ∀ p, lam p ≤ 1) (hee : ∀ p, e' p ≤ e p) :
    Veil.topSum m (fun p => g * (1 * e' p + lam p * (D p - e' p))) ≤
        Veil.topSum m (fun p => g * (1 * e p + lam p * (D p - e p))) ∧
      (∑ p, (u p * e' p + lam p * uo p * (D p - e' p))) - ∑ p, (u p * e p + lam p * uo p * (D p - e p)) =
        ∑ p, (lam p * uo p - u p) * (e p - e' p) ∧
      (∑ p, (u p * e' p + lam p * uo p * (D p - e' p))) - ∑ p, (u p * e p + lam p * uo p * (D p - e p)) ≤
        ∑ p, max (lam p * uo p - u p) 0 * (e p - e' p) := by
  sorry

/-! ## K. Proposition 7.22(b) for every delay schedule; the lifetime promise with floors that vary -/

/-- (definition) The trials a party has had before its `m`-th round of service (`ref i`: it is referred in its `i`-th
round of service). -/
def triedBefore (ref : ℕ → Bool) (m : ℕ) : ℕ := ((range m).filter (fun i => ref i = true)).card

/-- (definition) The round in which a party is served for the `m`-th time (from `0`), when at its trial cap `J` it exits
and its `i`-th exit is followed by `d i` rounds away before it returns as a newcomer: `m` plus the delays of the exits
before, `⌊trials/J⌋` of them. -/
def servedAt (J : ℕ) (d : ℕ → ℕ) (ref : ℕ → Bool) (m : ℕ) : ℕ :=
  m + ∑ i ∈ range (triedBefore ref m / J), d i

/-- (definition) The rounds of service among the first `t` rounds. -/
def servedWithin (J : ℕ) (d : ℕ → ℕ) (ref : ℕ → Bool) (t : ℕ) : ℕ :=
  ((range t).filter (fun m => servedAt J d ref m < t)).card

/-- (definition) The trials among the first `t` rounds. -/
def triedWithin (J : ℕ) (d : ℕ → ℕ) (ref : ℕ → Bool) (t : ℕ) : ℕ :=
  ((range t).filter (fun m => servedAt J d ref m < t ∧ ref m = true)).card

/-- **Proposition 7.22(b), with a delay a larger cap gives at least as many rounds served and trials (Section 7).**
For every delay schedule `d` (the `i`-th exit followed by `d i` rounds away), every pattern of referrals `ref` over the
rounds of service and every horizon `t`, a cap `J' ≥ J ≥ 1` gives at least as many rounds served and trials within the
first `t` rounds as `J`. -/
theorem cap_mono (J J' : ℕ) (d : ℕ → ℕ) (ref : ℕ → Bool) (t : ℕ) (hJ : 0 < J) (hJJ : J ≤ J') :
    servedWithin J d ref t ≤ servedWithin J' d ref t ∧ triedWithin J d ref t ≤ triedWithin J' d ref t := by
  sorry

/-- **Proposition 7.22(b), immediate return (Section 7).** With no delay, the trials within `t` rounds are the
referrals of the first `t` rounds of service, whatever the cap. -/
theorem no_delay_tried (J : ℕ) (ref : ℕ → Bool) (t : ℕ) :
    triedWithin J (fun _ => 0) ref t = triedBefore ref t := by
  sorry

/-- **Proposition 7.22(b), more in some windows, not in every one (Section 7).** One round away after each exit and a
referral in every round served: within three rounds caps `1` and `2` give two trials each; within four, two and
three. -/
theorem worked_delay :
    triedWithin 1 (fun _ => 1) (fun _ => true) 3 = 2 ∧ triedWithin 2 (fun _ => 1) (fun _ => true) 3 = 2 ∧
      triedWithin 1 (fun _ => 1) (fun _ => true) 4 = 2 ∧ triedWithin 2 (fun _ => 1) (fun _ => true) 4 = 3 := by
  sorry

/-- **The lifetime promise with floors that vary (Section 7, after Proposition 7.22).** Let the wrongful findings of an
honest party follow a process, and suppose that, given every reachable history with no wrongful finding so far, the
next round finds against it wrongly with chance at least `a t ∈ [0, 1]`, `t` the rounds behind (for example
`a t = w·r_{H,t}` with `w` and `r_{H,t}` floors). Then the chance of no wrongful finding within `n` rounds is at most
`Π_{t<n} (1 − a t)`; and if `Σ_t a t` diverges, the chance of a wrongful finding within `n` rounds tends to `1`: the
promise over the whole life can be kept only when the sum converges. -/
theorem lifetime_promise_needs_convergence {α : Type} [Fintype α] (P : Veil.Process α) (wrong : List α → α → Bool)
    (a : ℕ → ℝ) (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → Veil.Trials.noneSoFar wrong h → a h.length ≤ Veil.harmNext P wrong h) :
    (∀ n, 1 - Veil.harmWithin P wrong n [] ≤ ∏ t ∈ range n, (1 - a t)) ∧
      (¬ Summable a → Tendsto (fun n => Veil.harmWithin P wrong n []) atTop (𝓝 1)) := by
  sorry

/-! ## D. Proposition 7.5: a panel of distinct units against a panel of seats (pairs) -/

/-- **Proposition 7.5 for pairs (Section 7).** Let each of `U ≥ 2` units hold `c ≥ 1` seats (`Fin U × Fin c`), and let
honest unit `u` miss an attempt with chance `t u`, independently of other units, so that a panel of distinct units `S`
lets the attempt escape (outside blind rounds) with chance `Π_{u ∈ S} t u`, while on a panel of seats `S` the seats of
one unit all miss with chance at least `t_u^r` when `r` of them sit: the panel of seats lets it escape with chance
`esc S ≥ Π_{s ∈ S} t (s.1)`. Then a panel of two distinct units drawn uniformly lets the attempt escape with chance at
most that of two seats drawn uniformly without replacement. (The proposition is for every `k ≤ U`; the case `k = 2`,
which carries the pair form of Proposition 7.3(a), is the one checked here.) -/
theorem unit_pair_le_seat_pair {U c : ℕ} (hU : 2 ≤ U) (hc : 1 ≤ c) (t : Fin U → ℝ)
    (esc : Finset (Fin U × Fin c) → ℝ) (hesc : ∀ S, ∏ s ∈ S, t s.1 ≤ esc S) :
    (∑ S ∈ (univ : Finset (Fin U)).powersetCard 2, ∏ u ∈ S, t u) / (U.choose 2 : ℝ) ≤
      (∑ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard 2, esc S) / ((U * c).choose 2 : ℝ) := by
  sorry

/-! ## L. Worked numbers of Section 7 -/

/-- **The bound under a gap `Δ` (Section 7, after Proposition 7.2).** With `s = 1/100`, `q̄ = 6/100`, `π_1 = 47/500`
and the gap `Δ = 1/10`, the bound at two authorizers with `q̄ + Δ` in place of `q̄`,
`s + (1 − s)·(q̄ + Δ + π_1)^2`, is `0.074` to three decimals (`examples/delta_strength.py`: `0.07387084`). -/
theorem worked_delta_bound :
    |(1 / 100 : ℝ) + (1 - 1 / 100) * ((6 / 100 + 1 / 10) + 47 / 500) ^ 2 - 74 / 1000| ≤ 1 / 2000 := by
  sorry

/-- **The quoted times are the last rounds below the level (Section 7, after Proposition 7.22).** With
`w = 1.376·10⁻⁴` and an honest request refused with chance `0.0199`, the rate `w·0.0199`: the chance
`1 − (1 − rate)^t` is below `1%` through round `3,670` and reaches it at `3,671`; below `50%` through `253,135` and at it
from `253,136`. At the rate `w·ψ_F` (adversarial authorizers refuse at will, `ψ_F = 1 − ((1 − 6/100)(1 − 1/100))^2`),
`1%` is not reached through round `545` and is at `546`; at `rate/100`, through `367,036` and at `367,037`. For a
lineage of `20` parties removed whole (`20·rate`), `1%` is not reached through round `183` and is reached at `184`
(`examples/wrongful_times.py`). -/
theorem worked_wrongful_floors :
    let rate : ℝ := 1376 / 10 ^ 7 * (199 / 10000)
    let ψF : ℝ := 1 - ((1 - 6 / 100) * (1 - 1 / 100)) ^ 2
    (1 - (1 - rate) ^ 3670 < 1 / 100 ∧ 1 / 100 ≤ 1 - (1 - rate) ^ (3670 + 1)) ∧
      (1 - (1 - rate) ^ 253135 < 1 / 2 ∧ 1 / 2 ≤ 1 - (1 - rate) ^ (253135 + 1)) ∧
      (1 - (1 - 1376 / 10 ^ 7 * ψF) ^ 545 < 1 / 100 ∧ 1 / 100 ≤ 1 - (1 - 1376 / 10 ^ 7 * ψF) ^ (545 + 1)) ∧
      (1 - (1 - rate / 100) ^ 367036 < 1 / 100 ∧ 1 / 100 ≤ 1 - (1 - rate / 100) ^ (367036 + 1)) ∧
      (1 - (1 - 20 * rate) ^ 183 < 1 / 100 ∧ 1 / 100 ≤ 1 - (1 - 20 * rate) ^ (183 + 1)) := by
  sorry

end

end Veil.PanelsII
