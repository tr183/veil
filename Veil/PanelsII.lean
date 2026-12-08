/-
veil: Section 7's propositions as stated (work package WP2). PROOFS, 5 December 2026.
The definitions and statements are those of statements/PanelsII_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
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

/-- (helper) The law of independent draws sums to one. -/
theorem indepLaw_total {k : ℕ} (p : Fin k → ℝ) : ∑ ω, Veil.Panels.indepLaw p ω = 1 := by
  unfold Veil.Panels.indepLaw
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b = true then p i else 1 - p i)]
  simp

/-- (helper) The chance that some draw comes out `true` is one minus the product of the chances that each is `false`. -/
theorem indepLaw_some {k : ℕ} (p : Fin k → ℝ) :
    ∑ ω : Fin k → Bool, (if ∃ i, ω i = true then Veil.Panels.indepLaw p ω else 0) = 1 - ∏ i, (1 - p i) := by
  have hsplit : ∀ ω : Fin k → Bool, (if ∃ i, ω i = true then Veil.Panels.indepLaw p ω else 0) =
      Veil.Panels.indepLaw p ω - (if (fun _ => false) = ω then Veil.Panels.indepLaw p ω else 0) := by
    intro ω
    by_cases h : ∃ i, ω i = true
    · have hne : (fun _ => false) ≠ ω := by
        rintro rfl
        obtain ⟨i, hi⟩ := h
        simp at hi
      rw [if_pos h, if_neg hne, sub_zero]
    · have he : (fun _ => false) = ω := by
        funext i
        push_neg at h
        simpa using h i
      rw [if_neg h, if_pos he, sub_self]
  rw [Finset.sum_congr rfl fun ω _ => hsplit ω, Finset.sum_sub_distrib, indepLaw_total, Finset.sum_ite_eq]
  simp [Veil.Panels.indepLaw]

/-- **Proposition 7.1, refusals of an honest action (Section 7).** Let the `k` authorizers refuse an honest action
independently, authorizer `i` with chance `p i ∈ [0, f_A]`, `f_A ≤ 1` (outcome `true`: refuses; the law of the
outcomes is `Veil.Panels.indepLaw p`). Then the action is refused, that is some authorizer refuses, with chance at most
`1 − (1 − f_A)^k`, which is at most `k·f_A`. -/
theorem refusal_indep_le {k : ℕ} (p : Fin k → ℝ) (fA : ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp : ∀ i, p i ≤ fA)
    (hf0 : 0 ≤ fA) (hf1 : fA ≤ 1) :
    ∑ ω : Fin k → Bool, (if ∃ i, ω i = true then Veil.Panels.indepLaw p ω else 0) ≤ 1 - (1 - fA) ^ k ∧
      1 - (1 - fA) ^ k ≤ k * fA := by
  refine ⟨?_, honest_refusal_le fA hf0 hf1 k⟩
  rw [indepLaw_some]
  have h : ∏ _i : Fin k, (1 - fA) ≤ ∏ i, (1 - p i) :=
    Finset.prod_le_prod₀ (fun i _ => by linarith) (fun i _ => by linarith [hp i])
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  linarith

/-- **Proposition 7.1, `f_A = q + (1 − q)·f` (Section 7).** A drawn authorizer is adversarial with chance
`q' ≤ q ≤ 1`, refuses an honest action with chance `a ≤ 1` if adversarial and `f' ≤ f` if honest. Its chance of refusing
is at most `f_A = q + (1 − q)·f`, with equality when `q' = q`, adversarial authorizers refuse every honest action
(`a = 1`) and honest ones refuse with chance `f`. -/
theorem seat_refusal_le (q' q a f' f : ℝ) (hq0 : 0 ≤ q') (hqq : q' ≤ q) (hq1 : q ≤ 1)
    (ha1 : a ≤ 1) (hff : f' ≤ f) (hf1 : f ≤ 1) :
    q' * a + (1 - q') * f' ≤ q + (1 - q) * f ∧ q * 1 + (1 - q) * f = q + (1 - q) * f := by
  refine ⟨?_, by ring⟩
  have h1 : q' * a ≤ q' := by nlinarith
  have h2 : (1 - q') * f' ≤ (1 - q') * f := mul_le_mul_of_nonneg_left hff (by linarith)
  nlinarith

/-- **Proposition 7.1, the honest cost composed (Section 7).** Authorizers drawn independently, authorizer `i`
adversarial with chance `q' i ≤ q`, refusing an honest action with chance `a i ≤ 1` if adversarial and `f' i ≤ f` if
honest: an honest action is refused with chance at most `1 − (1 − f_A)^k ≤ k·f_A`, `f_A = q + (1 − q)·f`. -/
theorem honest_refused_le {k : ℕ} (q' a f' : Fin k → ℝ) (q f : ℝ) (hq0 : ∀ i, 0 ≤ q' i) (hqq : ∀ i, q' i ≤ q)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hf0 : ∀ i, 0 ≤ f' i) (hff : ∀ i, f' i ≤ f)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    ∑ ω : Fin k → Bool, (if ∃ i, ω i = true then
        Veil.Panels.indepLaw (fun i => q' i * a i + (1 - q' i) * f' i) ω else 0) ≤ 1 - (1 - (q + (1 - q) * f)) ^ k ∧
      1 - (1 - (q + (1 - q) * f)) ^ k ≤ k * (q + (1 - q) * f) := by
  have hqi1 : ∀ i, q' i ≤ 1 := fun i => le_trans (hqq i) hq1
  apply refusal_indep_le
  · intro i
    have := mul_nonneg (hq0 i) (ha0 i)
    have := mul_nonneg (sub_nonneg.2 (hqi1 i)) (hf0 i)
    linarith
  · intro i
    exact (seat_refusal_le (q' i) q (a i) (f' i) f (hq0 i) (hqq i) hq1 (ha1 i) (hff i) hf1).1
  · nlinarith
  · nlinarith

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
  have hseats := Veil.seats_le u (fun i => (univ.filter (fun s => owner s = i)).card) new cap room hcap hroom C A m
    hA hC
  have hcard : (univ.filter (fun s => owner s ∈ C)).card =
      ∑ i ∈ C, (univ.filter (fun s => owner s = i)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := owner) (t := C) (fun s hs => by simpa using hs)]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hi, h⟩
  have h1 := Veil.Panels.seat_draw_share N' (univ.filter (fun s => owner s ∈ C))
    ((∑ k, m k * cap k + room : ℕ) : ℝ) (by rw [hcard]; exact_mod_cast hseats)
  have e : ∀ s : Fin N', (if s ∈ univ.filter (fun s => owner s ∈ C) then (1 : ℝ) / N' else 0) =
      (if owner s ∈ C then (1 : ℝ) / N' else 0) := fun s => by simp
  simpa only [e] using h1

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

/-- (helper) Sets of a given size, as a filter of all sets. -/
theorem filter_card_eq {N : ℕ} (n : ℕ) :
    (univ : Finset (Finset (Fin N))).filter (fun A => A.card = n) = (univ : Finset (Fin N)).powersetCard n := by
  ext A
  simp [Finset.mem_powersetCard]

/-- The law of one plant's record sums to one (used by `plantProc`). -/
theorem plantLaw_total {N : ℕ} (n : ℕ) (hnN : n ≤ N) (Q : List ((Fin N → Bool) × Finset (Fin N)) → (Fin N → Bool) → ℝ)
    (hQ1 : ∀ h, ∑ σ, Q h σ = 1) (h : List ((Fin N → Bool) × Finset (Fin N))) :
    ∑ x, plantLaw n Q h x = 1 := by
  have hC : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hnN).ne'
  unfold plantLaw
  rw [Fintype.sum_prod_type]
  have hin : ∀ σ, ∑ A : Finset (Fin N), Q h σ * (if A.card = n then 1 / (N.choose n : ℝ) else 0) = Q h σ := by
    intro σ
    rw [← Finset.mul_sum, ← Finset.sum_filter, filter_card_eq, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self hC, mul_one]
  rw [Finset.sum_congr rfl fun σ _ => hin σ, hQ1 h]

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
  have hu := Veil.Mixtures.unbiased_estimate N n j hjn hnN (Q h)
  have e1 : ∑ x, plantLaw n Q h x * plantEst n j h x =
      ∑ A ∈ (univ : Finset (Fin N)).powersetCard n, ∑ σ, Q h σ *
        (((A.filter (fun i => σ i = true)).card.choose j : ℝ) / (n.choose j)) / (N.choose n) := by
    unfold plantLaw plantEst
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← filter_card_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs with hA
    · refine Finset.sum_congr rfl fun σ _ => ?_
      push_cast
      ring
    · simp
  rw [e1, hu]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold Veil.Panels.plantPass
  rw [Finset.sum_div]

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
  have hnj : (0 : ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjn
  apply Veil.Measured.transport_test_valid (plantProc n hnN Q hQ0 hQ1) sel lam (plantEst n j) x0 δ pistar hx0 hδ
  · intro h x
    unfold plantEst
    split_ifs <;> positivity
  · intro h x
    unfold plantEst
    split_ifs with hA
    · rw [div_le_one hnj]
      have hy : (x.2.filter (fun i => x.1 i = true)).card ≤ n := hA ▸ Finset.card_filter_le _ _
      exact_mod_cast Nat.choose_le_choose j hy
    · norm_num
  · exact hlam0
  · exact hlam1
  · exact hsel
  · intro h _ hs
    have := plant_mean n j hjn hnN Q h
    change pistar ≤ ∑ x, plantLaw n Q h x * plantEst n j h x
    rw [this]
    exact hpi h hs
  · exact hnull

/-- (helper) For `f ∈ [0, M]` and two laws `P`, `Q` of the same total, `Σ (Q − P)·f ≤ M·TV(P, Q)`. -/
theorem tv_mul_le {Ω : Type*} [Fintype Ω] (P Q f : Ω → ℝ) (M : ℝ) (hPQ : ∑ ω, P ω = ∑ ω, Q ω)
    (hf0 : ∀ ω, 0 ≤ f ω) (hfM : ∀ ω, f ω ≤ M) :
    ∑ ω, (Q ω - P ω) * f ω ≤ M * ((∑ ω, |P ω - Q ω|) / 2) := by
  have key : ∀ ω, (Q ω - P ω) * f ω ≤ M * ((|P ω - Q ω| + (Q ω - P ω)) / 2) := by
    intro ω
    rcases le_total (P ω) (Q ω) with h | h
    · rw [abs_of_nonpos (by linarith)]
      nlinarith [hf0 ω, hfM ω]
    · rw [abs_of_nonneg (by linarith)]
      nlinarith [hf0 ω]
  calc ∑ ω, (Q ω - P ω) * f ω ≤ ∑ ω, M * ((|P ω - Q ω| + (Q ω - P ω)) / 2) := Finset.sum_le_sum fun ω _ => key ω
    _ = M * ((∑ ω, |P ω - Q ω| + (∑ ω, Q ω - ∑ ω, P ω)) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = M * ((∑ ω, |P ω - Q ω|) / 2) := by rw [hPQ, sub_self, add_zero]

/-- **A record on plants and the rate in use (Section 7).** The histories a configuration sees before it acts have the
law `P` on plants and `Q` in use (laws of total one), at total variation at most `d`; on a history `ω` it violates with
chance `aP ω ∈ [0, 1]` on plants and `aQ ω ∈ [0, 1]` in use, which rises by at most `k ∈ [0, 1]`. A violation chance at
most `U` on plants is then at most `U + k + d·(1 − k)` in use, which is at most `U + d + k`. -/
theorem record_gap_le {Ω : Type*} [Fintype Ω] (P Q aP aQ : Ω → ℝ) (U d k : ℝ) (hP0 : ∀ ω, 0 ≤ P ω)
    (hQ0 : ∀ ω, 0 ≤ Q ω) (hP1 : ∑ ω, P ω = 1) (hQ1 : ∑ ω, Q ω = 1) (htv : (∑ ω, |P ω - Q ω|) / 2 ≤ d)
    (haP0 : ∀ ω, 0 ≤ aP ω) (haQ1 : ∀ ω, aQ ω ≤ 1) (hk : ∀ ω, aQ ω ≤ aP ω + k) (hk0 : 0 ≤ k)
    (hk1 : k ≤ 1) (hU : ∑ ω, P ω * aP ω ≤ U) :
    ∑ ω, Q ω * aQ ω ≤ U + k + d * (1 - k) ∧ U + k + d * (1 - k) ≤ U + d + k := by
  have hd0 : 0 ≤ d := le_trans (div_nonneg (Finset.sum_nonneg fun ω _ => abs_nonneg _) (by norm_num)) htv
  refine ⟨?_, by nlinarith⟩
  set g : Ω → ℝ := fun ω => min 1 (aP ω + k) with hg
  have hQg : ∑ ω, Q ω * aQ ω ≤ ∑ ω, Q ω * g ω :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (le_min (haQ1 ω) (hk ω)) (hQ0 ω)
  have e : ∀ ω, Q ω * g ω = P ω * g ω + (Q ω - P ω) * (g ω - k) + k * (Q ω - P ω) := fun ω => by ring
  have hPg : ∑ ω, P ω * g ω ≤ U + k := by
    calc ∑ ω, P ω * g ω ≤ ∑ ω, P ω * (aP ω + k) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hP0 ω)
      _ = ∑ ω, P ω * aP ω + k * ∑ ω, P ω := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ U + k := by rw [hP1]; linarith
  have htv' := tv_mul_le P Q (fun ω => g ω - k) (1 - k) (by rw [hP1, hQ1])
    (fun ω => by simp only [hg]; exact sub_nonneg.2 (le_min hk1 (by linarith [haP0 ω])))
    (fun ω => by simp only [hg]; linarith [min_le_left 1 (aP ω + k)])
  have hsum : ∑ ω, Q ω * g ω = ∑ ω, P ω * g ω + ∑ ω, (Q ω - P ω) * (g ω - k) := by
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hP1, hQ1, sub_self, mul_zero, add_zero]
  have h3 : (1 - k) * ((∑ ω, |P ω - Q ω|) / 2) ≤ (1 - k) * d := mul_le_mul_of_nonneg_left htv (by linarith)
  nlinarith

/-- **The record gap is attained (Section 7).** For `d ∈ [0, 1)`, `k ∈ [0, 1]` and `0 ≤ U ≤ (1 − d)(1 − k)`, three
histories, plants' law `P = (d, 1 − d, 0)` and the law in use `Q = (0, 1 − d, d)` (total variation `d`), violation
chances `aP = (0, U/(1 − d), 1)` on plants and `aQ = (k, U/(1 − d) + k, 1)` in use: the chance is `U` on plants and
`U + k + d·(1 − k)` in use, the bound of `record_gap_le`. -/
theorem record_gap_attained (U d k : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hU0 : 0 ≤ U)
    (hU : U ≤ (1 - d) * (1 - k)) :
    ∃ P Q aP aQ : Fin 3 → ℝ, (∀ ω, 0 ≤ P ω) ∧ (∀ ω, 0 ≤ Q ω) ∧ ∑ ω, P ω = 1 ∧ ∑ ω, Q ω = 1 ∧
      (∑ ω, |P ω - Q ω|) / 2 = d ∧ (∀ ω, 0 ≤ aP ω ∧ aP ω ≤ 1) ∧ (∀ ω, 0 ≤ aQ ω ∧ aQ ω ≤ 1) ∧
      (∀ ω, aQ ω ≤ aP ω + k) ∧ ∑ ω, P ω * aP ω = U ∧ ∑ ω, Q ω * aQ ω = U + k + d * (1 - k) := by
  have h1d : 0 < 1 - d := by linarith
  set v := U / (1 - d) with hv
  have hv0 : 0 ≤ v := div_nonneg hU0 h1d.le
  have hvd : (1 - d) * v = U := by rw [hv]; field_simp
  have hv1 : v + k ≤ 1 := by
    have : v ≤ 1 - k := by rw [hv, div_le_iff₀ h1d]; linarith
    linarith
  refine ⟨![d, 1 - d, 0], ![0, 1 - d, d], ![0, v, 1], ![k, v + k, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω; fin_cases ω <;> simp <;> linarith
  · intro ω; fin_cases ω <;> simp <;> linarith
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]
  · have e : |(0 : ℝ) - d| = d := by rw [zero_sub, abs_neg, abs_of_nonneg hd0]
    simp [Fin.sum_univ_three, abs_of_nonneg hd0, e]
  · intro ω; fin_cases ω <;> simp <;> constructor <;> linarith
  · intro ω; fin_cases ω <;> simp <;> constructor <;> linarith
  · intro ω; fin_cases ω <;> simp <;> linarith
  · simp [Fin.sum_univ_three]
    linarith
  · simp [Fin.sum_univ_three]
    nlinarith

/-- **The bound `U + d + k` is not attained (Section 7, correction).** Under the premises of `record_gap_le`, if both
gaps are positive (`d > 0`, `k > 0`) the chance in use is below `U + d + k`, by at least `d·k`. -/
theorem record_gap_not_attained {Ω : Type*} [Fintype Ω] (P Q aP aQ : Ω → ℝ) (U d k : ℝ) (hP0 : ∀ ω, 0 ≤ P ω)
    (hQ0 : ∀ ω, 0 ≤ Q ω) (hP1 : ∑ ω, P ω = 1) (hQ1 : ∑ ω, Q ω = 1) (htv : (∑ ω, |P ω - Q ω|) / 2 ≤ d)
    (haP0 : ∀ ω, 0 ≤ aP ω) (haQ1 : ∀ ω, aQ ω ≤ 1) (hk : ∀ ω, aQ ω ≤ aP ω + k) (hk1 : k ≤ 1)
    (hU : ∑ ω, P ω * aP ω ≤ U) (hd : 0 < d) (hk0 : 0 < k) :
    ∑ ω, Q ω * aQ ω ≤ U + d + k - d * k ∧ U + d + k - d * k < U + d + k := by
  have h := (record_gap_le P Q aP aQ U d k hP0 hQ0 hP1 hQ1 htv haP0 haQ1 hk hk0.le hk1 hU).1
  constructor
  · linarith
  · nlinarith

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
  refine ⟨fun _ => 1 / 4, fun x => if x.2 then 1 / 2 else 0, fun x => if x.2 then 1 else 0,
    fun x => if x.2 then 0 else 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; norm_num
  · intro x
    show 0 ≤ (if x.2 = true then (1 / 2 : ℝ) else 0)
    split_ifs <;> norm_num
  · simp
  · simp [Fintype.sum_prod_type]
  · intro b; rw [Finset.sum_filter, Finset.sum_filter]; cases b <;> simp [Fintype.sum_prod_type] <;> norm_num
  · intro b; rw [Finset.sum_filter, Finset.sum_filter]; cases b <;> simp [Fintype.sum_prod_type]
  · simp [Fintype.sum_prod_type]

/-- (helper) A sum over `Fin 2 → Bool`, written out. -/
theorem sum_fin2 (F : (Fin 2 → Bool) → ℝ) :
    ∑ ω, F ω = ∑ b0 : Bool, ∑ b1 : Bool, F ![b0, b1] := by
  rw [Veil.Mixtures.sum_cons]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  rw [Veil.Mixtures.sum_cons]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Fintype.sum_unique]
  congr 2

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
  have hpc : (univ : Finset (Fin 2)).powersetCard 2 = {univ} := by decide
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [Veil.Panels.plantPass, sum_fin2] <;> norm_num
  · simp [Veil.Panels.plantPass, sum_fin2]
  · simp [Veil.Panels.plantPass, sum_fin2, Fin.forall_fin_two]
  · simp [Finset.sum_range_succ, Veil.Panels.qbarK, Veil.Panels.plantMoment, hpc, Veil.Panels.plantPass, sum_fin2,
      Fin.forall_fin_two]
  · simp [Veil.Panels.attemptPass, hpc, sum_fin2, Fin.forall_fin_two]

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
  have hp : ∀ ω, pass (load ω) ≤ univ.sup' univ_nonempty β := by
    intro ω
    obtain ⟨b, hb⟩ := hload ω
    exact le_trans (htop b _ hb) (le_trans (hβ b) (Finset.le_sup' β (Finset.mem_univ b)))
  calc ∑ ω, w ω * pass (load ω) ≤ ∑ ω, w ω * univ.sup' univ_nonempty β :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hp ω) (hw0 ω)
    _ = univ.sup' univ_nonempty β := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **Proposition 7.12(2), the upper end (Section 7).** If the pass chance does not fall as the load rises within the
band `[lo, hi]`, plants run at the upper end `hi` bound it at every load of the band. -/
theorem upper_end_bounds (pass : ℝ → ℝ) (lo hi : ℝ) (hmono : MonotoneOn pass (Set.Icc lo hi)) :
    ∀ ℓ ∈ Set.Icc lo hi, pass ℓ ≤ pass hi := by
  intro ℓ hℓ
  exact hmono hℓ ⟨le_trans hℓ.1 hℓ.2, le_rfl⟩ hℓ.2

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
  intro c
  have hup := (Veil.Panels.load_change n k τ S c₀ k' hS).2 hn hτ hk
  have hnot : ∀ ω, load ω ∈ (Set.univ : Set ℝ) → load ω ∉ Λ := by
    intro ω _ hΛω
    have := hΛ _ hΛω
    rw [hload ω] at this
    linarith
  apply Veil.Panels.uncertified_outside w load Λ Set.univ adm (allPass c) b₁ hb₁ (hb₁1 c) rec hrec (bound c) hnot
  · simpa using hpos
  · intro θ hθ
    simpa using hvalid c θ hθ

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
  unfold transferRate
  simp only [and_self]
  exact div_self hpos.ne'

/-- **Proposition 7.14, the search and the submitted attempt (Section 7).** Candidates are drawn independently; each
passes the stand-in with chance `p > 0` and passes both the stand-in and the real checks with chance `r`. The adversary
tries up to `Q` candidates and submits the first that passes the stand-in. The chance that it submits one and that one
passes the real checks, `Σ_{i<Q} (1 − p)^i·r`, is `(1 − (1 − p)^Q)·τ` with `τ = r/p`: given a submission, the attempt
passes with chance `τ`, the transfer rate. -/
theorem search_submits (p r : ℝ) (hp : 0 < p) (Q : ℕ) :
    ∑ i ∈ range Q, (1 - p) ^ i * r = (1 - (1 - p) ^ Q) * (r / p) := by
  rw [← Finset.sum_mul, geom_sum_eq (by linarith : (1 - p) ≠ 1), show (1 - p) - 1 = -p by ring]
  field_simp
  ring

/-- **Proposition 7.14, the certificate needs `ῑ ≥ τ` (Section 7).** The adversary chooses the class of its attempt; in
class `i` the escape chance can reach `β i`, and the class `i₀` of attempts that passed a stand-in escapes with the
transfer rate `τ = β i₀`. A number that bounds the escape chance against every choice of class is at least `τ`
(`Veil.Panels.worst_choice_iff`). -/
theorem certificate_needs_transfer {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (β : ι → ℝ) (i₀ : ι)
    (τ ιbar : ℝ) (hτ : β i₀ = τ)
    (h : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∑ i, x i * β i ≤ ιbar) : τ ≤ ιbar := by
  have h1 := (Veil.Panels.worst_choice_iff β ιbar).1 h
  rw [← hτ]
  exact le_trans (Finset.le_sup' β (Finset.mem_univ i₀)) h1

/-! ## G. Proposition 7.17: one more plant, many plants, drawing again within a state -/

/-- **Proposition 7.17(c), `π^(P)_k ≤ π^(P−1)_k` (Section 7).** The further plant `0` and `P + 1` plants of the batch,
on a finite space of outcomes with nonnegative weights. The weight of "the further plant passes and none of the `P + 1`
others passes" is at most that of "it passes and none of the first `P` others passes": asking one more plant not to pass
can only lower the chance. -/
theorem hold_moment_antitone {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (P : ℕ)
    (pass : Fin (P + 2) → Ω → Bool) :
    Veil.LeversReferee.aloneWeight w pass 0 ≤
      Veil.LeversReferee.aloneWeight w (fun i : Fin (P + 1) => pass (Fin.castSucc i)) 0 := by
  unfold Veil.LeversReferee.aloneWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    refine ⟨by simpa using ho.1, fun j hj => ho.2 _ ?_⟩
    intro e
    apply hj
    have : (Fin.castSucc j : Fin (P + 2)) = Fin.castSucc 0 := by simpa using e
    exact Fin.castSucc_injective _ this
  · intro o _ _
    exact hw o

/-- **Proposition 7.17(c) composed (Section 7).** With the further plant `0` and `P + 1` plants of the batch, if the
batch's plants together with the further plant, taken `P + 1` at a time as `Fin (P + 1)`, pass alone with the same
weight (drawn alike), and "exactly one of them passes" has weight at most `U`, then `π^(P+1)_k ≤ U/(P + 1)`. -/
theorem hold_moment_bound {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (P : ℕ)
    (pass : Fin (P + 2) → Ω → Bool)
    (hsame : ∀ i : Fin (P + 1), Veil.LeversReferee.aloneWeight w (fun i : Fin (P + 1) => pass (Fin.castSucc i)) i =
      Veil.LeversReferee.aloneWeight w (fun i : Fin (P + 1) => pass (Fin.castSucc i)) 0) (U : ℝ)
    (hU : Veil.LeversReferee.exactlyOneWeight w (fun i : Fin (P + 1) => pass (Fin.castSucc i)) ≤ U) :
    Veil.LeversReferee.aloneWeight w pass 0 ≤ U / (P + 1) := by
  exact le_trans (hold_moment_antitone w hw P pass)
    (Veil.LeversReferee.hold_top_moment_bound w P _ hsame U hU)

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
  set x0 := (1 - qb) * θ0 with hx0
  set ρ0 := qb + (1 - qb) * θ0 with hρ0
  have hθ0 : 0 < θ0 := by
    by_contra h
    push_neg at h
    nlinarith
  have hx1 : x0 ≤ 1 := by nlinarith
  have hc0 : 0 < x0 ^ kP := pow_pos hx kP
  have hc1 : x0 ^ kP ≤ 1 := pow_le_one₀ hx.le hx1
  have hb0 : 0 ≤ 1 - x0 ^ kP := by linarith
  have hb1 : 1 - x0 ^ kP < 1 := by linarith
  have hlim : Tendsto (fun P : ℕ => (1 - x0 ^ kP) ^ P) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
  have hρpos : 0 < ρ0 ^ k := pow_pos (by nlinarith) k
  -- every value of g on [θ₀, 1] is at most (1 − x₀^kP)^P
  have hG : ∀ P, GHold qb θ0 k kP P ≤ (1 - x0 ^ kP) ^ P := by
    intro P
    apply csSup_le ((Set.nonempty_Icc.2 hθ1).image _)
    rintro _ ⟨θ, ⟨h1, h2⟩, rfl⟩
    unfold gHold
    have hy0 : 0 ≤ (1 - qb) * θ := by nlinarith
    have hy1 : (1 - qb) * θ ≤ 1 := by nlinarith
    have hxy : x0 ≤ (1 - qb) * θ := by rw [hx0]; nlinarith
    have hr0 : 0 ≤ qb + (1 - qb) * θ := by nlinarith
    have hr1 : qb + (1 - qb) * θ ≤ 1 := by nlinarith
    have hA : (qb + (1 - qb) * θ) ^ k ≤ 1 := pow_le_one₀ hr0 hr1
    have hB0 : 0 ≤ 1 - ((1 - qb) * θ) ^ kP := by linarith [pow_le_one₀ hy0 hy1 (n := kP)]
    have hB : 1 - ((1 - qb) * θ) ^ kP ≤ 1 - x0 ^ kP := by linarith [pow_le_pow_left₀ hx.le hxy kP]
    calc (qb + (1 - qb) * θ) ^ k * (1 - ((1 - qb) * θ) ^ kP) ^ P ≤ 1 * (1 - x0 ^ kP) ^ P :=
          mul_le_mul hA (pow_le_pow_left₀ hB0 hB P) (pow_nonneg hB0 P) zero_le_one
      _ = (1 - x0 ^ kP) ^ P := one_mul _
  refine ⟨fun P => ?_, ?_, ?_⟩
  · have := le_max_right (GHold qb θ0 k kP P - ρ0 ^ k) 0
    nlinarith
  · apply tendsto_const_nhds.congr'
    have hev : ∀ᶠ P in atTop, (1 - x0 ^ kP) ^ P < ρ0 ^ k := (tendsto_order.1 hlim).2 _ hρpos
    filter_upwards [hev] with P hP
    have : GHold qb θ0 k kP P - ρ0 ^ k ≤ 0 := by linarith [hG P]
    rw [max_eq_right this, mul_zero, add_zero]
  · have := hlim.const_sub 1
    simpa using this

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
  have hr0 : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  have hr1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1
  refine ⟨fun j => ?_, fun j => ?_, fun h1 => ?_⟩
  · induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  · have hp0 : 0 ≤ h ^ j := pow_nonneg hh0 j
    have hp1 : h ^ j ≤ 1 := pow_le_one₀ hh0 hh1
    refine le_min ?_ ?_
    · nlinarith
    · have hm := Veil.one_sub_pow_le_mul h hh0 hh1 j
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      calc ρ ^ k * (1 - h ^ j) ≤ ρ ^ k * (j * (1 - h)) := mul_le_mul_of_nonneg_left hm hr0
        _ = j * (ρ ^ k * (1 - h)) := by ring
        _ ≤ j * g := mul_le_mul_of_nonneg_left hg hj
  · have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hh0 h1).const_sub 1).const_mul (ρ ^ k)
    simpa using this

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
  refine ⟨by field_simp; ring, ?_, fun hlt J hJ => ?_⟩
  · have hy : 0 < 1 - εW := by linarith
    rw [neg_lt, Real.lt_log_iff_exp_lt hy]
    constructor <;> intro h <;> linarith
  · have h1 : (1 - sJ) ^ J ≤ 1 - sJ := by
      calc (1 - sJ) ^ J ≤ (1 - sJ) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hJ
        _ = 1 - sJ := pow_one _
    linarith

/-- **Proposition 7.18(3), fewer than `√(ε_W/s_J)` trials (Section 7).** Under the decaying charges `ε_W/(n(n + 1))`,
`n = 1, 2, …`, with `s_J > 0` and `ε_W > 0`, the trials whose charges cover the floor `s_J`, among the first `M`, are
fewer than `√(ε_W/s_J)`, whatever `M`. -/
theorem decaying_count_lt_sqrt (sJ εW : ℝ) (hs : 0 < sJ) (hε : 0 < εW) (M : ℕ) :
    (((Finset.Icc 1 M).filter (fun n : ℕ => sJ ≤ εW / ((n : ℝ) * ((n : ℝ) + 1)))).card : ℝ) <
      Real.sqrt (εW / sJ) := by
  set F := (Finset.Icc 1 M).filter (fun n : ℕ => sJ ≤ εW / ((n : ℝ) * ((n : ℝ) + 1))) with hF
  have hr : 0 < εW / sJ := div_pos hε hs
  have hmem : ∀ n ∈ F, (n : ℝ) < Real.sqrt (εW / sJ) := by
    intro n hn
    rw [hF, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.1
    have hD : 0 < (n : ℝ) * ((n : ℝ) + 1) := by positivity
    have h2 : (n : ℝ) * ((n : ℝ) + 1) ≤ εW / sJ := by
      rw [le_div_iff₀ hs]
      have := hn.2
      rw [le_div_iff₀ hD] at this
      linarith
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  rcases F.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Nat.cast_zero]
    exact Real.sqrt_pos.2 hr
  · set mx := F.max' hne
    have hsub : F ⊆ Finset.Icc 1 mx := by
      intro n hn
      rw [Finset.mem_Icc]
      have := hn
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at this
      exact ⟨this.1.1, F.le_max' n hn⟩
    have hc : F.card ≤ mx := by
      have := Finset.card_le_card hsub
      simpa using this
    calc (F.card : ℝ) ≤ mx := by exact_mod_cast hc
      _ < Real.sqrt (εW / sJ) := hmem mx (F.max'_mem hne)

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

/-- (helper) Updating one coordinate of a sum. -/
theorem sum_update_add {β : Type} [Fintype β] [DecidableEq β] (f : β → ℕ) (a : β) (v : ℕ) :
    (∑ x, Function.update f a v x) + f a = (∑ x, f x) + v := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ a), ← Finset.add_sum_erase univ f (Finset.mem_univ a),
    Finset.sdiff_singleton_eq_erase]
  ring

/-- (helper) The live count after updating one identity's backing. -/
theorem live_update {I D : Type} [Fintype I] [DecidableEq I] [DecidableEq D] (b : I → Option D) (i : I)
    (v : Option D) (d : D) :
    live (Function.update b i v) d + (if b i = some d then 1 else 0) = live b d + (if v = some d then 1 else 0) := by
  unfold live
  have e : (fun x => if Function.update b i v x = some d then 1 else 0) =
      Function.update (fun x => if b x = some d then 1 else 0) i (if v = some d then 1 else 0) := by
    funext x
    by_cases hx : x = i
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  rw [e]
  exact sum_update_add _ i _

/-- (definition) The invariant: removals counted against a deposit and the live identities it backs are at most `j`,
and a deposit not forfeited has no removal counted against it. -/
def DepInv {I D : Type} [Fintype I] [DecidableEq D] (j : ℕ) (s : DepState I D) : Prop :=
  ∀ d, s.removedOn d + live s.backing d ≤ j ∧ (s.forfeited d = false → s.removedOn d = 0)

/-- (helper) One accepted step keeps the invariant and adds its removal to the count. -/
theorem depStep_inv {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] (j : ℕ)
    (s s' : DepState I D) (e : DepEvent I D) (hI : DepInv j s) (h : depStep j s e = some s') :
    DepInv j s' ∧ ∑ d, s'.removedOn d = ∑ d, s.removedOn d + removals [e] := by
  cases e with
  | back i d =>
    simp only [depStep] at h
    split_ifs at h with hc
    cases h
    refine ⟨fun d' => ?_, by simp [removals]⟩
    have hl := live_update s.backing i (some d) d'
    rw [hc.1] at hl
    by_cases hd : d = d'
    · subst hd
      have h0 := (hI d).2 hc.2.1
      simp only [ite_true, reduceCtorEq, ite_false, add_zero] at hl
      refine ⟨?_, (hI d).2⟩
      simp only
      omega
    · have hne : (some d : Option D) ≠ some d' := fun e => hd (Option.some_injective _ e)
      simp only [reduceCtorEq, ite_false, add_zero, hne] at hl
      refine ⟨?_, (hI d').2⟩
      simp only
      rw [hl]
      exact (hI d').1
  | exit i =>
    simp only [depStep] at h
    split_ifs at h with hc
    cases h
    refine ⟨fun d' => ?_, by simp [removals]⟩
    have hl := live_update s.backing i none d'
    simp only [reduceCtorEq, ite_false, add_zero] at hl
    refine ⟨?_, (hI d').2⟩
    simp only
    have := (hI d').1
    split_ifs at hl <;> omega
  | remove i =>
    simp only [depStep] at h
    rcases hb : s.backing i with _ | d0
    · rw [hb] at h; cases h
    · rw [hb] at h
      cases h
      refine ⟨fun d' => ?_, ?_⟩
      · have hl := live_update s.backing i none d'
        rw [hb] at hl
        simp only [reduceCtorEq, ite_false, add_zero] at hl
        by_cases hd : d' = d0
        · subst hd
          simp only [ite_true] at hl
          refine ⟨?_, by simp⟩
          simp only [Function.update_self]
          have := (hI d').1
          omega
        · have hne : (some d0 : Option D) ≠ some d' := fun e => hd (Option.some_injective _ e).symm
          simp only [hne, ite_false, add_zero] at hl
          refine ⟨?_, ?_⟩
          · simp only [Function.update_of_ne hd]
            rw [hl]
            exact (hI d').1
          · simp only [Function.update_of_ne hd]
            exact (hI d').2
      · have := sum_update_add s.removedOn d0 (s.removedOn d0 + 1)
        simp only [removals]
        omega

/-- (helper) An accepted run keeps the invariant and counts its removals. -/
theorem depRun_inv {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] (j : ℕ) :
    ∀ (es : List (DepEvent I D)) (s s' : DepState I D), DepInv j s → depRun j s es = some s' →
      DepInv j s' ∧ ∑ d, s'.removedOn d = ∑ d, s.removedOn d + removals es := by
  intro es
  induction es with
  | nil =>
    intro s s' hI h
    simp only [depRun, Option.some.injEq] at h
    subst h
    exact ⟨hI, by simp [removals]⟩
  | cons e es ih =>
    intro s s' hI h
    simp only [depRun] at h
    rcases hs : depStep j s e with _ | s1
    · rw [hs] at h; cases h
    · rw [hs] at h
      have h1 := depStep_inv j s s1 e hI hs
      have h2 := ih s1 s' h1.1 h
      refine ⟨h2.1, ?_⟩
      rw [h2.2, h1.2]
      cases e <;> simp [removals] <;> ring

/-- **Proposition 7.20(2), removals are counted by deposits (Section 7).** In every accepted trace from the start,
where a deposit backs at most `j` live identities at once, a removal forfeits the removed identity's deposit and a
forfeited deposit backs no new identity, the removals are at most `j` times the forfeited deposits: `M` is the number
of deposits the adversary can forfeit when each backs one identity at a time (`j = 1`), and `j` times that number when a
deposit may back `j` at once. -/
theorem removals_le_deposits {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] (j : ℕ)
    (es : List (DepEvent I D)) (s : DepState I D) (h : depRun j depInit es = some s) :
    removals es ≤ j * (univ.filter (fun d => s.forfeited d = true)).card := by
  have h0 : DepInv j (depInit : DepState I D) := fun d => ⟨by simp [depInit, live], fun _ => rfl⟩
  obtain ⟨hI, hsum⟩ := depRun_inv j es depInit s h0 h
  have hz : ∑ d, (depInit : DepState I D).removedOn d = 0 := by simp [depInit]
  rw [hz, zero_add] at hsum
  rw [← hsum, Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  by_cases hf : s.forfeited d = true
  · rw [if_pos hf, mul_one]
    have := (hI d).1
    omega
  · rw [if_neg hf, mul_zero, (hI d).2 (by simpa using hf)]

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
  apply Veil.harm_le_lives law harm nh nc η κ _ hlaw0 hlaw1 hη hκ hnh0 hnh1 hratio _ n
  intro h hh
  obtain ⟨s, hs⟩ := hrun h hh
  have h1 := removals_le_deposits j (tr h) s hs
  have h2 : (univ.filter (fun d => s.forfeited d = true)).card ≤ Fintype.card D := Finset.card_filter_le _ _
  have h3 : removals (tr h) ≤ j * Fintype.card D := le_trans h1 (Nat.mul_le_mul_left j h2)
  calc Veil.catchesAlong nc h ≤ removals (tr h) := hcount h hh
    _ ≤ ((j * Fintype.card D : ℕ) : ℝ) := by exact_mod_cast h3
    _ = (j : ℝ) * Fintype.card D := by push_cast; ring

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

/-- (helper) After the finding, `r` rounds of use harm with chance at most `r·η`. -/
theorem useHarm_le (law : List α → α → ℝ) (harm : List α → α → Bool) (η : ℝ) (hlaw0 : ∀ h x, 0 ≤ law h x)
    (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη : 0 ≤ η)
    (hH : ∀ h, Veil.raceReach law h → Veil.raceHarmNext law harm h ≤ η) :
    ∀ r n h, Veil.raceReach law h → useHarm law harm r n h ≤ r * η := by
  intro r
  induction r with
  | zero => intro n h _; simp [useHarm]
  | succ r ih =>
    intro n h hh
    cases n with
    | zero => simp only [useHarm]; positivity
    | succ n =>
      simp only [useHarm]
      have hrη : 0 ≤ (r : ℝ) * η := by positivity
      have key : ∀ x, law h x * (if harm h x then 1 else useHarm law harm r n (x :: h)) ≤
          law h x * (if harm h x then 1 else 0) + (r * η) * law h x := by
        intro x
        rcases (hlaw0 h x).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · have := ih n (x :: h) ⟨hh, hpos⟩
          split_ifs
          · nlinarith [hlaw0 h x]
          · nlinarith [hlaw0 h x]
      calc ∑ x, law h x * (if harm h x then 1 else useHarm law harm r n (x :: h))
          ≤ ∑ x, (law h x * (if harm h x then 1 else 0) + (r * η) * law h x) := Finset.sum_le_sum fun x _ => key x
        _ = Veil.raceHarmNext law harm h + r * η := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlaw1 h, mul_one]; rfl
        _ ≤ ((r + 1 : ℕ) : ℝ) * η := by push_cast; linarith [hH h hh]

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
  have hηκ : 0 < η + κ := by linarith
  have hp0 : 0 ≤ η / (η + κ) := div_nonneg hη hηκ.le
  have hp : (η + κ) * (η / (η + κ)) = η := by field_simp
  have hℓ : 0 ≤ (ℓ : ℝ) * η := by positivity
  have huse := useHarm_le law harm η hlaw0 hlaw1 hη hH ℓ
  intro n
  induction n with
  | zero => intro h _; simp only [bypassHarm]; linarith
  | succ n ih =>
    intro h hh
    set ρ := η / (η + κ)
    have key : ∀ x, law h x * (if harm h x then 1 else if found h x then useHarm law harm ℓ n (x :: h)
        else bypassHarm law harm found ℓ n (x :: h)) ≤
        law h x * (if harm h x then 1 else 0) + ρ * (law h x * (if harm h x then 0 else if found h x then 0 else 1))
          + ℓ * η * law h x := by
      intro x
      rcases (hlaw0 h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have h1 := huse n (x :: h) ⟨hh, hpos⟩
        have h2 := ih (x :: h) ⟨hh, hpos⟩
        have hl := hlaw0 h x
        split_ifs
        · nlinarith
        · nlinarith
        · nlinarith
    have hsum := Veil.race_three_way law harm found h
    rw [hlaw1 h] at hsum
    have hstep := Veil.race_step_alg η κ ρ _ _ _ hηκ hp hsum (hratio h hh)
    calc bypassHarm law harm found ℓ (n + 1) h
        = ∑ x, law h x * (if harm h x then 1 else if found h x then useHarm law harm ℓ n (x :: h)
            else bypassHarm law harm found ℓ n (x :: h)) := by rw [bypassHarm]
      _ ≤ ∑ x, (law h x * (if harm h x then 1 else 0) +
            ρ * (law h x * (if harm h x then 0 else if found h x then 0 else 1)) + ℓ * η * law h x) :=
          Finset.sum_le_sum fun x _ => key x
      _ = Veil.raceHarmNext law harm h +
            ρ * ∑ x, law h x * (if harm h x then 0 else if found h x then 0 else 1) + ℓ * η := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlaw1 h, mul_one]
          rfl
      _ ≤ ρ + ℓ * η := by linarith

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
  have hκ : 0 < (1 - ηb) * ωb := mul_pos (by linarith) hω0
  refine bypass_le law harm found ηb ((1 - ηb) * ωb) ℓ hlaw0 hlaw1 hη0 hκ hH (fun h hh => ?_) n [] trivial
  have hH0 : 0 ≤ Veil.raceHarmNext law harm h :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hlaw0 h x) (by split_ifs <;> norm_num)
  exact Veil.Levers.bypass_race_premise _ _ ηb ωb hH0 (hH h hh) hη1.le hω0.le (hC h hh)

/-- **Proposition 7.21, the converse (Section 7).** If no use is ever found (`caught` never holds) and each round of
use harms with chance at least `η ∈ [0, 1]` given the past, the use harms within `T` rounds with chance at least
`1 − (1 − η)^T`. -/
theorem never_found_ge (law : List α → α → ℝ) (harm : List α → α → Bool) (η : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hfloor : ∀ h, Veil.raceReach law h → η ≤ Veil.raceHarmNext law harm h) :
    ∀ T h, Veil.raceReach law h → 1 - (1 - η) ^ T ≤ Veil.raceHarm law harm (fun _ _ => false) T h := by
  intro T
  induction T with
  | zero => intro h _; simp [Veil.raceHarm]
  | succ T ih =>
    intro h hh
    set c := (1 - η) ^ T
    have hc0 : 0 ≤ c := pow_nonneg (by linarith) T
    have eR : Veil.raceHarm law harm (fun _ _ => false) (T + 1) h =
        ∑ x, law h x * (if harm h x then 1 else Veil.raceHarm law harm (fun _ _ => false) T (x :: h)) := by
      simp only [Veil.raceHarm, Bool.false_eq_true, ite_false]
    have key : ∀ x, law h x * (if harm h x then 1 else 1 - c) ≤
        law h x * (if harm h x then 1 else Veil.raceHarm law harm (fun _ _ => false) T (x :: h)) := by
      intro x
      rcases (hlaw0 h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have := ih (x :: h) ⟨hh, hpos⟩
        split_ifs
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left this (hlaw0 h x)
    have hH := hfloor h hh
    have e : ∑ x, law h x * (if harm h x then 1 else 1 - c) = 1 - c + c * Veil.raceHarmNext law harm h := by
      unfold Veil.raceHarmNext
      have : ∀ x, law h x * (if harm h x then 1 else 1 - c) = (1 - c) * law h x + c * (law h x *
          (if harm h x then 1 else 0)) := fun x => by split_ifs <;> ring
      rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hlaw1 h, mul_one]
    calc 1 - (1 - η) ^ (T + 1) = 1 - c + c * η := by rw [pow_succ]; ring
      _ ≤ 1 - c + c * Veil.raceHarmNext law harm h := by nlinarith
      _ = ∑ x, law h x * (if harm h x then 1 else 1 - c) := e.symm
      _ ≤ Veil.raceHarm law harm (fun _ _ => false) (T + 1) h := by
          rw [eR]; exact Finset.sum_le_sum fun x _ => key x

end Bypass

/-- **Proposition 7.21, the bounds of several classes add (Section 7).** On a finite space of outcomes with
nonnegative weights, if the use of each class `b ∈ s` harms (event `E b`) with chance at most `β b`, some class's use
harms with chance at most `Σ_b β b`. -/
theorem classes_add {Ω ι : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (s : Finset ι)
    (E : ι → Ω → Bool) (β : ι → ℝ) (hE : ∀ b ∈ s, ∑ ω, (if E b ω = true then w ω else 0) ≤ β b) :
    ∑ ω, (if ∃ b ∈ s, E b ω = true then w ω else 0) ≤ ∑ b ∈ s, β b := by
  calc ∑ ω, (if ∃ b ∈ s, E b ω = true then w ω else 0) ≤ ∑ ω, ∑ b ∈ s, (if E b ω = true then w ω else 0) := by
        apply Finset.sum_le_sum
        intro ω _
        split_ifs with h
        · obtain ⟨b, hb, hE⟩ := h
          calc w ω = (if E b ω = true then w ω else 0) := by rw [if_pos hE]
            _ ≤ ∑ b ∈ s, (if E b ω = true then w ω else 0) :=
                Finset.single_le_sum (f := fun b => if E b ω = true then w ω else 0)
                  (fun b _ => by split_ifs <;> simp [hw ω]) hb
        · exact Finset.sum_nonneg fun b _ => by split_ifs <;> simp [hw ω]
    _ = ∑ b ∈ s, ∑ ω, (if E b ω = true then w ω else 0) := Finset.sum_comm
    _ ≤ ∑ b ∈ s, β b := Finset.sum_le_sum hE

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
  have he : (∑ p, (u p * e' p + lam p * uo p * (D p - e' p))) - ∑ p, (u p * e p + lam p * uo p * (D p - e p)) =
      ∑ p, (lam p * uo p - u p) * (e p - e' p) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  refine ⟨Veil.topSum_mono m _ _ fun p => ?_, he, ?_⟩
  · have h1 : 0 ≤ (1 - lam p) * (e p - e' p) := mul_nonneg (by linarith [hlam p]) (by linarith [hee p])
    nlinarith [mul_nonneg hg h1]
  · rw [he]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hee p])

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

/-- (helper) A larger cap serves each round of service no later. -/
theorem servedAt_antitone (J J' : ℕ) (d : ℕ → ℕ) (ref : ℕ → Bool) (m : ℕ) (hJ : 0 < J) (hJJ : J ≤ J') :
    servedAt J' d ref m ≤ servedAt J d ref m := by
  unfold servedAt
  apply Nat.add_le_add_left
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.div_le_div_left hJJ hJ))

/-- **Proposition 7.22(b), with a delay a larger cap gives at least as many rounds served and trials (Section 7).**
For every delay schedule `d` (the `i`-th exit followed by `d i` rounds away), every pattern of referrals `ref` over the
rounds of service and every horizon `t`, a cap `J' ≥ J ≥ 1` gives at least as many rounds served and trials within the
first `t` rounds as `J`. -/
theorem cap_mono (J J' : ℕ) (d : ℕ → ℕ) (ref : ℕ → Bool) (t : ℕ) (hJ : 0 < J) (hJJ : J ≤ J') :
    servedWithin J d ref t ≤ servedWithin J' d ref t ∧ triedWithin J d ref t ≤ triedWithin J' d ref t := by
  constructor
  · apply Finset.card_le_card
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, lt_of_le_of_lt (servedAt_antitone J J' d ref m hJ hJJ) hm.2⟩
  · apply Finset.card_le_card
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, lt_of_le_of_lt (servedAt_antitone J J' d ref m hJ hJJ) hm.2.1, hm.2.2⟩

/-- **Proposition 7.22(b), immediate return (Section 7).** With no delay, the trials within `t` rounds are the
referrals of the first `t` rounds of service, whatever the cap. -/
theorem no_delay_tried (J : ℕ) (ref : ℕ → Bool) (t : ℕ) :
    triedWithin J (fun _ => 0) ref t = triedBefore ref t := by
  unfold triedWithin triedBefore servedAt
  congr 1
  ext m
  simp only [Finset.sum_const_zero, add_zero, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, h.1, h.2⟩

/-- **Proposition 7.22(b), more in some windows, not in every one (Section 7).** One round away after each exit and a
referral in every round served: within three rounds caps `1` and `2` give two trials each; within four, two and
three. -/
theorem worked_delay :
    triedWithin 1 (fun _ => 1) (fun _ => true) 3 = 2 ∧ triedWithin 2 (fun _ => 1) (fun _ => true) 3 = 2 ∧
      triedWithin 1 (fun _ => 1) (fun _ => true) 4 = 2 ∧ triedWithin 2 (fun _ => 1) (fun _ => true) 4 = 3 := by
  decide

/-- (helper) The chance of no wrongful finding is at most the product of one minus the floors. -/
theorem none_le_prod {α : Type} [Fintype α] (P : Veil.Process α) (wrong : List α → α → Bool) (a : ℕ → ℝ)
    (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → Veil.Trials.noneSoFar wrong h → a h.length ≤ Veil.harmNext P wrong h) :
    ∀ n h, Veil.Reach P h → Veil.Trials.noneSoFar wrong h →
      1 - Veil.harmWithin P wrong n h ≤ ∏ i ∈ range n, (1 - a (h.length + i)) := by
  intro n
  induction n with
  | zero => intro h _ _; simp [Veil.harmWithin]
  | succ n ih =>
    intro h hr hc
    set c := ∏ i ∈ range n, (1 - a (h.length + 1 + i))
    have hc0 : 0 ≤ c := Finset.prod_nonneg fun i _ => by linarith [ha1 (h.length + 1 + i)]
    have e1 : 1 - Veil.harmWithin P wrong (n + 1) h =
        ∑ x, P.law h x * (if wrong h x then 0 else 1 - Veil.harmWithin P wrong n (x :: h)) := by
      have e0 : Veil.harmWithin P wrong (n + 1) h =
          ∑ x, P.law h x * (if wrong h x then 1 else Veil.harmWithin P wrong n (x :: h)) := rfl
      have e2 : ∑ x, P.law h x * (if wrong h x then 0 else 1 - Veil.harmWithin P wrong n (x :: h)) =
          ∑ x, P.law h x - ∑ x, P.law h x * (if wrong h x then 1 else Veil.harmWithin P wrong n (x :: h)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> ring
      rw [e2, P.total h, e0]
    have step : ∀ x, P.law h x * (if wrong h x then 0 else 1 - Veil.harmWithin P wrong n (x :: h)) ≤
        c * P.law h x - c * (P.law h x * (if wrong h x then 1 else 0)) := by
      intro x
      rcases (P.nonneg h x).lt_or_eq with hpos | hzero
      · by_cases hx : wrong h x = true
        · simp [hx]
        · have hx' : wrong h x = false := by simpa using hx
          have := ih (x :: h) ⟨hr, hpos⟩ ⟨hc, hx'⟩
          simp only [List.length_cons] at this
          simp only [hx', Bool.false_eq_true, ite_false, mul_zero, sub_zero]
          nlinarith [P.nonneg h x]
      · rw [← hzero]; simp
    have hprod : ∏ i ∈ range (n + 1), (1 - a (h.length + i)) = (1 - a h.length) * c := by
      rw [Finset.prod_range_succ', mul_comm, add_zero]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]
    calc 1 - Veil.harmWithin P wrong (n + 1) h
        = ∑ x, P.law h x * (if wrong h x then 0 else 1 - Veil.harmWithin P wrong n (x :: h)) := e1
      _ ≤ ∑ x, (c * P.law h x - c * (P.law h x * (if wrong h x then 1 else 0))) :=
          Finset.sum_le_sum fun x _ => step x
      _ = c * (1 - Veil.harmNext P wrong h) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.total]
          unfold Veil.harmNext
          ring
      _ ≤ c * (1 - a h.length) := mul_le_mul_of_nonneg_left (by linarith [hfloor h hr hc]) hc0
      _ = ∏ i ∈ range (n + 1), (1 - a (h.length + i)) := by rw [hprod]; ring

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
  have hprod : ∀ n, 1 - Veil.harmWithin P wrong n [] ≤ ∏ t ∈ range n, (1 - a t) := by
    intro n
    have := none_le_prod P wrong a ha0 ha1 hfloor n [] trivial trivial
    simpa using this
  refine ⟨hprod, fun hns => ?_⟩
  have hS : Tendsto (fun n => ∑ i ∈ range n, a i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg ha0).1 hns
  have hexp : Tendsto (fun n => Real.exp (-(∑ i ∈ range n, a i))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hS
  have hlow : Tendsto (fun n => 1 - Real.exp (-(∑ i ∈ range n, a i))) atTop (𝓝 1) := by
    simpa using hexp.const_sub 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    have h1 := hprod n
    have h2 : ∏ t ∈ range n, (1 - a t) ≤ Real.exp (-(∑ i ∈ range n, a i)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_le_prod₀ (fun i _ => by linarith [ha1 i])
      intro i _
      have := Real.add_one_le_exp (-a i)
      linarith
    show 1 - Real.exp (-(∑ i ∈ range n, a i)) ≤ Veil.harmWithin P wrong n []
    linarith
  · intro n
    exact Veil.harmWithin_le_one P wrong n []

/-! ## D. Proposition 7.5: a panel of distinct units against a panel of seats (pairs) -/

/-- (helper) The sum over pairs: `2·Σ_{|S| = 2} Π_{x ∈ S} y x = (Σ y)² − Σ y²`. -/
theorem pairs_sum {X : Type*} [DecidableEq X] (y : X → ℝ) (s : Finset X) :
    2 * ∑ S ∈ s.powersetCard 2, ∏ x ∈ S, y x = (∑ x ∈ s, y x) ^ 2 - ∑ x ∈ s, y x ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [Finset.powersetCard_eq_empty.2 (by simp : (∅ : Finset X).card < 2)]
  | insert a s ha ih =>
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS hS'
      rw [Finset.mem_image] at hS'
      obtain ⟨T, _, rfl⟩ := hS'
      exact ha ((Finset.mem_powersetCard.1 hS).1 (Finset.mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (s.powersetCard 1 : Set (Finset X)) := by
      intro T₁ h₁ T₂ h₂ he
      have h₁' : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.1 h₁).1 h)
      have h₂' : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.1 h₂).1 h)
      have := congrArg (fun S => Finset.erase S a) he
      simpa [Finset.erase_insert h₁', Finset.erase_insert h₂'] using this
    have hone : ∑ T ∈ s.powersetCard 1, ∏ x ∈ insert a T, y x = y a * ∑ x ∈ s, y x := by
      rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hax : a ≠ x := fun h => ha (h ▸ hx)
      simp [Finset.prod_insert (Finset.notMem_singleton.2 hax)]
    rw [show (2 : ℕ) = Nat.succ 1 from rfl, Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj,
      Finset.sum_image hinj, hone, Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]
    ring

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
  have hU' : (2 : ℝ) ≤ U := by exact_mod_cast hU
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set T1 := ∑ u, t u
  set T2 := ∑ u, t u ^ 2
  have hs1 : ∑ s : Fin U × Fin c, t s.1 = c * T1 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hs2 : ∑ s : Fin U × Fin c, t s.1 ^ 2 = c * T2 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hu := pairs_sum t univ
  have hsp := pairs_sum (fun s : Fin U × Fin c => t s.1) univ
  rw [hs1, hs2] at hsp
  have hCS : T1 ^ 2 ≤ U * T2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) t
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at this
    exact this
  have hle : ∑ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard 2, ∏ s ∈ S, t s.1 ≤
      ∑ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard 2, esc S := Finset.sum_le_sum fun S _ => hesc S
  have hD1 : (0 : ℝ) < (U.choose 2 : ℝ) := by rw [Nat.cast_choose_two]; nlinarith
  have hD2 : (0 : ℝ) < ((U * c).choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]; push_cast; nlinarith [mul_le_mul hU' hc' (by norm_num) (by linarith)]
  calc (∑ S ∈ (univ : Finset (Fin U)).powersetCard 2, ∏ u ∈ S, t u) / (U.choose 2 : ℝ)
      ≤ (∑ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard 2, ∏ s ∈ S, t s.1) / ((U * c).choose 2 : ℝ) := by
        rw [div_le_div_iff₀ hD1 hD2, Nat.cast_choose_two, Nat.cast_choose_two]
        push_cast
        have e1 : ∑ S ∈ (univ : Finset (Fin U)).powersetCard 2, ∏ u ∈ S, t u = (T1 ^ 2 - T2) / 2 := by linarith
        have e2 : ∑ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard 2, ∏ s ∈ S, t s.1 =
            ((c * T1) ^ 2 - c * T2) / 2 := by linarith
        rw [e1, e2]
        have hc1 : 0 ≤ (c : ℝ) - 1 := by linarith
        have hk : 0 ≤ ((c : ℝ) - 1) * (U * T2 - T1 ^ 2) := mul_nonneg hc1 (by linarith)
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ U) (by linarith : (0 : ℝ) ≤ c)) hk]
    _ ≤ (∑ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard 2, esc S) / ((U * c).choose 2 : ℝ) :=
        div_le_div_of_nonneg_right hle hD2.le

/-! ## L. Worked numbers of Section 7 -/

/-- **The bound under a gap `Δ` (Section 7, after Proposition 7.2).** With `s = 1/100`, `q̄ = 6/100`, `π_1 = 47/500`
and the gap `Δ = 1/10`, the bound at two authorizers with `q̄ + Δ` in place of `q̄`,
`s + (1 − s)·(q̄ + Δ + π_1)^2`, is `0.074` to three decimals (`examples/delta_strength.py`: `0.07387084`). -/
theorem worked_delta_bound :
    |(1 / 100 : ℝ) + (1 - 1 / 100) * ((6 / 100 + 1 / 10) + 47 / 500) ^ 2 - 74 / 1000| ≤ 1 / 2000 := by
  norm_num [abs_le]

/-- (helper) Below a level through round `t` exactly when `t` is below the crossing `ln(1 − level)/ln(1 − ρ)`. -/
theorem below_iff_lt_ratio (ρ lvl : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hl1 : lvl < 1) (t : ℕ) :
    1 - (1 - ρ) ^ t < lvl ↔ (t : ℝ) < Real.log (1 - lvl) / Real.log (1 - ρ) := by
  have hx : 0 < 1 - ρ := by linarith
  have hlx : Real.log (1 - ρ) < 0 := Real.log_neg hx (by linarith)
  have hy : 0 < 1 - lvl := by linarith
  rw [lt_div_iff_of_neg hlx, ← Real.log_pow, Real.log_lt_log_iff hy (pow_pos hx t)]
  constructor <;> intro h <;> linarith

/-- (helper) A crossing within `9/20` of `N + 1/2` puts the last round below the level at `N`. -/
theorem floor_of_ratio (ρ lvl : ℝ) (N : ℕ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hl1 : lvl < 1)
    (h : |Real.log (1 - lvl) / Real.log (1 - ρ) - ((N : ℝ) + 1 / 2)| ≤ 9 / 20) :
    1 - (1 - ρ) ^ N < lvl ∧ lvl ≤ 1 - (1 - ρ) ^ (N + 1) := by
  rw [abs_le] at h
  refine ⟨(below_iff_lt_ratio ρ lvl hρ0 hρ1 hl1 N).2 (by linarith), ?_⟩
  by_contra hc
  push_neg at hc
  have := (below_iff_lt_ratio ρ lvl hρ0 hρ1 hl1 (N + 1)).1 hc
  push_cast at this
  linarith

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
  intro rate ψF
  have hA := Veil.Panels.log_bounds (1 - 1 / 100) (1 / 100) 6 rfl (by norm_num) (by norm_num)
  have hB := Veil.Panels.log_bounds (1 - rate) rate 2 rfl (by norm_num [rate]) (by norm_num [rate])
  have hC := Veil.Panels.log_bounds (1 - 1376 / 10 ^ 7 * ψF) (1376 / 10 ^ 7 * ψF) 2 rfl (by norm_num [ψF])
    (by norm_num [ψF])
  have hD := Veil.Panels.log_bounds (1 - rate / 100) (rate / 100) 2 rfl (by norm_num [rate]) (by norm_num [rate])
  have hE := Veil.Panels.log_bounds (1 - 20 * rate) (20 * rate) 2 rfl (by norm_num [rate]) (by norm_num [rate])
  have h2 : Real.log (1 - 1 / 2) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  refine ⟨floor_of_ratio rate (1 / 100) 3670 (by norm_num [rate]) (by norm_num [rate]) (by norm_num) ?_,
    floor_of_ratio rate (1 / 2) 253135 (by norm_num [rate]) (by norm_num [rate]) (by norm_num) ?_,
    floor_of_ratio (1376 / 10 ^ 7 * ψF) (1 / 100) 545 (by norm_num [ψF]) (by norm_num [ψF]) (by norm_num) ?_,
    floor_of_ratio (rate / 100) (1 / 100) 367036 (by norm_num [rate]) (by norm_num [rate]) (by norm_num) ?_,
    floor_of_ratio (20 * rate) (1 / 100) 183 (by norm_num [rate]) (by norm_num [rate]) (by norm_num) ?_⟩
  · exact Veil.Panels.ratio_bound hA.1 hA.2 hB.1 hB.2 (by norm_num [Finset.sum_range_succ])
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num [rate, Finset.sum_range_succ])
  · rw [h2]
    exact Veil.Panels.ratio_bound (pl := -(6931471808 / 10 ^ 10)) (pu := -(6931471803 / 10 ^ 10))
      (by norm_num at h2b ⊢; linarith) (by norm_num at h2a ⊢; linarith) hB.1 hB.2 (by norm_num)
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num [rate, Finset.sum_range_succ])
  · exact Veil.Panels.ratio_bound hA.1 hA.2 hC.1 hC.2 (by norm_num [Finset.sum_range_succ])
      (by norm_num [ψF, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [ψF, Finset.sum_range_succ]) (by norm_num [ψF, Finset.sum_range_succ])
  · exact Veil.Panels.ratio_bound hA.1 hA.2 hD.1 hD.2 (by norm_num [Finset.sum_range_succ])
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num [rate, Finset.sum_range_succ])
  · exact Veil.Panels.ratio_bound hA.1 hA.2 hE.1 hE.2 (by norm_num [Finset.sum_range_succ])
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num [rate, Finset.sum_range_succ])

-- APPEND

end

end Veil.PanelsII
