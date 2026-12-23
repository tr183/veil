/-
veil: release 55, a ledger whose fields are hidden, less its cryptography (Proposition 12.22(2), and what its checks
need). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/HiddenFields.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.HiddenFields: a ledger whose fields are hidden, less its cryptography

Proposition 12.22(2) of version 5: seats that sign on a proof and do not read the figures. The premise on the
cryptography is one number: `η` (the paper's `δ_com`) bounds the chance that, ever, some accepted entry's hidden figures
do not satisfy the kernel's inequality. Nothing here proves that a scheme meets it, and nothing here is about a
commitment or a proof system. Part 1 of Proposition 12.22 adds no term and has no theorem of its own.

1. `hidden_ledger_joint` (Proposition 12.22(2)): the allotments are shown and sum to at most `L₀` on every path; given what
   the bottleneck observes, the chance of a harm while the certificates hold and no entry has failed is at most the
   allotment. Then the chance of a severe harm, ever, is at most `L₀ + δ + η`. `hidden_ledger`: the same with the cover
   asked given the full state, hidden figures included, and only where the round's cost fits its allotment.
   `hidden_bound`, `hidden_bound_given`, `hidden_ideal`: the one-step forms. `hidden_attained`: the three terms add up,
   and none can be dropped. `failures_add`: `η` over an endless horizon is at most the sum of the rounds' failures.
   `schedule_sum`: a schedule of failures whose sum is at most `2 ^ -l`.
2. `sum_only_fails`, `sum_only_unbounded`, `ranges_suffice`: a check of the sum alone passes 107 and −7 against an
   allowance of 100, and so any overspend; with each figure shown not to be negative it bounds every share.
   `residues_need_ranges`, `no_wrap_iff`: where the check is on residues modulo `q`, a proof that a figure is not negative
   says nothing; `n` figures shown to be at most `b` are safe exactly when `n b < q`.
3. `threshold_iff`, `threshold_exists_iff`, `sharing_exists_iff`: with openings split among `N` holders so that any `k`
   can read, `f` holders can neither read nor block exactly when `f + 1 ≤ k ≤ N − f`, which is possible exactly when
   `N ≥ 2 f + 1`; no other way of splitting does better. `block_iff`: `N − k + 1` can block. In the paper the holders are
   the `Q` signers of an entry, who alone are sure to hold shares, so `N` is `Q` here: `worked_five_signers` gives `3` for
   Appendix D's `Q = 5` and `f = 2`. `worked_seven` is the case in which all seven seats are sure to hold shares.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Veil.HiddenFields

/-! ### 1. The bound with hidden fields -/

section Bound

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Proposition 12.22(2), one step.** Let `good` be the event that every accepted round's hidden figures satisfy the
kernel's inequality. If the chance of a severe harm together with `good` is at most `L₀ + δ`, and `good` fails with
chance at most `η`, the chance of a severe harm is at most `L₀ + δ + η`. -/
theorem hidden_bound (harm good : Set Ω) {L₀ δ η : ℝ} (h : μ.real (harm ∩ good) ≤ L₀ + δ)
    (hη : μ.real goodᶜ ≤ η) : μ.real harm ≤ L₀ + δ + η := by
  sorry

/-- **The same, with the bound read as a chance given that the figures fit.** -/
theorem hidden_bound_given (harm good : Set Ω) (hg : MeasurableSet good) {L₀ δ η : ℝ} (h0 : 0 ≤ L₀ + δ)
    (h : (μ[|good]).real harm ≤ L₀ + δ) (hη : μ.real goodᶜ ≤ η) : μ.real harm ≤ L₀ + δ + η := by
  sorry

/-- **The same, with the bound proved for another run.** Let `harm'` be the severe harm in the run where the kernel sees
every figure, and let the two runs agree while no proof has failed. A bound of `L₀ + δ` for that run gives
`L₀ + δ + η` for the run with hidden fields. -/
theorem hidden_ideal (harm harm' good : Set Ω) {L₀ δ η : ℝ} (hsame : harm ∩ good ⊆ harm')
    (h : μ.real harm' ≤ L₀ + δ) (hη : μ.real goodᶜ ≤ η) : μ.real harm ≤ L₀ + δ + η := by
  sorry

/-- **Hidden fields, round by round, with the cover asked given the full state (Theorem 5.1, second form).** `ℱ t` is
the full state before round `t` runs, hidden figures included. `harm t` is the event of a severe harm in round `t`, and
`cert t` the event that the certificates hold through it. `cost t` is the certified cost of the round's true figures
(the kernel's `c Top_m(e) + ∑ u e`), and `a t` the public allotment.
- *cover*: given the full state, where the cost fits the allotment, the chance of a harm while the certificates hold is at
  most the cost;
- *spend*: the allotments are never negative and sum to at most `L₀` on every path; they are public, so this needs no
  proof about hidden figures;
- *fit*: on the event `ok t`, that round `t`'s entry opens, in one way, to a step the kernel accepts, the cost fits the
  allotment. Nothing else is asked of `ok t`: it need not be known, to the kernel or in the full state.
If the certificates fail, ever, with chance at most `δ`, and `ok` fails, ever, with chance at most `η`, the chance of a
severe harm, ever, is at most `L₀ + δ + η`. -/
theorem hidden_ledger (ℱ : Filtration ℕ m) (harm cert ok : ℕ → Set Ω) (cost a : ℕ → Ω → ℝ) {L₀ δ η : ℝ}
    (hharm : ∀ t, MeasurableSet (harm t)) (hcert : ∀ t, MeasurableSet (cert t))
    (hcost : ∀ t, Measurable[ℱ t] (cost t)) (ha : ∀ t, Measurable[ℱ t] (a t))
    (hcover : ∀ t, ∀ᵐ ω ∂μ, cost t ω ≤ a t ω →
      (μ[(harm t ∩ cert t).indicator (fun _ => (1 : ℝ)) | ℱ t]) ω ≤ cost t ω)
    (ha0 : ∀ t ω, 0 ≤ a t ω) (hspend : ∀ T ω, ∑ t ∈ range T, a t ω ≤ L₀)
    (hfit : ∀ t, ∀ ω ∈ ok t, cost t ω ≤ a t ω)
    (hδ : μ.real (⋃ t, (cert t)ᶜ) ≤ δ) (hη : μ.real (⋃ t, (ok t)ᶜ) ≤ η) :
    μ.real (⋃ t, harm t) ≤ L₀ + δ + η := by
  sorry

/-- **Proposition 12.22(2): the cover asked on the joint event** (as Corollary 5.2's second form asks it). `𝒪 t` is
what the bottleneck has observed before round `t`, and the premise is that, given it, the chance of a harm while the
certificates hold and no entry has failed is at most the public allotment. The events `ok t` need not be in `𝒪 t`. -/
theorem hidden_ledger_joint (𝒪 : Filtration ℕ m) (harm cert ok : ℕ → Set Ω) (a : ℕ → Ω → ℝ) {L₀ δ η : ℝ}
    (hharm : ∀ t, MeasurableSet (harm t)) (hcert : ∀ t, MeasurableSet (cert t)) (hok : ∀ t, MeasurableSet (ok t))
    (ha : ∀ t, Measurable[𝒪 t] (a t))
    (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ[(harm t ∩ (cert t ∩ ok t)).indicator (fun _ => (1 : ℝ)) | 𝒪 t]) ω ≤ a t ω)
    (ha0 : ∀ t ω, 0 ≤ a t ω) (hspend : ∀ T ω, ∑ t ∈ range T, a t ω ≤ L₀)
    (hδ : μ.real (⋃ t, (cert t)ᶜ) ≤ δ) (hη : μ.real (⋃ t, (ok t)ᶜ) ≤ η) :
    μ.real (⋃ t, harm t) ≤ L₀ + δ + η := by
  sorry

/-- **None of the three terms can be dropped.** For all `L₀, δ, η ≥ 0` with sum at most `1` there is a law under which
the harm together with `good` has chance exactly `L₀ + δ`, `good` fails with chance exactly `η`, and the harm has chance
exactly `L₀ + δ + η`. -/
theorem hidden_attained {L₀ δ η : ℝ} (hL : 0 ≤ L₀) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (h1 : L₀ + δ + η ≤ 1) :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (harm good : Set ℝ), MeasurableSet harm ∧ MeasurableSet good ∧
      ν.real (harm ∩ good) = L₀ + δ ∧ ν.real goodᶜ = η ∧ ν.real harm = L₀ + δ + η := by
  sorry

/-- **The failures of single proofs add.** If round `t`'s entry fails with chance at most `e t`, some entry fails, ever,
with chance at most `∑ e t`, whatever the dependence between them; so over an endless horizon it is enough that the
rounds' errors have a finite sum. -/
theorem failures_add (ok : ℕ → Set Ω) (e : ℕ → ℝ) (he0 : ∀ t, 0 ≤ e t) (he : Summable e)
    (h : ∀ t, μ.real (ok t)ᶜ ≤ e t) : μ.real (⋃ t, (ok t)ᶜ) ≤ ∑' t, e t := by
  sorry

omit [IsProbabilityMeasure μ] in
/-- **A schedule with a finite sum.** Group the entries in blocks `i = 0, 1, 2, …` of `2 ^ i` entries each. If each
entry of block `i` fails with chance at most `2 ^ -(l + 2 i + 1)`, some entry fails, ever, with chance at most `2 ^
-l`. -/
theorem schedule_sum (l : ℕ) (bad : (Σ i : ℕ, Fin (2 ^ i)) → Set Ω)
    (h : ∀ x, μ (bad x) ≤ (2⁻¹ : ℝ≥0∞) ^ (l + 2 * x.1 + 1)) : μ (⋃ x, bad x) ≤ (2⁻¹ : ℝ≥0∞) ^ l := by
  sorry

end Bound

/-! ### 2. A check of the sum alone -/

/-- **A check of the sum alone does not suffice.** Hidden shares of `107` and `-7` sum to `100` and pass an allowance of
`100`, while the first ledger, which holds `107`, passes it by `7`: the exposure at work is `107`. -/
theorem sum_only_fails :
    ∃ x : Fin 2 → ℤ, ∑ i, x i ≤ 100 ∧ x 0 = 107 ∧ x 1 = -7 ∧ 100 < x 0 ∧ ∑ i, max (x i) 0 = 107 := by
  sorry

/-- **It bounds nothing.** For every allowance `a` and every `b` there are two hidden figures whose sum passes `a` and
of which the first is above `b`. -/
theorem sum_only_unbounded (a b : ℤ) : ∃ x : Fin 2 → ℤ, ∑ i, x i ≤ a ∧ b < x 0 := by
  sorry

/-- **With ranges the check of the sum suffices.** If no figure is negative, a sum of at most `a` bounds every figure
and every partial sum by `a`. -/
theorem ranges_suffice {ι : Type*} [Fintype ι] (x : ι → ℤ) (hx : ∀ i, 0 ≤ x i) {a : ℤ} (h : ∑ i, x i ≤ a) :
    (∀ i, x i ≤ a) ∧ (∀ T : Finset ι, ∑ i ∈ T, x i ≤ a) ∧ ∑ i, max (x i) 0 ≤ a := by
  sorry

/-- **Where sums are taken modulo `q`, "not negative" is no range.** Every residue is one of `0, …, q - 1`. The figures
`107` and `q - 7`, both in that range, have the residue sum `100`; for `q = 1009` they are `107` and `1002`. -/
theorem residues_need_ranges (q : ℕ) (hq : 107 < q) :
    ∃ x : Fin 2 → ℕ, (∀ i, x i < q) ∧ ((∑ i, x i : ℕ) : ZMod q) = ((100 : ℕ) : ZMod q) ∧ x 0 = 107 ∧
      ∑ i, x i = q + 100 := by
  sorry

/-- (helper) Every total up to `n b` is a sum of `n` figures of at most `b`. -/
theorem exists_sum_eq (b : ℕ) : ∀ n s : ℕ, s ≤ n * b → ∃ x : Fin n → ℕ, (∀ i, x i ≤ b) ∧ ∑ i, x i = s := by
  sorry

/-- **How wide a range may be.** Let `n` hidden figures each be shown to be at most `b`, and let their sum be checked
modulo `q > 0`. The check is right for all such figures (a residue sum equal to `s < q` means a sum equal to `s`)
exactly when `n b < q`. -/
theorem no_wrap_iff (n b q : ℕ) (hq : 0 < q) :
    (∀ x : Fin n → ℕ, (∀ i, x i ≤ b) → ∀ s < q, ((∑ i, x i : ℕ) : ZMod q) = (s : ZMod q) → ∑ i, x i = s) ↔
      n * b < q := by
  sorry

/-! ### 3. Who can open -/

section Threshold

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- **The opening threshold.** Split the openings among `N` holders so that a set of holders can read exactly when it
has at least `k` members. No `f` holders can read, and the rest can read when any `f` are silent, exactly when `f + 1 ≤
k` and `k ≤ N - f` (written `k + f ≤ N`, so that nothing is cut off at zero). -/
theorem threshold_iff (k f : ℕ) :
    ((∀ T : Finset H, T.card ≤ f → ¬ k ≤ T.card) ∧ (∀ T : Finset H, T.card ≤ f → k ≤ Tᶜ.card)) ↔
      f + 1 ≤ k ∧ k + f ≤ Fintype.card H := by
  sorry

/-- **Some threshold serves exactly when `N ≥ 2 f + 1`.** -/
theorem threshold_exists_iff (N f : ℕ) : (∃ k, f + 1 ≤ k ∧ k + f ≤ N) ↔ 2 * f + 1 ≤ N := by
  sorry

/-- **No other way of splitting does better.** Let any family of sets of holders be the ones that can read. Some family
that no `f` holders can read, and that the rest can read when any `f` are silent, exists exactly when `N ≥ 2 f + 1`:
with `N ≤ 2 f` the holders split into two sets of at most `f`, and one's silence leaves only the other to read. -/
theorem sharing_exists_iff (f : ℕ) :
    (∃ canRead : Finset H → Prop,
        (∀ T, T.card ≤ f → ¬ canRead T) ∧ (∀ T, T.card ≤ f → canRead Tᶜ)) ↔ 2 * f + 1 ≤ Fintype.card H := by
  sorry

/-- **How many can block.** For a threshold `k ≤ N`, the silence of the holders in `T` stops a reading exactly when
`T` has at least `N - k + 1` members. -/
theorem block_iff (k : ℕ) (hkN : k ≤ Fintype.card H) (T : Finset H) :
    ¬ k ≤ Tᶜ.card ↔ Fintype.card H - k + 1 ≤ T.card := by
  sorry

/-- **Five signers, two of them captured (Appendix D).** Read `threshold_iff` with the `Q = 5` signers of an entry as
the holders, since only they are sure to hold shares, and `f = 2` of them captured. The one threshold that serves is 3.
-/
theorem worked_five_signers : ∀ k : ℕ, (2 + 1 ≤ k ∧ k + 2 ≤ 5) ↔ k = 3 := by
  sorry

/-- **Seven holders, two of them bad.** The thresholds that serve are 3, 4, and 5. This asks that all seven are sure to
hold shares; one seat that never confirms its share would then block every entry. -/
theorem worked_seven : ∀ k : ℕ, (2 + 1 ≤ k ∧ k + 2 ≤ 7) ↔ k = 3 ∨ k = 4 ∨ k = 5 := by
  sorry

end Threshold

end Veil.HiddenFields
