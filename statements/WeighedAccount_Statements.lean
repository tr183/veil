/-
veil: release 56, a world that may end otherwise: the weighed account and the weakened floor (Section 5). STATEMENTS,
23 December 2026.
Every proof here is `sorry`. The proof file `Veil/WeighedAccount.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.WeighedAccount: the ledger where another cause may end the world

The ledger of Corollary 5.2 counts every round as if it will be reached. Suppose instead that another cause may end the
world in any round. `E t` is the event that round `t` is reached, known to the bottleneck before round `t`; `F t` is
what it has observed by then; given that, round `t + 1` is reached with chance at most `1 − r` where round `t` is, and
not at all elsewhere. A harm of round `t` needs `E t`. Everything here is on any probability space with a filtration,
for allotments that adapt to the past in any way, and under any dependence between rounds.

1. The martingale argument: `account_supermartingale` (what remains of the allowance, weighed by the chance that the
   round is reached, plus what has been charged, is a supermartingale) and `charges_le` (the charges of the rounds that
   are reached come to at most `L₀` in the mean).
2. The weighed account: `weighed_account` by round `T`, `weighed_account_ever` for all time; the bound of Corollary
   5.2's second form needs only `∑ (1 − r) ^ t a t ≤ L₀` on every path. `weighed_account_schedule` allows a rate of the
   other end that changes from round to round. `ledger_ever` is the case `r = 0`: Corollary 5.2's second form for all
   time on any probability space, and `ledger_rounds` the same over any set of rounds. The allotments need not be known
   before the round for the bound, only for `charges_le`.
3. `weighed_account_fixed`: for allotments fixed in advance the chances are asked only given that the round is reached,
   not given every past.
4. `steady_charge`: a steady charge `a` costs `a / r` for all time.
5. The weakened floor: `floor_within`, `weakened_floor`. If a round that is reached harms with chance at least `q` and
   otherwise brings another end with chance at most `r`, the chance of a harm, ever, is at least `q / (q + r − q r)`.
   The two chances are asked only given that the round is reached. `weakened_floor_every_past` is the case where they
   hold given every past. `floor_certain`: at `r = 0` harm is certain.
6. Failing closed: `missed_failure`. If work stops for good at a failure that is noticed, and a share of at most `ζ`
   goes unnoticed, the chance that a failure is ever missed is at most `ζ`; over `k` starts, `k ζ`
   (`missed_failure_starts`).
7. The worked figures.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Veil.WeighedAccount

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. The martingale argument -/

/-- (definition) What remains of the allowance `L₀` before round `t`, with the charge of round `s` weighed by `w s`. -/
noncomputable def left (w : ℕ → ℝ) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  L₀ - ∑ s ∈ range t, w s * a s ω

/-- (definition) The account: what remains, over the weight of the round, where the round is reached; zero elsewhere. -/
noncomputable def account (w : ℕ → ℝ) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (E : ℕ → Set Ω) (t : ℕ) (ω : Ω) : ℝ :=
  left w a L₀ t ω / w t * (E t).indicator (fun _ => 1) ω

/-- (definition) What the rounds reached before round `t` have been charged. -/
noncomputable def charged (a : ℕ → Ω → ℝ) (E : ℕ → Set Ω) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ range t, a s ω * (E s).indicator (fun _ => 1) ω

omit mΩ in
/-- (helper) One more round. -/
theorem left_succ (w : ℕ → ℝ) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (t : ℕ) (ω : Ω) :
    left w a L₀ (t + 1) ω = left w a L₀ t ω - w t * a t ω := by
  sorry

/-- (helper) What remains is between zero and `L₀`. -/
theorem left_bounds (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ha0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) (t : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ left w a L₀ t ω ∧ left w a L₀ t ω ≤ L₀ := by
  sorry

/-- (helper) An allotment is at most the allowance over its weight, so it has a mean. -/
theorem charge_integrable [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ham : ∀ t, StronglyMeasurable[F t] (a t)) (ha0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) (t : ℕ) : Integrable (a t) μ := by
  sorry

/-- **The account is a supermartingale.** Let `w` be weights above zero. If, given the past, the next round is reached
with chance at most `w (t + 1) / w t` where this one is, and not at all elsewhere, and if the weighed allotments, each
known before its round, stay within `L₀` on every path, then what remains over the weight of the round, plus what the
rounds reached so far have been charged, never rises in the mean, given any past. -/
theorem account_supermartingale [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, w t * (μ⟦E (t + 1)|F t⟧) ω ≤ w (t + 1) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ham : ∀ t, StronglyMeasurable[F t] (a t)) (ha0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) :
    Supermartingale (fun t => account w a L₀ E t + charged a E t) F μ := by
  sorry

/-- **The charges of the rounds that are reached come to at most `L₀` in the mean.** With `w 0 = 1`. -/
theorem charges_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (hw0 : w 0 = 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, w t * (μ⟦E (t + 1)|F t⟧) ω ≤ w (t + 1) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ham : ∀ t, StronglyMeasurable[F t] (a t)) (ha0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) (T : ℕ) :
    ∑ t ∈ range T, ∫ ω in E t, a t ω ∂μ ≤ L₀ := by
  sorry

/-! ### 2. The weighed account -/

/-- (helper) The chances of the harms that come while the certificates hold sum to at most `L₀`. The conditional chances
are themselves allotments known before their rounds, so the allotments given need not be. -/
theorem certified_harms_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E H G : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t))
    (hHE : ∀ t, H t ⊆ E t) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (hw0 : w 0 = 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, w t * (μ⟦E (t + 1)|F t⟧) ω ≤ w (t + 1) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) (T : ℕ) :
    ∑ t ∈ range T, μ.real (H t ∩ G t) ≤ L₀ := by
  sorry

/-- (helper) From the certified harms to the harms, by round `T`; the certificates are nested. -/
theorem by_round (H G : ℕ → Set Ω) (hG : Antitone G) (L₀ : ℝ) (T : ℕ) [IsProbabilityMeasure μ]
    (h : ∑ t ∈ range T, μ.real (H t ∩ G t) ≤ L₀) : μ (⋃ t ∈ range T, H t) ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-- (helper) From the certified harms to the harms, for all time. -/
theorem for_all_time [IsProbabilityMeasure μ] (H G : ℕ → Set Ω) (L₀ : ℝ)
    (h : ∀ T, ∑ t ∈ range T, μ.real (H t ∩ G t) ≤ L₀) : μ (⋃ t, H t) ≤ μ (⋂ t, G t)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-- **The weighed account, for a rate that changes from round to round.** The weights are `w 0 = 1` and `w t > 0`; given
the past, round `t + 1` is reached with chance at most `w (t + 1) / w t` where round `t` is, and not at all elsewhere.
A harm of round `t` needs round `t` to be reached. While the certificates hold (`G t`, nested), the chance of a harm in
round `t`, given what the bottleneck has observed, is at most the allotment `a t`. If the weighed allotments stay within
`L₀` on every path, the chance of a harm by round `T` is at most the chance that the certificates fail by `T` plus `L₀`.
-/
theorem weighed_account_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E H G : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t))
    (hG : Antitone G) (hHE : ∀ t, H t ⊆ E t) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (hw0 : w 0 = 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, w t * (μ⟦E (t + 1)|F t⟧) ω ≤ w (t + 1) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) (T : ℕ) :
    μ (⋃ t ∈ range T, H t) ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-- (helper) A fixed rate, in the form of the weights. -/
theorem fixed_rate (F : Filtration ℕ mΩ) (E : ℕ → Set Ω) (r : ℝ) (hr : r < 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, (μ⟦E (t + 1)|F t⟧) ω ≤ (1 - r) * (E t).indicator (fun _ => 1) ω) (t : ℕ) :
    ∀ᵐ ω ∂μ, (1 - r) ^ t * (μ⟦E (t + 1)|F t⟧) ω ≤ (1 - r) ^ (t + 1) * (E t).indicator (fun _ => 1) ω := by
  sorry

/-- **The weighed account.** In every round another cause ends the world with chance at least `r`, given the past: round
`t + 1` is reached with chance at most `1 − r` where round `t` is, and not at all elsewhere. The premises on the harms
and the certificates are those of Corollary 5.2's second form, and a harm of round `t` needs round `t` to be reached.
Then it is enough that `∑ (1 − r) ^ t a t ≤ L₀` on every path, in place of `∑ a t ≤ L₀`: the chance of a harm by round
`T` is at most the chance that the certificates fail by `T` plus `L₀`. -/
theorem weighed_account [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E H G : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t))
    (hG : Antitone G) (hHE : ∀ t, H t ⊆ E t) (r : ℝ) (hr : r < 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, (μ⟦E (t + 1)|F t⟧) ω ≤ (1 - r) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, (1 - r) ^ t * a t ω ≤ L₀) (T : ℕ) :
    μ (⋃ t ∈ range T, H t) ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-- **The weighed account, for all time.** Under the premises of `weighed_account`, the chance of a harm, ever, is at
most the chance that the certificates ever fail plus `L₀`. The certificates need not be nested. -/
theorem weighed_account_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E H G : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t))
    (hHE : ∀ t, H t ⊆ E t) (r : ℝ) (hr : r < 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, (μ⟦E (t + 1)|F t⟧) ω ≤ (1 - r) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, (1 - r) ^ t * a t ω ≤ L₀) :
    μ (⋃ t, H t) ≤ μ (⋂ t, G t)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-- **The ledger is the case `r = 0`.** Corollary 5.2, second form, for all time, on any probability space with a
filtration: where nothing else ends the world, allotments within `L₀` on every path bound the chance of a harm, ever, by
the chance that the certificates ever fail plus `L₀`. -/
theorem ledger_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H G : ℕ → Set Ω)
    (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t)) (a : ℕ → Ω → ℝ) (L₀ : ℝ)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω) (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, a t ω ≤ L₀) :
    μ (⋃ t, H t) ≤ μ (⋂ t, G t)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-- **The ledger over a set of rounds.** The same for the harms of the rounds in `J` alone, finitely many or infinitely
many: only the charges and the certificates of those rounds enter. -/
theorem ledger_rounds [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (J : Set ℕ) [DecidablePred (· ∈ J)]
    (H G : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t)) (a : ℕ → Ω → ℝ) (L₀ : ℝ)
    (hcover : ∀ t ∈ J, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T with t ∈ J, a t ω ≤ L₀) :
    μ (⋃ t ∈ J, H t) ≤ μ (⋂ t ∈ J, G t)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-! ### 3. Allotments fixed in advance -/

/-- **Allotments fixed in advance.** If the allotments do not adapt to the past, the chances are asked only given that
the round is reached: round `t + 1` is reached with chance at most `1 − r` times that of round `t`, and a round that is
reached harms, with the certificates holding, with chance at most `a t`. -/
theorem weighed_account_fixed [IsProbabilityMeasure μ] (E H G : ℕ → Set Ω) (r : ℝ) (hr : r ≤ 1)
    (hreach : ∀ t, μ.real (E (t + 1)) ≤ (1 - r) * μ.real (E t)) (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (L₀ : ℝ)
    (hcover : ∀ t, μ.real (H t ∩ G t) ≤ a t * μ.real (E t)) (hL : ∀ T, ∑ t ∈ range T, (1 - r) ^ t * a t ≤ L₀) :
    μ (⋃ t, H t) ≤ μ (⋂ t, G t)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-! ### 4. A steady charge -/

/-- **A steady charge `a` costs `a / r` for all time.** The weighed charges of a steady allotment sum to `a / r`, and by
any round to less; so an allowance of `a / r` carries it forever, and no smaller one does. -/
theorem steady_charge (a r : ℝ) (ha : 0 ≤ a) (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' t : ℕ, (1 - r) ^ t * a = a / r ∧ ∀ L₀ : ℝ, (∀ T, ∑ t ∈ range T, (1 - r) ^ t * a ≤ L₀) ↔ a / r ≤ L₀ := by
  sorry

/-! ### 5. The weakened floor -/

/-- (definition) The rounds that are reached: neither a harm nor another end has come before round `t`. -/
def reached (H X : ℕ → Set Ω) (t : ℕ) : Set Ω := {ω | ∀ s < t, ω ∉ H s ∧ ω ∉ X s}

omit mΩ in
/-- (helper) One more round. -/
theorem reached_succ (H X : ℕ → Set Ω) (t : ℕ) :
    reached H X (t + 1) = (reached H X t \ H t) \ ((X t \ H t) ∩ reached H X t) := by
  sorry

omit mΩ in
/-- (helper) Whether a round is reached is measurable. -/
theorem measurableSet_reached {m : MeasurableSpace Ω} (H X : ℕ → Set Ω) (t : ℕ)
    (hH : ∀ s < t, MeasurableSet[m] (H s)) (hX : ∀ s < t, MeasurableSet[m] (X s)) :
    MeasurableSet[m] (reached H X t) := by
  sorry

/-- (helper) The recursion of the floor, on numbers: `ρ t` is the chance that round `t` is reached and `h t` that it is
reached and harms. -/
theorem floor_numbers (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (p : ℕ → ℝ) (hp0 : p 0 = 0)
    (hp : ∀ n, p (n + 1) = q + (1 - q) * (1 - r) * p n) (ρ h : ℕ → ℝ)
    (hq : ∀ t, q * ρ t ≤ h t) (hr : ∀ t, (1 - r) * (ρ t - h t) ≤ ρ (t + 1)) (n : ℕ) :
    (0 ≤ p n ∧ p n ≤ 1) ∧ ∀ t, p n * ρ t ≤ ∑ s ∈ range n, h (t + s) := by
  sorry

/-- (helper) The recursion in closed form, and its limit. -/
theorem floor_closed (q r : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < q + r - q * r ∧ (∀ n : ℕ, q / (q + r - q * r) * (1 - ((1 - q) * (1 - r)) ^ (n + 1)) =
      q + (1 - q) * (1 - r) * (q / (q + r - q * r) * (1 - ((1 - q) * (1 - r)) ^ n))) ∧
      Tendsto (fun n : ℕ => q / (q + r - q * r) * (1 - ((1 - q) * (1 - r)) ^ n)) atTop (𝓝 (q / (q + r - q * r))) := by
  sorry

/-- **The weakened floor, by round `n`.** Let a round that is reached harm with chance at least `q > 0`, and let one
that is reached and does not harm bring another end with chance at most `r`; both chances are given only that the round
is reached. Then the chance of a harm within `n` rounds is at least `q / (q + r − q r) (1 − ((1 − q) (1 − r)) ^ n)`,
the `p n` with `p 0 = 0` and `p (n + 1) = q + (1 − q) (1 − r) p n`. -/
theorem floor_within [IsProbabilityMeasure μ] (H X : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t))
    (hX : ∀ t, MeasurableSet (X t)) (q r : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hq : ∀ t, q * μ.real (reached H X t) ≤ μ.real (H t ∩ reached H X t))
    (hr : ∀ t, μ.real ((X t \ H t) ∩ reached H X t) ≤ r * μ.real (reached H X t \ H t)) (n : ℕ) :
    q / (q + r - q * r) * (1 - ((1 - q) * (1 - r)) ^ n) ≤ μ.real {ω | ∃ t < n, ω ∈ H t ∧ ω ∈ reached H X t} := by
  sorry

/-- **The weakened floor.** Under the premises of `floor_within`, the chance of a harm, ever, is at least
`q / (q + r − q r)`. -/
theorem weakened_floor [IsProbabilityMeasure μ] (H X : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t))
    (hX : ∀ t, MeasurableSet (X t)) (q r : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hq : ∀ t, q * μ.real (reached H X t) ≤ μ.real (H t ∩ reached H X t))
    (hr : ∀ t, μ.real ((X t \ H t) ∩ reached H X t) ≤ r * μ.real (reached H X t \ H t)) :
    q / (q + r - q * r) ≤ μ.real {ω | ∃ t, ω ∈ H t ∧ ω ∈ reached H X t} := by
  sorry

/-- **The weakened floor, with the chances given every past.** If, given every past at which a round is reached, the
round harms with chance at least `q`, and brings another end without a harm with chance at most `r` times the chance
that it does not harm, the chance of a harm, ever, is at least `q / (q + r − q r)`. -/
theorem weakened_floor_every_past [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H X : ℕ → Set Ω)
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hX : ∀ t, MeasurableSet[F (t + 1)] (X t)) (q r : ℝ) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hq : ∀ t, ∀ᵐ ω ∂μ, ω ∈ reached H X t → q ≤ (μ⟦H t|F t⟧) ω)
    (hr : ∀ t, ∀ᵐ ω ∂μ, ω ∈ reached H X t → (μ⟦X t \ H t|F t⟧) ω ≤ r * (μ⟦(H t)ᶜ|F t⟧) ω) :
    q / (q + r - q * r) ≤ μ.real {ω | ∃ t, ω ∈ H t ∧ ω ∈ reached H X t} := by
  sorry

/-- **At `r = 0` harm is certain,** and the number `q / (q + r − q r)` is the fixed point of the recursion: it rises
with `q` and falls with `r`. -/
theorem floor_certain (q r : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    q / (q + 0 - q * 0) = 1 ∧ (∀ x : ℝ, x = q + (1 - q) * (1 - r) * x ↔ x = q / (q + r - q * r)) ∧
      (∀ q' r' : ℝ, q ≤ q' → q' ≤ 1 → 0 ≤ r' → r' ≤ r → q / (q + r - q * r) ≤ q' / (q' + r' - q' * r')) := by
  sorry

/-! ### 6. Failing closed -/

/-- **Failing closed.** `D t` is a first failure of the structure in round `t`, so at most one of the `D t` comes, and
`M t` one that goes unnoticed. If in every round, given the past, a missed failure has at most `ζ` times the chance of a
failure, the chance that a failure is ever missed is at most `ζ` times the chance that one ever comes, so at most `ζ`,
for all time and whatever the chances of failure are. -/
theorem missed_failure [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D M : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet (D t)) (hM : ∀ t, MeasurableSet (M t)) (hdis : Pairwise fun s t => Disjoint (D s) (D t))
    (ζ : ℝ) (hζ : 0 ≤ ζ) (h : ∀ t, ∀ᵐ ω ∂μ, (μ⟦M t|F t⟧) ω ≤ ζ * (μ⟦D t|F t⟧) ω) :
    μ (⋃ t, M t) ≤ ENNReal.ofReal ζ * μ (⋃ t, D t) ∧ μ (⋃ t, M t) ≤ ENNReal.ofReal ζ := by
  sorry

/-- **Over `k` starts.** If work starts at most `k` times, each time with the structure whole, the chance that a
failure is ever missed is at most `k ζ`. -/
theorem missed_failure_starts [IsProbabilityMeasure μ] (k : ℕ) (M : ℕ → ℕ → Set Ω) (ζ : ℝ)
    (h : ∀ i < k, μ (⋃ t, M i t) ≤ ENNReal.ofReal ζ) :
    μ (⋃ i ∈ range k, ⋃ t, M i t) ≤ k * ENNReal.ofReal ζ := by
  sorry

/-! ### 7. The worked figures -/

/-- **What the account carries.** At `L₀ = 9 / 1000`, a chance of another end of `1 / 1000` a round carries `9 · 10⁻⁶` a
round forever, a tenth of `9 · 10⁻⁵`; a chance of one in a thousand a year, a round being a day, carries `2.5 · 10⁻⁸`,
less than a three-thousandth of it. -/
theorem worked_carried (L r : ℝ) (hL : L = 9 / 1000) (hr : r = 1 / 1000 / 365.25) :
    L * (1 / 1000) = 9 / 100000 / 10 ∧ |L * r - 25 / 10 ^ 9| ≤ 5 / 10 ^ 10 ∧ L * r < 9 / 100000 / 3000 := by
  sorry

/-- **What two floors become.** At a chance of another end of one in a thousand a year, a round being a day, a floor of
`6 · 10⁻⁵` a round brings a harm with chance `0.956`, and one of `1.21 · 10⁻⁸` with chance `0.004`. -/
theorem worked_floors (f : ℝ → ℝ) (r : ℝ) (hr : r = 1 / 1000 / 365.25) (hf : f = fun q => q / (q + r - q * r)) :
    |f (6 / 100000) - 956 / 1000| ≤ 5 / 10000 ∧ |f (121 / 10 ^ 10) - 4 / 1000| ≤ 5 / 10000 := by
  sorry

end Veil.WeighedAccount
