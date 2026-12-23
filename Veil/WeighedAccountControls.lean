/-
veil: release 56, negative controls for `Veil.WeighedAccount` (Section 5). PROOFS, 23 December 2026.
The statements are those of statements/WeighedAccountControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.WeighedAccount
import Veil.BlindRace

/-!
# Veil.WeighedAccountControls: what each premise of the weighed account and of the weakened floor is for

Each control keeps the other premises and drops one.

1. The rate of the other end: if nothing else ends the world and the account is weighed at a stated `r > 0`, a harm that
   is certain can cost as little as one likes (`needs_the_rate`).
2. A harm needs its round to be reached (`needs_reached`).
3. The certificates are nested, for the bound by round `T` (`needs_nested`); the bound for all time does without.
4. The bottleneck knows whether the round is reached (`needs_known`).
5. The weighed sum is bounded on every path; a bound in the mean is not enough (`needs_every_path`).
6. For allotments that adapt, the rate must hold given the past, not on average (`needs_rate_given_past`); for
   allotments fixed in advance the average is enough (`Veil.WeighedAccount.weighed_account_fixed`).
7. The weakened floor is attained by independent rounds (`floor_attained`). If the other end comes before the harm in
   its round, the chance is lower, `q (1 − r) / (q + r − q r)` (`other_end_first`). The chance of a harm must be given
   that the round is reached, not on average (`floor_needs_reached`).
8. Failing closed bounds all time only by ending the work: if work starts again after every repair, a missed failure is
   certain at every share `ζ > 0` (`unlimited_starts`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.WeighedAccount Veil.BlindRace

namespace Veil.WeighedAccountControls

section General

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) The chance of the certain event, given anything. -/
theorem cond_univ [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (ω : Ω) :
    (μ⟦(Set.univ : Set Ω)|m⟧) ω = 1 := by
  rw [Set.indicator_univ, condExp_const hm]

/-- (helper) The chance of the empty event, given anything. -/
theorem cond_empty (m : MeasurableSpace Ω) (ω : Ω) : (μ⟦(∅ : Set Ω)|m⟧) ω = 0 := by
  have h1 : ((∅ : Set Ω).indicator fun _ => (1 : ℝ)) = 0 := by ext; simp
  rw [h1, condExp_zero]; rfl

/-- (definition) A harm that comes for certain in round `n`, and only then. -/
def lateHarm (Ω : Type*) (n t : ℕ) : Set Ω := {_ω | t = n}

/-- (helper) Its chance in each round, given anything, and ever. -/
theorem lateHarm_facts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (n : ℕ) :
    (∀ t, MeasurableSet (lateHarm Ω n t)) ∧
    (∀ t, ∀ ω, (μ⟦lateHarm Ω n t|F t⟧) ω = if t = n then 1 else 0) ∧ μ (⋃ t, lateHarm Ω n t) = 1 := by
  have h1 : lateHarm Ω n n = Set.univ := by ext; simp [lateHarm]
  have h2 : ∀ t, t ≠ n → lateHarm Ω n t = ∅ := fun t ht => by ext; simp [lateHarm, ht]
  refine ⟨fun t => MeasurableSet.const _, fun t ω => ?_, ?_⟩
  · by_cases ht : t = n
    · rw [ht, h1, cond_univ _ (F.le n), ite_eq_left rfl]
    · rw [h2 t ht, cond_empty, ite_eq_right ht]
  · have h3 : ⋃ t, lateHarm Ω n t = Set.univ :=
      Set.eq_univ_of_univ_subset (h1 ▸ Set.subset_iUnion (lateHarm Ω n) n)
    rw [h3, measure_univ]

/-- (helper) What it costs in the weighed account. -/
theorem lateHarm_cost (r : ℝ) (hr : r ≤ 1) (n T : ℕ) :
    ∑ t ∈ range T, (1 - r) ^ t * (if t = n then (1 : ℝ) else 0) ≤ (1 - r) ^ n := by
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
  split_ifs
  · exact le_rfl
  · exact pow_nonneg (by linarith) n

/-! ### 1. The rate of the other end -/

/-- **The rate must be true.** On any probability space where nothing else ends the world, let the account be weighed at
a stated `r`. A harm that comes for certain in round `n` is charged in full, `1`, in its round, and its weighed cost is
`(1 − r) ^ n`, which is as small as one likes if `r > 0`. So a rate stated above the true one breaks the bound at every
`L₀ > 0`. -/
theorem needs_the_rate [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (r L₀ : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hL₀ : 0 < L₀) :
    ∃ (H : ℕ → Set Ω) (a : ℕ → ℝ), (∀ t, MeasurableSet (H t)) ∧ (∀ t, 0 ≤ a t) ∧
      (∀ t, ∀ᵐ ω ∂μ, (μ⟦H t|F t⟧) ω ≤ a t) ∧ (∀ T, ∑ t ∈ range T, (1 - r) ^ t * a t ≤ L₀) ∧
      μ (⋃ t, H t) = 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hL₀ (by linarith : 1 - r < 1)
  obtain ⟨h1, h2, h3⟩ := lateHarm_facts (μ := μ) F n
  exact ⟨lateHarm Ω n, fun t => if t = n then 1 else 0, h1, fun t => by beta_reduce; split_ifs <;> norm_num,
    fun t => Eventually.of_forall fun ω => (h2 t ω).le, fun T => (lateHarm_cost r hr1 n T).trans hn.le, h3⟩

/-! ### 2. A harm needs its round to be reached -/

/-- **A harm that comes after the end.** The world ends after round `0` for certain, so the premise on the other end
holds at every `r ≤ 1`. If a harm can come in a round that is not reached, a certain one costs `(1 − r) ^ n` as before.
-/
theorem needs_reached [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (r L₀ : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hL₀ : 0 < L₀) :
    ∃ (E H : ℕ → Set Ω) (a : ℕ → ℝ), E 0 = Set.univ ∧ (∀ t, MeasurableSet[F t] (E t)) ∧
      (∀ t, ∀ᵐ ω ∂μ, (μ⟦E (t + 1)|F t⟧) ω ≤ (1 - r) * (E t).indicator (fun _ => 1) ω) ∧
      (∀ t, MeasurableSet (H t)) ∧ (∀ t, 0 ≤ a t) ∧
      (∀ t, ∀ᵐ ω ∂μ, (μ⟦H t|F t⟧) ω ≤ a t) ∧ (∀ T, ∑ t ∈ range T, (1 - r) ^ t * a t ≤ L₀) ∧
      μ (⋃ t, H t) = 1 := by
  obtain ⟨H, a, h1, h2, h3, h4, h5⟩ := needs_the_rate (μ := μ) F r L₀ hr0 hr1 hL₀
  refine ⟨lateHarm Ω 0, H, a, by ext; simp [lateHarm], fun t => MeasurableSet.const _, fun t => ?_, h1, h2, h3, h4, h5⟩
  refine Eventually.of_forall fun ω => ?_
  have h6 : lateHarm Ω 0 (t + 1) = ∅ := by ext; simp [lateHarm]
  rw [h6, cond_empty]
  exact mul_nonneg (by linarith) (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)

/-! ### 3. Nested certificates -/

/-- **Certificates that fail and hold again.** The certificates fail in round `0`, where the harm comes for certain, and
hold from round `1` on. No allotment is spent, and the chance that they fail at round `1` is zero; the harm by round `1`
is certain. So the bound by round `T` needs a failure to last. -/
theorem needs_nested [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) :
    ∃ H G : ℕ → Set Ω, (∀ t, MeasurableSet (H t)) ∧ (∀ t, MeasurableSet (G t)) ∧
      (∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ 0) ∧ μ (G 1)ᶜ = 0 ∧ μ (⋃ t ∈ range 1, H t) = 1 := by
  refine ⟨lateHarm Ω 0, fun t => {_ω | t ≠ 0}, fun t => MeasurableSet.const _, fun t => MeasurableSet.const _,
    fun t => Eventually.of_forall fun ω => ?_, ?_, ?_⟩
  · have h1 : lateHarm Ω 0 t ∩ {_ω | t ≠ 0} = ∅ := by ext; simp [lateHarm]
    rw [h1, cond_empty]
  · have h1 : {_ω : Ω | (1 : ℕ) ≠ 0}ᶜ = ∅ := by ext; simp
    rw [h1, measure_empty]
  · have h1 : ⋃ t ∈ range 1, lateHarm Ω 0 t = Set.univ := by ext; simp [lateHarm]
    rw [h1, measure_univ]

end General

/-! ### 4. The bottleneck knows whether the round is reached -/

/-- (definition) One half, as a chance. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- (helper) A fair coin. -/
theorem fair_coin (b : Bool) : (coin half).real {b} = 1 / 2 := by
  cases b
  · rw [measureReal_def, coin_false, ENNReal.toReal_ofReal (by norm_num [half])]; norm_num [half]
  · rw [measureReal_def, coin_true, ENNReal.toReal_ofReal (by norm_num [half])]; norm_num [half]

/-- (definition) The world that a fair coin ends after round `0`: round `0` is reached, round `1` if the coin shows
`true`, and no later round. -/
def coinWorld (t : ℕ) : Set Bool := {b | t = 0 ∨ (t = 1 ∧ b = true)}

/-- (helper) Its rounds. -/
theorem coinWorld_rounds : coinWorld 0 = Set.univ ∧ coinWorld 1 = {true} ∧ ∀ t, coinWorld (t + 2) = ∅ := by
  refine ⟨by ext; simp [coinWorld], by ext; simp [coinWorld], fun t => by ext; simp [coinWorld]⟩

/-- **A bottleneck that does not know whether the round is reached.** It observes nothing. A fair coin ends the world
after round `0`, so the rate is `r = 1/2`, given the past as it sees it. A harm comes in round `1` if that round is
reached. Seen from the bottleneck its chance is `1/2`, so its allotment is `1/2` and its weighed cost `1/4`; and its
chance is `1/2`. -/
theorem needs_known :
    let F : Filtration ℕ (inferInstance : MeasurableSpace Bool) := ⊥
    coinWorld 0 = Set.univ ∧
    (∀ t, ∀ᵐ ω ∂coin half, ((coin half)⟦coinWorld (t + 1)|F t⟧) ω ≤
      (1 - 1 / 2) * (coinWorld t).indicator (fun _ => 1) ω) ∧
    ∃ (H : ℕ → Set Bool) (a : ℕ → ℝ), (∀ t, MeasurableSet (H t)) ∧ (∀ t, H t ⊆ coinWorld t) ∧ (∀ t, 0 ≤ a t) ∧
      (∀ t, ∀ᵐ ω ∂coin half, ((coin half)⟦H t|F t⟧) ω ≤ a t) ∧
      (∀ T, ∑ t ∈ range T, (1 - 1 / 2) ^ t * a t ≤ 1 / 4) ∧ (coin half).real (⋃ t, H t) = 1 / 2 := by
  intro F
  have hbot : ∀ (A : Set Bool) (t : ℕ) (ω : Bool), ((coin half)⟦A|F t⟧) ω = (coin half).real A := fun A t ω => by
    change ((coin half)[A.indicator (fun _ => (1 : ℝ))|(⊥ : MeasurableSpace Bool)]) ω = _
    rw [condExp_bot, integral_indicator (Set.toFinite A).measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  obtain ⟨e0, e1, e2⟩ := coinWorld_rounds
  refine ⟨e0, fun t => Eventually.of_forall fun ω => ?_, fun t => if t = 1 then {true} else ∅,
    fun t => if t = 1 then 1 / 2 else 0, fun t => (Set.toFinite _).measurableSet, fun t => ?_,
    fun t => by beta_reduce; split_ifs <;> norm_num, fun t => Eventually.of_forall fun ω => ?_, fun T => ?_, ?_⟩
  · rw [hbot]
    rcases t with _ | t
    · rw [e1, e0, fair_coin]; simp; norm_num
    · rw [e2 t, measureReal_empty]
      exact mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  · beta_reduce
    by_cases ht : t = 1
    · rw [ht, e1, ite_eq_left rfl]
    · rw [ite_eq_right ht]; exact Set.empty_subset _
  · rw [hbot]
    beta_reduce
    by_cases ht : t = 1
    · rw [ite_eq_left ht, ite_eq_left ht, fair_coin]
    · rw [ite_eq_right ht, ite_eq_right ht, measureReal_empty]
  · simp only [mul_ite, mul_zero, sum_ite_eq', mem_range]
    split_ifs <;> norm_num
  · have h1 : ⋃ t : ℕ, (if t = 1 then {true} else ∅ : Set Bool) = {true} := by
      ext b
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨t, h⟩ => by
        by_cases ht : t = 1
        · rwa [ite_eq_left ht] at h
        · rw [ite_eq_right ht] at h; exact h.elim, fun h => ⟨1, by rwa [ite_eq_left rfl]⟩⟩
    rw [h1, fair_coin]

/-! ### 5. The weighed sum on every path -/

/-- (helper) Nothing, and then the coin. -/
@[instance_reducible]
def seenBy : ℕ → MeasurableSpace Bool
  | 0 => ⊥
  | _ + 1 => inferInstance

/-- (definition) What a bottleneck has observed that sees the coin after round `0`. -/
def seen : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq := seenBy
  mono' := fun s t h => by
    rcases s with _ | s
    · exact bot_le (a := seenBy t)
    · rcases t with _ | t
      · exact absurd h (Nat.not_succ_le_zero s)
      · exact le_refl (seenBy (s + 1))
  le' := fun t => by
    rcases t with _ | t
    · exact bot_le (a := (inferInstance : MeasurableSpace Bool))
    · exact le_refl (inferInstance : MeasurableSpace Bool)

/-- **A bound in the mean is not enough.** The same world, seen: the bottleneck knows before round `1` whether that
round is reached. A harm comes in round `1` whenever it is reached. Its allotment is `1` if the round is reached and `0`
otherwise; the weighed sum is `1/2` on one path and `0` on the other, `1/4` in the mean, and the chance of the harm is
`1/2`. So `∑ (1 − r) ^ t a t ≤ L₀` is needed on every path. -/
theorem needs_every_path :
    coinWorld 0 = Set.univ ∧ (∀ t, MeasurableSet[seen t] (coinWorld t)) ∧
    (∀ t, ∀ᵐ ω ∂coin half, ((coin half)⟦coinWorld (t + 1)|seen t⟧) ω ≤
      (1 - 1 / 2) * (coinWorld t).indicator (fun _ => 1) ω) ∧
    ∃ (H : ℕ → Set Bool) (a : ℕ → Bool → ℝ), (∀ t, MeasurableSet (H t)) ∧ (∀ t, H t ⊆ coinWorld t) ∧
      (∀ t ω, 0 ≤ a t ω) ∧ (∀ t, StronglyMeasurable[seen t] (a t)) ∧
      (∀ t, ∀ᵐ ω ∂coin half, ((coin half)⟦H t|seen t⟧) ω ≤ a t ω) ∧
      (∀ T, ∫ ω, ∑ t ∈ range T, (1 - 1 / 2) ^ t * a t ω ∂coin half ≤ 1 / 4) ∧
      (coin half).real (⋃ t, H t) = 1 / 2 := by
  have hseen0 : seen 0 = (⊥ : MeasurableSpace Bool) := rfl
  have hseen : ∀ t, seen (t + 1) = (inferInstance : MeasurableSpace Bool) := fun _ => rfl
  have hbot : ∀ (A : Set Bool) (ω : Bool), ((coin half)⟦A|seen 0⟧) ω = (coin half).real A := fun A ω => by
    rw [hseen0, condExp_bot, integral_indicator (Set.toFinite A).measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  have htop : ∀ (A : Set Bool) (t : ℕ) (ω : Bool), ((coin half)⟦A|seen (t + 1)⟧) ω = A.indicator (fun _ => 1) ω :=
    fun A t ω => by
      have hA : MeasurableSet A := (Set.toFinite A).measurableSet
      have h1 : StronglyMeasurable (A.indicator fun _ => (1 : ℝ)) := stronglyMeasurable_const.indicator hA
      have h2 : Integrable (A.indicator fun _ => (1 : ℝ)) (coin half) := (integrable_const _).indicator hA
      exact congr_fun (condExp_of_stronglyMeasurable (m := (inferInstance : MeasurableSpace Bool)) le_rfl h1 h2) ω
  obtain ⟨e0, e1, e2⟩ := coinWorld_rounds
  have hU : ⋃ t : ℕ, (if t = 1 then {true} else ∅ : Set Bool) = {true} := by
    ext b
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨t, h⟩ => by
      by_cases ht : t = 1
      · rwa [ite_eq_left ht] at h
      · rw [ite_eq_right ht] at h; exact h.elim, fun h => ⟨1, by rwa [ite_eq_left rfl]⟩⟩
  refine ⟨e0, fun t => ?_, fun t => Eventually.of_forall fun ω => ?_, fun t => if t = 1 then {true} else ∅,
    fun t => (if t = 1 then {true} else ∅ : Set Bool).indicator fun _ => 1,
    fun t => (Set.toFinite _).measurableSet, fun t => ?_,
    fun t ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω, fun t => ?_,
    fun t => Eventually.of_forall fun ω => ?_, fun T => ?_, by rw [hU, fair_coin]⟩
  · rcases t with _ | t
    · rw [e0]; exact MeasurableSet.univ
    · rw [hseen]; exact (Set.toFinite _).measurableSet
  · rcases t with _ | t
    · rw [hbot, e1, e0, fair_coin]; simp; norm_num
    · rw [e2 t, cond_empty]
      exact mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  · beta_reduce
    by_cases ht : t = 1
    · rw [ht, e1, ite_eq_left rfl]
    · rw [ite_eq_right ht]; exact Set.empty_subset _
  · rcases t with _ | t
    · have h1 : ((if (0 : ℕ) = 1 then {true} else ∅ : Set Bool).indicator fun _ => (1 : ℝ)) = fun _ => 0 := by
        ext; simp
      beta_reduce
      rw [h1]; exact stronglyMeasurable_const
    · exact (stronglyMeasurable_const (β := ℝ)).indicator (by rw [hseen]; exact (Set.toFinite _).measurableSet)
  · rcases t with _ | t
    · rw [hbot]; simp
    · rw [htop]
  · have h1 : ∀ ω : Bool, ∑ t ∈ range T, (1 - 1 / 2 : ℝ) ^ t *
        (if t = 1 then {true} else ∅ : Set Bool).indicator (fun _ => 1) ω ≤
        1 / 2 * ({true} : Set Bool).indicator (fun _ => 1) ω := fun ω => by
      have h2 : ∀ t ∈ range T, (1 - 1 / 2 : ℝ) ^ t *
          (if t = 1 then {true} else ∅ : Set Bool).indicator (fun _ => 1) ω =
          if t = 1 then 1 / 2 * ({true} : Set Bool).indicator (fun _ => 1) ω else 0 := fun t _ => by
        by_cases ht : t = 1
        · rw [ite_eq_left ht, ite_eq_left ht, ht]; norm_num
        · rw [ite_eq_right ht, ite_eq_right ht]; simp
      rw [sum_congr rfl h2, sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    refine (integral_mono Integrable.of_finite Integrable.of_finite h1).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_indicator (Set.toFinite _).measurableSet, setIntegral_const, fair_coin,
      smul_eq_mul]
    norm_num

/-! ### 6. The rate given the past -/

/-- (definition) The outcomes of rounds `0, …, t`: what is known before round `t` when the first coin is known from the
start. -/
def pastFrom : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool × Bool)) where
  seq t := past (Bool × Bool) (t + 1)
  mono' := fun _ _ h => (past (Bool × Bool)).mono (Nat.succ_le_succ h)
  le' := fun t => (past (Bool × Bool)).le (t + 1)

/-- (definition) The world that a fair coin ends after round `0`, on the space of independent rounds. -/
def knownWorld (t : ℕ) : Set (ℕ → Bool × Bool) := {ω | t = 0 ∨ (t = 1 ∧ ω ∈ blindIn 0)}

/-- **For allotments that adapt, the rate must hold given the past.** A fair coin decides whether round `1` is reached,
and no later round is; so on average round `t + 1` is reached with half the chance of round `t`. The bottleneck knows
the coin from the start. If round `1` will not be reached it allots `1/2` to round `0`, where a harm comes with that
chance; if it will be, it allots `1` to round `1`, where the harm is then certain. On every path the weighed sum is
`1/2`, and the chance of a harm is `3/4`. -/
theorem needs_rate_given_past :
    knownWorld 0 = Set.univ ∧ (∀ t, MeasurableSet[pastFrom t] (knownWorld t)) ∧
    (∀ t, (rounds half half).real (knownWorld (t + 1)) ≤ (1 - 1 / 2) * (rounds half half).real (knownWorld t)) ∧
    ∃ (H : ℕ → Set (ℕ → Bool × Bool)) (a : ℕ → (ℕ → Bool × Bool) → ℝ), (∀ t, MeasurableSet (H t)) ∧
      (∀ t, H t ⊆ knownWorld t) ∧ (∀ t ω, 0 ≤ a t ω) ∧ (∀ t, StronglyMeasurable[pastFrom t] (a t)) ∧
      (∀ t, ∀ᵐ ω ∂rounds half half, ((rounds half half)⟦H t|pastFrom t⟧) ω ≤ a t ω) ∧
      (∀ T ω, ∑ t ∈ range T, (1 - 1 / 2) ^ t * a t ω ≤ 1 / 2) ∧
      (rounds half half).real (⋃ t, H t) = 3 / 4 := by
  set P := rounds half half with hP
  have hb : MeasurableSet[past (Bool × Bool) 1] (blindIn 0) := blindIn_known 0
  have hb' : MeasurableSet (blindIn 0) := (past (Bool × Bool)).le 1 _ hb
  have hh' : MeasurableSet (harmIn 1) := (past (Bool × Bool)).le 2 _ (harmIn_known 1)
  have hbv : P.real (blindIn 0) = 1 / 2 := by
    have h1 := integral_congr_ae (rounds_blind half half 0)
    rw [integral_condExp ((past (Bool × Bool)).le 0), integral_indicator hb', setIntegral_const, integral_const,
      probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul] at h1
    rw [h1]; norm_num [half]
  have hC : P⟦(blindIn 0)ᶜ ∩ harmIn 1|past (Bool × Bool) 1⟧ =ᵐ[P]
      (blindIn 0)ᶜ.indicator fun _ => (1 / 2 : ℝ) := by
    have h1 : ((blindIn 0)ᶜ ∩ harmIn 1).indicator (fun _ => (1 : ℝ)) =
        (blindIn 0)ᶜ.indicator ((harmIn 1).indicator fun _ => (1 : ℝ)) := (Set.indicator_indicator _ _ _).symm
    rw [h1]
    refine (condExp_indicator ((integrable_const _).indicator hh') hb.compl).trans ?_
    filter_upwards [rounds_harm half half 1] with ω h2
    by_cases hω : ω ∈ (blindIn 0)ᶜ
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, h2]; norm_num [half]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have hCv : P.real ((blindIn 0)ᶜ ∩ harmIn 1) = 1 / 4 := by
    have h1 := integral_congr_ae hC
    rw [integral_condExp ((past (Bool × Bool)).le 1), integral_indicator (hb'.compl.inter hh'), setIntegral_const,
      integral_indicator hb'.compl, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, probReal_compl_eq_one_sub hb',
      hbv] at h1
    rw [h1]; norm_num
  have e0 : knownWorld 0 = Set.univ := by ext; simp [knownWorld]
  have e1 : knownWorld 1 = blindIn 0 := by ext; simp [knownWorld]
  have e2 : ∀ t, knownWorld (t + 2) = ∅ := fun t => by ext; simp [knownWorld]
  let H : ℕ → Set (ℕ → Bool × Bool) := fun t => match t with
    | 0 => (blindIn 0)ᶜ ∩ harmIn 1
    | 1 => blindIn 0
    | _ + 2 => ∅
  let a : ℕ → (ℕ → Bool × Bool) → ℝ := fun t => match t with
    | 0 => (blindIn 0)ᶜ.indicator fun _ => 1 / 2
    | 1 => (blindIn 0).indicator fun _ => 1
    | _ + 2 => fun _ => 0
  have hpf : ∀ t, MeasurableSet[pastFrom t] (blindIn 0) := fun t =>
    (past (Bool × Bool)).mono (Nat.succ_le_succ (Nat.zero_le t)) _ hb
  refine ⟨e0, fun t => ?_, fun t => ?_, H, a, fun t => ?_, fun t => ?_, fun t ω => ?_, fun t => ?_, fun t => ?_,
    fun T ω => ?_, ?_⟩
  · rcases t with _ | _ | t
    · rw [e0]; exact MeasurableSet.univ
    · rw [e1]; exact hpf 1
    · rw [e2]; exact @MeasurableSet.empty _ (pastFrom (t + 2))
  · rcases t with _ | t
    · rw [e1, e0, hbv, probReal_univ]; norm_num
    · rw [e2, measureReal_empty]; exact mul_nonneg (by norm_num) measureReal_nonneg
  · rcases t with _ | _ | t
    · exact hb'.compl.inter hh'
    · exact hb'
    · exact MeasurableSet.empty
  · rcases t with _ | _ | t
    · rw [e0]; exact Set.subset_univ _
    · rw [e1]
    · exact Set.empty_subset _
  · rcases t with _ | _ | t
    exacts [Set.indicator_nonneg (fun _ _ => by norm_num) ω, Set.indicator_nonneg (fun _ _ => zero_le_one) ω, le_rfl]
  · rcases t with _ | _ | t
    exacts [(stronglyMeasurable_const (β := ℝ)).indicator (hpf 0).compl,
      (stronglyMeasurable_const (β := ℝ)).indicator (hpf 1), stronglyMeasurable_const]
  · rcases t with _ | _ | t
    · exact hC.le
    · have h1 : P⟦blindIn 0|pastFrom 1⟧ = (blindIn 0).indicator fun _ => (1 : ℝ) :=
        condExp_of_stronglyMeasurable (pastFrom.le 1) ((stronglyMeasurable_const (β := ℝ)).indicator (hpf 1))
          ((integrable_const _).indicator hb')
      exact Eventually.of_forall fun ω => (congr_fun h1 ω).le
    · exact Eventually.of_forall fun ω => (cond_empty (μ := P) (pastFrom (t + 2)) ω).le
  · have h1 : ∀ n, ∑ t ∈ range (n + 2), (1 - 1 / 2 : ℝ) ^ t * a t ω = 1 / 2 := fun n => by
      induction n with
      | zero =>
        rw [sum_range_succ, sum_range_one]
        change (1 - 1 / 2 : ℝ) ^ 0 * (blindIn 0)ᶜ.indicator (fun _ => 1 / 2) ω +
          (1 - 1 / 2) ^ 1 * (blindIn 0).indicator (fun _ => 1) ω = 1 / 2
        by_cases hω : ω ∈ blindIn 0
        · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω)]; norm_num
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem (show ω ∈ (blindIn 0)ᶜ from hω)]; norm_num
      | succ n ih => rw [sum_range_succ, ih]; change 1 / 2 + _ * (0 : ℝ) = 1 / 2; ring
    have h2 : ∀ t, 0 ≤ (1 - 1 / 2 : ℝ) ^ t * a t ω := fun t => by
      refine mul_nonneg (by positivity) ?_
      rcases t with _ | _ | t
      exacts [Set.indicator_nonneg (fun _ _ => by norm_num) ω, Set.indicator_nonneg (fun _ _ => zero_le_one) ω, le_rfl]
    refine le_trans ?_ (h1 T).le
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right T 2)) fun t _ _ => h2 t
  · have h1 : ⋃ t, H t = blindIn 0 ∪ ((blindIn 0)ᶜ ∩ harmIn 1) := by
      ext ω
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨_ | _ | t, h⟩
        exacts [Or.inr h, Or.inl h, h.elim]
      · rintro (h | h)
        exacts [⟨1, h⟩, ⟨0, h⟩]
    rw [h1, measureReal_union (disjoint_compl_right.mono_right Set.inter_subset_left) (hb'.compl.inter hh'), hbv, hCv]
    norm_num

/-! ### 7. The weakened floor -/

/-- (helper) A harm in a round that is reached, on the space of independent rounds: the first round that brings either
end brings a harm. -/
theorem reached_iff (H X : Set (Bool × Bool)) (ω : ℕ → Bool × Bool) (t : ℕ) :
    ω ∈ reached (fun s => {ω | ω s ∈ H}) (fun s => {ω | ω s ∈ X}) t ↔ ∀ s < t, ω s ∉ H ∪ X := by
  simp only [reached, Set.mem_ofPred_eq, Set.mem_union, not_or]

/-- **The floor is attained.** Let every round bring a harm with chance `q` and another end with chance `r`,
independently of each other and of the past, the harm counting where both come. Then the chance that a harm comes in a
round that is reached is exactly `q / (q + r − q r)`. -/
theorem floor_attained (q r : unitInterval) (hq : 0 < (q : ℝ)) :
    (∀ t, (rounds r q)⟦harmIn t|past (Bool × Bool) t⟧ =ᵐ[rounds r q] fun _ => (q : ℝ)) ∧
    (∀ t, (rounds r q)⟦blindIn t|past (Bool × Bool) t⟧ =ᵐ[rounds r q] fun _ => (r : ℝ)) ∧
    (rounds r q).real {ω | ∃ t, ω ∈ harmIn t ∧ ω ∈ reached harmIn blindIn t} = q / (q + r - q * r) := by
  have hq0 : 0 < (q : ℝ) + r - q * r := by
    have h1 : 0 ≤ (r : ℝ) * (1 - q) := mul_nonneg r.2.1 (by linarith [q.2.2])
    linarith
  set E : Set (Bool × Bool) := {p | p.2 = true} with hE
  set Q : Set (Bool × Bool) := {p | p.2 = true} ∪ {p | p.1 = true} with hQ
  have hQv : ((coin r).prod (coin q)).real Q = q + r - q * r := by
    have h1 := measureReal_inter_add_sdiff (μ := (coin r).prod (coin q)) (s := Q)
      (t := {p : Bool × Bool | p.1 = true}) (Set.toFinite _).measurableSet
    have h2 : Q ∩ {p : Bool × Bool | p.1 = true} = {p | p.1 = true} := Set.inter_eq_self_of_subset_right
      Set.subset_union_right
    have h3 : Q \ {p : Bool × Bool | p.1 = true} = {p | p.2 = true} ∩ {p | p.1 = true}ᶜ := by
      ext p; simp only [hQ, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [h2, h3, (pair_chance r q).1, (pair_chance r q).2.2.2] at h1
    linarith
  have hset : {ω | ∃ t, ω ∈ harmIn t ∧ ω ∈ reached harmIn blindIn t} =
      {ω : ℕ → Bool × Bool | ∃ t, ω t ∈ E ∧ ∀ s < t, ω s ∉ Q} := by
    ext ω
    exact exists_congr fun t => and_congr Iff.rfl (reached_iff {p | p.2 = true} {p | p.1 = true} ω t)
  refine ⟨rounds_harm r q, rounds_blind r q, ?_⟩
  rw [hset, measureReal_def, rounds, first_value _ E Q (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
    Set.subset_union_left, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, hQv, (pair_chance r q).2.2.1]

/-- **If the other end comes first in its round, the floor is lower.** In the same rounds, let a harm count only where
no other end has come by the end of its round. The chance of a harm, ever, is `q (1 − r) / (q + r − q r)`, below the
floor if `0 < r`. So the floor reads `q` as the chance of a harm in a round that is reached, whatever else that round
brings. -/
theorem other_end_first (q r : unitInterval) (hq : 0 < (q : ℝ)) (hr : 0 < (r : ℝ)) :
    (rounds r q).real {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} = q * (1 - r) / (q + r - q * r) ∧
    (q : ℝ) * (1 - r) / (q + r - q * r) < q / (q + r - q * r) := by
  have h1 : 0 ≤ (r : ℝ) * (1 - q) := mul_nonneg r.2.1 (by linarith [q.2.2])
  have h2 : 0 ≤ (q : ℝ) * (1 - r) := mul_nonneg q.2.1 (by linarith [r.2.2])
  refine ⟨?_, ?_⟩
  · rw [measureReal_def, rounds_value r q, ENNReal.toReal_ofReal (div_nonneg h2 (add_nonneg r.2.1 h2))]
    congr 1; ring
  · refine div_lt_div_of_pos_right ?_ (by linarith)
    nlinarith

/-- **The chance of a harm must be given that the round is reached.** A fair coin decides once for all: if it shows
`true`, every round would harm, and if not, none does. Nothing else ends the world. In every round the chance of a harm
is `1/2`, on average, and the chance of a harm, ever, is `1/2` and not one: once round `0` has passed without a harm,
none comes. -/
theorem floor_needs_reached :
    ∃ H X : ℕ → Set Bool, (∀ t, (coin half).real (H t) = 1 / 2) ∧ (∀ t, X t = ∅) ∧
      (coin half).real {ω | ∃ t, ω ∈ H t ∧ ω ∈ reached H X t} = 1 / 2 ∧
      (1 / 2 : ℝ) / (1 / 2 + 0 - 1 / 2 * 0) = 1 := by
  refine ⟨fun _ => {true}, fun _ => ∅, fun _ => fair_coin true, fun _ => rfl, ?_, by norm_num⟩
  have h1 : {ω : Bool | ∃ t, ω ∈ ({true} : Set Bool) ∧ ω ∈ reached (fun _ => {true}) (fun _ => ∅) t} = {true} := by
    ext b
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, fun s hs => absurd hs (Nat.not_lt_zero s)⟩⟩
  rw [h1, fair_coin]

/-! ### 8. Failing closed -/

/-- **Work that starts again after every repair.** In every round the structure fails with chance `p`, and a failure
goes unnoticed with chance `ζ`, independently of the past. If work goes on after every failure, a missed failure comes
sooner or later, with chance one, however small `p` and `ζ` are. -/
theorem unlimited_starts (ζ p : unitInterval) (hζ : 0 < (ζ : ℝ)) (hp : 0 < (p : ℝ)) :
    rounds ζ p {ω | ∃ t, ω ∈ harmIn t ∧ ω ∈ blindIn t} = 1 := by
  set E : Set (Bool × Bool) := {p | p.2 = true} ∩ {p | p.1 = true} with hE
  have h1 := first_value ((coin ζ).prod (coin p)) E E (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
    subset_rfl
  have h2 : ((coin ζ).prod (coin p)) E ≠ 0 := by
    have h3 : E = {true} ×ˢ {true} := by ext x; simp [hE, Prod.ext_iff, and_comm]
    rw [h3, Measure.prod_prod, coin_true, coin_true]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 hζ).ne' (ENNReal.ofReal_pos.2 hp).ne'
  rw [ENNReal.div_self h2 (measure_ne_top _ _)] at h1
  refine le_antisymm prob_le_one (h1.symm.le.trans (measure_mono ?_))
  rintro ω ⟨t, ht, _⟩
  exact ⟨t, ht⟩

end Veil.WeighedAccountControls
