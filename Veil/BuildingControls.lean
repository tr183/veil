/-
veil: negative controls for `Veil.Building`. PROOFS, 9 December 2026.
The statements are those of statements/BuildingControls_Statements.lean, word for word. The statements file was
made from this module by replacing each proof with `sorry`. The proofs are checked here: the word-for-word check, a
build, the axiom audit and a replay.
-/
import Veil.Building

/-!
# Veil.BuildingControls: negative controls for Sections 1, 12 and 13 (release 47)

Each control is a true statement, the negation of a nearby claim of `Veil.Building`: a premise of a statement dropped
or changed (every other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names
the instance. Controls show which premises carry weight.
-/

open scoped BigOperators

namespace Veil.BuildingControls

open Veil Veil.Building

/-! ## The registry: signed time (Section 12) -/

/-- **Control for `lapse_margin_le` and `signed_lapse_half`: the margin needs a count at least `27/40` of real time.**
At a count of half real time the margin `I(1/r − 1)` is the whole interval `I = 1`, above `13/27` of it. -/
theorem lapse_needs_rate :
    ¬ ∀ r I : ℝ, 0 < r → r ≤ 1 → 0 ≤ I → I * (1 / r - 1) ≤ I * (13 / 27) := by
  intro h
  have := h (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `chained_answers_expose`: the chain must order the signing times.** Without `σ₁ ≤ σ₂`, answers
signed at `10` (interval `[9, 11]`) and at `0` (interval `[−1, 1]`) both lie within their intervals though the second
interval ends before the first begins. -/
theorem chained_needs_order :
    ¬ ∀ σ₁ σ₂ M₁ M₂ R₁ R₂ : ℝ, M₂ + R₂ < M₁ - R₁ →
      ¬ ((M₁ - R₁ ≤ σ₁ ∧ σ₁ ≤ M₁ + R₁) ∧ (M₂ - R₂ ≤ σ₂ ∧ σ₂ ≤ M₂ + R₂)) := by
  intro h
  exact h 10 0 10 0 1 1 (by norm_num) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ## A class closed because a bound failed (Section 12, item 1) -/

/-- **Control for `closing_term_iff` and `closing_certified_falls_true_rises`: the certified term needs `λ ≤ ῑ`.**
With `γ = 1`, `ῑ = 0`, `λ = 1` and demand `1`, refusing the party raises the term from `0` to `1`. -/
theorem closing_needs_lam_le :
    deliberateTerm 1 0 1 1 1 = 0 ∧ deliberateTerm 1 0 1 1 0 = 1 ∧
      ¬ deliberateTerm 1 0 1 1 0 ≤ deliberateTerm 1 0 1 1 1 := by
  simp only [deliberateTerm]
  norm_num

/-- **Control for `closing_term_iff`: the equivalence needs a positive potency.** With `γ = 0` the term never rises,
whether or not `λ ≤ ι`: here `λ = 1` and `ι = 0`. -/
theorem closing_needs_potency :
    deliberateTerm 0 0 1 1 0 ≤ deliberateTerm 0 0 1 1 1 ∧ ¬ (1 : ℝ) ≤ 0 := by
  simp only [deliberateTerm]
  norm_num

/-! ## The kernel's trusted base (Section 12) -/

/-- **Control for `partition_keeps_cases`: without the partition a party's own event closes its case.** In a
kernel that ignores the channel, party `0` of one, holding case `0`, resolves it from its own channel, and its
outstanding cases change. -/
theorem naive_kernel_closes_own_case :
    ∃ (P : Veil.KernelCases.Params 1) (s s' : Veil.KernelCases.State 1),
      stepAny P s (.party 0) (.resolve 0 0) = some s' ∧ ¬ s'.cases = s.cases := by
  let P : Veil.KernelCases.Params 1 := ⟨0, 0, fun _ => 0⟩
  let s : Veil.KernelCases.State 1 := ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => {0}, fun _ => false⟩
  have hI : Veil.KernelCases.Inv P s := by
    refine ⟨fun _ => Nat.zero_le _, ?_⟩
    show Veil.KernelCases.capCost P 0 (fun _ => 0) ≤ 0
    simp [Veil.KernelCases.capCost]
  obtain ⟨s', h1, h2, -, -, -, -⟩ := own_settlement_accepted P s 0 0 hI (Finset.mem_singleton_self 0)
  refine ⟨P, s, s', h1, fun h => h2 ?_⟩
  rw [h]
  exact Finset.mem_singleton_self 0

/-! ## A step-down in a least plan (Section 12, after Proposition 12.14) -/

/-- **Control for `stepdown_served`: the number of authorizers matters.** With one authorizer the round's certified
escape chance, `0.16246`, is above `λ = 0.04`, so Proposition 10.7(c)'s condition for serving fails. -/
theorem stepdown_needs_authorizers : ¬ Veil.ThreeLinesII.iotaK 1 ≤ 4 / 100 := by
  unfold Veil.ThreeLinesII.iotaK
  norm_num

/-! ## Seats rebuilt before they fail (Section 12) -/

/-- **Control for `capture_with_chance_one`: the chance of a compromise must be positive.** At `p = 0` the chance of
no capture may stay `1` in every round, meeting the recursion, and never falls below `1/2`. -/
theorem capture_needs_positive :
    (∀ t : ℕ, (fun _ : ℕ => (1 : ℝ)) (t + 1) ≤ (1 - (0 : ℝ) ^ 34) * (fun _ : ℕ => (1 : ℝ)) t) ∧
      ¬ ∃ t : ℕ, (1 / 2 : ℝ) < 1 - (fun _ : ℕ => (1 : ℝ)) t := by
  constructor
  · intro t
    norm_num
  · rintro ⟨t, ht⟩
    norm_num at ht

/-! ## Service the kernel can check (Section 12) -/

/-- The outcome of a window in the population control: the first ten of a hundred clients miss and the rest are
served. -/
def tenMiss : Fin 100 → Bool := fun i => decide (i.val < 10)

/-- The process of the population control: every window, whatever came before, has the outcome `tenMiss`. -/
noncomputable def sameTen : Veil.Process (Fin 100 → Bool) where
  law _ x := if x = tenMiss then 1 else 0
  nonneg _ x := by
    by_cases hx : x = tenMiss <;> simp [hx]
  total _ := by
    simp

/-- (helper) The law of the population control: the outcome `tenMiss` with chance `1`. -/
theorem sameTen_law (h : List (Fin 100 → Bool)) (x : Fin 100 → Bool) :
    sameTen.law h x = if x = tenMiss then 1 else 0 := by rfl

/-- (helper) In the population control the same ten clients miss in every window, so client `0` misses every window
with chance `1`. -/
theorem sameTen_run : ∀ k h, missRun sameTen (fun _ x => x 0) k h = 1 := by
  intro k
  induction k with
  | zero =>
    intro h
    rfl
  | succ k ih =>
    intro h
    show ∑ x, sameTen.law h x * (if x 0 then missRun sameTen (fun _ x => x 0) k (x :: h) else 0) = 1
    have h0 : tenMiss 0 = true := rfl
    rw [Finset.sum_eq_single tenMiss (fun x _ hx => by simp [sameTen_law, hx])
      (fun hn => absurd (Finset.mem_univ _) hn)]
    simp [sameTen_law, ih, h0]

/-- **Control for `missRun_le` and `three_misses`: a share over the population is not a floor for a person.** With a
hundred clients and the same ten missing in every window, every window serves `9/10` of the population, yet client
`0` misses the next window with chance `1`, above `1/10`, and misses three in a row with chance `1`, above `1/1000`. -/
theorem population_share_no_floor :
    (∀ h x, sameTen.law h x ≠ 0 → ((Finset.univ.filter (fun i => x i = false)).card : ℝ) / 100 = 9 / 10) ∧
      ¬ (∀ h, Veil.harmNext sameTen (fun _ x => x 0) h ≤ 1 / 10) ∧
      ¬ (missRun sameTen (fun _ x => x 0) 3 [] ≤ 1 / 1000) := by
  refine ⟨fun h x hx => ?_, fun hq => ?_, ?_⟩
  · have hxe : x = tenMiss := by
      by_contra hne
      exact hx (by simp [sameTen_law, hne])
    subst hxe
    have hc : (Finset.univ.filter (fun i => tenMiss i = false)).card = 90 := by decide +kernel
    rw [hc]
    norm_num
  · have h1 : Veil.harmNext sameTen (fun _ x => x 0) [] = missRun sameTen (fun _ x => x 0) 1 [] := by
      show _ = ∑ x, sameTen.law [] x * (if x 0 then missRun sameTen (fun _ x => x 0) 0 (x :: []) else 0)
      rfl
    have h2 := hq []
    rw [h1, sameTen_run] at h2
    norm_num at h2
  · rw [sameTen_run]
    norm_num

/-! ## Changes to the rules: cycles (Section 12) -/

/-- **Control for `cycle_bound`: the steps must close a cycle.** On a chain of four versions, ranked in order, each of
the three steps from one version to the next is approved by all `100` seats, so `Q` times the number of steps,
`300`, is above `N` times one step fewer, `200`. -/
theorem cycle_bound_needs_cycle :
    (∀ i : Fin 3, 100 ≤ (Finset.univ.filter (fun _s : Fin 100 => 3 - i.succ.val < 3 - i.castSucc.val)).card) ∧
      ¬ 100 * 3 ≤ 100 * 2 := by
  exact ⟨by decide +kernel, by norm_num⟩

/-! ## Review under a flood (Section 13) -/

/-- **Control for `arrival_by_party`: the adversary's units are at most `m`.** Two parties, both adversarial, each
within a quota of burst `1` and rate `0`, admit `2` in round `0`, above the bound `1` that the largest single quota
gives (`m = 1`). -/
theorem arrival_needs_card :
    (∀ (_p : Fin 2) (s t : ℕ), s ≤ t →
      ∑ j ∈ Finset.Ico s t, (if j = 0 then (1 : ℝ) else 0) ≤ 1 + 0 * ((t : ℝ) - s)) ∧
      ¬ (∑ j ∈ Finset.Ico 0 1, ∑ _p ∈ (∅ : Finset (Fin 2)) ∪ Finset.univ, (if j = 0 then (1 : ℝ) else 0) ≤
        (∑ _p ∈ (∅ : Finset (Fin 2)), (1 : ℝ) + topSum 1 (fun _ : Fin 2 => (1 : ℝ))) +
          (∑ _p ∈ (∅ : Finset (Fin 2)), (0 : ℝ) + topSum 1 (fun _ : Fin 2 => (0 : ℝ))) *
            (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))) := by
  refine ⟨fun _ s t _ => ?_, ?_⟩
  · rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  · rw [Veil.topSum_const (ι := Fin 2) 1 1 (by simp), Veil.topSum_const (ι := Fin 2) 1 0 (by simp)]
    norm_num [Nat.Ico_zero_eq_range]

end Veil.BuildingControls
