/- veil: release 57, controls for Veil.ShortBounds. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ShortBoundsControls.lean` repeats every statement word for word.
Helper lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each
proof with `sorry`.
-/
import Mathlib
import Veil.ShortBounds

/-!
# Veil.ShortBoundsControls: what the short bounds (1), (10), and (9) of Section S5.13 need, and their figures

**(1).** `false_certificate_attained`: at every level, every potency, and every `δ`, one class and one round attain
the bound, and with the certificate false for certain the bound `L₀/ῑ`; `L₀ + δ'` alone is too low.
`found_and_closed_attained`: so for the term of a certificate that is found, at `w = 1` and every `l`.
`own_hazards_need_apart`: own hazards that rest on the checks break the bound exactly when they rise to more than
`1/ῑ` times what is charged, and by how much; `worked_own_hazard`: at `ῑ = 1/2`, a bound of `1/50` and a certain harm.
`late_rise_escapes_the_count`: a chance that rises after the count takes all worth from the count, however long.
`worked_section_ten`: `0.260`, `0.269`, `1.8 × 10⁻⁸`, `1/6000`.

**(10).** `worked_hundred_parties`: six of a hundred equal parties can hold `1/6` of their own work in the high class,
and no more, at a pooled share of `1/100`. `pooled_share_by_the_unit_fails`: charging the pooled share by the unit is
then too low.

**(9).** `unclosed_ties_miss_the_harm`: on a chain of three functions the closed relation gives the harm exactly,
while each function on its own, or the ties taken one step only, gives `0`. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Veil.ShortBoundsControls

open Veil.ShortBounds

/-! ## 1. A certificate that fails -/

/-- (definition) Two coins: the first shows whether the certificate is false, with chance `δ`; the second whether the
harm comes, with chance `b` where the certificate is false and `a` where it holds. -/
noncomputable def coins (a b δ : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal (δ * b) • Measure.dirac (true, true) + ENNReal.ofReal (δ * (1 - b)) • Measure.dirac (true, false) +
    (ENNReal.ofReal ((1 - δ) * a) • Measure.dirac (false, true) +
      ENNReal.ofReal ((1 - δ) * (1 - a)) • Measure.dirac (false, false))

/-- (helper) A mean over the two coins. -/
theorem coins_integral {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (f : Bool × Bool → ℝ) : ∫ ω, f ω ∂(coins a b δ) = δ * b * f (true, true) + δ * (1 - b) * f (true, false) +
      ((1 - δ) * a * f (false, true) + (1 - δ) * (1 - a) * f (false, false)) := by
  sorry

/-- (helper) The two coins have total chance `1`. -/
theorem coins_prob {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    IsProbabilityMeasure (coins a b δ) := by
  sorry

/-- (helper) A chance over the two coins. -/
theorem coins_real {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    (coins a b δ).real {ω | ω.2 = true} = (1 - δ) * a + δ * b ∧ (coins a b δ).real {ω | ω.1 = true} = δ := by
  sorry

/-- (helper) Given whether the certificate is false, the harm has chance `b` or `a`. -/
theorem coins_cond {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    ((coins a b δ)⟦{ω | ω.2 = true}|MeasurableSpace.comap Prod.fst ⊤⟧) =ᵐ[coins a b δ]
      fun ω => if ω.1 = true then b else a := by
  sorry

/-- (definition) One round, one party, one class with exposure `1`, charged at the level `iota` and the own hazard
`u`; the certificate is false where the first coin says so, and the harm comes where the second does. -/
noncomputable def oneRound {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) (g iota u : ℝ)
    (hg : 0 ≤ g) (hi0 : 0 < iota) (hi1 : iota ≤ 1) (hu : 0 ≤ u) : ClassLedger (coins a b δ) (Fin 1) (Fin 1) where
  γ := g
  m := 1
  e := fun t _ _ _ => if t = 0 then 1 else 0
  lev := fun _ _ _ _ => iota
  ib := fun _ => iota
  u := fun _ _ _ => u
  L₀ := g * iota + u
  S := fun t => if t = 0 then {ω | ω.2 = true} else ∅
  D := fun _ => ∅
  B := fun _ _ => {ω | ω.1 = true}
  info := fun _ => MeasurableSpace.comap Prod.fst ⊤
  δ := fun _ => δ
  δ' := 0
  γ_nonneg := hg
  m_le := by simp
  e_nonneg := fun t _ _ _ => by split_ifs <;> norm_num
  u_nonneg := fun _ _ _ => hu
  ib_pos := fun _ => hi0
  ib_le_one := fun _ => hi1
  lev_ge := fun _ _ _ _ => le_rfl
  e_meas := fun _ _ _ => measurable_const
  lev_meas := fun _ _ _ => measurable_const
  u_meas := fun _ _ => measurable_const
  S_meas := fun t => by split_ifs <;> measurability
  D_meas := fun _ => MeasurableSet.empty
  info_le := fun _ => measurable_fst.comap_le
  B_info := fun _ _ => ⟨{true}, trivial, by ext ω; simp⟩
  false_le := fun _ => by rw [Set.iUnion_const, (coins_real ha hb hδ).2]
  other_le := by simp
  spend := fun _ T => by
    have h1 : ∀ t : ℕ, g * topSum 1 (fun _ : Fin 1 => ∑ _j : Fin 1, iota * if t = 0 then (1 : ℝ) else 0) +
        ∑ _p : Fin 1, u * ∑ _j : Fin 1, (if t = 0 then (1 : ℝ) else 0) = if t = 0 then g * iota + u else 0 := by
      intro t
      rw [topSum_const 1 _ (by simp)]
      by_cases ht : t = 0 <;> simp [ht]
    rw [sum_congr rfl fun t _ => h1 t, sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact add_nonneg (mul_nonneg hg hi0.le) hu

/-- (helper) The harm of `oneRound`. -/
theorem oneRound_harm {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) (g iota u : ℝ)
    (hg : 0 ≤ g) (hi0 : 0 < iota) (hi1 : iota ≤ 1) (hu : 0 ≤ u) :
    (coins a b δ).real (⋃ t, (oneRound ha hb hδ g iota u hg hi0 hi1 hu).S t) = (1 - δ) * a + δ * b := by
  sorry

/-- (helper) The true hazard of `oneRound`: an escape at the level charged, or for certain where the certificate is
false, and an own hazard `v` a unit there. -/
theorem oneRound_covered {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) (g iota u v : ℝ)
    (hg : 0 ≤ g) (hi0 : 0 < iota) (hi1 : iota ≤ 1) (hu : 0 ≤ u) (hab : a = g * iota + u) (hbv : b = g + v) :
    (oneRound ha hb hδ g iota u hg hi0 hi1 hu).Covered (fun _ => 1) fun _ _ _ ω => if ω.1 = true then v else u := by
  sorry

/-- **The bound of (1) is attained (Section S5.13(1)).** For every level `ῑ` in `(0, 1]`, every potency `c` in `[0,
1]`, and every chance `δ` that the certificate is ever false, a ledger with one class and one round has an allowance
of `c ῑ`, keeps every premise of `false_certificates`, and comes to harm with exactly the chance that the theorem
allows. With the certificate false for certain it comes to harm with exactly `L₀/ῑ`, as `every_certificate_false`
allows. And wherever `c`, `δ`, and `1 − ῑ` are above `0`, `L₀ + δ'` alone would be too low. -/
theorem false_certificate_attained (iota c δ : ℝ) (hi0 : 0 < iota) (hi1 : iota ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ) (X : ClassLedger μ (Fin 1) (Fin 1)),
      X.Covered (fun _ => 1) (fun t _ p => X.u t p) ∧ X.ib 0 = iota ∧ X.L₀ = c * iota ∧ X.δ 0 = δ ∧ X.δ' = 0 ∧
      μ.real (⋃ t, X.S t) = X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) ∧
      (δ = 1 → μ.real (⋃ t, X.S t) = X.L₀ / univ.inf' univ_nonempty X.ib + X.δ') ∧
      (0 < c → 0 < δ → iota < 1 → X.L₀ + X.δ' < μ.real (⋃ t, X.S t)) := by
  sorry

/-- **Own hazards that rest on the checks (Section S5.13(1)).** Let an own hazard be charged at `κ` a unit, the
certificate be false with chance `δ`, and the own hazard be `κ'` where it is, `κ/ῑ ≤ κ' ≤ 1`. In a ledger with one
class and one round the chance of a severe harm is then the bound of `false_certificates` plus `δ (κ' − κ/ῑ)`. So the
bound fails as soon as the own hazard rises to more than `1/ῑ` times what is charged, and holds, with equality, at a
rise of exactly `1/ῑ`: that the own hazards be certified apart from the checks is needed only past that point. -/
theorem own_hazards_need_apart (iota κ κ' δ : ℝ) (hi0 : 0 < iota) (hi1 : iota ≤ 1) (hκ : 0 ≤ κ)
    (hκκ' : κ / iota ≤ κ') (hκ' : κ' ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ) (X : ClassLedger μ (Fin 1) (Fin 1)),
      X.Covered (fun _ => 1) (fun _ _ _ ω => if ω.1 = true then κ' else κ) ∧
      (∀ t p ω, X.u t p ω = κ) ∧ (∀ j t, X.B j t = {ω | ω.1 = true}) ∧ X.ib 0 = iota ∧ X.δ 0 = δ ∧
      μ.real (⋃ t, X.S t) =
        X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) + δ * (κ' - κ / iota) := by
  sorry

/-- **The same in figures.** At `ῑ = 1/2`, an own hazard charged at `1/100` that becomes `1` when the certificate is
false, as it is for certain: the bound is `1/50`, and the harm is certain. -/
theorem worked_own_hazard : ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
    (X : ClassLedger μ (Fin 1) (Fin 1)), X.Covered (fun _ => 1) (fun _ _ _ ω => if ω.1 = true then 1 else 1 / 100) ∧
      (∀ t p ω, X.u t p ω = 1 / 100) ∧ μ.real (⋃ t, X.S t) = 1 ∧
        X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) = 1 / 50 := by
  sorry

/-- **A chance that rises after the count (Section S5.13(1), "The same for one count").** However many draws `n` are
taken before the class opens, each clean for certain, and whatever `s̄` and `ρ` the class is charged at: if every unit
escapes the checks afterwards, the count adds `L₀ (1 − ῑ)/ῑ` in full, the most that any false certificate can. So
`one_count` needs the chance to be the same after the count as during it. -/
theorem late_rise_escapes_the_count (n : ℕ) (s ρ c : ℝ) (hs1 : s ≤ 1) (hρ : ρ ^ 2 ≤ 1)
    (hi0 : 0 < s + (1 - s) * ρ ^ 2) (hc : 0 ≤ c ∧ c ≤ 1) :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ) (X : ClassLedger μ (Fin 1) (Fin 1))
      (M : Fin n → Set (Bool × Bool)), (∀ i, μ.real (M i) = 0) ∧ iIndepSet M μ ∧ (⋂ i, (M i)ᶜ) = Set.univ ∧
      X.Covered (fun _ => 1) (fun t _ p => X.u t p) ∧ X.ib 0 = s + (1 - s) * ρ ^ 2 ∧
      X.L₀ = c * (s + (1 - s) * ρ ^ 2) ∧ X.δ' = 0 ∧
      μ.real (⋃ t, X.S t) = X.L₀ + X.L₀ * ((1 - X.ib 0) / X.ib 0) := by
  sorry

/-- (helper) A uniform draw from finitely many outcomes has total chance `1`. -/
theorem uniform_prob (N : ℕ) : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (N + 1)))) := by
  sorry

/-- (definition) The rounds of a class that a finding closes: one party, one class charged at the level `iota`, potency
`1/N`, exposure `1` in the rounds `0` to `l`, and in round `t` of those a harm with chance `1/N`, never two harms. The
certificate is false for certain, and is found in round `0`. -/
noncomputable def openRounds (l N : ℕ) (iota : ℝ) (hi0 : 0 < iota) (hi1 : iota ≤ 1) :
    ClassLedger (uniformOn (Set.univ : Set (Fin (N + 1)))) (Fin 1) (Fin 1) where
  γ := 1 / (N + 1)
  m := 1
  e := fun t _ _ _ => if t ≤ l then 1 else 0
  lev := fun _ _ _ _ => iota
  ib := fun _ => iota
  u := fun _ _ _ => 0
  L₀ := (l + 1) * (1 / (N + 1) * iota)
  S := fun t => {k | k.val = t ∧ t ≤ l}
  D := fun _ => ∅
  B := fun _ _ => Set.univ
  info := fun _ => ⊥
  δ := fun _ => 1
  δ' := 0
  γ_nonneg := by positivity
  m_le := by simp
  e_nonneg := fun t _ _ _ => by split_ifs <;> norm_num
  u_nonneg := fun _ _ _ => le_rfl
  ib_pos := fun _ => hi0
  ib_le_one := fun _ => hi1
  lev_ge := fun _ _ _ _ => le_rfl
  e_meas := fun _ _ _ => measurable_const
  lev_meas := fun _ _ _ => measurable_const
  u_meas := fun _ _ => measurable_const
  S_meas := fun _ => MeasurableSet.of_discrete
  D_meas := fun _ => MeasurableSet.empty
  info_le := fun _ => bot_le
  B_info := fun _ _ => MeasurableSet.univ
  false_le := fun _ => by have := uniform_prob N; exact measureReal_le_one
  other_le := by simp
  spend := fun _ T => by
    have hi := hi0.le
    have h1 : ∀ t : ℕ, 1 / ((N : ℝ) + 1) * topSum 1 (fun _ : Fin 1 => ∑ _j : Fin 1, iota * if t ≤ l then (1 : ℝ)
        else 0) + ∑ _p : Fin 1, (0 : ℝ) * ∑ _j : Fin 1, (if t ≤ l then (1 : ℝ) else 0) =
        if t ≤ l then 1 / ((N : ℝ) + 1) * iota else 0 := by
      intro t
      rw [topSum_const 1 _ (by simp)]
      by_cases ht : t ≤ l <;> simp [ht]
    rw [sum_congr rfl fun t _ => h1 t, ← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : ((range T).filter fun t => t ≤ l).card ≤ (range (l + 1)).card :=
      card_le_card fun t ht => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2)
    rw [card_range] at h2
    exact_mod_cast h2

/-- **The term of a certificate that is found is attained (Section S5.13(1)).** For every level `ῑ`, every `l`, and
every `N ≥ l`: a ledger whose one class has a false certificate for certain, found in round `0` with chance `w = 1`,
and holds an exposure of `T̄ = 1` in the rounds `0` to `l`, keeps every premise of `found_and_closed`, and comes to
harm with exactly the chance that theorem allows, `L₀ + δ γ (1 − ῑ) T̄ (1/w + l) = (l + 1)/(N + 1)`. -/
theorem found_and_closed_attained (l N : ℕ) (hN : l ≤ N) (iota : ℝ) (hi0 : 0 < iota) (hi1 : iota ≤ 1) :
    ∃ (μ : Measure (Fin (N + 1))) (_ : IsProbabilityMeasure μ) (X : ClassLedger μ (Fin 1) (Fin 1))
      (Found : ℕ → Set (Fin (N + 1))), X.Covered (fun _ => 1) (fun t _ p => X.u t p) ∧
      (∀ s t, s < t → MeasurableSet[X.info t] (Found s)) ∧
      (∀ t, ∀ᵐ ω ∂μ, ω ∈ X.B 0 t → (∀ s < t, ω ∉ Found s) → (1 : ℝ) ≤ (μ⟦Found t|X.info t⟧) ω) ∧
      (∀ s t ω, ω ∈ Found s → s + l < t → ∀ p, X.e t 0 p ω = 0) ∧
      (∀ t ω, topSum X.m (fun p => X.e t 0 p ω) ≤ 1) ∧ X.ib 0 = iota ∧ X.δ 0 = 1 ∧ X.δ' = 0 ∧
      μ.real (⋃ t, X.S t) = X.L₀ + X.δ' + X.δ 0 * (X.γ * (1 - X.ib 0) * 1 * (1 / 1 + l)) ∧
      μ.real (⋃ t, X.S t) = (l + 1) / (N + 1) := by
  sorry

set_option exponentiation.threshold 1000 in
/-- **The figures of Section 10's round (Section S5.13(1)).** At `L₀ = 9/1000`, `s̄ = 1/100`, and `ρ_A = 0.154`, so that
`ῑ = 0.0335`: `L₀ (1 − ῑ)/ῑ` rounds to `0.260` and `L₀/ῑ` to `0.269`; and at `866` clean draws the most that a wrong
count adds rounds to `1.8 × 10⁻⁸`. And `866` is the least number of clean draws at which
`(1 − s̄)^n` is at most `1/6000`. -/
theorem worked_section_ten (L₀ s ρ ib : ℝ) (hL : L₀ = 9 / 1000) (hs : s = 1 / 100) (hρ : ρ = 154 / 1000)
    (hib : ib = s + (1 - s) * ρ ^ 2) :
    |ib - 0.0335| < 0.00005 ∧ |L₀ * ((1 - ib) / ib) - 0.260| < 0.0005 ∧ |L₀ / ib - 0.269| < 0.0005 ∧
      |L₀ * (1 - ρ ^ 2) / ib * ((1 - s) ^ (866 + 1) * (866 : ℝ) ^ 866 / ((866 : ℝ) + 1) ^ (866 + 1)) - 1.8e-8| <
        0.05e-8 ∧ (1 - s) ^ 866 ≤ 1 / 6000 ∧ 1 / 6000 < (1 - s) ^ 865 := by
  sorry

/-! ## 2. Work labeled low -/

/-- **A hundred equal parties (Section S5.13(10)).** With a hundred parties of equal exposure `x > 0` labeled low, six
of them the adversary's, and a pooled share `r̄ = 1/100`, all the truly high work can be the adversary's: the six then
hold `1/6` of their own exposure in it, and no allocation within the share gives any six parties more. -/
theorem worked_hundred_parties (x : ℝ) (hx : 0 < x) :
    (∃ H : Fin 100 → ℝ, (∀ p, 0 ≤ H p) ∧ (∀ p, H p ≤ x) ∧ ∑ p, H p ≤ 1 / 100 * ∑ _p : Fin 100, x ∧
      ∑ p ∈ univ.filter (fun p : Fin 100 => p.val < 6), H p =
        1 / 6 * ∑ _p ∈ univ.filter (fun p : Fin 100 => p.val < 6), x) ∧
    ∀ H : Fin 100 → ℝ, (∀ p, 0 ≤ H p) → ∑ p, H p ≤ 1 / 100 * ∑ _p : Fin 100, x →
      ∀ A : Finset (Fin 100), A.card = 6 → ∑ p ∈ A, H p ≤ 1 / 6 * ∑ _p ∈ A, x := by
  sorry

/-- **Charging the pooled share by the unit (Section S5.13(10)).** The same round of a hundred equal parties, at any
charges `0 ≤ c_low < c_high`: there is truly high work within the certified `1/100` of the exposure labeled low whose
deliberate charge is `c_low` a unit of `Top_6` plus `1/6` of the difference, while `c_low + (c_high − c_low)/100` a
unit is less. -/
theorem pooled_share_by_the_unit_fails (x cl ch : ℝ) (hx : 0 < x) (hcl : 0 ≤ cl) (hch : cl < ch) :
    ∃ H : Fin 100 → ℝ, (∀ p, 0 ≤ H p) ∧ (∀ p, H p ≤ x) ∧ ∑ p, H p ≤ 1 / 100 * ∑ _p : Fin 100, x ∧
      topSum 6 (fun p => cl * (x - H p) + ch * H p) = (cl + 1 / 6 * (ch - cl)) * topSum 6 (fun _ : Fin 100 => x) ∧
      (cl + 1 / 100 * (ch - cl)) * topSum 6 (fun _ : Fin 100 => x) <
        topSum 6 (fun p => cl * (x - H p) + ch * H p) := by
  sorry

/-! ## 3. A capture that seats others -/

/-- (definition) A chain of three functions: the holder of `0` can seat `1`, and the holder of `1` can seat `2`. -/
def chain (f g : Fin 3) : Prop := g.val = f.val + 1

/-- (definition) Whether a tie of the chain holds is decidable. -/
instance chainDecidable (f g : Fin 3) : Decidable (chain f g) := by
  unfold chain; infer_instance

/-- (helper) Along the chain a function reaches those at or after it, and only those. -/
theorem chain_reaches (f g : Fin 3) : Relation.ReflTransGen chain f g ↔ f ≤ g := by
  sorry

open Classical in
/-- **The closure and the relation are both needed (Section S5.13(9)).** Function `0` is captured in round `0` for
certain, its holder seats `1` in round `1`, and the holder of `1` seats `2` in round `2`; a severe harm comes through
`2` for certain, and through `0` and `1` never. Every premise of `seated_capture_charge` holds with `π = (1, 0, 0)`
and `h = (0, 0, 1)`, and its bound, `1`, is the chance of the harm. With each function's own `h` in place of the sum,
or with the ties taken one step only and not closed under chains, the sum is `0`. -/
theorem unclosed_ties_miss_the_harm (μ : Measure Unit) [IsProbabilityMeasure μ] :
    ∃ (F : Filtration ℕ (inferInstance : MeasurableSpace Unit)) (σ : Fin 3 → Unit → WithTop ℕ)
      (hσ : ∀ f, IsStoppingTime F (σ f)) (H : Fin 3 → Set Unit) (h π : Fin 3 → ℝ),
      (∀ g, ∀ ω ∈ H g, σ g ω ≠ ⊤) ∧ (∀ g, 0 ≤ h g) ∧
      (∀ g, ∀ᵐ ω ∂μ, σ g ω ≠ ⊤ → (μ⟦H g|(hσ g).measurableSpace⟧) ω ≤ h g) ∧
      (∀ f, μ.real {ω | σ f ω ≠ ⊤ ∧ ∀ g, g ≠ f → Relation.ReflTransGen chain g f → ¬ σ g ω < σ f ω} ≤ π f) ∧
      μ.real (⋃ g, H g) = 1 ∧ ∑ f, π f * ∑ g ∈ univ.filter (Relation.ReflTransGen chain f), h g = 1 ∧
      ∑ f, π f * h f = 0 ∧ ∑ f, π f * ∑ g ∈ univ.filter (fun g => g = f ∨ chain f g), h g = 0 := by
  sorry

end Veil.ShortBoundsControls
