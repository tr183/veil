/-
veil: release 57, controls for `Veil.GuardCounts` (Section S8.9, and four remarks). PROOFS, 23 December 2026.
The statements are those of statements/GuardCountsControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`. -/
import Mathlib
import Veil.GuardCounts
import Veil.PanelMomentsControls

/-!
# Veil.GuardCountsControls: the bounds are attained, and what the premises are for

1. States: `states_sharp`: at `3 j + 2 j'` states no placement holds, at one more some does.
2. Compute outside: `needs_divisible`: for whole units the share can be certified above the capacity of part 2.
   `all_not_one`: a bound on the share of all refused work bounds no one party's share. `needs_largest_demand`: part 3
   fails if `C / w` is at most some party's demand but not that of a party with the largest charge.
3. Terms: `needs_one_meter`: with a meter each, two decisions exceed the chain's reservation.
4. Standbys: `standby_count_met`: the premises under which the count is exact can be met.
5. Makers: `makers_met`: the premises can be met with the bound attained. `needs_apart`: the bound fails if one cause
   breaks two makers' parts together, though each maker alone keeps its rate.
6. Remarks: `silent_attained`: the two-point bound is attained. `one_check_fixes_nothing`, `needs_refusal`: one check,
or a check that never refuses, leaves the common part open. `one_plant_cannot_tell`: one plant a batch cannot tell blind
batches from hard items. `needs_missed_share`: Proposition 13.2 fails if `r` is the share that the channel finds of all
the evidence, and not of what the checks have missed. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal
open Veil.GuardCounts

namespace Veil.GuardCountsControls

/-- **The count of states is sharp.** With `3 j + 2 j'` states no number of seats, placement, and quorum holds against
`j` compelled states and `j'` cut off; with one state more some do. -/
theorem states_sharp (j j' : ℕ) :
    ¬ Withstands (3 * j + 2 * j') j j' ∧ Withstands (3 * j + 2 * j' + 1) j j' := by
  rw [states_iff, states_iff]
  omega

/-- **Part 2 needs work to be divisible.** Three whole units are refused, each needs one operation, and `1.9` can be
done outside. At most one whole unit runs outside, a third of the refused work, so a share of `1/2` is certified,
although `C = 1.9` is more than `ℓ w r = 1.5`. -/
theorem needs_divisible :
    (∀ n : ℕ, n ≤ 3 → (1 : ℝ) * n ≤ 19 / 10 → (n : ℝ) / 3 ≤ 1 / 2) ∧ ¬ (19 / 10 : ℝ) ≤ 1 / 2 * 1 * 3 := by
  refine ⟨fun n _ h => ?_, by norm_num⟩
  have h1 : (n : ℝ) < (2 : ℕ) := lt_of_le_of_lt (by linarith) (by norm_num : (19 / 10 : ℝ) < (2 : ℕ))
  have h2 : n < 2 := by exact_mod_cast h1
  have h3 : (n : ℝ) ≤ (1 : ℕ) := by exact_mod_cast Nat.lt_succ_iff.1 h2
  push_cast at h3
  linarith

/-- **A bound on the share of all refused work bounds no one party's share (part 2).** Two parties had one unit and nine
refused, and one unit's work can be done outside. At most a tenth of all of it runs outside, and all of the first
party's can. -/
theorem all_not_one :
    (∀ n ops : Fin 2 → ℝ, Outside ![1, 9] 1 1 n ops → (∑ p, n p) / ∑ p, (![1, 9] : Fin 2 → ℝ) p ≤ 1 / 10) ∧
      ∃ n ops : Fin 2 → ℝ, Outside ![1, 9] 1 1 n ops ∧ n 0 / (![1, 9] : Fin 2 → ℝ) 0 = 1 := by
  have h9 : ∑ p, (![1, 9] : Fin 2 → ℝ) p = 10 := by norm_num [Fin.sum_univ_two]
  constructor
  · refine (capacity_share_iff ![1, 9] 1 1 (1 / 10) one_pos zero_le_one (fun p => ?_) ?_ (by norm_num)).2 ?_
    · fin_cases p <;> norm_num
    · rw [h9]; norm_num
    · rw [h9]; norm_num
  · refine ⟨![1, 0], ![1, 0], ⟨fun p => ?_, fun p => ?_, fun p => ?_, ?_⟩, by norm_num⟩
    · fin_cases p <;> norm_num
    · fin_cases p <;> norm_num
    · fin_cases p <;> norm_num
    · norm_num [Fin.sum_univ_two]

/-- **Part 3 needs the demand of a party with the largest charge.** The adversary's party, with the largest charge
`γ + u = 2`, had one unit refused, another party, uncharged, ten; five units can run outside. The capacity is less than
the second party's demand. Refusing everything is certified to stay below a charge of `3`, although
`(γ + max u) C / w = 10`. -/
theorem needs_largest_demand :
    (∀ n ops : Fin 2 → ℝ, Outside ![1, 10] 1 5 n ops → outsideCharge 1 ![1, 0] {0} n < 3) ∧
      (5 : ℝ) / 1 ≤ (![1, 10] : Fin 2 → ℝ) 1 ∧ (∀ p, (![1, 0] : Fin 2 → ℝ) p ≤ (![1, 0] : Fin 2 → ℝ) 0) ∧
      ¬ (1 + (![1, 0] : Fin 2 → ℝ) 0) * (5 / 1) < 3 := by
  refine ⟨fun n ops h => ?_, by norm_num, fun p => ?_, by norm_num⟩
  · have h1 := h.refused 0
    have h2 : outsideCharge 1 ![1, 0] {0} n = 2 * n 0 := by
      unfold outsideCharge
      rw [Fin.sum_univ_two]
      norm_num
      ring
    rw [h2]
    norm_num at h1
    linarith
  · fin_cases p <;> norm_num

/-- **Part 1 needs one meter.** With a meter for each decision, a decision and its renewal, whose terms end at `1` and
`2` after the margin `B > 0` is added to each, can let through more than the chain's reservation. -/
theorem needs_one_meter (B e : ℝ) (hB : 0 < B) (he : 0 < e) :
    ∃ (S E : ℕ → ℝ) (use : ℕ → Measure ℝ), (∀ i, use i (Set.Icc (S i) (E i + B))ᶜ = 0) ∧
      (∀ i s t, s ≤ t → use i (Set.Icc s t) ≤ ENNReal.ofReal (e * (t - s))) ∧
      ENNReal.ofReal (e * (E 1 + B - S 0)) < ∑ i ∈ range 2, use i Set.univ := by
  obtain ⟨use, h1, h2, h3⟩ := chain_each_meter 1 (fun i => i) (fun i => i + 1) B e he.le hB.le (fun i => by simp)
    (fun i => by push_cast; ring)
  refine ⟨fun i => i, fun i => i + 1, use, h1, h2, ?_⟩
  rw [h3]
  refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos he (by norm_num; linarith))).2 (mul_lt_mul_of_pos_left ?_ he)
  push_cast
  linarith

/-- **The premises of the exact count can be met.** For `A` marked standbys, none seated at the start, and pools of
`e_min ≥ A > 0` members, some process of appointments brings a marked standby with chance exactly `(A − M) / e_min`. -/
theorem standby_count_met (A emin : ℕ) (hA : 0 < A) (he : A ≤ emin) :
    ∃ P : Veil.Process Bool, ∀ h : List Bool, (∑ x : Bool, if id x then P.law h.reverse x else 0) =
      ((A - (0 + Veil.Panels4.markedHeld id (fun g => range g.length) h) : ℕ) : ℝ) / emin := by
  have hcount : ∀ h : List Bool, Veil.Panels4.markedHeld id (fun g : List Bool => range g.length) h = h.countP id := by
    intro h
    induction h using List.reverseRecOn with
    | nil => simp [Veil.Panels4.markedHeld]
    | append_singleton h x ih => rw [markedHeld_all, ih, List.countP_append]; simp [List.countP_cons]
  refine ⟨countProcess A emin 0, fun h => ?_⟩
  have h1 : (0 : ℝ) < emin := by exact_mod_cast hA.trans_le he
  rw [hcount]
  simp only [countProcess, Fintype.sum_bool, id, ite_true, Bool.false_eq_true, ite_false, add_zero, List.countP_reverse]
  rw [rise, min_eq_right]
  rw [div_le_one h1]
  exact_mod_cast (Nat.sub_le _ _).trans he

/-! ### Makers -/

/-- (definition) What has happened before round `t`, in the model below: nothing before round `0`, everything after. -/
@[instance_reducible] def soFar (t : ℕ) : MeasurableSpace (ℕ → Bool) :=
  if t = 0 then ⊥ else MeasurableSpace.pi

/-- (definition) The model's breaks: in round `0` every maker breaks if the one coin says so, and later none does. One
coin is one cause. -/
def oneCause (n : ℕ) (t : ℕ) (_ : Fin n) : Set (ℕ → Bool) := if t = 0 then {ω | ω 0 = true} else ∅

/-- (helper) The model's coin. -/
theorem coin_event : MeasurableSet {ω : ℕ → Bool | ω 0 = true} := by
  exact measurableSet_eq_fun (measurable_pi_apply 0) measurable_const

/-- (helper) The model's facts: what is known grows, breaks are known after their round, and any set of makers breaks in
a round with chance at most the coin's. -/
theorem oneCause_facts (n : ℕ) (s : unitInterval) :
    (∀ t, soFar t ≤ MeasurableSpace.pi) ∧ Monotone soFar ∧ (∀ t i, MeasurableSet[soFar (t + 1)] (oneCause n t i)) ∧
      ∀ t (S : Finset (Fin n)), S.Nonempty →
        ∀ᵐ ω ∂LedgerSpace.coins s, ((LedgerSpace.coins s)⟦⋂ i ∈ S, oneCause n t i|soFar t⟧) ω ≤ s := by
  have hle : ∀ t, soFar t ≤ MeasurableSpace.pi := fun t => by
    unfold soFar
    split_ifs
    exacts [bot_le, le_rfl]
  refine ⟨hle, fun a b hab => ?_, fun t i => ?_, fun t S hS => ?_⟩
  · unfold soFar
    split_ifs with h1 h2 h2
    exacts [le_rfl, bot_le, absurd (Nat.le_zero.1 (h2 ▸ hab)) h1, le_rfl]
  · have h1 : soFar (t + 1) = MeasurableSpace.pi := ite_eq_right (Nat.succ_ne_zero t)
    rw [h1]
    unfold oneCause
    split_ifs
    exacts [coin_event, MeasurableSet.empty]
  · obtain ⟨i, hi⟩ := hS
    rcases Nat.eq_zero_or_pos t with h1 | h1
    · subst h1
      have h2 : (⋂ i ∈ S, oneCause n 0 i) = {ω | ω 0 = true} := by
        ext ω
        simp only [oneCause, ite_true, Set.mem_iInter]
        exact ⟨fun h => h i hi, fun h _ _ => h⟩
      have h3 : soFar 0 = ⊥ := ite_eq_left rfl
      rw [h2, h3, condExp_bot, integral_indicator coin_event, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        PanelMomentsControls.coin_true, ENNReal.toReal_ofReal s.2.1]
      exact Eventually.of_forall fun _ => le_rfl
    · have h2 : (⋂ i ∈ S, oneCause n t i) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω h => ?_
        have h3 := Set.mem_iInter₂.1 h i hi
        simp only [oneCause, h1.ne', ite_false, Set.mem_empty_iff_false] at h3
      rw [h2, (PanelMomentsControls.cond_sure (LedgerSpace.coins s) (hle t)).2]
      exact Eventually.of_forall fun _ => s.2.1

/-- (helper) In the first round all makers' parts are broken exactly if the coin says so. -/
theorem oneCause_down (n : ℕ) (hn : 0 < n) (s : unitInterval) :
    (LedgerSpace.coins s).real {ω | ∃ t < 1, ∀ i, ω ∈ brokenIn (oneCause n) (fun _ => 1) t i} = s := by
  have h1 : {ω | ∃ t < 1, ∀ i, ω ∈ brokenIn (oneCause n) (fun _ => 1) t i} = {ω : ℕ → Bool | ω 0 = true} := by
    ext ω
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨y, hy, -, h2⟩ := h ⟨0, hn⟩
      have h3 : y = 0 := by omega
      subst h3
      simpa [oneCause] using h2
    · intro h
      exact ⟨0, one_pos, fun i => ⟨0, le_rfl, by norm_num, by simpa [oneCause] using h⟩⟩
  rw [h1, measureReal_def, PanelMomentsControls.coin_true, ENNReal.toReal_ofReal s.2.1]

/-- **The premises of `Veil.GuardCounts.makers_all_down` can be met, and the bound attained.** One maker, whose parts
break in the first round with chance `s`: all makers' parts are broken in that round with chance exactly the bound. -/
theorem makers_met (s : unitInterval) :
    (∀ t (S : Finset (Fin 1)), ∀ᵐ ω ∂LedgerSpace.coins s,
        ((LedgerSpace.coins s)⟦⋂ i ∈ S, oneCause 1 t i|soFar t⟧) ω ≤ ∏ _i ∈ S, (s : ℝ)) ∧
      (LedgerSpace.coins s).real {ω | ∃ t < 1, ∀ i, ω ∈ brokenIn (oneCause 1) (fun _ => 1) t i} =
        ∑ i : Fin 1, (1 : ℕ) * (s : ℝ) * ∏ _k ∈ univ.erase i, (1 - (1 - (s : ℝ)) ^ 1) := by
  refine ⟨fun t S => ?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with h | h
    · subst h
      have h1 : (⋂ i ∈ (∅ : Finset (Fin 1)), oneCause 1 t i) = Set.univ := by simp
      rw [h1, (PanelMomentsControls.cond_sure (LedgerSpace.coins s) ((oneCause_facts 1 s).1 t)).1]
      exact Eventually.of_forall fun _ => by simp
    · have h1 : #S = 1 := le_antisymm ((card_le_univ S).trans (by simp)) (card_pos.2 h)
      rw [prod_const, h1, pow_one]
      exact (oneCause_facts 1 s).2.2.2 t S h
  · rw [oneCause_down 1 one_pos]
    simp

/-- **One cause that breaks two makers' parts.** Two makers' parts break together, by one coin of chance `1/4`. What is
known grows with the rounds, and given it each maker alone breaks with chance at most `1/4` in any round; but both are
broken in the first round with chance `1/4`, and the bound for two makers is `1/8`. -/
theorem needs_apart : ∃ s : unitInterval, (s : ℝ) = 1 / 4 ∧
    (∀ t (i : Fin 2), ∀ᵐ ω ∂LedgerSpace.coins s, ((LedgerSpace.coins s)⟦oneCause 2 t i|soFar t⟧) ω ≤ s) ∧
      ∑ i : Fin 2, (1 : ℕ) * (s : ℝ) * ∏ _k ∈ univ.erase i, (1 - (1 - (s : ℝ)) ^ 1) <
        (LedgerSpace.coins s).real {ω | ∃ t < 1, ∀ i, ω ∈ brokenIn (oneCause 2) (fun _ => 1) t i} := by
  refine ⟨⟨1 / 4, by norm_num, by norm_num⟩, rfl, fun t i => ?_, ?_⟩
  · have h1 := (oneCause_facts 2 ⟨1 / 4, by norm_num, by norm_num⟩).2.2.2 t {i} (singleton_nonempty i)
    have h2 : (⋂ k ∈ ({i} : Finset (Fin 2)), oneCause 2 t k) = oneCause 2 t i := by simp
    rwa [h2] at h1
  · rw [oneCause_down 2 two_pos]
    simp only [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, sum_const]
    norm_num

/-! ### The remarks -/

/-- **The two-point bound is attained.** Two laws that share no record, at total variation one: a rule that never
certifies the false premise certifies the true one with chance one, `α + tv`. -/
theorem silent_attained :
    tvDist (Measure.dirac true) (Measure.dirac false) / 2 = 1 ∧ (Measure.dirac false).real {true} = 0 ∧
      (Measure.dirac true).real {true} = 0 + tvDist (Measure.dirac true) (Measure.dirac false) / 2 := by
  have h1 : (Measure.dirac true) ⟂ₘ (Measure.dirac false) := ⟨{false}, MeasurableSet.singleton _, by simp, by simp⟩
  have h2 : tvDist (Measure.dirac true) (Measure.dirac false) / 2 = 1 := by
    rw [tvDist_of_mutuallySingular h1]
    simp
  refine ⟨h2, by simp [measureReal_def], ?_⟩
  rw [h2]
  simp [measureReal_def]

/-- **One check fixes nothing (`Veil.GuardCounts.common_part_unique` at `k = 1`).** No blind rounds and a check that
passes one attempt in two, or a quarter of the rounds blind and one in three elsewhere: the same rate, which is also the
joint rate. -/
theorem one_check_fixes_nothing :
    (0 : ℝ) + (1 - 0) * (1 / 2) = 1 / 4 + (1 - 1 / 4) * (1 / 3) ∧ (0 : ℝ) ≠ 1 / 4 := by
  norm_num

/-- **Each check must refuse something elsewhere.** Two checks, the second of which passes everything: with no blind
rounds and with a quarter of the rounds blind, both checks have the same rates and the same joint rate. -/
theorem needs_refusal (r r' : ℕ → ℝ) (h0 : r 0 = 1 / 2) (h1 : r 1 = 1) (h0' : r' 0 = 1 / 3) (h1' : r' 1 = 1) :
    (∀ i < 2, (0 : ℝ) + (1 - 0) * r i = 1 / 4 + (1 - 1 / 4) * r' i) ∧
      (0 : ℝ) + (1 - 0) * ∏ i ∈ range 2, r i = 1 / 4 + (1 - 1 / 4) * ∏ i ∈ range 2, r' i := by
  refine ⟨fun i hi => ?_, ?_⟩
  · interval_cases i
    · rw [h0, h0']; norm_num
    · rw [h1, h1']; norm_num
  · rw [prod_range_succ, prod_range_one, prod_range_succ, prod_range_one, h0, h1, h0', h1']
    norm_num

/-- **One plant a batch cannot tell blind batches from hard items.** A quarter of the batches blind and no plant passed
elsewhere, or no blind batch and every plant passed everywhere with chance `1/4`: one plant passes everywhere with the
same chance `1/4`. Two plants of the class tell them apart: both pass with chance `1/4` and `1/16`. -/
theorem one_plant_cannot_tell :
    (1 / 4 : ℝ) + (1 - 1 / 4) * 0 = 0 + (1 - 0) * (1 / 4) ∧
      (1 / 4 : ℝ) + (1 - 1 / 4) * 0 ^ 2 ≠ 0 + (1 - 0) * (1 / 4) ^ 2 := by
  norm_num

/-- **Proposition 13.2 needs the share of what the checks have not found.** A channel that surfaces half of all the
evidence, but just the half that the checks surface too, adds nothing: the chance stays `1/2`, and not `3/4`. -/
theorem needs_missed_share : ∃ (s : unitInterval) (C H : Set (ℕ → Bool)), MeasurableSet C ∧ MeasurableSet H ∧
    (LedgerSpace.coins s).real C = 1 / 2 ∧ (LedgerSpace.coins s).real H = 1 / 2 ∧
      (LedgerSpace.coins s).real (C ∪ H) = 1 / 2 ∧ (1 : ℝ) - (1 - 1 / 2) * (1 - 1 / 2) = 3 / 4 := by
  have h1 : (LedgerSpace.coins ⟨1 / 2, by norm_num, by norm_num⟩).real {ω | ω 0 = true} = 1 / 2 := by
    rw [measureReal_def, PanelMomentsControls.coin_true, ENNReal.toReal_ofReal (by norm_num)]
  exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, {ω | ω 0 = true}, {ω | ω 0 = true}, coin_event, coin_event, h1, h1,
    by rw [Set.union_self]; exact h1, by norm_num⟩

end Veil.GuardCountsControls
