/-
veil: release 57, negative controls for Veil.WearOut (Section S9.11). PROOFS, 23 December 2026.
The statements are those of statements/WearOutControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.BlindRace
import Veil.WearOut

/-!
# Veil.WearOutControls: what the premises of `Veil.WearOut` are for

1. Parts that wear out. `parts_exist`: the premises can be met, with any numbers of parts and any chance.
   `fail_as_one`: without independence no number of parts is enough. `two_that_never_meet`: without it, two parts can
   be enough, so (b) needs it too. `more_logs_hold`: a larger multiple of `ln t` does keep the chance small, so (b)
   needs its bound on `c`.
2. Chances that depend on the past. `certain_round_decides`: a finite sum is not enough where one round harms for
   certain. `needed_not_enough`: `∑ p t ≤ −ln(1 − ε)` does not keep the chance within `ε`. `selection_exists`: the
   worlds of `selection_example` exist, and there `∑ p t` passes `1/2` though the chance ever is `1/2`: `∑ p t ≤ ε` is
   not needed.
3. The outside. `closing_needs_the_same`: if the outside brings less once the inside is closed, the bound on closing
   fails.
4. What size can bound. `chosen_act`: a mean over ordinary acts bounds nothing. `total_is_not_each_round`: the total
   is within the bound and one round harms for certain. `one_for_one_no_bound`: at `R = 1` there is no bound.
   `one_fate_dies_out`: pieces that share one fate die out at a mean of `3/2`. `another_law_less`: with another law of
   the same mean, one piece passes a threshold with chance at most `1/10`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.WearOutControls

open WearOut JointDraws JoinedLaw

/-! ### 1. Parts that wear out -/

/-- (definition) Independent coins, one for every pair of a round and a part, each `true` with chance `p`. -/
noncomputable def coins (p : unitInterval) : Measure (ℕ × ℕ → Bool) := Measure.infinitePi fun _ => BlindRace.coin p

/-- (definition) The coin of part `i` in round `t` is `true`. -/
def heads (t i : ℕ) : Set (ℕ × ℕ → Bool) := {ω | ω (t, i) = true}

/-- (helper) A chance of one in all. -/
instance coins_prob (p : unitInterval) : IsProbabilityMeasure (coins p) := by
  exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ × ℕ => BlindRace.coin p))

/-- (helper) It is an event. -/
theorem heads_meas (t i : ℕ) : MeasurableSet (heads t i) := by
  have h : Measurable fun ω : ℕ × ℕ → Bool => ω (t, i) := measurable_pi_apply (t, i)
  exact h (measurableSet_singleton true)

/-- (definition) What the coins listed in `S` show. -/
@[instance_reducible] def seen (S : Set (ℕ × ℕ)) : MeasurableSpace (ℕ × ℕ → Bool) :=
  ⨆ q ∈ S, MeasurableSpace.comap (fun ω => ω q) inferInstance

/-- (helper) What some coins show are events. -/
theorem seen_le (S : Set (ℕ × ℕ)) : seen S ≤ (inferInstance : MeasurableSpace (ℕ × ℕ → Bool)) := by
  exact iSup₂_le fun q _ => (measurable_pi_apply q).comap_le

/-- (definition) What is known before round `t`: the coins of the rounds before it. -/
def rounds : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × ℕ → Bool)) where
  seq t := seen {q | q.1 < t}
  mono' _ _ h := biSup_mono fun _ hq => lt_of_lt_of_le hq h
  le' _ := seen_le _

/-- (helper) A coin is known from any list that has it. -/
theorem heads_seen (S : Set (ℕ × ℕ)) (t i : ℕ) (h : (t, i) ∈ S) : MeasurableSet[seen S] (heads t i) := by
  have h1 : MeasurableSpace.comap (fun ω : ℕ × ℕ → Bool => ω (t, i)) inferInstance ≤ seen S :=
    le_iSup₂_of_le (f := fun (q : ℕ × ℕ) (_ : q ∈ S) =>
      MeasurableSpace.comap (fun ω : ℕ × ℕ → Bool => ω q) inferInstance) (t, i) h le_rfl
  exact h1 _ ⟨{true}, measurableSet_singleton true, rfl⟩

/-- (helper) The coins of a round are independent of the past. -/
theorem fresh (p : unitInterval) (t : ℕ) (E : Set (ℕ × ℕ → Bool)) (hE : MeasurableSet[seen {q | q.1 = t}] E) :
    (coins p)⟦E|rounds t⟧ =ᵐ[coins p] fun _ => (coins p).real E := by
  have h1 : Disjoint {q : ℕ × ℕ | q.1 = t} {q : ℕ × ℕ | q.1 < t} := by
    rw [Set.disjoint_left]
    intro q h1 h2
    exact absurd h1 (ne_of_lt h2)
  have h2 : iIndepFun (fun (q : ℕ × ℕ) (ω : ℕ × ℕ → Bool) => ω q) (coins p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => BlindRace.coin p) (X := fun _ y => y) fun _ => measurable_id
  have h3 : Indep (seen {q | q.1 = t}) (seen {q | q.1 < t}) (coins p) :=
    indep_iSup_of_disjoint (m := fun q : ℕ × ℕ => MeasurableSpace.comap (fun ω : ℕ × ℕ → Bool => ω q) inferInstance)
      (fun q => (measurable_pi_apply q).comap_le) h2.iIndep h1
  have h4 := condExp_indep_eq (μ := coins p) (f := E.indicator fun _ => (1 : ℝ)) (seen_le _) (seen_le _)
    ((@measurable_const _ _ _ (seen {q | q.1 = t}) (1 : ℝ)).indicator hE).stronglyMeasurable h3
  refine h4.trans (Eventually.of_forall fun ω => ?_)
  exact integral_indicator_one (seen_le _ _ hE)

/-- (helper) `k` coins are all `true` with chance `p ^ k`. -/
theorem all_heads (p : unitInterval) (t : ℕ) (S : Finset ℕ) :
    (coins p).real (⋂ i ∈ S, heads t i) = (p : ℝ) ^ #S := by
  have h1 : (⋂ i ∈ S, heads t i) = Set.pi (S.map ⟨fun i => (t, i), fun i j h => (Prod.mk.inj h).2⟩ : Set (ℕ × ℕ))
      fun _ => {true} := by
    ext ω
    rw [Set.mem_iInter₂, Set.mem_pi]
    refine ⟨fun h q hq => ?_, fun h i hi => h (t, i) (Finset.mem_coe.2 (Finset.mem_map.2 ⟨i, hi, rfl⟩))⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hq)
    exact h i hi
  rw [h1, measureReal_def, coins, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  rw [prod_const, card_map, ENNReal.toReal_pow]
  congr 1
  rw [BlindRace.coin_true, ENNReal.toReal_ofReal p.2.1]

/-- **The premises of (a) and (b) can be met.** For any numbers `N t` of parts and any chance `p`, there are parts
that fail independently given the past, each with chance `p` given it. -/
theorem parts_exist (p : unitInterval) (N : ℕ → ℕ) :
    Parts (coins p) rounds N (fun t i => heads t i) ∧
      ∀ t (i : Fin (N t)), ∀ᵐ ω ∂(coins p), ((coins p)⟦heads t i|rounds t⟧) ω = p := by
  have h0 : ∀ t i, ∀ᵐ ω ∂(coins p), ((coins p)⟦heads t i|rounds t⟧) ω = p := fun t i => by
    have h1 := all_heads p t {i}
    rw [set_biInter_singleton, card_singleton, pow_one] at h1
    rw [← h1]
    exact fresh p t _ (heads_seen _ t i rfl)
  refine ⟨⟨fun t i => heads_seen _ t i (Nat.lt_succ_self t), fun t S => ?_⟩, fun t i => h0 t i⟩
  have h1 : ((⋂ i ∈ S, heads t i : Set (ℕ × ℕ → Bool))) = ⋂ j ∈ S.map Fin.valEmbedding, heads t j := by
    ext ω; simp
  have h2 : MeasurableSet[seen {q | q.1 = t}] (⋂ i ∈ S, heads t i) :=
    @Finset.measurableSet_biInter _ _ (seen {q | q.1 = t}) _ S fun i _ => heads_seen _ t i rfl
  have h3 := all_heads p t (S.map Fin.valEmbedding)
  rw [← h1, card_map] at h3
  have h4 : ∀ᵐ ω ∂(coins p), ∀ i : Fin (N t), ((coins p)⟦heads t i|rounds t⟧) ω = p := ae_all_iff.2 fun i => h0 t i
  filter_upwards [fresh p t _ h2, h4] with ω h5 h6
  rw [h5, h3, prod_congr rfl fun i _ => h6 i, prod_const]


/-- (definition) The chance `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- (helper) One coin, given the past. -/
theorem one_coin (p : unitInterval) (t i : ℕ) : ∀ᵐ ω ∂(coins p), ((coins p)⟦heads t i|rounds t⟧) ω = p := by
  exact (parts_exist p fun _ => i + 1).2 t ⟨i, Nat.lt_succ_self i⟩

/-- **Control: the parts must fail apart (on parts that wear out, (a)).** One coin decides all the parts of a period.
Each fails with chance `1/2` given the past, below the share `θ = 3/4`, and whatever the numbers `N t`, three quarters
of them fail in infinitely many periods, almost surely. -/
theorem fail_as_one (N : ℕ → ℕ) : ∃ (μ : Measure (ℕ × ℕ → Bool)) (_ : IsProbabilityMeasure μ)
    (F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × ℕ → Bool))) (A : (t : ℕ) → Fin (N t) → Set (ℕ × ℕ → Bool)),
    (∀ t i, MeasurableSet[F (t + 1)] (A t i)) ∧ (∀ t i, ∀ᵐ ω ∂μ, (μ⟦A t i|F t⟧) ω = 1 / 2) ∧
      ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, 3 / 4 * (N t : ℝ) ≤ failed (A t) ω := by
  refine ⟨coins half, inferInstance, rounds, fun t _ => heads t 0, fun t _ => heads_seen _ t 0 (Nat.lt_succ_self t),
    fun t _ => one_coin half t 0, ?_⟩
  refine strikes_fail (μ := coins half) rounds (fun t => heads t 0)
    (fun t => {ω | 3 / 4 * (N t : ℝ) ≤ failed (fun _ : Fin (N t) => heads t 0) ω})
    (fun t => heads_seen _ t 0 (Nat.lt_succ_self t))
    (fun t ω hω => ?_) (fun _ => 1 / 2) (fun _ => by norm_num) (fun t => ?_) ?_
  · have h1 := (all_of_failed (fun _ : Fin (N t) => heads t 0) ω).2 fun _ => hω
    rw [Fintype.card_fin] at h1
    have h2 : (0 : ℝ) ≤ N t := Nat.cast_nonneg _
    exact le_trans (by linarith) h1
  · filter_upwards [one_coin half t 0] with ω h
    rw [h]; exact le_rfl
  · intro h
    have h1 := h.tendsto_atTop_zero
    have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
    norm_num at h2

/-- **Control: (b) needs it too.** Two parts, each failing with chance `1/2` given the past in every period, that
never fail together. -/
theorem two_that_never_meet : ∃ (μ : Measure (ℕ × ℕ → Bool)) (_ : IsProbabilityMeasure μ)
    (F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × ℕ → Bool))) (A : ℕ → Fin 2 → Set (ℕ × ℕ → Bool)),
    (∀ t i, MeasurableSet[F (t + 1)] (A t i)) ∧ (∀ t i, ∀ᵐ ω ∂μ, (μ⟦A t i|F t⟧) ω = 1 / 2) ∧
      ∀ t, ⋂ i, A t i = ∅ := by
  refine ⟨coins half, inferInstance, rounds, fun t i => if i = 0 then heads t 0 else (heads t 0)ᶜ, fun t i => ?_,
    fun t i => ?_, fun t => ?_⟩
  · have h1 : MeasurableSet[rounds (t + 1)] (heads t 0) := heads_seen _ t 0 (Nat.lt_succ_self t)
    dsimp only
    split_ifs
    · exact h1
    · exact h1.compl
  · dsimp only
    split_ifs
    · exact one_coin half t 0
    · filter_upwards [fresh half t (heads t 0)ᶜ (heads_seen _ t 0 rfl).compl] with ω h
      have h1 := all_heads half t {0}
      rw [set_biInter_singleton, card_singleton, pow_one] at h1
      rw [h, probReal_compl_eq_one_sub (heads_meas t 0), h1]
      change (1 : ℝ) - 1 / 2 = 1 / 2; norm_num
  · refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    have h0 := Set.mem_iInter.1 hω 0
    have h1 := Set.mem_iInter.1 hω 1
    simp only [ite_true, one_ne_zero, ite_false] at h0 h1
    exact h1 h0

/-- **Control: (b) needs the bound on `c`.** For every `p` between `0` and `1` and every `ε > 0` there are numbers
`N t`, in the end at most `c ln t` for some `c`, with which parts of (b) all fail in some period with chance at most
`ε`. -/
theorem more_logs_hold (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ → ℕ) (c : ℝ), (∀ᶠ t : ℕ in atTop, N t ≤ c * Real.log t) ∧
      Parts (coins p) rounds N (fun t i => heads t i) ∧
      (∀ t (i : Fin (N t)), ∀ᵐ ω ∂(coins p), ((coins p)⟦heads t i|rounds t⟧) ω = p) ∧
      coins p (⋃ t, {ω | ∀ i : Fin (N t), ω ∈ heads t i}) ≤ ENNReal.ofReal ε := by
  have hkl : kl 1 p = Real.log (1 / p) := by simp [kl]
  have hL : 0 < kl 1 p := kl_pos 1 p hp0 hp1 le_rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, N = fun t : ℕ => ⌈Real.log ((t + 1) * (t + 2) / ε) / kl 1 p⌉₊ := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := parts_exist p N
  refine ⟨N, (3 + 1) / kl 1 p, ?_, h1, h2, ?_⟩
  · -- `(t + 1)(t + 2) / ε · e ^ kl ≤ t ^ 4` in the end
    have h1 : ∀ᶠ t : ℕ in atTop, 6 / ε * Real.exp (kl 1 p) ≤ t := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h1, eventually_ge_atTop 1] with t h2 h3
    have h0 : N t = ⌈Real.log ((t + 1) * (t + 2) / ε) / kl 1 p⌉₊ := by rw [hN]
    rw [h0]
    have h4 : (1 : ℝ) ≤ t := by exact_mod_cast h3
    have h5 : (0 : ℝ) < (t + 1) * (t + 2) / ε := by positivity
    have h6 : 0 ≤ Real.log ((t + 1) * (t + 2) / ε) / kl 1 p ∨ Real.log ((t + 1) * (t + 2) / ε) / kl 1 p < 0 :=
      le_or_gt _ _
    have h7 : 0 ≤ (3 + 1) / kl 1 p * Real.log t := mul_nonneg (by positivity) (Real.log_nonneg h4)
    rcases h6 with h6 | h6
    · refine (Nat.ceil_lt_add_one h6).le.trans ?_
      rw [div_add_one hL.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hL]
      have h8 : (t + 1) * (t + 2) / ε * Real.exp (kl 1 p) ≤ (t : ℝ) ^ 4 := by
        have h9 : ((t : ℝ) + 1) * (t + 2) ≤ 6 * t ^ 2 := by nlinarith
        calc ((t : ℝ) + 1) * (t + 2) / ε * Real.exp (kl 1 p) ≤ 6 * t ^ 2 / ε * Real.exp (kl 1 p) := by gcongr
          _ = 6 / ε * Real.exp (kl 1 p) * t ^ 2 := by ring
          _ ≤ t * t ^ 2 := by gcongr
          _ ≤ (t : ℝ) ^ 4 := by nlinarith [pow_pos (lt_of_lt_of_le one_pos h4) 3]
      have h10 := Real.log_le_log (by positivity) h8
      rw [Real.log_mul h5.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h10
      push_cast at h10; linarith
    · rw [Nat.ceil_eq_zero.2 h6.le]; simpa using h7
  · have h3 := wear_out_schedule (μ := coins p) rounds N (fun t i => heads t i) h1 (fun _ => ∅)
      (fun t => {ω | ∀ i : Fin (N t), ω ∈ heads t i}) (fun _ => MeasurableSet.empty) p 1 hp0 hp1 le_rfl
      (fun t i => (h2 t i).mono fun ω h => h.le) (fun _ => 0) (fun t => Eventually.of_forall fun ω => ?_)
      (fun t ω hω => Or.inr ?_) ε hε fun t => by rw [hN]; exact Nat.le_ceil _
    · simpa using h3
    · simp
    · have h4 := (all_of_failed (fun i : Fin (N t) => heads t i) ω).2 hω
      rw [Fintype.card_fin] at h4
      rw [Set.mem_ofPred_eq, one_mul]; exact h4

/-! ### 2. Chances that depend on the past -/

/-- **Control: every `h t` must be below one (after Proposition 11.13).** One round harms for certain and no other
can: the chances sum to `1` on every path, and the harm is certain. -/
theorem certain_round_decides : ∃ (κ : (n : ℕ) → Kernel (Past (fun _ => Unit) n) Unit) (_ : ∀ n, IsMarkovKernel (κ n))
    (H : (n : ℕ) → Set (Past (fun _ => Unit) n × Unit)) (x₀ : Past (fun _ => Unit) 0),
    (∀ n, MeasurableSet (H n)) ∧ (∀ ω : ℕ → Unit, ∑' n, harmChance κ H n (past (E := fun _ => Unit) n ω) = 1) ∧
      ∀ᵐ ω ∂(Kernel.traj κ 0 x₀), ∃ n, ω ∈ harmAt H n := by
  refine ⟨fun n => Kernel.const _ (Measure.dirac ()), fun n => inferInstance,
    fun n => if n = 0 then Set.univ else ∅, fun _ => (), fun n => ?_, fun ω => ?_,
    Eventually.of_forall fun ω => ⟨0, by simp [harmAt]⟩⟩
  · dsimp only; split_ifs; exacts [MeasurableSet.univ, MeasurableSet.empty]
  · rw [tsum_eq_single 0 fun n hn => by simp [harmChance, hn]]
    simp [harmChance]

/-- (helper) One event, in the first round. -/
theorem one_event_chances (p : unitInterval) :
    HarmChance (BlindRace.coin p) (fun t => if t = 0 then {true} else ∅) (fun t => if t = 0 then (p : ℝ) else 0) ∧
      (BlindRace.coin p).real (⋃ t : ℕ, if t = 0 then {true} else ∅) = p := by
  have h1 : (BlindRace.coin p).real {true} = p := by
    rw [measureReal_def, BlindRace.coin_true, ENNReal.toReal_ofReal p.2.1]
  constructor
  · intro t _
    by_cases ht : t = 0
    · subst ht
      have h2 : noneBefore (fun t => if t = 0 then ({true} : Set Bool) else ∅) 0 = Set.univ := by
        ext ω; simp [noneBefore]
      rw [h2, cond_univ]; simp [h1]
    · simp [ht]
  · have h2 : (⋃ t : ℕ, if t = 0 then ({true} : Set Bool) else ∅) = {true} := by
      ext ω; simp
    rw [h2, h1]

/-- **Control: `∑ p t ≤ −ln(1 − ε)` is not enough (after Proposition 11.13).** One round with chance `0.6`, at
`ε = 1/2`: the sum is below `ln 2`, and the chance ever is above `1/2`. -/
theorem needed_not_enough : ∃ (H : ℕ → Set Bool) (p : ℕ → ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ),
    HarmChance μ H p ∧ (∀ T, ∑ t ∈ range T, p t ≤ -Real.log (1 - 1 / 2)) ∧ 1 / 2 < μ.real (⋃ t, H t) := by
  obtain ⟨h1, h2⟩ := one_event_chances ⟨3 / 5, by norm_num, by norm_num⟩
  refine ⟨_, _, _, inferInstance, h1, fun T => ?_, by rw [h2]; norm_num⟩
  have h3 : (3 / 5 : ℝ) ≤ -Real.log (1 - 1 / 2) := by
    rw [← Real.log_inv]; norm_num; linarith [Real.log_two_gt_d9]
  rw [sum_ite_eq' (range T) 0 fun _ => _]
  split_ifs
  · exact h3
  · linarith

/-- (definition) The first coins of the rounds before `t` are all `false`. -/
def quietRun (t : ℕ) : Set (ℕ × ℕ → Bool) := {ω | ∀ s < t, ω ∉ heads s 0}

/-- (helper) Its chance. -/
theorem quiet_run_chance (p : unitInterval) (t : ℕ) : (coins p).real (quietRun t) = (1 - (p : ℝ)) ^ t := by
  have h1 : quietRun t = Set.pi ((range t).map ⟨fun s => (s, 0), fun i j h => (Prod.mk.inj h).1⟩ : Finset (ℕ × ℕ))
      fun _ => {false} := by
    ext ω
    rw [Set.mem_pi]
    refine ⟨fun h q hq => ?_, fun h s hs h2 => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hq)
      exact Bool.eq_false_iff.2 (h s (mem_range.1 hs))
    · have h3 := h (s, 0) (Finset.mem_coe.2 (Finset.mem_map.2 ⟨s, mem_range.2 hs, rfl⟩))
      exact Bool.false_ne_true (h3.symm.trans h2)
  rw [h1, measureReal_def, coins, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  rw [prod_const, card_map, card_range, ENNReal.toReal_pow, BlindRace.coin_false,
    ENNReal.toReal_ofReal (by linarith [p.2.2])]

/-- (definition) A fair coin decides whether a world is dangerous; the coins of its rounds have chance `1/100`. -/
noncomputable def worlds : Measure (Bool × (ℕ × ℕ → Bool)) :=
  (BlindRace.coin half).prod (coins ⟨1 / 100, by norm_num, by norm_num⟩)

/-- (helper) A chance of one in all. -/
instance worlds_prob : IsProbabilityMeasure worlds := by
  unfold worlds; infer_instance

/-- (definition) The world is dangerous, and its coins are in `E`. -/
def dangerous (E : Set (ℕ × ℕ → Bool)) : Set (Bool × (ℕ × ℕ → Bool)) := {true} ×ˢ E

/-- (helper) It is an event. -/
theorem dangerous_meas (E : Set (ℕ × ℕ → Bool)) (hE : MeasurableSet E) : MeasurableSet (dangerous E) := by
  exact (measurableSet_singleton true).prod hE

/-- (helper) Its chance. -/
theorem dangerous_chance (E : Set (ℕ × ℕ → Bool)) :
    worlds.real (dangerous E) = 1 / 2 * (coins ⟨1 / 100, by norm_num, by norm_num⟩).real E := by
  rw [measureReal_def, worlds, dangerous, Measure.prod_prod, ENNReal.toReal_mul, BlindRace.coin_true,
    ENNReal.toReal_ofReal half.2.1]
  rfl

/-- (helper) Dangerous, and still free of harm. -/
theorem dangerous_free (t : ℕ) :
    dangerous Set.univ ∩ noneBefore (fun s => dangerous (heads s 0)) t = dangerous (quietRun t) := by
  ext ⟨b, ω⟩
  constructor
  · rintro ⟨⟨h2, _⟩, h3⟩
    exact ⟨h2, fun s hs h4 => h3 s hs ⟨h2, h4⟩⟩
  · rintro ⟨h2, h3⟩
    exact ⟨⟨h2, Set.mem_univ _⟩, fun s hs h4 => h3 s hs h4.2⟩

/-- (helper) Dangerous, free of harm so far, and harmed in round `t`. -/
theorem dangerous_harm (t : ℕ) :
    dangerous (quietRun t) ∩ dangerous (heads t 0) = dangerous (quietRun t \ quietRun (t + 1)) := by
  ext ⟨b, ω⟩
  constructor
  · rintro ⟨⟨h2, h3⟩, ⟨_, h4⟩⟩
    exact ⟨h2, h3, fun h5 => h5 t (Nat.lt_succ_self t) h4⟩
  · rintro ⟨h2, h3, h4⟩
    refine ⟨⟨h2, h3⟩, h2, ?_⟩
    by_contra h5
    refine h4 fun s hs => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h6 | rfl
    · exact h3 s h6
    · exact h5

/-- (helper) Given that, a round harms with chance `1/100`. -/
theorem dangerous_rate (t : ℕ) :
    (worlds[|dangerous Set.univ ∩ noneBefore (fun s => dangerous (heads s 0)) t]).real (dangerous (heads t 0)) =
      1 / 100 := by
  have hqm : ∀ t, MeasurableSet (quietRun t) := fun t =>
    noneBefore_meas (fun s => heads s 0) (fun s => heads_meas s 0) t
  have h3 : quietRun (t + 1) ⊆ quietRun t := fun ω h s hs => h s (Nat.lt_succ_of_lt hs)
  rw [dangerous_free, cond_real _ _ (dangerous_meas _ (hqm t)), dangerous_harm, dangerous_chance, dangerous_chance,
    measureReal_sdiff h3 (hqm _), quiet_run_chance, quiet_run_chance]
  change (1 / 2 * (1 - 1 / 100 : ℝ) ^ t)⁻¹ * (1 / 2 * ((1 - 1 / 100 : ℝ) ^ t - (1 - 1 / 100 : ℝ) ^ (t + 1))) = 1 / 100
  have h4 : (0 : ℝ) < (1 - 1 / 100) ^ t := pow_pos (by norm_num) t
  rw [pow_succ]
  generalize (1 - 1 / 100 : ℝ) ^ t = a at h4 ⊢
  field_simp
  norm_num

/-- **The worlds of `selection_example` exist, and `∑ p t ≤ ε` is not needed (after Proposition 11.13).** Half of all
worlds harm in each round with chance `1/100` given none before, and the others never. The chance ever is at most
`1/2`, and the `p t` sum to more than `1/2`. -/
theorem selection_exists : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (W : Set Ω)
    (H : ℕ → Set Ω), MeasurableSet W ∧ μ.real W = 1 / 2 ∧ (∀ t, MeasurableSet (H t)) ∧ (∀ t, H t ⊆ W) ∧
      (∀ t, (μ[|W ∩ noneBefore H t]).real (H t) = 1 / 100) ∧
      ∃ p, HarmChance μ H p ∧ μ.real (⋃ t, H t) ≤ 1 / 2 ∧ ∃ T, 1 / 2 < ∑ t ∈ range T, p t := by
  have hW2 : worlds.real (dangerous Set.univ) = 1 / 2 := by rw [dangerous_chance, probReal_univ, mul_one]
  have hW := dangerous_meas _ MeasurableSet.univ
  have hH : ∀ t, MeasurableSet (dangerous (heads t 0)) := fun t => dangerous_meas _ (heads_meas t 0)
  have hsub : ∀ t, dangerous (heads t 0) ⊆ dangerous Set.univ := fun t => Set.prod_mono le_rfl (Set.subset_univ _)
  have hp : HarmChance worlds (fun t => dangerous (heads t 0)) fun t =>
      (worlds[|noneBefore (fun s => dangerous (heads s 0)) t]).real (dangerous (heads t 0)) := fun t _ => rfl
  obtain ⟨_, _, ⟨s, h1, h2, _⟩, h3⟩ := selection_example (dangerous Set.univ) hW hW2 _ hH hsub dangerous_rate _ hp
  exact ⟨_, _, worlds, inferInstance, dangerous Set.univ, fun t => dangerous (heads t 0), hW, hW2, hH, hsub,
    dangerous_rate, _, hp, h3.le,
    (h1.tendsto_sum_nat.eventually (lt_mem_nhds (by linarith : (1 : ℝ) / 2 < s))).exists⟩

/-! ### 3. The outside -/

/-- **Control: the outside's chances must stay as they are (after Proposition 11.13).** With the inside open the
outside harms for certain, and with it closed never: closing adds more than the chance that the inside harms first,
which is `0`. -/
theorem closing_needs_the_same : ∃ (μ ν : Measure Unit) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
    (O I O' : ℕ → Set Unit), μ.real (noneBefore (fun s => O s ∪ I s) 1) + μ.real (insideFirst O I 1) <
      ν.real (noneBefore O' 1) := by
  refine ⟨Measure.dirac (), Measure.dirac (), inferInstance, inferInstance, fun _ => Set.univ,
    fun _ => ∅, fun _ => ∅, ?_⟩
  simp [noneBefore, insideFirst]

/-! ### 4. What size can bound -/

/-- **Control: the act that is chosen (after "What size can bound").** Of `1000` acts of a kind, `999` bring `1/2000`
of the threshold each, and one brings half of it. The mean is `0.0009995`; two units would be charged below `1/500`;
and two units of the one act reach the threshold. -/
theorem chosen_act : (999 * (1 / 2000) + 1 / 2) / 1000 = (0.0009995 : ℝ) ∧ 2 * (0.0009995 : ℝ) < 1 / 500 ∧
    (1 : ℝ) ≤ 2 * (1 / 2) := by
  norm_num

/-- **Control: the law counts, not only its mean (after "What size can bound").** A piece sets off `15` pieces with
chance `1/10` and otherwise none, `3/2` on average. Then one piece passes any threshold at or above its own size with
chance at most `1/10`; for the geometric law of the same mean the chance is at least `1/3`. So the chance of `1/6`,
where the mean is `0` or `3/2` with equal chance, needs the law to be named. -/
theorem another_law_less : ∃ (P : Measure ℕ) (_ : IsProbabilityMeasure P), ∫⁻ k, (k : ℝ≥0∞) ∂P = 3 / 2 ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → ℕ → Ω → ℕ), Branching μ P ξ →
      ∀ z x : ℝ, 0 < z → z ≤ x → μ {ω | ∃ n, x < z * ∑ j ∈ range n, (gen ξ j ω : ℝ)} ≤ 1 / 10 := by
  have hP : IsProbabilityMeasure
      ((1 / 10 : ℝ≥0∞) • Measure.dirac 15 + (9 / 10 : ℝ≥0∞) • Measure.dirac 0 : Measure ℕ) := by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, show (1 + 9 : ℝ≥0∞) = 10 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]
  refine ⟨(1 / 10 : ℝ≥0∞) • Measure.dirac 15 + (9 / 10 : ℝ≥0∞) • Measure.dirac 0, hP, ?_, ?_⟩
  · rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    simp only [Nat.cast_ofNat, Nat.cast_zero, smul_eq_mul, mul_zero, add_zero]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  · intro Ω _ μ _ ξ h z x hz hx
    have h1 : μ {ω | ξ 0 0 ω ≠ 0} = 1 / 10 := by
      have h2 := Measure.map_apply (μ := μ) (h.meas 0 0) (MeasurableSet.of_discrete (s := {0}ᶜ))
      rw [h.law 0 0] at h2
      change μ (ξ 0 0 ⁻¹' {0}ᶜ) = _
      rw [← h2]
      simp
    rw [← h1]
    refine measure_mono fun ω hω h2 => ?_
    obtain ⟨n, hn⟩ := hω
    have h3 : ∀ j, gen ξ (j + 1) ω = 0 := by
      intro j
      induction j with
      | zero => simp [gen, h2]
      | succ j ih =>
        change ∑ i ∈ range (gen ξ (j + 1) ω), ξ (j + 1) i ω = 0
        rw [ih, range_zero, sum_empty]
    have h4 : ∑ j ∈ range n, (gen ξ j ω : ℝ) ≤ 1 := by
      cases n with
      | zero => simp
      | succ n => rw [sum_range_succ', sum_eq_zero fun j _ => by rw [h3 j, Nat.cast_zero]]; simp [gen]
    nlinarith

/-- **Control: (d) needs `R < 1`.** At `R = 1` a piece that always sets off one like itself meets the other premises,
and the total is infinite. -/
theorem one_for_one_no_bound : ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
    (F : Filtration ℕ (inferInstance : MeasurableSpace Unit)) (s o : ℕ → ℕ → Unit → ℝ≥0∞),
    (∀ j i, ∀ᵐ ω ∂μ, (μ⁻[o j i|F j]) ω ≤ 1 * s j i ω) ∧
      (∀ j ω, ∑' i, s (j + 1) i ω ≤ ∑' i, o j i ω) ∧ ∫⁻ ω, ∑' i, s 0 i ω ∂μ ≤ 1 ∧
      ∫⁻ ω, ∑' j, ∑' i, s j i ω ∂μ = ⊤ := by
  refine ⟨Measure.dirac (), inferInstance, Filtration.const ℕ inferInstance le_rfl,
    fun _ i _ => if i = 0 then 1 else 0, fun _ i _ => if i = 0 then 1 else 0, fun j i => ?_, fun _ _ => le_rfl, ?_, ?_⟩
  · rw [condLExp_const (Filtration.le _ _)]
    exact Eventually.of_forall fun _ => (one_mul _).symm.le
  · simp
  · simp

/-- **Control: the total (after "What size can bound").** Each of `n + 1` units surely brings the share `1 / (n + 1)`
of the threshold, in the text with `n + 1 = 1000`. The charges sum to `1`, as (b) allows, and the harm comes in the
last round with chance one, though that round is charged `1 / (n + 1)`. -/
theorem total_is_not_each_round {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    ∃ X : ℕ → Ω → ℝ, (∀ t ω, X (t + 1) ω - X t ω = 1 / (n + 1)) ∧
      (∀ ω, ∑ t ∈ range (n + 1), (X (t + 1) ω - X t ω) = 1) ∧ μ.real {ω | X n ω < 1 ∧ 1 ≤ X (n + 1) ω} = 1 := by
  have h0 : (0 : ℝ) < n + 1 := by positivity
  have h1 : ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) / (n + 1) - t / (n + 1) = 1 / (n + 1) := fun t => by push_cast; ring
  refine ⟨fun t _ => t / (n + 1), fun t _ => h1 t, fun _ => ?_, ?_⟩
  · dsimp only
    rw [sum_congr rfl fun t _ => h1 t, sum_const, card_range, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel h0.ne'
  · have h2 : {_ω : Ω | (n : ℝ) / (n + 1) < 1 ∧ 1 ≤ ((n + 1 : ℕ) : ℝ) / (n + 1)} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω => ⟨(div_lt_one h0).2 (by linarith), ?_⟩
      push_cast
      exact (div_self h0.ne').symm.le
    dsimp only
    rw [h2, probReal_univ]

/-- **Control: (e) needs each piece to act on its own.** In each generation one fair coin decides for all pieces
whether each sets off three or none. The law of each is the same, of mean `3/2`, and the line dies out almost surely.
-/
theorem one_fate_dies_out : ∃ (μ : Measure (ℕ × ℕ → Bool)) (_ : IsProbabilityMeasure μ) (P : Measure ℕ)
    (ξ : ℕ → ℕ → (ℕ × ℕ → Bool) → ℕ), (∀ n i, Measurable (ξ n i)) ∧ (∀ n i, μ.map (ξ n i) = P) ∧
      ∫⁻ k, (k : ℝ≥0∞) ∂P = 3 / 2 ∧ ∀ᵐ ω ∂μ, ∃ n, gen ξ n ω = 0 := by
  have hf : Measurable fun b : Bool => if b then 3 else 0 := measurable_from_top
  refine ⟨coins half, inferInstance, (BlindRace.coin half).map fun b => if b then 3 else 0,
    fun n _ ω => if ω (n, 0) then 3 else 0, fun n i => hf.comp (measurable_pi_apply (n, 0)), fun n i => ?_, ?_, ?_⟩
  · have h1 := Measure.infinitePi_map_eval (μ := fun _ : ℕ × ℕ => BlindRace.coin half) (n, 0)
    rw [← h1, Measure.map_map hf (measurable_pi_apply (n, 0))]
    rfl
  · rw [lintegral_map measurable_from_nat hf, BlindRace.coin, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    simp only [ite_true, Bool.false_eq_true, ite_false, Nat.cast_zero, smul_eq_mul, mul_zero, add_zero]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal half.2.1, show (half : ℝ) = 1 / 2 from rfl]
    norm_num
  · have h1 : ∀ t, ∀ᵐ ω ∂(coins half), 1 / 2 ≤ ((coins half)⟦(heads t 0)ᶜ|rounds t⟧) ω := fun t => by
      filter_upwards [fresh half t (heads t 0)ᶜ (heads_seen _ t 0 rfl).compl] with ω h
      have h1 := all_heads half t {0}
      rw [set_biInter_singleton, card_singleton, pow_one] at h1
      rw [h, probReal_compl_eq_one_sub (heads_meas t 0), h1]
      change (1 : ℝ) / 2 ≤ 1 - 1 / 2; norm_num
    have h2 := strikes_fail (μ := coins half) rounds (fun t => (heads t 0)ᶜ) (fun t => (heads t 0)ᶜ)
      (fun t => (heads_seen _ t 0 (Nat.lt_succ_self t)).compl) (fun t => le_rfl) (fun _ => 1 / 2)
      (fun _ => by norm_num) h1 fun h => by
        have h2 := tendsto_nhds_unique h.tendsto_atTop_zero tendsto_const_nhds
        norm_num at h2
    filter_upwards [h2] with ω h
    obtain ⟨t, ht⟩ := h.exists
    refine ⟨t + 1, ?_⟩
    have h3 : ω (t, 0) = false := Bool.eq_false_iff.2 ht
    simp [gen, h3]

end Veil.WearOutControls
