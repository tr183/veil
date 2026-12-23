/-
veil: release 57, negative controls for Veil.WearOut (Section S9.11). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/WearOutControls.lean` repeats every statement word for word.
Helper lemmas carry docstrings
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
  sorry

/-- (definition) What the coins listed in `S` show. -/
@[instance_reducible] def seen (S : Set (ℕ × ℕ)) : MeasurableSpace (ℕ × ℕ → Bool) :=
  ⨆ q ∈ S, MeasurableSpace.comap (fun ω => ω q) inferInstance

/-- (helper) What some coins show are events. -/
theorem seen_le (S : Set (ℕ × ℕ)) : seen S ≤ (inferInstance : MeasurableSpace (ℕ × ℕ → Bool)) := by
  sorry

/-- (definition) What is known before round `t`: the coins of the rounds before it. -/
def rounds : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × ℕ → Bool)) where
  seq t := seen {q | q.1 < t}
  mono' _ _ h := biSup_mono fun _ hq => lt_of_lt_of_le hq h
  le' _ := seen_le _

/-- (helper) A coin is known from any list that has it. -/
theorem heads_seen (S : Set (ℕ × ℕ)) (t i : ℕ) (h : (t, i) ∈ S) : MeasurableSet[seen S] (heads t i) := by
  sorry

/-- (helper) The coins of a round are independent of the past. -/
theorem fresh (p : unitInterval) (t : ℕ) (E : Set (ℕ × ℕ → Bool)) (hE : MeasurableSet[seen {q | q.1 = t}] E) :
    (coins p)⟦E|rounds t⟧ =ᵐ[coins p] fun _ => (coins p).real E := by
  sorry

/-- (helper) `k` coins are all `true` with chance `p ^ k`. -/
theorem all_heads (p : unitInterval) (t : ℕ) (S : Finset ℕ) :
    (coins p).real (⋂ i ∈ S, heads t i) = (p : ℝ) ^ #S := by
  sorry

/-- **The premises of (a) and (b) can be met.** For any numbers `N t` of parts and any chance `p`, there are parts
that fail independently given the past, each with chance `p` given it. -/
theorem parts_exist (p : unitInterval) (N : ℕ → ℕ) :
    Parts (coins p) rounds N (fun t i => heads t i) ∧
      ∀ t (i : Fin (N t)), ∀ᵐ ω ∂(coins p), ((coins p)⟦heads t i|rounds t⟧) ω = p := by
  sorry


/-- (definition) The chance `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- (helper) One coin, given the past. -/
theorem one_coin (p : unitInterval) (t i : ℕ) : ∀ᵐ ω ∂(coins p), ((coins p)⟦heads t i|rounds t⟧) ω = p := by
  sorry

/-- **Control: the parts must fail apart (on parts that wear out, (a)).** One coin decides all the parts of a period.
Each fails with chance `1/2` given the past, below the share `θ = 3/4`, and whatever the numbers `N t`, three quarters
of them fail in infinitely many periods, almost surely. -/
theorem fail_as_one (N : ℕ → ℕ) : ∃ (μ : Measure (ℕ × ℕ → Bool)) (_ : IsProbabilityMeasure μ)
    (F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × ℕ → Bool))) (A : (t : ℕ) → Fin (N t) → Set (ℕ × ℕ → Bool)),
    (∀ t i, MeasurableSet[F (t + 1)] (A t i)) ∧ (∀ t i, ∀ᵐ ω ∂μ, (μ⟦A t i|F t⟧) ω = 1 / 2) ∧
      ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, 3 / 4 * (N t : ℝ) ≤ failed (A t) ω := by
  sorry

/-- **Control: (b) needs it too.** Two parts, each failing with chance `1/2` given the past in every period, that
never fail together. -/
theorem two_that_never_meet : ∃ (μ : Measure (ℕ × ℕ → Bool)) (_ : IsProbabilityMeasure μ)
    (F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × ℕ → Bool))) (A : ℕ → Fin 2 → Set (ℕ × ℕ → Bool)),
    (∀ t i, MeasurableSet[F (t + 1)] (A t i)) ∧ (∀ t i, ∀ᵐ ω ∂μ, (μ⟦A t i|F t⟧) ω = 1 / 2) ∧
      ∀ t, ⋂ i, A t i = ∅ := by
  sorry

/-- **Control: (b) needs the bound on `c`.** For every `p` between `0` and `1` and every `ε > 0` there are numbers
`N t`, in the end at most `c ln t` for some `c`, with which parts of (b) all fail in some period with chance at most
`ε`. -/
theorem more_logs_hold (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ → ℕ) (c : ℝ), (∀ᶠ t : ℕ in atTop, N t ≤ c * Real.log t) ∧
      Parts (coins p) rounds N (fun t i => heads t i) ∧
      (∀ t (i : Fin (N t)), ∀ᵐ ω ∂(coins p), ((coins p)⟦heads t i|rounds t⟧) ω = p) ∧
      coins p (⋃ t, {ω | ∀ i : Fin (N t), ω ∈ heads t i}) ≤ ENNReal.ofReal ε := by
  sorry

/-! ### 2. Chances that depend on the past -/

/-- **Control: every `h t` must be below one (after Proposition 11.13).** One round harms for certain and no other
can: the chances sum to `1` on every path, and the harm is certain. -/
theorem certain_round_decides : ∃ (κ : (n : ℕ) → Kernel (Past (fun _ => Unit) n) Unit) (_ : ∀ n, IsMarkovKernel (κ n))
    (H : (n : ℕ) → Set (Past (fun _ => Unit) n × Unit)) (x₀ : Past (fun _ => Unit) 0),
    (∀ n, MeasurableSet (H n)) ∧ (∀ ω : ℕ → Unit, ∑' n, harmChance κ H n (past (E := fun _ => Unit) n ω) = 1) ∧
      ∀ᵐ ω ∂(Kernel.traj κ 0 x₀), ∃ n, ω ∈ harmAt H n := by
  sorry

/-- (helper) One event, in the first round. -/
theorem one_event_chances (p : unitInterval) :
    HarmChance (BlindRace.coin p) (fun t => if t = 0 then {true} else ∅) (fun t => if t = 0 then (p : ℝ) else 0) ∧
      (BlindRace.coin p).real (⋃ t : ℕ, if t = 0 then {true} else ∅) = p := by
  sorry

/-- **Control: `∑ p t ≤ −ln(1 − ε)` is not enough (after Proposition 11.13).** One round with chance `0.6`, at
`ε = 1/2`: the sum is below `ln 2`, and the chance ever is above `1/2`. -/
theorem needed_not_enough : ∃ (H : ℕ → Set Bool) (p : ℕ → ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ),
    HarmChance μ H p ∧ (∀ T, ∑ t ∈ range T, p t ≤ -Real.log (1 - 1 / 2)) ∧ 1 / 2 < μ.real (⋃ t, H t) := by
  sorry

/-- (definition) The first coins of the rounds before `t` are all `false`. -/
def quietRun (t : ℕ) : Set (ℕ × ℕ → Bool) := {ω | ∀ s < t, ω ∉ heads s 0}

/-- (helper) Its chance. -/
theorem quiet_run_chance (p : unitInterval) (t : ℕ) : (coins p).real (quietRun t) = (1 - (p : ℝ)) ^ t := by
  sorry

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
  sorry

/-- (helper) Its chance. -/
theorem dangerous_chance (E : Set (ℕ × ℕ → Bool)) :
    worlds.real (dangerous E) = 1 / 2 * (coins ⟨1 / 100, by norm_num, by norm_num⟩).real E := by
  sorry

/-- (helper) Dangerous, and still free of harm. -/
theorem dangerous_free (t : ℕ) :
    dangerous Set.univ ∩ noneBefore (fun s => dangerous (heads s 0)) t = dangerous (quietRun t) := by
  sorry

/-- (helper) Dangerous, free of harm so far, and harmed in round `t`. -/
theorem dangerous_harm (t : ℕ) :
    dangerous (quietRun t) ∩ dangerous (heads t 0) = dangerous (quietRun t \ quietRun (t + 1)) := by
  sorry

/-- (helper) Given that, a round harms with chance `1/100`. -/
theorem dangerous_rate (t : ℕ) :
    (worlds[|dangerous Set.univ ∩ noneBefore (fun s => dangerous (heads s 0)) t]).real (dangerous (heads t 0)) =
      1 / 100 := by
  sorry

/-- **The worlds of `selection_example` exist, and `∑ p t ≤ ε` is not needed (after Proposition 11.13).** Half of all
worlds harm in each round with chance `1/100` given none before, and the others never. The chance ever is at most
`1/2`, and the `p t` sum to more than `1/2`. -/
theorem selection_exists : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (W : Set Ω)
    (H : ℕ → Set Ω), MeasurableSet W ∧ μ.real W = 1 / 2 ∧ (∀ t, MeasurableSet (H t)) ∧ (∀ t, H t ⊆ W) ∧
      (∀ t, (μ[|W ∩ noneBefore H t]).real (H t) = 1 / 100) ∧
      ∃ p, HarmChance μ H p ∧ μ.real (⋃ t, H t) ≤ 1 / 2 ∧ ∃ T, 1 / 2 < ∑ t ∈ range T, p t := by
  sorry

/-! ### 3. The outside -/

/-- **Control: the outside's chances must stay as they are (after Proposition 11.13).** With the inside open the
outside harms for certain, and with it closed never: closing adds more than the chance that the inside harms first,
which is `0`. -/
theorem closing_needs_the_same : ∃ (μ ν : Measure Unit) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
    (O I O' : ℕ → Set Unit), μ.real (noneBefore (fun s => O s ∪ I s) 1) + μ.real (insideFirst O I 1) <
      ν.real (noneBefore O' 1) := by
  sorry

/-! ### 4. What size can bound -/

/-- **Control: the act that is chosen (after "What size can bound").** Of `1000` acts of a kind, `999` bring `1/2000`
of the threshold each, and one brings half of it. The mean is `0.0009995`; two units would be charged below `1/500`;
and two units of the one act reach the threshold. -/
theorem chosen_act : (999 * (1 / 2000) + 1 / 2) / 1000 = (0.0009995 : ℝ) ∧ 2 * (0.0009995 : ℝ) < 1 / 500 ∧
    (1 : ℝ) ≤ 2 * (1 / 2) := by
  sorry

/-- **Control: the law counts, not only its mean (after "What size can bound").** A piece sets off `15` pieces with
chance `1/10` and otherwise none, `3/2` on average. Then one piece passes any threshold at or above its own size with
chance at most `1/10`; for the geometric law of the same mean the chance is at least `1/3`. So the chance of `1/6`,
where the mean is `0` or `3/2` with equal chance, needs the law to be named. -/
theorem another_law_less : ∃ (P : Measure ℕ) (_ : IsProbabilityMeasure P), ∫⁻ k, (k : ℝ≥0∞) ∂P = 3 / 2 ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → ℕ → Ω → ℕ), Branching μ P ξ →
      ∀ z x : ℝ, 0 < z → z ≤ x → μ {ω | ∃ n, x < z * ∑ j ∈ range n, (gen ξ j ω : ℝ)} ≤ 1 / 10 := by
  sorry

/-- **Control: (d) needs `R < 1`.** At `R = 1` a piece that always sets off one like itself meets the other premises,
and the total is infinite. -/
theorem one_for_one_no_bound : ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
    (F : Filtration ℕ (inferInstance : MeasurableSpace Unit)) (s o : ℕ → ℕ → Unit → ℝ≥0∞),
    (∀ j i, ∀ᵐ ω ∂μ, (μ⁻[o j i|F j]) ω ≤ 1 * s j i ω) ∧
      (∀ j ω, ∑' i, s (j + 1) i ω ≤ ∑' i, o j i ω) ∧ ∫⁻ ω, ∑' i, s 0 i ω ∂μ ≤ 1 ∧
      ∫⁻ ω, ∑' j, ∑' i, s j i ω ∂μ = ⊤ := by
  sorry

/-- **Control: the total (after "What size can bound").** Each of `n + 1` units surely brings the share `1 / (n + 1)`
of the threshold, in the text with `n + 1 = 1000`. The charges sum to `1`, as (b) allows, and the harm comes in the
last round with chance one, though that round is charged `1 / (n + 1)`. -/
theorem total_is_not_each_round {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    ∃ X : ℕ → Ω → ℝ, (∀ t ω, X (t + 1) ω - X t ω = 1 / (n + 1)) ∧
      (∀ ω, ∑ t ∈ range (n + 1), (X (t + 1) ω - X t ω) = 1) ∧ μ.real {ω | X n ω < 1 ∧ 1 ≤ X (n + 1) ω} = 1 := by
  sorry

/-- **Control: (e) needs each piece to act on its own.** In each generation one fair coin decides for all pieces
whether each sets off three or none. The law of each is the same, of mean `3/2`, and the line dies out almost surely.
-/
theorem one_fate_dies_out : ∃ (μ : Measure (ℕ × ℕ → Bool)) (_ : IsProbabilityMeasure μ) (P : Measure ℕ)
    (ξ : ℕ → ℕ → (ℕ × ℕ → Bool) → ℕ), (∀ n i, Measurable (ξ n i)) ∧ (∀ n i, μ.map (ξ n i) = P) ∧
      ∫⁻ k, (k : ℝ≥0∞) ∂P = 3 / 2 ∧ ∀ᵐ ω ∂μ, ∃ n, gen ξ n ω = 0 := by
  sorry

end Veil.WearOutControls
