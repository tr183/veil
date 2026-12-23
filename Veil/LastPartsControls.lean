/-
veil: release 57, negative controls for Veil.LastParts (Propositions 12.3(1), 12.21(3)(a), 12.21(5), and 12.22(1)).
PROOFS, 23 December 2026.
The statements are those of statements/LastPartsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.LastParts
import Veil.WearOutControls

/-!
# Veil.LastPartsControls: what the premises of `Veil.LastParts` are for

- Proposition 12.3(1): `hasty_flow_misleads`, the flow must be of greatest value; `half_units`, and integral.
- Proposition 12.21(3)(a): `late_attained`, the bound with late findings is attained, over any number of lives;
  `hidden_draws_cost`, the draws whose findings are not out yet must count as past.
- Proposition 12.21(5): `without_domain_check`, a negative allotment credits the ledger; `worked_messages`, the text's
  four examples.
- Proposition 12.22(1): `stale_state_no_bound`, a gateway must refuse a state of an earlier round;
  `fork_spends_twice`, at `2Q − N` captured seats two signed states each spend the allowance; `unread_figures`, a seat
  must read; `seats_premises_met`, the premises can be met.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.LastPartsControls

/-! ### Findings that come late -/

/-- (definition) The coins of life `j` in the rounds before `t` are all `false`. -/
def quiet (j t : ℕ) : Set (ℕ × ℕ → Bool) := {ω | ∀ s < t, ω ∉ WearOutControls.heads s j}

/-- (helper) Its chance. -/
theorem quiet_chance (p : unitInterval) (j t : ℕ) :
    WearOutControls.coins p (quiet j t) = ENNReal.ofReal ((1 - (p : ℝ)) ^ t) := by
  have h1 : quiet j t = Set.pi ((range t).map ⟨fun s => (s, j), fun i k h => (Prod.mk.inj h).1⟩ : Finset (ℕ × ℕ))
      fun _ => {false} := by
    ext ω
    rw [Set.mem_pi]
    refine ⟨fun h q hq => ?_, fun h s hs h2 => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hq)
      exact Bool.eq_false_iff.2 (h s (mem_range.1 hs))
    · have h3 := h (s, j) (Finset.mem_coe.2 (Finset.mem_map.2 ⟨s, mem_range.2 hs, rfl⟩))
      exact Bool.false_ne_true (h3.symm.trans h2)
  rw [h1, WearOutControls.coins, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  rw [prod_const, card_map, card_range, BlindRace.coin_false, ENNReal.ofReal_pow (by linarith [p.2.2])]

/-- (helper) It is known once its rounds are past. -/
theorem quiet_known (j t n : ℕ) (h : t ≤ n) : MeasurableSet[WearOutControls.rounds n] (quiet j t) := by
  have h1 : quiet j t = ⋂ s, ⋂ (_ : s < t), (WearOutControls.heads s j)ᶜ := by
    ext ω; simp [quiet]
  rw [h1]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs =>
    (WearOutControls.heads_seen _ s j (lt_of_lt_of_le hs h)).compl

/-- (helper) The expected excess of a gateway that exceeds by `c` in every round, up to the round `m n`. -/
theorem quiet_total (p : unitInterval) (j : ℕ) (m : ℕ → ℕ) (c : ℝ) :
    ∫⁻ ω, ∑' n, ENNReal.ofReal ((quiet j (m n)).indicator (fun _ => c) ω) ∂(WearOutControls.coins p) =
      ENNReal.ofReal c * ∑' n, ENNReal.ofReal ((1 - (p : ℝ)) ^ m n) := by
  have h1 : ∀ n, MeasurableSet (quiet j (m n)) := fun n =>
    WearOutControls.rounds.le _ _ (quiet_known j (m n) (m n) le_rfl)
  have h2 : ∀ n ω, ENNReal.ofReal ((quiet j (m n)).indicator (fun _ => c) ω) =
      (quiet j (m n)).indicator (fun _ => ENNReal.ofReal c) ω := fun n ω => by
    by_cases h : ω ∈ quiet j (m n) <;> simp [h]
  simp only [h2]
  rw [lintegral_tsum fun n => (measurable_const.indicator (h1 n)).aemeasurable, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => by rw [lintegral_indicator_const (h1 n), quiet_chance]

/-- (helper) A geometric sum in `[0, ∞]`. -/
theorem geom_total (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∑' n : ℕ, ENNReal.ofReal ((1 - (p : ℝ)) ^ n) = ENNReal.ofReal (1 / p) := by
  have h1 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
  have h2 : 1 - (p : ℝ) < 1 := by linarith
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg h1 n) (summable_geometric_of_lt_one h1 h2),
    tsum_geometric_of_lt_one h1 h2, sub_sub_cancel, one_div]

/-- **The bound of Proposition 12.21(3)(a) with late findings is attained, over any number `M` of lives.** Every
operator exceeds by `(g − 1) E` in every round until its gateway ends, and each round's excess is found, `d` rounds
late, by a coin of chance exactly `p` of its own. Every premise of `Veil.LastParts.late_excess_over_lives` holds, and
the expected excess is exactly `M (g − 1) E / p + M (g − 1) E d`. With `M = 1` it is the bound for one operator. -/
theorem late_attained (M : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ)) (g E : ℝ) (hg : 1 ≤ g) (hE : 0 ≤ E) (d : ℕ) :
    ∃ (μ : Measure (ℕ × ℕ → Bool)) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ inferInstance)
      (up found : Fin M → ℕ → Set (ℕ × ℕ → Bool)) (x : Fin M → ℕ → (ℕ × ℕ → Bool) → ℝ),
      (∀ j, LastParts.LateAudit μ F (up j) (found j) (x j) g E p d 0) ∧
      ∫⁻ ω, ∑ j, ∑' n, ENNReal.ofReal (x j n ω) ∂μ =
        ENNReal.ofReal (M * (g - 1) * E / p + M * (g - 1) * E * d) := by
  have hc : 0 ≤ (g - 1) * E := mul_nonneg (by linarith) hE
  have hq : ∀ j n, MeasurableSet[WearOutControls.rounds n] (quiet j (n - d)) := fun j n =>
    quiet_known j _ n (Nat.sub_le n d)
  have hx : ∀ j n, Measurable[WearOutControls.rounds n] ((quiet j (n - d)).indicator fun _ => (g - 1) * E) :=
    fun j n => (@measurable_const _ _ _ (WearOutControls.rounds n) _).indicator (hq j n)
  refine ⟨WearOutControls.coins p, inferInstance, WearOutControls.rounds, fun j n => quiet j (n - d),
    fun j n => WearOutControls.heads n j, fun j n => (quiet j (n - d)).indicator fun _ => (g - 1) * E,
    fun j => ⟨hg, hE, hp, hq j, hx j, fun n => WearOutControls.heads_seen _ n j (Nat.lt_succ_self n), fun n ω => ?_,
      fun n ω h => (Set.indicator_of_notMem h _).le,
      fun n => (WearOutControls.one_coin p n j).mono fun ω h _ _ => h.ge,
      fun n k ω _ _ h1 h2 h3 => h3 n (by omega) h1⟩, ?_⟩
  · by_cases h : ω ∈ quiet j (n - d) <;> simp [h, hc]
  · have h1 : ∑' n, ENNReal.ofReal ((1 - (p : ℝ)) ^ (n - d)) = ENNReal.ofReal (1 / p + d) := by
      rw [← Summable.sum_add_tsum_nat_add' (k := d) CompleteLattice.summable,
        ENNReal.ofReal_add (by positivity) (by positivity),
        add_comm]
      · congr 1
        · simp only [Nat.add_sub_cancel]; exact geom_total p hp
        · rw [sum_congr rfl fun n hn => by rw [Nat.sub_eq_zero_of_le (mem_range.1 hn).le, pow_zero], sum_const,
            card_range, ENNReal.ofReal_one, nsmul_eq_mul, mul_one, ENNReal.ofReal_natCast]
    dsimp only
    rw [lintegral_finsetSum' _ fun (j : Fin M) _ => AEMeasurable.tsum fun n =>
      ((hx j n).mono (WearOutControls.rounds.le n) le_rfl).ennreal_ofReal.aemeasurable]
    rw [sum_congr rfl fun (j : Fin M) _ =>
        (quiet_total p j (fun n => n - d) _).trans (by rw [h1, ← ENNReal.ofReal_mul hc]),
      sum_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    congr 1; ring

/-- **Control: the draws whose findings are not out yet must count as past.** One coin decides the audits of `d + 1`
rounds in a row. Given all that an operator can know, which is every finding that has come out, each round's excess is
found with chance exactly `p`, and every other premise of `Veil.LastParts.late_excess` holds. The expected excess is
`(d + 1) (g − 1) E / p`, more than `(g − 1) E (1 / p + d)`. -/
theorem hidden_draws_cost (p : unitInterval) (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (g E : ℝ) (hg : 1 < g) (hE : 0 < E)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ (μ : Measure (ℕ × ℕ → Bool)) (_ : IsProbabilityMeasure μ) (K : Filtration ℕ inferInstance)
      (up found : ℕ → Set (ℕ × ℕ → Bool)) (x : ℕ → (ℕ × ℕ → Bool) → ℝ),
      LastParts.LateAudit μ K up found x g E p d d ∧
      ∫⁻ ω, ∑' n, ENNReal.ofReal (x n ω) ∂μ = ENNReal.ofReal ((d + 1) * ((g - 1) * E / p)) ∧
      (g - 1) * E / p + (g - 1) * E * d < (d + 1) * ((g - 1) * E / p) := by
  have hc : 0 < (g - 1) * E := mul_pos (by linarith) hE
  let K : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × ℕ → Bool)) :=
    { seq := fun n => WearOutControls.rounds (n / (d + 1))
      mono' := fun i j hij => WearOutControls.rounds.mono (Nat.div_le_div_right hij)
      le' := fun n => WearOutControls.rounds.le _ }
  have hq : ∀ n, MeasurableSet[K n] (quiet 0 (n / (d + 1))) := fun n => quiet_known 0 _ _ le_rfl
  have hnext : ∀ n, (n + d + 1) / (d + 1) = n / (d + 1) + 1 := fun n => by
    rw [Nat.add_assoc, Nat.add_div_right _ (Nat.succ_pos d)]
  refine ⟨WearOutControls.coins p, inferInstance, K, fun n => quiet 0 (n / (d + 1)),
    fun n => WearOutControls.heads (n / (d + 1)) 0, fun n => (quiet 0 (n / (d + 1))).indicator fun _ => (g - 1) * E,
    ⟨hg.le, hE.le, hp, hq, fun n => (@measurable_const _ _ _ (K n) _).indicator (hq n), fun n => ?_, fun n ω => ?_,
      fun n ω h => (Set.indicator_of_notMem h _).le,
      fun n => (WearOutControls.one_coin p (n / (d + 1)) 0).mono fun ω h _ _ => h.ge, fun n k ω _ _ h1 h2 h3 => ?_⟩,
    ?_, ?_⟩
  · change MeasurableSet[WearOutControls.rounds ((n + d + 1) / (d + 1))] _
    rw [hnext]
    exact WearOutControls.heads_seen _ _ 0 (Nat.lt_succ_self _)
  · by_cases h : ω ∈ quiet 0 (n / (d + 1)) <;> simp [h, hc.le]
  · refine h3 (n / (d + 1)) ?_ h1
    calc n / (d + 1) < n / (d + 1) + 1 := Nat.lt_succ_self _
      _ = (n + d + 1) / (d + 1) := (hnext n).symm
      _ ≤ k / (d + 1) := Nat.div_le_div_right h2
  · rw [quiet_total p 0 (fun n => n / (d + 1)) _, ← (Nat.divModEquiv (d + 1)).symm.tsum_eq, tsum_prod']
    have h1 : ∀ (j : ℕ) (a : Fin (d + 1)), ((Nat.divModEquiv (d + 1)).symm (j, a)) / (d + 1) = j := fun j a => by
      change (j * (d + 1) + a) / (d + 1) = j
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos d), Nat.div_eq_of_lt a.2, zero_add]
    simp only [h1, tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.tsum_mul_left, geom_total p hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hc.le]
    congr 1; push_cast; ring
  · have h1 : (g - 1) * E < (g - 1) * E / p := by rw [lt_div_iff₀ hp]; nlinarith
    have h2 : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith

/-! ### Seats that read, and domain checks -/

/-- (definition) One party, one of the adversary's, a charge of one a unit. -/
def oneParty : Kernel.Params 1 := ⟨1, 1, fun _ => 0⟩

/-- (definition) A fresh ledger with an allowance of `1`. -/
def freshLedger : Kernel.State 1 := ⟨1, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩

/-- (definition) The round's opening: all of the allowance, at a cap of one. -/
def openAll : List (Kernel.Event 1) := [.newRound 1 1 fun _ => 1]

/-- (definition) The same round once the party has been admitted one unit. -/
def openAdmit : List (Kernel.Event 1) := [.newRound 1 1 fun _ => 1, .admit 0 1]

/-- (definition) The round opened otherwise: the same allotment at a cap of zero. -/
def openOther : List (Kernel.Event 1) := [.newRound 1 0 fun _ => 1]

/-- (helper) The kernel accepts the round. -/
theorem open_admit_run : ∃ s, Kernel.run oneParty freshLedger openAdmit = some s ∧ s.allot = 1 ∧ s.exp 0 = 1 := by
  exact ⟨_, rfl, rfl, rfl⟩

/-- **Control: a gateway must refuse a state of an earlier round.** One seat, that reads and is not captured, has
signed one round, which spends the whole allowance `L₀ = 1/2` (one unit at a scale of `2`). Gateways act on that
signed state in every round. In every round the chance of a severe harm is within the state's allotment, and yet a
harm comes for certain. So signatures alone do not bound the chance: the state must be of the round it is used in. -/
theorem stale_state_no_bound :
    ∃ (P : Kernel.Params 1) (s₀ : Kernel.State 1) (l₀ l : List (Kernel.Event 1)) (S : ℕ → Set (ℕ × ℕ → Bool)),
      s₀.spent = 0 ∧ s₀.cap = 0 ∧ (∀ p, s₀.exp p = 0) ∧
      (∀ T, LastParts.Reads P s₀ (fun _ => l) (fun _ l' => l' = l₀ ∨ l' = l) T) ∧
      (∀ T, LastParts.Signed 1 1 (fun _ _ l' => l' = l₀ ∨ l' = l) T l₀ ∧
        LastParts.Signed 1 1 (fun _ _ l' => l' = l₀ ∨ l' = l) T l) ∧
      LastParts.opened l₀ = 1 ∧ LastParts.opened l = 1 ∧
      (∀ t, ∀ᵐ ω ∂(WearOutControls.coins WearOutControls.half),
        ((WearOutControls.coins WearOutControls.half)⟦S (t + 1)|WearOutControls.rounds t⟧) ω ≤
          LastParts.hazard P 2 (LastParts.stateOf P s₀ l) {0}) ∧
      (s₀.remaining : ℝ) / 2 = 1 / 2 ∧ WearOutControls.coins WearOutControls.half (⋃ t, S (t + 1)) = 1 := by
  have h1 : Kernel.run oneParty freshLedger openAdmit =
      some ((Kernel.run oneParty freshLedger openAdmit).getD freshLedger) :=
    rfl
  refine ⟨oneParty, freshLedger, openAll, openAdmit, fun t => WearOutControls.heads (t - 1) 0, rfl, rfl, fun _ => rfl,
    fun T => ⟨fun _ _ => List.prefix_refl _, fun _ _ => ⟨_, h1⟩, fun _ _ l' h => ?_⟩, fun T => ⟨?_, ?_⟩, rfl, rfl,
    fun t => ?_, ?_, ?_⟩
  · rcases h with rfl | rfl
    · exact ⟨[.admit 0 1], rfl⟩
    · exact List.prefix_refl _
  · exact ⟨{0}, by simp, by simp, fun i _ => ⟨0, Nat.zero_le T, Or.inl rfl⟩⟩
  · exact ⟨{0}, by simp, by simp, fun i _ => ⟨0, Nat.zero_le T, Or.inr rfl⟩⟩
  · have h2 : LastParts.hazard oneParty 2 (LastParts.stateOf oneParty freshLedger openAdmit) {0} = 1 / 2 := by
      have h3 : (LastParts.stateOf oneParty freshLedger openAdmit).exp 0 = 1 := rfl
      simp only [LastParts.hazard, sum_singleton, h3]
      norm_num [oneParty]
    rw [h2]
    filter_upwards [WearOutControls.one_coin WearOutControls.half t 0] with ω h3
    simp only [Nat.add_sub_cancel, h3]
    exact le_rfl
  · simp [freshLedger]
  · have h2 : ∀ t : ℕ, MeasurableSet (WearOutControls.heads (t + 1 - 1) 0) := fun t => WearOutControls.heads_meas _ _
    have h3 := MeasurableSet.iUnion h2
    rw [← prob_compl_eq_zero_iff h3]
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun T : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ T)) ?_ fun T => ?_)
      zero_le
    · have h4 := (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      rwa [ENNReal.ofReal_zero] at h4
    · have h4 := quiet_chance WearOutControls.half 0 T
      have h5 : (1 : ℝ) - (WearOutControls.half : ℝ) = 1 / 2 := by
        change (1 : ℝ) - 1 / 2 = 1 / 2; norm_num
      rw [h5] at h4
      rw [← h4]
      refine measure_mono fun ω hω s _ h6 => hω (Set.mem_iUnion.2 ⟨s, h6⟩)

/-- **Control: fewer than `2Q − N` seats captured.** For every `x ≤ N` with `x ≥ 2Q − N` there are `x` captured seats
such that, with every other seat reading, two states are signed of which neither extends the other. Each spends the
whole allowance, so together they spend it twice. -/
theorem fork_spends_twice (N Q x : ℕ) (hx : x ≤ N) (hQ : 2 * Q ≤ N + x) :
    ∃ (P : Kernel.Params 1) (s₀ : Kernel.State 1) (held : ℕ → ℕ → List (Kernel.Event 1))
      (signs : ℕ → ℕ → List (Kernel.Event 1) → Prop) (C : Finset ℕ) (l l' : List (Kernel.Event 1)),
      s₀.spent = 0 ∧ #C = x ∧ (∀ T, ∀ i, i ∉ C → LastParts.Reads P s₀ (held i) (signs i) T) ∧
      LastParts.Signed N Q signs 0 l ∧ LastParts.Signed N Q signs 0 l' ∧ ¬ l <+: l' ∧ ¬ l' <+: l ∧
      LastParts.opened l = 1 ∧ LastParts.opened l' = 1 ∧ s₀.remaining = 1 ∧
      (LastParts.stateOf P s₀ l).allot + (LastParts.stateOf P s₀ l').allot = 2 := by
  classical
  obtain ⟨A, B, C, hA, hB, -, hCx, hAQ, hBQ, hAB⟩ := quorum_split N Q x hx hQ
  refine ⟨oneParty, freshLedger, fun i _ => if i ∈ A then openAll else openOther,
    fun i _ l => i ∈ C ∨ (i ∈ A ∧ l = openAll) ∨ (i ∉ A ∧ l = openOther), C, openAll, openOther, rfl, hCx,
    fun T i hi => ⟨fun _ _ => List.prefix_refl _, fun _ _ => ?_, fun _ _ l h => ?_⟩, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · by_cases h : i ∈ A
    · exact ⟨_, by simp only [ite_eq_left h]; rfl⟩
    · exact ⟨_, by simp only [ite_eq_right h]; rfl⟩
  · rcases h with h | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact absurd h hi
    · simp only [ite_eq_left h]; exact List.prefix_refl _
    · simp only [ite_eq_right h]; exact List.prefix_refl _
  · exact ⟨A, hA, hAQ, fun i hi => ⟨0, le_rfl, Or.inr (Or.inl ⟨hi, rfl⟩)⟩⟩
  · refine ⟨B, hB, hBQ, fun i hi => ⟨0, le_rfl, ?_⟩⟩
    by_cases h : i ∈ A
    · exact Or.inl (hAB (mem_inter.2 ⟨h, hi⟩))
    · exact Or.inr (Or.inr ⟨h, rfl⟩)
  · intro h
    have h1 := h.eq_of_length rfl
    simp [openAll, openOther] at h1
  · intro h
    have h1 := h.eq_of_length rfl
    simp [openAll, openOther] at h1

/-- **Control: a seat signs only what its own kernel accepts.** If the seats sign without it, a log is signed that
allots the allowance twice, and that the kernel refuses. -/
theorem unread_figures (N Q : ℕ) (hQ : Q ≤ N) :
    ∃ (P : Kernel.Params 1) (s₀ : Kernel.State 1) (l : List (Kernel.Event 1)),
      s₀.spent = 0 ∧ s₀.remaining = 1 ∧ LastParts.Signed N Q (fun _ _ l' => l' <+: l) 0 l ∧
      l = [.newRound 1 1 fun _ => 1, .newRound 1 1 fun _ => 1] ∧ Kernel.run P s₀ l = none := by
  exact ⟨oneParty, freshLedger, _, rfl, rfl,
    ⟨range N, subset_rfl, by rwa [card_range], fun i _ => ⟨0, le_rfl, List.prefix_refl _⟩⟩, rfl, rfl⟩

/-- **Control: the check comes before the step.** A step that agrees with the kernel on every event of its domain,
here allotments of `0` or more, and computes the same formulas for a negative one, is credited by an allotment of
`−10`: from an allowance of `1` it then allots `11`. Behind the check the same sequence is refused. -/
theorem without_domain_check : ∃ (read : ℤ → Option (Kernel.Event 1))
    (impl : Kernel.State 1 → ℤ → Option (Kernel.State 1)),
    (∀ s r e, read r = some e → impl s r = Kernel.step oneParty s e) ∧
      (∃ s, LastParts.runOf impl freshLedger [-10, 11] = some s ∧ s.spent = 11) ∧ freshLedger.remaining = 1 ∧
      LastParts.runOf (LastParts.checkedStep read impl) freshLedger [-10, 11] = none := by
  refine ⟨fun r => if 0 ≤ r then some (.newRound r.toNat 0 fun _ => 0) else none,
    fun s r => if r ≤ s.remaining then some { s with
      remaining := ((s.remaining : ℤ) - r).toNat, spent := s.spent + r.toNat, allot := r.toNat, cap := 0,
      dem := fun _ => 0, exp := fun _ => 0 } else none, fun s r e h => ?_, ⟨_, rfl, rfl⟩, rfl, rfl⟩
  dsimp only at h ⊢
  split_ifs at h with h1
  cases h
  have h2 : Kernel.capCost oneParty 0 (fun _ => 0) = 0 := rfl
  simp only [Kernel.step, h2, Nat.zero_le, and_true]
  have h3 : r.toNat ≤ s.remaining ↔ r ≤ s.remaining := by omega
  simp only [h3]
  split_ifs with h4
  · congr 2; omega
  · rfl

/-- **The text's four examples are refused**, for three parties: a negative amount, a party out of range, a vector of
the wrong length, and a number written with a separator. -/
theorem worked_messages :
    LastParts.readMessage 3 (.admit ['1'] ['-', '5']) = none ∧
      LastParts.readMessage 3 (.admit ['3'] ['5']) = none ∧
      LastParts.readMessage 3 (.newRound ['6', '0'] ['4'] [['4'], ['4']]) = none ∧
      LastParts.readMessage 3 (.admit ['1'] ['1', ',', '0', '0', '0']) = none := by
  simp only [← Option.not_isSome_iff_eq_none, LastParts.read_iff]
  norm_num [LastParts.InDomain, LastParts.IsNumber, LastParts.value, Nat.ofDigitChars, Char.isDigit]

/-- (helper) A kernel's run goes on from the state it has reached. -/
theorem run_on {n : ℕ} (P : Kernel.Params n) : ∀ (l r : List (Kernel.Event n)) (s s₁ : Kernel.State n),
    Kernel.run P s l = some s₁ → Kernel.run P s (l ++ r) = Kernel.run P s₁ r := by
  intro l
  induction l with
  | nil => intro r s s₁ h; simp only [Kernel.run, Option.some.injEq] at h; subst h; rfl
  | cons e l ih =>
    intro r s s₁ h
    simp only [List.cons_append, Kernel.run] at h ⊢
    cases hs : Kernel.step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s₂ => rw [hs] at h; exact ih r s₂ s₁ h

/-- (definition) The log that opens the rounds `0` to `t`, each with its allotment `a` and a cap of zero. -/
def openings (n : ℕ) (a : ℕ → ℕ) : ℕ → List (Kernel.Event n)
  | 0 => [.newRound (a 0) 0 fun _ => 0]
  | t + 1 => openings n a t ++ [.newRound (a (t + 1)) 0 fun _ => 0]

/-- (helper) The kernel accepts it while the allotments are within the allowance. -/
theorem openings_run {n : ℕ} (P : Kernel.Params n) (s₀ : Kernel.State n) (a : ℕ → ℕ)
    (ha : ∀ T, ∑ t ∈ range T, a t ≤ s₀.remaining) (t : ℕ) : ∃ s, Kernel.run P s₀ (openings n a t) = some s ∧
      s.allot = a t ∧ s.remaining + ∑ i ∈ range (t + 1), a i = s₀.remaining ∧
      LastParts.opened (openings n a t) = t + 1 := by
  have h0 : Kernel.capCost P 0 (fun _ => 0) = 0 := by simp [Kernel.capCost]
  induction t with
  | zero =>
    have h1 := ha 1
    rw [sum_range_one] at h1
    have h2 : Kernel.step P s₀ (.newRound (a 0) 0 fun _ => 0) = some _ := ite_eq_left ⟨h1, h0.le.trans (Nat.zero_le _)⟩
    refine ⟨_, by simp only [openings, Kernel.run, h2]; rfl, rfl, ?_, rfl⟩
    rw [zero_add, sum_range_one]
    exact Nat.sub_add_cancel h1
  | succ t ih =>
    obtain ⟨s, h1, -, h3, h4⟩ := ih
    have h5 := ha (t + 2)
    rw [sum_range_succ] at h5
    have h6 : a (t + 1) ≤ s.remaining := by omega
    have h2 : Kernel.step P s (.newRound (a (t + 1)) 0 fun _ => 0) = some _ :=
      ite_eq_left ⟨h6, h0.le.trans (Nat.zero_le _)⟩
    refine ⟨_, by simp only [openings, run_on P _ _ _ _ h1, Kernel.run, h2]; rfl, rfl, ?_, ?_⟩
    · rw [sum_range_succ]; dsimp only; omega
    · simp only [LastParts.opened, openings, List.countP_append] at h4 ⊢
      rw [h4]; rfl

/-- **The premises of Proposition 12.22(1) on seats and gateways can be met, and the whole allowance can be spent.**
For any allotments that stay within the allowance, and any quorum `Q` of `N` seats with `N < 2Q`, there are seats that
read, and signed openings that allot exactly these. -/
theorem seats_premises_met (n N Q : ℕ) (hQ : Q ≤ N) (hN : N < 2 * Q) (P : Kernel.Params n) (s₀ : Kernel.State n)
    (a : ℕ → ℕ) (ha : ∀ T, ∑ t ∈ range T, a t ≤ s₀.remaining) :
    ∃ (held : ℕ → ℕ → List (Kernel.Event n)) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop)
      (opening : ℕ → List (Kernel.Event n)), ∀ t, LastParts.ActsOnSigned P s₀ N Q held signs ∅ opening opening t ∧
        (LastParts.stateOf P s₀ (opening t)).allot = a t := by
  have h1 := openings_run P s₀ a ha
  have h2 : ∀ t, LastParts.Signed N Q (fun _ t l => l = openings n a t) t (openings n a t) := fun t =>
    ⟨range N, subset_rfl, by rwa [card_range], fun i _ => ⟨t, le_rfl, rfl⟩⟩
  refine ⟨fun _ => openings n a, fun _ t l => l = openings n a t, openings n a, fun t => ⟨⟨by simpa using hN,
    fun i _ _ => ⟨fun k _ => ⟨_, rfl⟩, fun k _ => ?_, fun k _ l hl => ?_⟩, h2 t, h2 t, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨s, h, -⟩ := h1 k; exact ⟨s, h⟩
  · rw [hl]
  · obtain ⟨s, -, -, -, h⟩ := h1 t; exact h
  · obtain ⟨s, -, -, -, h⟩ := h1 t; exact h
  · obtain ⟨s, h, h3, -⟩ := h1 t
    simp only [LastParts.stateOf, h, Option.getD_some, h3]

/-! ### Flows -/

/-- (definition) Obligation `0` can use either slot, obligation `1` only slot `0`. -/
def twoDuties : Fin 2 → Finset (Fin 2) := ![{0, 1}, {0}]

/-- (definition) The flow that gives slot `0` to obligation `0`, and stops there. -/
def hasty : LastParts.Node (Fin 2) (Fin 2) → LastParts.Node (Fin 2) (Fin 2) → ℕ
  | .inl (.inl ()), .inl (.inr i) => if i = 0 then 1 else 0
  | .inl (.inr i), .inr (.inl a) => if i = 0 ∧ a = 0 then 1 else 0
  | .inr (.inl a), .inr (.inr ()) => if a = 0 then 1 else 0
  | _, _ => 0

/-- **Control: the flow must be of greatest value.** Slot `0` is given to the obligation that could have used slot
`1`, and the flow stops at value one of two. Both obligations are reached, and they do not lack slots: an assignment
exists. -/
theorem hasty_flow_misleads : LastParts.IsFlow (LastParts.cap twoDuties) LastParts.source LastParts.sink hasty ∧
    LastParts.net hasty LastParts.source < Fintype.card (Fin 2) ∧
    (∀ i, LastParts.Reached (LastParts.cap twoDuties) hasty LastParts.source (LastParts.duty i)) ∧
    ¬ #((univ : Finset (Fin 2)).biUnion twoDuties) < #(univ : Finset (Fin 2)) ∧
    ∃ φ : Fin 2 → Fin 2, Function.Injective φ ∧ ∀ i, φ i ∈ twoDuties i := by
  have h1 : LastParts.ReachedIn (LastParts.cap twoDuties) hasty LastParts.source 1 (LastParts.duty 1) :=
    ⟨LastParts.source, rfl, Or.inl (by decide)⟩
  refine ⟨⟨by decide, by decide⟩, by decide, fun i => ?_, by decide, ![1, 0], by decide, by decide⟩
  fin_cases i
  · exact ⟨3, LastParts.slot 0, ⟨LastParts.duty 1, h1, Or.inl (by decide)⟩, Or.inr (by decide)⟩
  · exact ⟨1, h1⟩

/-- **Control: the flow must be integral.** Two obligations share two slots by halves. The flow has the greatest
value, two, and gives no obligation a slot of its own. -/
theorem half_units : ∃ x : Fin 2 → Fin 2 → ℝ, (∀ i a, 0 ≤ x i a ∧ x i a ≤ 1) ∧ (∀ i, ∑ a, x i a = 1) ∧
    (∀ a, ∑ i, x i a = 1) ∧ ∑ i, ∑ a, x i a = 2 ∧ ¬ ∃ i a, x i a = 1 := by
  refine ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num, ?_⟩
  rintro ⟨i, a, h⟩
  norm_num at h

end Veil.LastPartsControls
