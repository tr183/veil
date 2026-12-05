/-
veil: negative controls for `Veil.Rest`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/RestControls.lean` repeats every statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each proof with
`sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Rest

open scoped BigOperators

namespace Veil.RestControls

open Veil Veil.Rest

section SweepGates

open Veil.Rest

/-- **Control for `mimicry_tv_attained`: attainment is at the set's own `α` only.** With `P = (1, 0)` adversarial and
`Q = (1/2, 1/2)` honest (distance `1/2`), no test flags `Q` with chance exactly `1/4`, so no test of size `1/4` reaches
`1/4 + 1/2`. -/
theorem mimicry_tv_not_every_alpha :
    ¬ ∃ T : Finset (Fin 2), ∑ ω ∈ T, (fun _ : Fin 2 => (1 / 2 : ℝ)) ω = 1 / 4 ∧
      ∑ ω ∈ T, ((![1, 0] : Fin 2 → ℝ) ω) = 1 / 4 + 1 / 2 := by
  sorry

/-- **Control for `fail_sum_attained`: the sum needs an assignment that reads the case.** If the assignment ignores
the observation (`π` constant at `k₀`), it fails with chance exactly `Pr(f k₀) = r k₀`, whatever the rates. -/
theorem fail_sum_needs_observation {X : Type} [Fintype X] (K : ℕ) (P : X → ℝ) (f : Fin K → X → Bool)
    (r : Fin K → ℝ) (hf : ∀ k, ∑ x, (if f k x = true then P x else 0) = r k) (k₀ : Fin K) :
    ∑ x, (if f ((fun _ => k₀) x) x = true then P x else 0) = r k₀ := by
  sorry

/-- **Control for `union_term_le_two`: the union bound is not the work controlled.** With one party whose work `1` is
on one lineage, `m = m_L = 1`, the union bound `2` exceeds what any choice of a party and a lineage controls. -/
theorem union_term_not_exact :
    ¬ ∃ (A : Finset (Fin 1)) (Λ : Finset (Fin 1)), A.card = 1 ∧ Λ.card = 1 ∧
      topSum 1 (fun p : Fin 1 => ∑ l : Fin 1, (fun _ _ => (1 : ℝ)) p l) +
        topSum 1 (fun l : Fin 1 => ∑ p : Fin 1, (fun _ _ => (1 : ℝ)) p l) ≤ unionControl (fun _ _ => (1 : ℝ)) A Λ := by
  sorry

end SweepGates

section SweepLedger

open MeasureTheory Filter Topology

open Veil.Rest

/-- `calendar_charge` needs the qualifications: with no qualification finding the rise (`unseen` constant `1`) and
`η = 1/100`, the harm over `T = 2·Tq/dq + 1` rounds with `Tq = 1`, `dq = 1/2` exceeds `η·Tq/dq = 1/50`: five rounds
at `1/100` give `1/20`. -/
theorem calendar_charge_needs_qualification :
    ¬ ∀ (η dq : ℝ) (Tq : ℕ) (unseen harm : ℕ → ℝ), 0 ≤ η → 0 < dq → dq ≤ 1 → 0 < Tq → unseen 0 ≤ 1 →
      Antitone unseen → (∀ t, harm t ≤ η * unseen t) →
      ∀ T, ∑ t ∈ Finset.range T, harm t ≤ η * Tq / dq := by
  sorry

/-- A single score does not reveal the answers: on two items, no submission's score tells every pair of answer keys
apart. -/
theorem scores_one_query_not_enough :
    ¬ ∃ y : Fin 2 → Bool, ∀ x x' : Fin 2 → Bool, itemScore x y = itemScore x' y → x = x' := by
  sorry

/-- Corollary 5.2's second form needs the certificate events nested (`G` antitone): on the one-point space, with a
harm in round `0` (`S 1` everything), `G 0 = ∅` and `G 1` everything, the premise holds with allotment `0` (the joint
event `S 1 ∩ G 0` is empty), yet the harm, of chance `1`, exceeds `μ (G 1)ᶜ + 0 = 0`. -/
theorem joint_cover_needs_antitone :
    ∃ S G : ℕ → Set Unit,
      (∀ t < 1, (Measure.dirac ())[(S (t + 1) ∩ G t).indicator (fun _ => (1 : ℝ)) | ⊥] ≤ᵐ[Measure.dirac ()]
        fun _ => (0 : ℝ)) ∧
      Measure.dirac () (G 1)ᶜ + ENNReal.ofReal 0 < Measure.dirac () (⋃ t ∈ Finset.range 1, S (t + 1)) := by
  sorry

end SweepLedger

section Panels

open Veil.Panels Veil.Rest

/-- **Proposition 7.16 needs the factor `q_j`, not the share `A/N'`.** A pool of `10` seats: one honest unit of `8`
and two adversarial units of `1` (`A/N' = 1/5`). Once the honest unit is drawn (`8` seats removed), the next member is
the adversary's with chance `2/2 = 1 > 1/5`; Proposition 7.16(a)'s `q_2 = min(1, 2/(10 − 8)) = 1` covers it. -/
theorem weighted_unit_plain_share_fails :
    ¬ ∀ removed adv : ℝ, removed ≤ 1 * 8 → 0 ≤ adv → adv ≤ 2 → adv ≤ 10 - removed →
      adv / (10 - removed) ≤ (2 : ℝ) / 10 := by
  sorry

/-- **Proposition 7.9(c): an attempt's passage given its submission has no bound.** A term leaks with chance
`p ∈ (0, 1)`; the adversary submits exactly when it has leaked, and every submission passes. Submission and passage
together have chance `p = p_ℓ`, while passage given submission has chance `1`, above `p + (1 − p)·ῑ` for every `ῑ < 1`. -/
theorem term_leak_timing (p ι : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hι : ι < 1) :
    let P : Bool → ℝ := fun b => if b = true then p else 1 - p
    let submit : Bool → Bool := fun leaked => leaked
    let pass : Bool → Bool := fun leaked => submit leaked
    (∑ b, if submit b = true ∧ pass b = true then P b else 0) = p ∧
      (∑ b, if submit b = true ∧ pass b = true then P b else 0) / (∑ b, if submit b = true then P b else 0) = 1 ∧
      p + (1 - p) * ι < 1 := by
  sorry

/-- **Proposition 7.6(2)(iii) needs every reached load to be a tested mode.** At a load `ℓ` outside the modes `M`,
plants run at the modes leave the pass chance free: any pass chance can be changed to `1` at `ℓ` without changing it at
any mode. -/
theorem modes_outside_free (M : Finset ℝ) (ℓ : ℝ) (hℓ : ℓ ∉ M) (pass : ℝ → ℝ) :
    ∃ pass' : ℝ → ℝ, (∀ x ∈ M, pass' x = pass x) ∧ pass' ℓ = 1 := by
  sorry

/-- **Proposition 7.20(b) without independence is not the independent bound.** Two honest seats, each refusing with
chance at most `1/2`: the law of `refusal_attained` makes both refuse with chance `1/2`, above the `(1/2)^2 = 1/4` of
independent refusals. -/
theorem refusal_dependence_exceeds_independent :
    ∃ P : Finset (Fin 2) → ℝ, (∀ X, 0 ≤ P X) ∧ ∑ X, P X = 1 ∧ (∀ i, ∑ X, (if i ∈ X then P X else 0) ≤ 1 / 2) ∧
      ∑ X, (if 2 ≤ X.card then P X else 0) = 1 / 2 ∧ (1 / 2 : ℝ) ^ 2 < 1 / 2 := by
  sorry

/-- (helper) The point law at the pattern `σ₀`. -/
noncomputable def pointLaw {N : ℕ} (σ₀ : Fin N → Bool) : (Fin N → Bool) → ℝ := fun σ => if σ = σ₀ then 1 else 0

/-- **Proposition 7.19: the adversary moves `π_j` and not `π⁰_j`.** Two seats, seat `1` the adversary's, one state.
If it catches the plant (`σ = (pass, fail)`), `π_2 = 0`; if it passes it (`σ = (pass, pass)`), `π_2 = 1`, with nothing
else changed; `π⁰_2 = 0` in both, since no pair of seats is all honest. A bound on `π_j` certified while adversarial
seats catch plants fails when the adversary chooses. -/
theorem plants_on_command_moves_moment :
    let w : Unit → ℝ := fun _ => 1
    let Adv : Unit → Finset (Fin 2) := fun _ => {1}
    poolMoment (Finset.univ : Finset (Fin 2)) 2 w (fun _ => pointLaw ![true, false]) = 0 ∧
      poolMoment (Finset.univ : Finset (Fin 2)) 2 w (fun _ => pointLaw ![true, true]) = 1 ∧
      poolMoment0 (Finset.univ : Finset (Fin 2)) 2 w (fun _ => pointLaw ![true, false]) Adv = 0 ∧
      poolMoment0 (Finset.univ : Finset (Fin 2)) 2 w (fun _ => pointLaw ![true, true]) Adv = 0 := by
  sorry

/-- **Proposition 7.22 needs its factor.** Two seats, one state, seat `0` passing every plant and seat `1` none:
`π_1 = 1/2` on the pool, and after seat `1` is suspended `π'_1 = 1 > π_1`; the factor `C(2, 1)/C(1, 1) = 2` of
`suspended_moment_le` covers it exactly. -/
theorem suspended_moment_needs_factor :
    let w : Unit → ℝ := fun _ => 1
    poolMoment ({0} : Finset (Fin 2)) 1 w (fun _ => pointLaw ![true, false]) = 1 ∧
      poolMoment (Finset.univ : Finset (Fin 2)) 1 w (fun _ => pointLaw ![true, false]) = 1 / 2 := by
  sorry

end Panels

section Marks

open Veil.Rest

/-- **Control for `leximin_unique`: the set must be convex.** On the two-point set `{(0, 1), (1, 0)}` both points are
leximin allocations with the same sorted levels, and they differ. -/
theorem leximin_unique_needs_convex :
    ∃ (F : Set (Fin 2 → ℝ)) (x y : Fin 2 → ℝ), x ∈ F ∧ y ∈ F ∧ (∀ z ∈ F, ¬ LeximinBetter z x) ∧
      (∀ w, levelCount x w = levelCount y w) ∧ x ≠ y := by
  sorry

/-- **Control for `vstep_refuses_stale`: without the clause a stale decision is admitted.** The kernel's own step
(`Veil.KernelLimits.step`), which does not read versions, accepts the opening of a round whatever version it was decided
under: at the least version `1`, the versioned kernel refuses a round opened under version `0` that the unversioned
kernel accepts. -/
theorem stale_admitted_without_clause :
    let P : Veil.Kernel.Params 1 := ⟨0, 0, fun _ => 0⟩
    let s : Veil.KernelLimits.State 1 := ⟨1, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩
    (Veil.KernelLimits.step P s (.newRound 1 0 (fun _ => 0) (fun _ => 0))).isSome = true ∧
      (vstep P ⟨s, 1⟩ (.ev 0 (.newRound 1 0 (fun _ => 0) (fun _ => 0)))).isNone = true := by
  sorry

end Marks

section Service

open Veil

/-- **Control for `identities_guarantee`: a record above `u₀` breaks it.** One party (`m = 1`, `c = 1`) held by the
adversary with record `1 > u₀ = 0`, demand `1`, allotment `1`: the largest cap that fits is `θ = 1/2`, while the
claimed guarantee `min(1, 1/(1 + 0 + 1·0)) = 1`. -/
theorem identities_guarantee_needs_record_le :
    ∃ (θ : ℝ), hazard 1 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => min 1 θ) ≤ 1 ∧
      (∀ θ' : ℝ, θ < θ' → 1 < hazard 1 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => min 1 θ')) ∧
      min 1 θ < min 1 ((1 : ℝ) / (1 * 1 + ∑ q ∈ Finset.univ.filter (fun q : Fin 1 => q ∉ ({0} : Finset (Fin 1))),
        (fun _ => (1 : ℝ)) q + ({0} : Finset (Fin 1)).card * 0)) := by
  sorry

/-- **Control for `identities_room_m`: identities beyond `m` break it.** With `c = 1`, `u₀ = 0`, `U_H = 0`, `a = 1`,
`m = 1`, `N_H = 0`, `k = 0` and `N_A = 2` (so `k + N_A = 2 > m`), the level `1/(1 + 2) = 1/3` is below the claimed
`1/(X + m·(c + u₀)) = 1/2`. -/
theorem identities_room_needs_count :
    (1 : ℝ) / (1 * 1 + 0 + 0 * 0 + ((0 + 2 : ℕ) : ℝ) * (1 + 0)) < 1 / (1 * 1 + 0 + 0 * (1 + 0) + 1 * (1 + 0)) := by
  sorry

/-- (helper) The two-party hazard of Section 11's example, `m = 1`, `γ = 1`, `ῑ = 1/5`: party `0` (`r`) has demand `1`,
`λ_r = 1/2`, `u_r = 1/20`, `u°_r = 0`; party `1` (`q`) has demand `5`, share `lq` and no own hazard. -/
noncomputable def shareHazard (lq : ℝ) (e : Fin 2 → ℝ) : ℝ :=
  riskHazard 1 1 (1 / 5) ![1 / 2, lq] ![1 / 20, 0] ![0, 0] ![1, 5] e

/-- **Control for Proposition 11.3: service is not monotone in another party's share.** In the example
(`examples/service_attacks.py`), at `λ_q = 0` every least plan serves `r` in full, with least hazard `1/4`; at
`λ_q = 1` the only least plan serves `q` in full and refuses `r`, with least hazard `1`. Raising `q`'s share moves
`r` out of service. -/
theorem outside_share_moves_other :
    (Veil.Rule.LeastPlan 1 1 (1 / 5) ![1 / 2, 0] ![1 / 20, 0] ![0, 0] ![1, 5] ![1, 0] ∧
      shareHazard 0 ![1, 0] = 1 / 4 ∧
      ∀ e, Veil.Rule.LeastPlan 1 1 (1 / 5) ![1 / 2, 0] ![1 / 20, 0] ![0, 0] ![1, 5] e → e 0 = 1) ∧
    (Veil.Rule.LeastPlan 1 1 (1 / 5) ![1 / 2, 1] ![1 / 20, 0] ![0, 0] ![1, 5] ![0, 5] ∧
      shareHazard 1 ![0, 5] = 1 ∧
      ∀ e, Veil.Rule.LeastPlan 1 1 (1 / 5) ![1 / 2, 1] ![1 / 20, 0] ![0, 0] ![1, 5] e → e 0 = 0 ∧ e 1 = 5) := by
  sorry

/-- **Control for `change_control_clocked`: rule (iii) carries weight.** Without the validity check on exits, a party
whose hold is open exits and leaves the hold with an owner that no longer exists: one party, one obligation, open,
owned by the party, which is live before the exit and not after it. -/
theorem change_control_exit_needs_rule_iii :
    ∃ (S : Veil.Rest.Clocked Unit Unit Unit) (p : Unit) (i : Unit), S.active i ∧ S.reg.owner i = p ∧
      S.reg.owner i ∈ S.reg.live ∧ ¬ (Veil.Rest.CEvent.exit p).Valid S ∧
      ((Veil.Rest.CEvent.exit p).apply S).active i ∧
      ((Veil.Rest.CEvent.exit p).apply S).reg.owner i ∉ ((Veil.Rest.CEvent.exit p).apply S).reg.live := by
  sorry

/-- **Control for `capture_le_entry`: the equality needs two seats.** Six units at the cap of `5`, a full room of
`2` and an entering unit with one seat hold `33`, below the harmful level `34`: the entry does not capture. -/
theorem capture_one_seat_short : ∑ _i : Fin 6, (5 : ℕ) + 2 + 1 < 34 := by
  sorry

end Service

end Veil.RestControls
