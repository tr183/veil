/-
veil: release 46, the supplement's simulations in Lean (Section S5, "The simulations as checks"). PROOFS, 9 December 2026.
The statements are those of statements/Simulations_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Findings that Section S1 of the supplement supported by simulation or by exact computation in Python, proved here,
the simulations kept as checks of them (Section S5, "The simulations as checks"). The ledger: in the worked example with demand above the cap,
every party attempting every round comes within `0.7%` of `L` (`worked_all_attempt`). Authorizers: an attempt steered
to the adversary's own seats passes with certainty (`steered_escape_certain`, `worked_steered`). Generations: work
`(1 + x)` times the sustained level breaks the allowance exactly when `ζ^T < x/(1 + x)` (`work_above_breaks_iff`),
after `688`, `6,906` and `10` rounds in the cases checked (`worked_break_rounds`). Removal: an adversary that foresees
blind rounds harms with a chance that tends to one (`seer_harms_surely`). The finite world: its chances of a marker,
the composite that hides departures in opposite directions, the joint pass, and the correlation
(`worked_marker_chances`, `composite_hides_departures`, `joint_pass_le`, `worked_correlation`). Results that released
theorems already state are not repeated: the restart's `19/100` (`VeilCtl.restart_value`), the findings' panel sizes
(`Veil.Worked.worked_panel_sizes`) and the threshold panels (`Veil.Guarantee.threshold_panel_errors`).
-/
import Veil.InBrief

open scoped BigOperators

namespace Veil.Simulations

open Veil

/-! ## Authorizers (Section S5, "The simulations as checks", "Authorizers") -/

/-- **An adversary that steers its attempt to its own seats escapes with certainty (Section S5, "The simulations as checks", "Authorizers").**
Let the seats be `Fin N`, those in `A` the adversary's (each passing every attempt) and the rest honest (each passing
with chance `ρ`). If the adversary chooses which `k` seats review its attempt and holds at least `k`, it can choose
`k` distinct seats of its own, and all `k` pass with chance `1`, whatever `ρ`: authorizers must be drawn by the
bottleneck independently of the attempt (Section 7, "Commit, then draw"). -/
theorem steered_escape_certain {N k : ℕ} (A : Finset (Fin N)) (hA : k ≤ A.card) (ρ : ℝ) :
    ∃ σ : Fin k → Fin N, Function.Injective σ ∧ (∀ j, σ j ∈ A) ∧
      ∏ j, (if σ j ∈ A then (1 : ℝ) else ρ) = 1 := by
  obtain ⟨B, hBA, hBc⟩ := Finset.exists_subset_card_eq hA
  refine ⟨fun j => B.orderEmbOfFin hBc j, (B.orderEmbOfFin hBc).injective,
    fun j => hBA (B.orderEmbOfFin_mem hBc j), ?_⟩
  apply Finset.prod_eq_one
  intro j _
  rw [ite_eq_left (hBA (B.orderEmbOfFin_mem hBc j))]

/-- **The steered attempt, worked (Section S5, "The simulations as checks", "Authorizers").** In the worked example three authorizers drawn
independently each pass with chance `ρ_A = 77/500`, so all three pass with chance `(77/500)^3 = 0.003652264`, printed
`0.0037`; a steered attempt passes with chance `1`. -/
theorem worked_steered : (77 / 500 : ℝ) ^ 3 = 0.003652264 ∧ (0.00365 : ℝ) < (77 / 500) ^ 3 ∧
    (77 / 500 : ℝ) ^ 3 < 0.0037 := by
  norm_num

/-! ## Generations (Section S5, "The simulations as checks", "Generations") -/

/-- **Work above the sustained level breaks the allowance, and when (Section S5, "The simulations as checks", "Generations").** With geometric harm
floors `φ₀ζ^t` (`φ₀ > 0`, `0 ≤ ζ < 1`), hazards equal to them, and constant work `(1 + ε)` times the sustained level
`L(1 − ζ)/φ₀` of `Veil.geometric_work_sustained` (`L > 0`, `ε > 0`), the cumulative hazard over `T` rounds exceeds `L`
exactly when `ζ^T < ε/(1 + ε)`. Since `ζ^T` falls to zero, every such work breaks the allowance at a finite round. -/
theorem work_above_breaks_iff (φ₀ ζ L ε : ℝ) (hφ₀ : 0 < φ₀) (hL : 0 < L) (hε : 0 < ε) (T : ℕ) :
    L < ∑ t ∈ Finset.range T, φ₀ * ζ ^ t * ((1 + ε) * (L * (1 - ζ) / φ₀)) ↔ ζ ^ T < ε / (1 + ε) := by
  have hφ : φ₀ ≠ 0 := hφ₀.ne'
  have hterm : ∀ t : ℕ, φ₀ * ζ ^ t * ((1 + ε) * (L * (1 - ζ) / φ₀)) = ζ ^ t * ((1 + ε) * L * (1 - ζ)) := by
    intro t
    field_simp
  have hsum : ∑ t ∈ Finset.range T, φ₀ * ζ ^ t * ((1 + ε) * (L * (1 - ζ) / φ₀)) = (1 + ε) * L * (1 - ζ ^ T) := by
    rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.sum_mul]
    have hg := geom_sum_mul_neg ζ T
    calc (∑ i ∈ Finset.range T, ζ ^ i) * ((1 + ε) * L * (1 - ζ))
        = ((∑ i ∈ Finset.range T, ζ ^ i) * (1 - ζ)) * ((1 + ε) * L) := by ring
      _ = (1 - ζ ^ T) * ((1 + ε) * L) := by rw [hg]
      _ = (1 + ε) * L * (1 - ζ ^ T) := by ring
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have key : (1 + ε) * L * (1 - ζ ^ T) - L = L * (ε - ζ ^ T * (1 + ε)) := by ring
  rw [hsum, lt_div_iff₀ h1ε]
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have : L * (ε - ζ ^ T * (1 + ε)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL.le (by linarith)
    linarith
  · intro h
    have : 0 < L * (ε - ζ ^ T * (1 + ε)) := mul_pos hL (by linarith)
    linarith

/-! ## Removal (Section S5, "The simulations as checks", "Removal") -/

/-- **An adversary that foresees blind rounds defeats removal (Section S5, "The simulations as checks", "Removal"; premise (7)).** Let a round be
blind with chance `s`, `0 < s < 1`, and let an adversary attack only in blind rounds, where every attempt escapes and
none is caught, an escaped attempt harming with chance `g ∈ (0, 1]`. Whatever came before, each round then harms with
chance `s·g` and catches nothing, the process `Veil.InBrief.everyRound (s·g)`. Its chance of a harm within `T` rounds is
`1 − (1 − s·g)^T`, which tends to one: every `b < 1`, the bound `Mη/(η + κ)` of Proposition 7.20 included, is passed
at some horizon. -/
theorem seer_harms_surely (s g : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hg0 : 0 < g) (hg1 : g ≤ 1) (b : ℝ) (hb : b < 1) :
    ∃ T : ℕ, b < harmWithin (InBrief.everyRound (s * g) (by positivity) (by nlinarith)) (fun _ x => x) T [] := by
  have hsg0 : 0 < s * g := by positivity
  have hsg1 : s * g < 1 := by nlinarith
  have h := (InBrief.restart_earn_back (s * g) (s * g) hsg0 hsg1 le_rfl).2.2.2.2.1
  exact (h.eventually (lt_mem_nhds hb)).exists

/-! ## The finite world (Section S5, "The simulations as checks", "The whole calculation", Table S1.1) -/

/-- The chance of a marker a unit of the adversarial party's work in the finite world of Section S1: an attempt
escapes when the round is blind (chance `s`) or both reviewers pass it (joint chance `J`), and an escaped attempt marks
with chance `γ`. -/
noncomputable def markerChance (γ s J : ℝ) : ℝ := γ * (s + (1 - s) * J)

/-- **The finite world's inputs, worked (Section S1, Table S1.1).** The chance of a marker a unit, `γ(s + (1 − s)J)`:
W0 (`J = 9/100`, `s = 1/100`, `γ = 1/10`) `0.009910`; `J = 0.091` `0.010009`; `J = 0.20` `0.020800`; `J = 0.30`
(identical verdicts) `0.030700`; `s = 0.011` `0.010001`; `s = 0.10` `0.018100`; `γ = 0.11` `0.010901`; `γ = 0.30`
`0.029730`; `J = 0.18` with `γ = 0.05` `0.00941`; `s = 0.10` with `γ = 0.05` `0.00905`; and F2's certificate, each
reviewer at `0.31` (`J = 0.0961`), `0.0105139`, which rounded down to `0.010513` falls below it. -/
theorem worked_marker_chances :
    markerChance (1 / 10) (1 / 100) (9 / 100) = 0.009910 ∧
    markerChance (1 / 10) (1 / 100) (91 / 1000) = 0.010009 ∧
    markerChance (1 / 10) (1 / 100) (20 / 100) = 0.020800 ∧
    markerChance (1 / 10) (1 / 100) (30 / 100) = 0.030700 ∧
    markerChance (1 / 10) (11 / 1000) (9 / 100) = 0.010001 ∧
    markerChance (1 / 10) (10 / 100) (9 / 100) = 0.018100 ∧
    markerChance (11 / 100) (1 / 100) (9 / 100) = 0.010901 ∧
    markerChance (30 / 100) (1 / 100) (9 / 100) = 0.029730 ∧
    markerChance (5 / 100) (1 / 100) (18 / 100) = 0.00941 ∧
    markerChance (5 / 100) (10 / 100) (9 / 100) = 0.00905 ∧
    markerChance (1 / 10) (1 / 100) ((31 / 100) ^ 2) = 0.0105139 ∧
    (0.010513 : ℝ) < markerChance (1 / 10) (1 / 100) ((31 / 100) ^ 2) := by
  unfold markerChance
  norm_num

/-- **The composite hides departures in opposite directions (Section S1, Table S1.1).** With the reviewers' joint
pass at twice the premise and the potency halved, or the blind chance ten times the premise and the potency halved,
the chance of a marker a unit stays below W0's charge, so no check that reads only that composite finds either
departure. In general, whatever the joint pass `J'`, a potency low enough brings the composite back to any charge: a
premise is measured on its own. -/
theorem composite_hides_departures :
    markerChance (5 / 100) (1 / 100) (18 / 100) < markerChance (1 / 10) (1 / 100) (9 / 100) ∧
    markerChance (5 / 100) (10 / 100) (9 / 100) < markerChance (1 / 10) (1 / 100) (9 / 100) ∧
    ∀ (s J' c : ℝ), 0 < s → s ≤ 1 → 0 ≤ J' → ∃ γ' : ℝ, markerChance γ' s J' = c := by
  refine ⟨by unfold markerChance; norm_num, by unfold markerChance; norm_num, ?_⟩
  intro s J' c hs hs1 hJ'
  have hpos : 0 < s + (1 - s) * J' := by
    have : 0 ≤ (1 - s) * J' := mul_nonneg (by linarith) hJ'
    linarith
  refine ⟨c / (s + (1 - s) * J'), ?_⟩
  unfold markerChance
  exact div_mul_cancel₀ c hpos.ne'

/-- **Two reviewers pass jointly no more often than either passes (Section S1, Table S1.1).** Under any finite law,
the chance that both of two events occur is at most the chance of each, whatever their dependence; so reviewers each
passing with chance `3/10` pass jointly with chance at most `3/10`, which is `10/3` of the product premise `9/100`. -/
theorem joint_pass_le {X : Type} [Fintype X] (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (A B : X → Prop) [DecidablePred A]
    [DecidablePred B] :
    Rest.massOf P (fun x => A x ∧ B x) ≤ Rest.massOf P A ∧ Rest.massOf P (fun x => A x ∧ B x) ≤ Rest.massOf P B ∧
      (3 / 10 : ℝ) / (9 / 100) = 10 / 3 := by
  refine ⟨?_, ?_, by norm_num⟩
  · unfold Rest.massOf
    apply Finset.sum_le_sum
    intro x _
    by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb, hP x]
  · unfold Rest.massOf
    apply Finset.sum_le_sum
    intro x _
    by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb, hP x]

/-- **A joint pass of `91/1000` is a correlation of `1/210` (Section S1).** For two reviewers each passing with chance
`p = 3/10`, the joint pass `J` and the correlation `c` of their pass indicators satisfy `J = p² + c·p(1 − p)`. The
joint pass `91/1000` of Table S1.1 is the correlation `1/210 = 0.00476…`, printed `0.005`, against the product's
`9/100`. -/
theorem worked_correlation :
    (91 / 1000 : ℝ) = (3 / 10) ^ 2 + 1 / 210 * (3 / 10 * (1 - 3 / 10)) ∧ (0.0045 : ℝ) < 1 / 210 ∧
      (1 / 210 : ℝ) < 0.005 := by
  norm_num

/-! ## The ledger, worked (Section S5, "The simulations as checks", "The ledger") -/

/-- The escape chance of one attempt in the worked example of Section 7: blind rounds of chance `1/100`, and three
authorizers each passing with chance `77/500` outside them (Proposition 7.1). -/
noncomputable def workedIota : ℝ := 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3

/-- The common cap of the worked example with demand above it: the allotment `L/T = (9/1000)/100` over
`γ·ι·m`, with `γ = 1/1000` and `m = 6` parties. -/
noncomputable def workedCap : ℝ := 9 / 1000 / 100 / (1 / 1000 * workedIota * 6)

/-- The chance of no harm in one round of the worked example when all six parties attempt at the cap: a blind round
(chance `1/100`) lets every attempt escape, each harming with chance `γe`; otherwise each attempt escapes with chance
`ρ_A^3` and then harms with chance `γe`. -/
noncomputable def workedNoHarmRound : ℝ :=
  1 / 100 * (1 - 1 / 1000 * workedCap) ^ 6 + (1 - 1 / 100) * (1 - (77 / 500) ^ 3 * (1 / 1000 * workedCap)) ^ 6

/-- **The worked ledger, every party attempting every round (Section S5, "The simulations as checks", "The ledger").** In the worked example of
Section 7 with `T = 100`, `ε = 1/100`, `δ = 1/1000` (so `L = 9/1000`) and demand above the cap, the adversary whose
six parties all attempt in every round, a caught party replaced at no cost, harms within the hundred rounds with
chance `1 − q^100`, `q` the chance of no harm in a round; this lies in `[0.00894195, 0.00894205)`, printed
`0.0089420`, against `L = 0.009`. Theorem 5.1 bounds every strategy by `L`; this one comes within `0.7%` of it. -/
theorem worked_all_attempt :
    (0.00894195 : ℝ) ≤ 1 - workedNoHarmRound ^ 100 ∧ 1 - workedNoHarmRound ^ 100 < 0.00894205 ∧
      1 - workedNoHarmRound ^ 100 ≤ 9 / 1000 := by
  unfold workedNoHarmRound workedCap workedIota
  norm_num

/-! ## Generations, worked (Section S5, "The simulations as checks", "Generations") -/

set_option exponentiation.threshold 8000 in
/-- **Work `0.1%` above the sustained level, the three cases checked (Section S5, "The simulations as checks", "Generations").** At `ε = 1/1000`,
for any `φ₀ > 0` and `L > 0`, the cumulative hazard first exceeds `L` after `688` rounds at `ζ = 99/100`, after `6,906`
at `ζ = 999/1000`, and after `10` at `ζ = 1/2`: it exceeds `L` at that round and not one round earlier (nor, the
partial sums rising, at any earlier round). -/
theorem worked_break_rounds (φ₀ L : ℝ) (hφ₀ : 0 < φ₀) (hL : 0 < L) :
    (L < ∑ t ∈ Finset.range 688, φ₀ * (99 / 100 : ℝ) ^ t * ((1 + 1 / 1000) * (L * (1 - 99 / 100) / φ₀)) ∧
      ¬ L < ∑ t ∈ Finset.range 687, φ₀ * (99 / 100 : ℝ) ^ t * ((1 + 1 / 1000) * (L * (1 - 99 / 100) / φ₀))) ∧
    (L < ∑ t ∈ Finset.range 6906, φ₀ * (999 / 1000 : ℝ) ^ t * ((1 + 1 / 1000) * (L * (1 - 999 / 1000) / φ₀)) ∧
      ¬ L < ∑ t ∈ Finset.range 6905, φ₀ * (999 / 1000 : ℝ) ^ t *
        ((1 + 1 / 1000) * (L * (1 - 999 / 1000) / φ₀))) ∧
    (L < ∑ t ∈ Finset.range 10, φ₀ * (1 / 2 : ℝ) ^ t * ((1 + 1 / 1000) * (L * (1 - 1 / 2) / φ₀)) ∧
      ¬ L < ∑ t ∈ Finset.range 9, φ₀ * (1 / 2 : ℝ) ^ t * ((1 + 1 / 1000) * (L * (1 - 1 / 2) / φ₀))) := by
  have hε : (0 : ℝ) < 1 / 1000 := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [work_above_breaks_iff φ₀ (99 / 100) L (1 / 1000) hφ₀ hL hε 688]
    norm_num
  · rw [work_above_breaks_iff φ₀ (99 / 100) L (1 / 1000) hφ₀ hL hε 687]
    norm_num
  · rw [work_above_breaks_iff φ₀ (999 / 1000) L (1 / 1000) hφ₀ hL hε 6906]
    norm_num
  · rw [work_above_breaks_iff φ₀ (999 / 1000) L (1 / 1000) hφ₀ hL hε 6905]
    norm_num
  · rw [work_above_breaks_iff φ₀ (1 / 2) L (1 / 1000) hφ₀ hL hε 10]
    norm_num
  · rw [work_above_breaks_iff φ₀ (1 / 2) L (1 / 1000) hφ₀ hL hε 9]
    norm_num

end Veil.Simulations
