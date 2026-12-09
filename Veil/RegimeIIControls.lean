/-
veil: release 47, negative controls for the recommended regime in Lean (`Veil.RegimeII` and `Veil.RegimeIIB`). PROOFS,
9 December 2026.
The statements are those of statements/RegimeIIControls_Statements.lean, word for word. The statements file was made
from this module by replacing each proof with `sorry`. Helper definitions carry docstrings beginning `(helper)`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), and its conclusion failing with it. Its docstring names the instance. Controls show which
premises carry weight.
-/
import Veil.RegimeIIB

open scoped BigOperators

namespace Veil.RegimeIIControls

open Veil Veil.RegimeII Veil.RegimeIIB Veil.GuaranteeStopped

/-- **Control for `Veil.RegimeII.removal_round_held`: the held level needs `θ_R` below the second term.** Two parties,
the first charged every round (`Fs = {0}`), no newcomers, `m = 1`, `c = 1`, `u = 1`, `u₀ = 0` and `a = 1`, every other
premise kept. With `θR = 1`, not below the second term `1/3`, the level left to the positions charged every round is
`0`, and part (a), that it is above `θR`, fails. -/
theorem held_needs_below :
    ¬ ((1 : ℝ) < 1 / (1 * ((min 1 ({0} : Finset (Fin 2)).card : ℕ) : ℝ) + ∑ _p : Fin 2, (1 : ℝ) +
        ((0 : ℕ) : ℝ) * (1 + 0))) ∧
      ¬ ((1 : ℝ) < heldLevel 1 0 1 0 1 1 (fun _ : Fin 2 => (1 : ℝ)) {0}) := by
  have e : (Finset.univ \ {0} : Finset (Fin 2)) = {1} := by decide
  refine ⟨?_, ?_⟩
  · rw [Finset.card_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [heldLevel, e]
    norm_num

/-- **Control for `Veil.RegimeII.fixed_plants_level`: the excess needs exposure in every round.** With no adversarial
exposure (`K = 0`, `g = 0`, so `g ≥ g₀ > 0` fails; `n = 1`), every round's least hazard is `0` at every level, and the
excess at the level `0` is `0`, not infinite. -/
theorem fixed_plants_needs_exposure :
    ∃ H : ℕ → ℝ → ℝ, (∀ t δ, H t δ = 0 + 0 * (1 - (δ / 6) ^ ((1 : ℝ) / (1 : ℕ)))) ∧
      ¬ ((∑' t, ENNReal.ofReal (H t 0 - H t 1)) + ENNReal.ofReal 0 = ⊤) := by
  refine ⟨fun _ _ => 0, fun t δ => by simp, ?_⟩
  simp

/-- (helper) A process with one outcome a round. -/
noncomputable def oneOutcome : Process Unit where
  law := fun _ _ => 1
  nonneg := by
    intro _ _
    norm_num
  total := by
    intro _
    simp

/-- (helper) A process of a fair coin a round. -/
noncomputable def coin : Process Bool where
  law := fun _ _ => 1 / 2
  nonneg := by
    intro _ _
    norm_num
  total := by
    intro _
    rw [Fintype.sum_bool]
    norm_num

/-- **Control for `Veil.RegimeIIB.units_removal_bound`: the bound needs the premise of Proposition 7.19.** One unit,
present from the start, one outcome a round; it harms in every round and is never caught. With `η = 0` and `κ = 1`
(so `ρ = 0` meets `η/(η + κ) ≤ ρ`), every other premise kept, the premise `κ·H ≤ η·C` fails at the start
(`1 ≤ 0`), and so does the bound: the chance of a harm within one round is `1`, above `ρ` times the expected count. -/
theorem units_bound_needs_ratio :
    ¬ ((1 : ℝ) * raceHarmNext oneOutcome.law (fun _ _ => true) [] ≤
        0 * raceCatchNext oneOutcome.law (fun _ _ => true) (fun _ _ => false) []) ∧
      ¬ (harmWithin oneOutcome (fun h _ => decide (∃ _c : Unit, (true : Bool) = true ∧
          forfeited (fun _ _ => false) h = false ∧ (true : Bool) = true)) 1 [] ≤
        0 * expAt oneOutcome (fun _ => ((Finset.univ.filter fun _c : Unit => (true : Bool) = true).card : ℝ)) 1 []) := by
  refine ⟨?_, ?_⟩
  · norm_num [raceHarmNext, raceCatchNext, oneOutcome]
  · norm_num [harmWithin, expAt, oneOutcome, forfeited]

/-- **Control for `Veil.RegimeIIB.units_removal_bound`: a unit, once entered, stays counted.** One unit, a fair coin a
round. The unit is counted only at the start (`ent h` holds only at `h = []`, so it does not stay true); in the first
round it harms on heads and is caught on tails. With `η = κ = 1` and `ρ = 1/2`, every other premise holds: at the
one history where the unit is counted, `κ·H = 1/2 ≤ 1/2 = η·C`. The chance of a harm within one round is `1/2`, above
`ρ` times the expected count at the end of the round, `0`. -/
theorem units_bound_needs_mono :
    ¬ (∀ (h : List Bool) (x : Bool), decide (h = []) = true → decide (x :: h = []) = true) ∧
      (∀ h : List Bool, Reach coin h → decide (h = []) = true →
        forfeited (fun h x => decide (h = []) && !x) h = false →
        (1 : ℝ) * raceHarmNext coin.law (fun h x => decide (h = []) && x) h ≤
          1 * raceCatchNext coin.law (fun h x => decide (h = []) && x) (fun h x => decide (h = []) && !x) h) ∧
      ¬ (harmWithin coin (fun h x => decide (∃ _c : Unit, decide (h = []) = true ∧
          forfeited (fun h x => decide (h = []) && !x) h = false ∧ (decide (h = []) && x) = true)) 1 [] ≤
        1 / 2 * expAt coin (fun h => ((Finset.univ.filter fun _c : Unit => decide (h = []) = true).card : ℝ)) 1 []) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hall
    have := hall [] true (by simp)
    simp at this
  · intro h _ he _
    have h0 : h = [] := by simpa using he
    subst h0
    norm_num [raceHarmNext, raceCatchNext, coin, Fintype.sum_bool]
  · norm_num [harmWithin, expAt, coin, Fintype.sum_bool, forfeited]

end Veil.RegimeIIControls
