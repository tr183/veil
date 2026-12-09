/-
veil: release 47, Section 11 in Lean, second part: the gate of Proposition 11.5(d) run from a start. STATEMENTS,
9 December 2026.
Helper lemmas carry docstrings beginning `(helper)`.
Section 11, after Proposition 11.5: "From that start the gate of (d) refuses a constant request of `0.42` in rounds `1`
and `23` only and admits it in every round after." The text named this run as not Lean-checked; it is proved here for
every round, not only for the `300` rounds of `examples/coupled_rectangle.py`, part C. The first `62` rounds are
computed exactly: the upper stock after round `t` is an integer vector over `1000 · 100^t`, and each round's orbit
check of `Veil.Final.vectorGateAdm` is made finite by `Veil.Final.coupled_check_finite` (the weighted sum, which
falls by `97/100` a step, at most `50/3`); the kernel decides the integer recurrence (`decide +kernel`). From round
`62` on the upper stock lies below the rectangle `z = (1, 2/5)` of `Veil.Final.worked_rectangle`, which keeps every
later check passing.
-/
import Veil.Final

open scoped BigOperators

namespace Veil.LimitsIIB

open Veil.Stock2 Veil.Final Matrix

/-! ## The integer form of the run (Section 11, after Proposition 11.5) -/

/-- The common denominator of the upper stock after round `t`: `1000 · 100^t`. -/
def sc (t : ℕ) : ℕ := 1000 * 100 ^ t

/-- The orbit check of the gate of Proposition 11.5(d) on the vector `(a, c)/D`, in integers, with `f` steps of fuel:
`some false` when some term of the orbit exceeds the thresholds `(1, 1/2)`, `some true` when the orbit has stayed below
them up to a term whose entries sum to at most `1/2`, and `none` when the fuel runs out first. One step multiplies by
the upper matrix, `(95 a + 2 c, 2 a + 95 c)` over `100 D`. -/
def ochk : ℕ → ℕ → ℕ → ℕ → Option Bool
  | 0, _, _, _ => none
  | f + 1, a, c, D =>
    if D < a ∨ D < 2 * c then some false
    else if 2 * (a + c) ≤ D then some true
    else ochk f (95 * a + 2 * c) (2 * a + 95 * c) (100 * D)

/-- The integer run of the gate from round `t` with upper stock `(a, c)/(1000 · 100^t)` for `n` more rounds, checking
that each round is decided by `ochk`, that it refuses exactly in the rounds `t + 1 = 1` and `t + 1 = 23`, and that the
upper stock at the end lies below `(1, 2/5)`. -/
def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, a, c => decide (a ≤ sc t) && decide (5 * c ≤ 2 * sc t)
  | n + 1, t, a, c =>
    match ochk 60 (95 * a + 2 * c + 42 * 100 ^ (t + 1)) (2 * a + 95 * c) (sc (t + 1)) with
    | some true => !(t == 0 || t == 22) && walk n (t + 1) (95 * a + 2 * c + 42 * 100 ^ (t + 1)) (2 * a + 95 * c)
    | some false => (t == 0 || t == 22) && walk n (t + 1) (95 * a + 2 * c) (2 * a + 95 * c)
    | none => false

/-- (helper) The kernel's computation: the integer run of the first `62` rounds from `(1, 1/2)`. -/
theorem walk_62 : walk 62 0 1000 500 = true := by
  sorry

/-- The real vector `(a/D, c/D)`. -/
noncomputable def vec (a c D : ℕ) : Fin 2 → ℝ := ![(a : ℝ) / D, (c : ℝ) / D]

/-- (helper) `sc (t + 1) = 100 · sc t`. -/
theorem sc_succ (t : ℕ) : sc (t + 1) = 100 * sc t := by
  sorry

/-- (helper) `sc t > 0`. -/
theorem sc_pos (t : ℕ) : 0 < sc t := by
  sorry

/-- (helper) One step of the upper matrix on `(a, c)/D`. -/
theorem mv_vec (a c D : ℕ) (hD : 0 < D) :
    coupledAbarEx *ᵥ vec a c D = vec (95 * a + 2 * c) (2 * a + 95 * c) (100 * D) := by
  sorry

/-- (helper) The round's candidate: one step of the upper matrix plus `21/50` times the potency bound. -/
theorem cand_vec (a c t : ℕ) :
    coupledAbarEx *ᵥ vec a c (sc t) + (21 / 50 : ℝ) • coupledBEx =
      vec (95 * a + 2 * c + 42 * 100 ^ (t + 1)) (2 * a + 95 * c) (sc (t + 1)) := by
  sorry

/-- (helper) The orbit check holds of a state exactly when the state is below the thresholds and its next term passes
the check. -/
theorem safe_iff_step (v : Fin 2 → ℝ) :
    coupledSafe coupledAbarEx coupledXEx v ↔
      (∀ i, v i ≤ coupledXEx i) ∧ coupledSafe coupledAbarEx coupledXEx (coupledAbarEx *ᵥ v) := by
  sorry

/-- (helper) A nonnegative state whose entries sum to at most `1/2` passes the orbit check, by
`Veil.Final.coupled_check_finite` with the weights `(100/3, 100/3)`. -/
theorem safe_of_sum (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : v 0 + v 1 ≤ 1 / 2) :
    coupledSafe coupledAbarEx coupledXEx v := by
  sorry

/-- (helper) The integer orbit check is sound: `some true` gives the real check, `some false` its failure. -/
theorem ochk_sound : ∀ (f a c D : ℕ), 0 < D →
    (ochk f a c D = some true → coupledSafe coupledAbarEx coupledXEx (vec a c D)) ∧
    (ochk f a c D = some false → ¬ coupledSafe coupledAbarEx coupledXEx (vec a c D)) := by
  sorry

open Classical in
/-- (helper) What the gate admits in a round, read from its orbit check. -/
theorem adm_eq (t : ℕ) :
    vectorGateAdm coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t =
      if coupledSafe coupledAbarEx coupledXEx
        (coupledAbarEx *ᵥ vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t +
          (21 / 50 : ℝ) • coupledBEx) then 21 / 50 else 0 := by
  sorry

/-- (helper) The integer run is the real run: from an upper stock `(a, c)/(1000 · 100^t)` after round `t`, a `walk`
of `n` rounds that the kernel accepts fixes what the gate admits in each of them and puts the upper stock after them
below `(1, 2/5)`. -/
theorem walk_sound : ∀ (n t a c : ℕ), walk n t a c = true →
    vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t = vec a c (sc t) →
    (∀ j, j < n → vectorGateAdm coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) (t + j) =
      if t + j = 0 ∨ t + j = 22 then 0 else 21 / 50) ∧
    ∀ i, vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) (t + n) i ≤
      (![1, 2 / 5] : Fin 2 → ℝ) i := by
  sorry

/-- (helper) Below the rectangle `z = (1, 2/5)`, the request `21/50` passes the check and the next upper stock stays
below `z`. -/
theorem tail_step (t : ℕ)
    (hz : ∀ i, vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t i ≤
      (![1, 2 / 5] : Fin 2 → ℝ) i) :
    vectorGateAdm coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t = 21 / 50 ∧
    ∀ i, vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) (t + 1) i ≤
      (![1, 2 / 5] : Fin 2 → ℝ) i := by
  sorry

/-! ## The run, every round (Section 11, after Proposition 11.5) -/

/-- **From a start below `(1, 1/2)` the gate of (d) refuses `0.42` in rounds `1` and `23` only (Section 11, after
Proposition 11.5).** The gate of Proposition 11.5(d) for the worked stocks (`Veil.Stock2.coupledAbarEx`, potency
bound `(1/10, 0)`, thresholds `(1, 1/2)`), run from the upper stock `(1, 1/2)` with a constant request of
`21/50 = 0.42`, admits nothing in rounds `1` and `23` (`t = 0` and `t = 22`, `vectorGateAdm … t` being what round
`t + 1` admits) and admits the whole request in every other round, for ever: from round `62` on its upper stock lies
below `z = (1, 2/5)`, where `Abar z + bbar · 0.42 = z`. -/
theorem gate_refuses_rounds_1_23 :
    (∀ t, vectorGateAdm coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t =
      if t = 0 ∨ t = 22 then 0 else 21 / 50) ∧
    ∀ t, 62 ≤ t → ∀ i, vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t i ≤
      (![1, 2 / 5] : Fin 2 → ℝ) i := by
  sorry

end Veil.LimitsIIB
