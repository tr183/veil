/-
veil: release 47, Section 11 in Lean, second part: the gate of Proposition 11.5(d) run from a start. PROOFS,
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
  decide +kernel

/-- The real vector `(a/D, c/D)`. -/
noncomputable def vec (a c D : ℕ) : Fin 2 → ℝ := ![(a : ℝ) / D, (c : ℝ) / D]

/-- (helper) `sc (t + 1) = 100 · sc t`. -/
theorem sc_succ (t : ℕ) : sc (t + 1) = 100 * sc t := by
  simp only [sc, pow_succ]
  ring

/-- (helper) `sc t > 0`. -/
theorem sc_pos (t : ℕ) : 0 < sc t := by
  unfold sc
  positivity

/-- (helper) One step of the upper matrix on `(a, c)/D`. -/
theorem mv_vec (a c D : ℕ) (hD : 0 < D) :
    coupledAbarEx *ᵥ vec a c D = vec (95 * a + 2 * c) (2 * a + 95 * c) (100 * D) := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  ext i
  fin_cases i <;> simp [vec, coupledAbarEx, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- (helper) The round's candidate: one step of the upper matrix plus `21/50` times the potency bound. -/
theorem cand_vec (a c t : ℕ) :
    coupledAbarEx *ᵥ vec a c (sc t) + (21 / 50 : ℝ) • coupledBEx =
      vec (95 * a + 2 * c + 42 * 100 ^ (t + 1)) (2 * a + 95 * c) (sc (t + 1)) := by
  rw [mv_vec a c (sc t) (sc_pos t), ← sc_succ]
  have hD : ((sc (t + 1) : ℕ) : ℝ) = 1000 * 100 ^ (t + 1) := by simp [sc]
  have hD' : (1000 : ℝ) * 100 ^ (t + 1) ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [vec, coupledBEx, hD]
  field_simp
  ring

/-- (helper) The orbit check holds of a state exactly when the state is below the thresholds and its next term passes
the check. -/
theorem safe_iff_step (v : Fin 2 → ℝ) :
    coupledSafe coupledAbarEx coupledXEx v ↔
      (∀ i, v i ≤ coupledXEx i) ∧ coupledSafe coupledAbarEx coupledXEx (coupledAbarEx *ᵥ v) := by
  constructor
  · intro h
    refine ⟨fun i => by simpa using h 0 i, coupledSafe_step _ _ _ h⟩
  · rintro ⟨h0, h1⟩ k i
    cases k with
    | zero => simpa using h0 i
    | succ k =>
      have := h1 k i
      rwa [Matrix.mulVec_mulVec, ← pow_succ] at this

/-- (helper) A nonnegative state whose entries sum to at most `1/2` passes the orbit check, by
`Veil.Final.coupled_check_finite` with the weights `(100/3, 100/3)`. -/
theorem safe_of_sum (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : v 0 + v 1 ≤ 1 / 2) :
    coupledSafe coupledAbarEx coupledXEx v := by
  obtain ⟨hinv, hN, hA, hW, -⟩ := worked_coupled_example
  have hk : ∀ i, ∑ j, coupledW coupledNEx j * (coupledAbarEx ^ 0 *ᵥ v) j ≤ coupledW coupledNEx i * coupledXEx i := by
    intro i
    simp only [pow_zero, Matrix.one_mulVec, Fin.sum_univ_two, hW]
    fin_cases i <;> simp [coupledXEx] <;> nlinarith [hv 0, hv 1]
  intro k i
  exact (coupled_check_finite coupledAbarEx coupledNEx hN hA hinv v coupledXEx hv 0 hk).2 k (Nat.zero_le k) i

/-- (helper) The integer orbit check is sound: `some true` gives the real check, `some false` its failure. -/
theorem ochk_sound : ∀ (f a c D : ℕ), 0 < D →
    (ochk f a c D = some true → coupledSafe coupledAbarEx coupledXEx (vec a c D)) ∧
    (ochk f a c D = some false → ¬ coupledSafe coupledAbarEx coupledXEx (vec a c D)) := by
  intro f
  induction f with
  | zero => intro a c D _; simp [ochk]
  | succ f ih =>
    intro a c D hD
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have hstep := ih (95 * a + 2 * c) (2 * a + 95 * c) (100 * D) (by omega)
    rw [← mv_vec a c D hD] at hstep
    simp only [ochk]
    split_ifs with h1 h2
    · refine ⟨fun h => by simp at h, fun _ hs => ?_⟩
      have h0 : (a : ℝ) / D ≤ 1 := by simpa [vec, coupledXEx] using hs 0 0
      have h1' : (c : ℝ) / D ≤ 1 / 2 := by simpa [vec, coupledXEx] using hs 0 1
      rw [div_le_one hD'] at h0
      rw [div_le_iff₀ hD'] at h1'
      rcases h1 with h | h
      · have : (D : ℝ) < a := by exact_mod_cast h
        linarith
      · have : (D : ℝ) < 2 * c := by exact_mod_cast h
        linarith
    · refine ⟨fun _ => ?_, fun h => by simp at h⟩
      apply safe_of_sum
      · intro i; fin_cases i <;> simp [vec] <;> positivity
      · have hsum : (a : ℝ) / D + (c : ℝ) / D ≤ 1 / 2 := by
          rw [← add_div, div_le_iff₀ hD']
          have : ((2 * (a + c) : ℕ) : ℝ) ≤ D := by exact_mod_cast h2
          push_cast at this
          linarith
        simpa [vec] using hsum
    · have hbelow : ∀ i, vec a c D i ≤ coupledXEx i := by
        push Not at h1
        intro i
        have e0 : (a : ℝ) / D ≤ 1 := by
          rw [div_le_one hD']
          exact_mod_cast h1.1
        have e1 : (c : ℝ) / D ≤ 1 / 2 := by
          rw [div_le_iff₀ hD']
          have : ((2 * c : ℕ) : ℝ) ≤ D := by exact_mod_cast h1.2
          push_cast at this
          linarith
        fin_cases i
        · simpa [vec, coupledXEx] using e0
        · simpa [vec, coupledXEx] using e1
      refine ⟨fun h => (safe_iff_step _).2 ⟨hbelow, hstep.1 h⟩, fun h hs => hstep.2 h ?_⟩
      exact ((safe_iff_step _).1 hs).2

open Classical in
/-- (helper) What the gate admits in a round, read from its orbit check. -/
theorem adm_eq (t : ℕ) :
    vectorGateAdm coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t =
      if coupledSafe coupledAbarEx coupledXEx
        (coupledAbarEx *ᵥ vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t +
          (21 / 50 : ℝ) • coupledBEx) then 21 / 50 else 0 := by
  unfold vectorGateAdm
  rfl

/-- (helper) The integer run is the real run: from an upper stock `(a, c)/(1000 · 100^t)` after round `t`, a `walk`
of `n` rounds that the kernel accepts fixes what the gate admits in each of them and puts the upper stock after them
below `(1, 2/5)`. -/
theorem walk_sound : ∀ (n t a c : ℕ), walk n t a c = true →
    vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t = vec a c (sc t) →
    (∀ j, j < n → vectorGateAdm coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) (t + j) =
      if t + j = 0 ∨ t + j = 22 then 0 else 21 / 50) ∧
    ∀ i, vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) (t + n) i ≤
      (![1, 2 / 5] : Fin 2 → ℝ) i := by
  intro n
  induction n with
  | zero =>
    intro t a c hw hX
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun i => ?_⟩
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hD : (0 : ℝ) < sc t := by exact_mod_cast sc_pos t
    rw [Nat.add_zero, hX]
    have e0 : (a : ℝ) / (sc t : ℕ) ≤ 1 := by
      rw [div_le_one hD]
      exact_mod_cast hw.1
    have e1 : (c : ℝ) / (sc t : ℕ) ≤ 2 / 5 := by
      rw [div_le_iff₀ hD]
      have : ((5 * c : ℕ) : ℝ) ≤ ((2 * sc t : ℕ) : ℝ) := by exact_mod_cast hw.2
      push_cast at this
      linarith
    fin_cases i
    · simpa [vec] using e0
    · simpa [vec] using e1
  | succ n ih =>
    intro t a c hw hX
    have hcand := cand_vec a c t
    have hstepX := vectorGateX_succ coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t
    have hsound := ochk_sound 60 (95 * a + 2 * c + 42 * 100 ^ (t + 1)) (2 * a + 95 * c) (sc (t + 1)) (sc_pos _)
    simp only [walk] at hw
    split at hw
    · rename_i hq
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at hw
      have hsafe := hsound.1 hq
      rw [← hcand, ← hX] at hsafe
      have hadm : vectorGateAdm coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t = 21 / 50 := by
        rw [adm_eq]; exact ite_eq_left hsafe
      have hX1 : vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) (t + 1) =
          vec (95 * a + 2 * c + 42 * 100 ^ (t + 1)) (2 * a + 95 * c) (sc (t + 1)) := by
        rw [hstepX, hadm, hX, hcand]
      obtain ⟨h1, h2⟩ := ih (t + 1) _ _ hw.2 hX1
      refine ⟨fun j hj => ?_, fun i => ?_⟩
      · cases j with
        | zero =>
          rw [Nat.add_zero, hadm, ite_eq_right (show ¬(t = 0 ∨ t = 22) by
            rintro (h | h)
            · exact hw.1.1 h
            · exact hw.1.2 h)]
        | succ j =>
          have := h1 j (by omega)
          rwa [show t + 1 + j = t + (j + 1) by omega] at this
      · have := h2 i
        rwa [show t + 1 + n = t + (n + 1) by omega] at this
    · rename_i hq
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
      have hns := hsound.2 hq
      rw [← hcand, ← hX] at hns
      have hadm : vectorGateAdm coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t = 0 := by
        rw [adm_eq]; exact ite_eq_right hns
      have hX1 : vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) (t + 1) =
          vec (95 * a + 2 * c) (2 * a + 95 * c) (sc (t + 1)) := by
        rw [hstepX, hadm, zero_smul, add_zero, hX, mv_vec a c (sc t) (sc_pos t), sc_succ]
      obtain ⟨h1, h2⟩ := ih (t + 1) _ _ hw.2 hX1
      refine ⟨fun j hj => ?_, fun i => ?_⟩
      · cases j with
        | zero =>
          rw [Nat.add_zero, hadm, ite_eq_left hw.1]
        | succ j =>
          have := h1 j (by omega)
          rwa [show t + 1 + j = t + (j + 1) by omega] at this
      · have := h2 i
        rwa [show t + 1 + n = t + (n + 1) by omega] at this
    · simp at hw

/-- (helper) Below the rectangle `z = (1, 2/5)`, the request `21/50` passes the check and the next upper stock stays
below `z`. -/
theorem tail_step (t : ℕ)
    (hz : ∀ i, vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t i ≤
      (![1, 2 / 5] : Fin 2 → ℝ) i) :
    vectorGateAdm coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t = 21 / 50 ∧
    ∀ i, vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) (t + 1) i ≤
      (![1, 2 / 5] : Fin 2 → ℝ) i := by
  obtain ⟨-, -, hA, -⟩ := worked_coupled_example
  have hrect := (worked_rectangle).1
  have hcz : ∀ i, (coupledAbarEx *ᵥ vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2]
      (fun _ => 21 / 50) t + (21 / 50 : ℝ) • coupledBEx) i ≤ (![1, 2 / 5] : Fin 2 → ℝ) i := by
    intro i
    have h1 := mv_mono coupledAbarEx hA _ _ hz i
    have h2 := congrFun hrect i
    simp only [Pi.add_apply] at h2 ⊢
    linarith
  have hAz : ∀ i, (coupledAbarEx *ᵥ (![1, 2 / 5] : Fin 2 → ℝ)) i ≤ (![1, 2 / 5] : Fin 2 → ℝ) i := by
    intro i
    have h2 := congrFun hrect i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    have hb : 0 ≤ coupledBEx i := by fin_cases i <;> simp [coupledBEx]
    have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 50) hb
    linarith
  have hpow : ∀ k i, (coupledAbarEx ^ k *ᵥ (![1, 2 / 5] : Fin 2 → ℝ)) i ≤ (![1, 2 / 5] : Fin 2 → ℝ) i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      exact le_trans (mv_mono _ (pow_entries_nonneg _ hA k) _ _ hAz i) (ih i)
  have hzx : ∀ i, (![1, 2 / 5] : Fin 2 → ℝ) i ≤ coupledXEx i := by
    intro i; fin_cases i <;> simp [coupledXEx]
    norm_num
  have hsafe : coupledSafe coupledAbarEx coupledXEx (coupledAbarEx *ᵥ vectorGateX coupledAbarEx coupledBEx
      coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t + (21 / 50 : ℝ) • coupledBEx) := by
    intro k i
    exact le_trans (mv_mono _ (pow_entries_nonneg _ hA k) _ _ hcz i) (le_trans (hpow k i) (hzx i))
  have hadm : vectorGateAdm coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) t = 21 / 50 := by
    rw [adm_eq]; exact ite_eq_left hsafe
  refine ⟨hadm, fun i => ?_⟩
  rw [vectorGateX_succ, hadm]
  exact hcz i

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
  have h0 : vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) 0 = vec 1000 500 (sc 0) := by
    simp only [vectorGateX]
    ext i
    fin_cases i <;> simp [vec, sc]
    norm_num
  obtain ⟨hfirst, h62⟩ := walk_sound 62 0 1000 500 walk_62 h0
  have htail : ∀ n i, vectorGateX coupledAbarEx coupledBEx coupledXEx ![1, 1 / 2] (fun _ => 21 / 50) (62 + n) i ≤
      (![1, 2 / 5] : Fin 2 → ℝ) i := by
    intro n
    induction n with
    | zero => simpa using h62
    | succ n ih => exact (tail_step (62 + n) ih).2
  refine ⟨fun t => ?_, fun t ht i => ?_⟩
  · rcases Nat.lt_or_ge t 62 with h | h
    · simpa using hfirst t h
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [(tail_step (62 + n) (htail n)).1, ite_eq_right (show ¬(62 + n = 0 ∨ 62 + n = 22) by omega)]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact htail n i

end Veil.LimitsIIB
