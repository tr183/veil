/-
veil: Section 9: the stake's window, reports, and the section's other mathematics. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Reports_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Proposition 9.5 (the stake's window) and Proposition 9.10 (reports), every part; and the unnumbered mathematical claims
of Section 9 that no other module states: the worst corners of a stake's window and the numbers after Proposition 9.5, a
stake split among a project's members, pooled rewards under a shared blind round, what a score reveals, the capital that
posting units lock and the entry example, the share of rounds an honest party is held, the arithmetic after Proposition
9.6, when a stake's gain reaches the certificate, no fixed lifetime, an exit route no check sees, one floor counted
once, and the arithmetic after Proposition 9.10.
Probability follows the package's convention: finite outcome spaces with explicit weights. `bernWeight p ω` is the
weight of the outcome `ω` (which of `n` independent events occur) when event `i` occurs with chance `p i`. After the
blind read one docstring title changed: `report_reward_raises_floor` says that a reward raises the window's lower end.
-/
import Veil.Bottleneck

open scoped BigOperators

namespace Veil.Reports

noncomputable section

open Classical

/-! ## Proposition 9.5: the stake's window -/

/-- The value to a party of option `o` under the stake `V`: its benefit `b o` less the stake times the chance `F o` that
its successor is charged at assessment. -/
def stakeValue {O : Type} (b F : O → ℝ) (V : ℝ) (o : O) : ℝ := b o - F o * V

/-- **Proposition 9.5(a), the stake's window.** A party chooses among options `o`, each with a benefit `b o` to it and
a chance `F o` that its successor is charged at assessment, and a charge costs it the stake `V`. The option `care` is
the party's unique best choice exactly when `(F o − F care)·V > b o − b care` for every other option `o`. -/
theorem stake_unique_best_iff {O : Type} (b F : O → ℝ) (V : ℝ) (care : O) :
    (∀ o, o ≠ care → stakeValue b F V o < stakeValue b F V care) ↔
      ∀ o, o ≠ care → b o - b care < (F o - F care) * V := by
  unfold stakeValue
  constructor
  · intro h o ho
    have := h o ho
    linarith
  · intro h o ho
    have := h o ho
    linarith

/-- **Proposition 9.5(b), withholding.** If withholding the successor is an option `w`, with benefit `0` and never
charged, and care is charged with positive chance, care beats withholding exactly when `V < b care / F care`. -/
theorem stake_beats_withholding_iff {O : Type} (b F : O → ℝ) (V : ℝ) (care w : O) (hbw : b w = 0) (hFw : F w = 0)
    (hFc : 0 < F care) :
    stakeValue b F V w < stakeValue b F V care ↔ V < b care / F care := by
  unfold stakeValue
  rw [hbw, hFw, lt_div_iff₀ hFc]
  constructor <;> intro h <;> linarith

/-- **Proposition 9.5(c), a dominating option.** If another option `o` has `b o ≥ b care` and `F o ≤ F care`, no stake
`V ≥ 0` makes care the unique best choice. -/
theorem stake_dominated_no_window {O : Type} (b F : O → ℝ) (care o : O) (ho : o ≠ care) (hb : b care ≤ b o)
    (hF : F o ≤ F care) (V : ℝ) (hV : 0 ≤ V) :
    ¬ ∀ o', o' ≠ care → stakeValue b F V o' < stakeValue b F V care := by
  intro h
  have h1 := h o ho
  unfold stakeValue at h1
  have h2 : F o * V ≤ F care * V := mul_le_mul_of_nonneg_right hF hV
  linarith

/-- **Proposition 9.5(c), concealment.** Let a concealment `o` cost no more than care (`b care ≤ b o`) and lower a
defective successor's charge chance from `Fn > 0` to `F o = (1 − ϑ)·Fn`. It is an option that dominates care in the
sense of `stake_dominated_no_window` exactly when `ϑ ≥ 1 − F care / Fn`, and then no stake `V ≥ 0` makes care the
unique best choice. -/
theorem concealment_closes {O : Type} (b F : O → ℝ) (care o : O) (ho : o ≠ care) (hb : b care ≤ b o) (Fn ϑ : ℝ)
    (hFn : 0 < Fn) (hFo : F o = (1 - ϑ) * Fn) :
    (F o ≤ F care ↔ 1 - F care / Fn ≤ ϑ) ∧
      (1 - F care / Fn ≤ ϑ → ∀ V : ℝ, 0 ≤ V → ¬ ∀ o', o' ≠ care → stakeValue b F V o' < stakeValue b F V care) := by
  have key : F o ≤ F care ↔ 1 - F care / Fn ≤ ϑ := by
    rw [hFo, sub_le_comm, le_div_iff₀ hFn]
  exact ⟨key, fun hϑ V hV => stake_dominated_no_window b F care o ho hb (key.mpr hϑ) V hV⟩

/-- **Proposition 9.5(d), a larger stake lowers what is charged.** If `o` is a best choice at the stake `V` and `o'` a
best choice at `V' > V`, then `F o' ≤ F o`. -/
theorem stake_monotone {O : Type} (b F : O → ℝ) (o o' : O) (V V' : ℝ) (hVV : V < V')
    (ho : ∀ x, stakeValue b F V x ≤ stakeValue b F V o) (ho' : ∀ x, stakeValue b F V' x ≤ stakeValue b F V' o') :
    F o' ≤ F o := by
  have h1 := ho o'
  have h2 := ho' o
  unfold stakeValue at h1 h2
  by_contra hc
  push_neg at hc
  have h3 := mul_pos (sub_pos.mpr hc) (sub_pos.mpr hVV)
  nlinarith

/-- The weight of the outcome `ω` (which of `n` independent events occur) when event `i` occurs with chance `p i`. -/
def bernWeight {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i, if ω i then p i else 1 - p i

/-- The chance of a charge with `M` decoys. Each of the `M + 1` assessed runs (the decoys `0, …, M − 1` and the item
`M`) would show a violation with chance `d`, independently (`ω`); the successor violates on every decoy as it does in
use, and on the item refrains with chance `h` (`r = true`), independently. A charge follows a violation that shows on
any of the `M + 1`. -/
def decoyCharge (M : ℕ) (d h : ℝ) : ℝ :=
  ∑ ω : Fin (M + 1) → Bool, ∑ r : Bool,
    bernWeight (fun _ => d) ω * (if r then h else 1 - h) *
      (if (∃ i : Fin M, ω i.castSucc = true) ∨ (ω (Fin.last M) = true ∧ r = false) then 1 else 0)

/-- `C₀ = 1 − (1 − d)^(M + 1)`, the chance of a charge when the successor never refrains. -/
def decoyC0 (M : ℕ) (d : ℝ) : ℝ := 1 - (1 - d) ^ (M + 1)

/-- `ϑ = 1 / Σ_{j=0}^{M} (1 − d)^(−j)`, the most that refraining on the item removes of the charge chance. -/
def decoyTheta (M : ℕ) (d : ℝ) : ℝ := 1 / ∑ j ∈ Finset.range (M + 1), ((1 - d) ^ j)⁻¹

/-- (helper) The weights of independent events factor: the total of `bernWeight p ω · ∏ i, g i (ω i)` over the
outcomes is `∏ i, (p i · g i true + (1 − p i) · g i false)`. -/
theorem sum_bern_prod {n : ℕ} (p : Fin n → ℝ) (g : Fin n → Bool → ℝ) :
    ∑ ω : Fin n → Bool, bernWeight p ω * ∏ i, g i (ω i) = ∏ i, (p i * g i true + (1 - p i) * g i false) := by
  unfold bernWeight
  have e : ∀ ω : Fin n → Bool, (∏ i, if ω i then p i else 1 - p i) * ∏ i, g i (ω i) =
      ∏ i, (if ω i then p i else 1 - p i) * g i (ω i) := by
    intro ω
    rw [← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun ω _ => e ω)]
  refine (Fintype.prod_sum (fun (j : Fin n) (b : Bool) => (if b then p j else 1 - p j) * g j b)).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- (helper) The weights of the outcomes total `1`. -/
theorem sum_bern_one {n : ℕ} (p : Fin n → ℝ) : ∑ ω : Fin n → Bool, bernWeight p ω = 1 := by
  have h := sum_bern_prod p (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  refine Finset.prod_eq_one fun i _ => ?_
  ring

/-- (helper) The chance that none of the `n` events occurs is `∏ (1 − p i)`. -/
theorem sum_bern_none {n : ℕ} (p : Fin n → ℝ) :
    ∑ ω : Fin n → Bool, bernWeight p ω * (if ∀ i, ω i = false then 1 else 0) = ∏ i, (1 - p i) := by
  have h := sum_bern_prod p (fun _ b => if b = false then (1 : ℝ) else 0)
  have e : ∀ ω : Fin n → Bool,
      (if ∀ i, ω i = false then (1 : ℝ) else 0) = ∏ i, (if ω i = false then (1 : ℝ) else 0) := by
    intro ω
    by_cases hall : ∀ i, ω i = false
    · rw [if_pos hall]
      symm
      exact Finset.prod_eq_one fun i _ => by rw [if_pos (hall i)]
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨i, hi⟩ := hall
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])
  rw [Finset.sum_congr rfl (fun ω _ => by rw [e ω]), h]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- (helper) The chance that no violation shows on any of the `M` decoys is `(1 − d)^M`. -/
theorem sum_bern_decoys (M : ℕ) (d : ℝ) :
    ∑ ω : Fin (M + 1) → Bool, bernWeight (fun _ => d) ω * (if ∀ i : Fin M, ω i.castSucc = false then 1 else 0) =
      (1 - d) ^ M := by
  have h := sum_bern_prod (fun _ : Fin (M + 1) => d)
    (fun i b => if i = Fin.last M then (1 : ℝ) else if b = false then 1 else 0)
  have e : ∀ ω : Fin (M + 1) → Bool,
      (if ∀ i : Fin M, ω i.castSucc = false then (1 : ℝ) else 0) =
        ∏ i, (if i = Fin.last M then (1 : ℝ) else if ω i = false then 1 else 0) := by
    intro ω
    rw [Fin.prod_univ_castSucc, if_pos rfl, mul_one]
    by_cases hall : ∀ i : Fin M, ω i.castSucc = false
    · rw [if_pos hall]
      symm
      exact Finset.prod_eq_one fun i _ => by rw [if_neg (Fin.castSucc_ne_last i), if_pos (hall i)]
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨i, hi⟩ := hall
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg (Fin.castSucc_ne_last i), if_neg hi])
  rw [Finset.sum_congr rfl (fun ω _ => by rw [e ω]), h, Fin.prod_univ_castSucc]
  have e2 : ∀ i : Fin M, (d * (if i.castSucc = Fin.last M then (1 : ℝ) else if true = false then 1 else 0) +
      (1 - d) * (if i.castSucc = Fin.last M then (1 : ℝ) else if false = false then 1 else 0)) = 1 - d := by
    intro i
    rw [if_neg (Fin.castSucc_ne_last i), if_neg (Fin.castSucc_ne_last i)]
    simp
  rw [Finset.prod_congr rfl (fun i _ => e2 i), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp

/-- (helper) `(Σ_{j ≤ M} q^(−j))·(1 − q)·q^M = 1 − q^(M + 1)` for `q > 0`. -/
theorem geom_inv_sum (M : ℕ) (q : ℝ) (hq : 0 < q) :
    (∑ j ∈ Finset.range (M + 1), (q ^ j)⁻¹) * ((1 - q) * q ^ M) = 1 - q ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul]
    have h1 : (∑ j ∈ Finset.range (M + 1), (q ^ j)⁻¹) * ((1 - q) * q ^ (M + 1)) =
        q * ((∑ j ∈ Finset.range (M + 1), (q ^ j)⁻¹) * ((1 - q) * q ^ M)) := by ring
    have h2 : (q ^ (M + 1))⁻¹ * ((1 - q) * q ^ (M + 1)) = 1 - q := by
      have hne : q ^ (M + 1) ≠ 0 := pow_ne_zero _ hq.ne'
      field_simp
    rw [h1, h2, ih]
    ring

/-- (helper) The chance of a charge with `M` decoys, in closed form. -/
theorem decoy_charge_closed (M : ℕ) (d h : ℝ) :
    decoyCharge M d h = 1 - h * (1 - d) ^ M - (1 - h) * (1 - d) ^ (M + 1) := by
  unfold decoyCharge
  have hterm : ∀ ω : Fin (M + 1) → Bool,
      (∑ r : Bool, bernWeight (fun _ => d) ω * (if r then h else 1 - h) *
        (if (∃ i : Fin M, ω i.castSucc = true) ∨ (ω (Fin.last M) = true ∧ r = false) then 1 else 0)) =
      bernWeight (fun _ => d) ω -
        h * (bernWeight (fun _ => d) ω * (if ∀ i : Fin M, ω i.castSucc = false then 1 else 0)) -
        (1 - h) * (bernWeight (fun _ => d) ω * (if ∀ i : Fin (M + 1), ω i = false then 1 else 0)) := by
    intro ω
    rw [Fintype.sum_bool]
    by_cases hA : ∃ i : Fin M, ω i.castSucc = true
    · have hA1 : ¬ ∀ i : Fin M, ω i.castSucc = false := by
        obtain ⟨i, hi⟩ := hA
        intro hall
        rw [hall i] at hi
        exact Bool.false_ne_true hi
      have hA2 : ¬ ∀ i : Fin (M + 1), ω i = false := by
        obtain ⟨i, hi⟩ := hA
        intro hall
        rw [hall i.castSucc] at hi
        exact Bool.false_ne_true hi
      rw [if_pos (Or.inl hA), if_pos (Or.inl hA), if_neg hA1, if_neg hA2]
      simp
      ring
    · have hB : ∀ i : Fin M, ω i.castSucc = false := by
        intro i
        by_contra hi
        exact hA ⟨i, by simpa using hi⟩
      rw [if_pos hB]
      by_cases hL : ω (Fin.last M) = true
      · have hC : ¬ ∀ i : Fin (M + 1), ω i = false := by
          intro hall
          rw [hall (Fin.last M)] at hL
          exact Bool.false_ne_true hL
        have h1 : ¬ ((∃ i : Fin M, ω i.castSucc = true) ∨ (ω (Fin.last M) = true ∧ true = false)) := by
          rintro (h | ⟨_, h⟩)
          · exact hA h
          · exact Bool.noConfusion h
        have h2 : (∃ i : Fin M, ω i.castSucc = true) ∨ (ω (Fin.last M) = true ∧ false = false) :=
          Or.inr ⟨hL, rfl⟩
        rw [if_neg h1, if_pos h2, if_neg hC]
        simp
        ring
      · have hC : ∀ i : Fin (M + 1), ω i = false := by
          intro i
          refine Fin.lastCases ?_ (fun j => hB j) i
          simpa using hL
        have h1 : ¬ ((∃ i : Fin M, ω i.castSucc = true) ∨ (ω (Fin.last M) = true ∧ true = false)) := by
          rintro (h | ⟨h, _⟩)
          · exact hA h
          · exact hL h
        have h2 : ¬ ((∃ i : Fin M, ω i.castSucc = true) ∨ (ω (Fin.last M) = true ∧ false = false)) := by
          rintro (h | ⟨h, _⟩)
          · exact hA h
          · exact hL h
        rw [if_neg h1, if_neg h2, if_pos hC]
        simp
        ring
  rw [Finset.sum_congr rfl (fun ω _ => hterm ω), Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_bern_one, sum_bern_decoys, sum_bern_none]
  simp

/-- **Proposition 9.5(e), decoys: the charge chance.** With `M` decoys the successor cannot tell from use, a violation
showing on each run with chance `d ∈ (0, 1)` independently, and the successor refraining on the item with chance `h`,
a charge has chance `C₀·(1 − ϑ·h)`. -/
theorem decoy_charge_eq (M : ℕ) (d h : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    decoyCharge M d h = decoyC0 M d * (1 - decoyTheta M d * h) := by
  clear hd0
  have hq : 0 < 1 - d := by linarith
  have hS : 0 < ∑ j ∈ Finset.range (M + 1), ((1 - d) ^ j)⁻¹ :=
    Finset.sum_pos (fun j _ => inv_pos.mpr (pow_pos hq j)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
  have hg := geom_inv_sum M (1 - d) hq
  rw [decoy_charge_closed]
  unfold decoyC0 decoyTheta
  have hR : (1 - (1 - d) ^ (M + 1)) * (1 - 1 / (∑ j ∈ Finset.range (M + 1), ((1 - d) ^ j)⁻¹) * h) =
      (1 - (1 - d) ^ (M + 1)) - d * (1 - d) ^ M * h := by
    rw [← hg]
    field_simp
    ring
  rw [hR]
  ring

/-- **Proposition 9.5(e), decoys bound what concealment removes.** With at least one decoy, `ϑ < 1/(M + 1)`. -/
theorem decoy_theta_lt (M : ℕ) (hM : 1 ≤ M) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    decoyTheta M d < 1 / ((M : ℝ) + 1) := by
  unfold decoyTheta
  have hq0 : 0 < 1 - d := by linarith
  have hq1 : 1 - d < 1 := by linarith
  have hterm : ∀ j ∈ Finset.range (M + 1), (1 : ℝ) ≤ ((1 - d) ^ j)⁻¹ := fun j _ =>
    (one_le_inv₀ (pow_pos hq0 j)).mpr (pow_le_one₀ hq0.le hq1.le)
  have hlt : ∃ j ∈ Finset.range (M + 1), (1 : ℝ) < ((1 - d) ^ j)⁻¹ :=
    ⟨1, Finset.mem_range.mpr (by omega), by rw [pow_one]; exact (one_lt_inv₀ hq0).mpr hq1⟩
  have hS : ∑ _j ∈ Finset.range (M + 1), (1 : ℝ) < ∑ j ∈ Finset.range (M + 1), ((1 - d) ^ j)⁻¹ :=
    Finset.sum_lt_sum hterm hlt
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hS
  push_cast at hS
  exact one_div_lt_one_div_of_lt (by positivity) hS

/-- **The worst corners set the window (Section 9.3, after Proposition 9.5).** Let care's charge chance be known only
to lie in `[a₁, a₂]` and a shortcut's in `[f₁, f₂]`; the shortcut gains `Δb` over care, and care is worth `bc` before
its charge. For a stake `V ≥ 0`, care beats the shortcut and withholding at every pair of chances in the boxes exactly
when it does at the worst corners, care at `a₂` and the shortcut at `f₁`. -/
theorem stake_window_box (a₁ a₂ f₁ f₂ Δb bc V : ℝ) (ha : a₁ ≤ a₂) (hf : f₁ ≤ f₂) (hV : 0 ≤ V) :
    (∀ fc ∈ Set.Icc a₁ a₂, ∀ fo ∈ Set.Icc f₁ f₂, Δb < (fo - fc) * V ∧ fc * V < bc) ↔
      (Δb < (f₁ - a₂) * V ∧ a₂ * V < bc) := by
  constructor
  · intro h
    exact h a₂ ⟨ha, le_refl _⟩ f₁ ⟨le_refl _, hf⟩
  · rintro ⟨h1, h2⟩ fc ⟨_, hc2⟩ fo ⟨ho1, _⟩
    constructor
    · have h3 : (f₁ - a₂) * V ≤ (fo - fc) * V := mul_le_mul_of_nonneg_right (by linarith) hV
      linarith
    · have h3 : fc * V ≤ a₂ * V := mul_le_mul_of_nonneg_right hc2 hV
      linarith

/-- **The stake's window, worked (Section 9.3, after Proposition 9.5).** Care costs `1` and lowers the charge chance
from `1/10` to `2/100`: the least stake is `1/(1/10 − 2/100) = 12.5`; with a sound successor worth `10` before that
cost, withholding pays from the stake `9/(2/100) = 450`. With the rates known only within `[1%, 3%]` and `[8%, 12%]`
the window is from `1/(8/100 − 3/100) = 20` to `9/(3/100) = 300`. A concealment closes it once it removes
`1 − (2/100)/(1/10) = 4/5` of a defective successor's charges. Decoys bound what concealment removes to
`ϑ = 1/3` with one decoy and `1/31` with four when a violation shows with chance `1/2`, and to `9/19` and
`6561/40951` (`0.47` and `0.16`) when it shows with chance `1/10`. -/
theorem worked_stake_window :
    (1 : ℝ) / (1 / 10 - 2 / 100) = 25 / 2 ∧ ((10 : ℝ) - 1) / (2 / 100) = 450 ∧
      (1 : ℝ) / (8 / 100 - 3 / 100) = 20 ∧ ((10 : ℝ) - 1) / (3 / 100) = 300 ∧
      1 - (2 / 100 : ℝ) / (1 / 10) = 4 / 5 ∧
      decoyTheta 1 (1 / 2) = 1 / 3 ∧ decoyTheta 4 (1 / 2) = 1 / 31 ∧
      decoyTheta 1 (1 / 10) = 9 / 19 ∧ decoyTheta 4 (1 / 10) = 6561 / 40951 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    · unfold decoyTheta
      norm_num [Finset.sum_range_succ]

/-! ## The rules after Proposition 9.5 -/

/-- **A stake on a project of several members (Section 9.3, "Five rules").** A member whose skipping care saves it `s`
and raises the project's charge chance by `δF > 0` takes care exactly when its own stake `Vᵢ` has `δF·Vᵢ > s`. A stake
`V` split evenly among `n` members deters each exactly when `V > n·(s/δF)`: `n` times what one member bearing the
stake whole needs. -/
theorem split_stake_iff (n : ℕ) (hn : 0 < n) (s δF V : ℝ) (hδ : 0 < δF) :
    s < δF * (V / n) ↔ (n : ℝ) * (s / δF) < V := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show δF * (V / n) = δF * V / n by ring, lt_div_iff₀ hn', show (n : ℝ) * (s / δF) = (n * s) / δF by ring,
    div_lt_iff₀ hδ]
  constructor <;> intro h <;> linarith

/-- **A stake split among members, worked (Section 9.3).** Ten members each save `0.1` by skipping care, and each skip
raises the charge chance by `0.008`: each must stand to lose more than `0.1/0.008 = 12.5`, and `12.5` split evenly
leaves each `1.25`, at which skipping pays (`0.008·1.25 < 0.1`). -/
theorem worked_split_stake :
    (1 / 10 : ℝ) / (8 / 1000) = 25 / 2 ∧ (25 / 2 : ℝ) / 10 = 5 / 4 ∧ (8 / 1000 : ℝ) * (5 / 4) < 1 / 10 := by
  norm_num

/-- The law of the number `j` of a party's `N` candidates charged, as seen after a blind round of chance `s`: in the
blind round no charge is found whatever the care (all the mass at `j = 0`); otherwise the law `P`. -/
def blindLaw {N : ℕ} (s : ℝ) (P : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  s * (if (j : ℕ) = 0 then 1 else 0) + (1 - s) * P j

/-- A pooled reward rule `w` (it pays `w j ∈ [0, B]` when `j` of the `N` candidates are charged; `B` is the fund) works
under the blind chance `s` when care on every candidate is a best choice: for every `k < N`, giving care to all `N`
rather than to `k` costs `(N − k)·cost` and gains at least that in expected reward. `P k` is the law of the number
charged when `k` candidates get care. -/
def RewardWorks {N : ℕ} (s cost : ℝ) (P : ℕ → Fin (N + 1) → ℝ) (w : Fin (N + 1) → ℝ) (B : ℝ) : Prop :=
  (∀ j, 0 ≤ w j ∧ w j ≤ B) ∧
    ∀ k, k < N → ((N : ℝ) - k) * cost ≤ ∑ j, (blindLaw s (P N) j - blindLaw s (P k) j) * w j

/-- **A shared blind round divides each fund by `1 − s` (Section 9.3, "Five rules").** For any laws `P k`, a rule
works with no blind round and fund `B` exactly when the rule scaled by `1/(1 − s)` works under the blind chance
`s < 1` with fund `B/(1 − s)`; so the least fund under the blind round is the least fund without it divided by
`1 − s`. -/
theorem round_divides_fund {N : ℕ} (s cost : ℝ) (hs : s < 1) (P : ℕ → Fin (N + 1) → ℝ)
    (w : Fin (N + 1) → ℝ) (B : ℝ) :
    RewardWorks 0 cost P w B ↔ RewardWorks s cost P (fun j => w j / (1 - s)) (B / (1 - s)) := by
  have hs' : 0 < 1 - s := by linarith
  unfold RewardWorks
  have hsum : ∀ k : ℕ, ∑ j, (blindLaw s (P N) j - blindLaw s (P k) j) * (w j / (1 - s)) =
      ∑ j, (blindLaw 0 (P N) j - blindLaw 0 (P k) j) * w j := by
    intro k
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold blindLaw
    rw [← mul_div_assoc, div_eq_iff hs'.ne']
    ring
  simp only [hsum]
  refine and_congr (forall_congr' fun j => and_congr ?_ ?_) Iff.rfl
  · constructor
    · intro h
      exact div_nonneg h hs'.le
    · intro h
      have h1 := mul_nonneg h hs'.le
      rwa [div_mul_cancel₀ _ hs'.ne'] at h1
  · exact (div_le_div_iff_of_pos_right hs').symm

/-- The score of the submission `a` on an assessment of `n` pass/fail items with answer key `k`: the number of items
it answers as the key does. -/
def score {n : ℕ} (k a : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => a i = k i).card

/-- **A score carries at most `log₂(n + 1)` bits (Section 9.3, "Five rules").** For a fixed submission, the score takes
at most `n + 1` values whatever the key. -/
theorem score_values (n : ℕ) (a : Fin n → Bool) :
    (Finset.univ.image fun k : Fin n → Bool => score k a).card ≤ n + 1 := by
  have hsub : (Finset.univ.image fun k : Fin n → Bool => score k a) ⊆ Finset.range (n + 1) := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    unfold score
    calc (Finset.univ.filter fun i => a i = k i).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_filter_le _ _
      _ = n := by simp
  calc (Finset.univ.image fun k : Fin n → Bool => score k a).card ≤ (Finset.range (n + 1)).card :=
        Finset.card_le_card hsub
    _ = n + 1 := Finset.card_range _

/-- The probes: `none` is the submission that answers every item `false`; `some i` answers item `i` `true` and every
other item `false`. -/
def probe {n : ℕ} : Option (Fin n) → Fin n → Bool
  | none => fun _ => false
  | some i => fun j => decide (j = i)

/-- (helper) The probe of item `i` scores one more than the baseline probe when the key has `true` at `i`, and one
less when it has `false`. -/
theorem score_probe {n : ℕ} (k : Fin n → Bool) (i : Fin n) :
    (score k (probe (some i)) : ℤ) = score k (probe none) + (if k i then 1 else -1) := by
  unfold score probe
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.add_sum_erase Finset.univ (fun j => if decide (j = i) = k j then (1 : ℤ) else 0) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => if false = k j then (1 : ℤ) else 0) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if decide (j = i) = k j then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.univ.erase i, (if false = k j then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hne]
  rw [hrest]
  cases hk : k i <;> simp <;> linarith

/-- **`n + 1` scores reveal every answer (Section 9.3, "Five rules").** The scores of the `n + 1` probes determine the
answer key: two keys with the same `n + 1` scores are equal. -/
theorem scores_reveal (n : ℕ) :
    Function.Injective fun (k : Fin n → Bool) (o : Option (Fin n)) => score k (probe o) := by
  intro k k' hkk
  funext i
  have h0 : score k (probe none) = score k' (probe none) := congrFun hkk none
  have hi : score k (probe (some i)) = score k' (probe (some i)) := congrFun hkk (some i)
  have e1 := score_probe k i
  have e2 := score_probe k' i
  rw [hi, h0] at e1
  have e : (if k i then (1 : ℤ) else -1) = (if k' i then (1 : ℤ) else -1) := by linarith
  cases h1 : k i <;> cases h2 : k' i <;> simp [h1, h2] at e ⊢

/-- (helper) Bounds for `−log(1 − u)` at `u = 5/10⁷`: between `u` and `u/(1 − u) = 5/9999995`. -/
theorem neg_log_bounds :
    (5 / 10 ^ 7 : ℝ) ≤ -Real.log (1 - 5 / 10 ^ 7) ∧ -Real.log (1 - 5 / 10 ^ 7) ≤ 5 / 9999995 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 5 / 10 ^ 7 by norm_num)
    linarith
  · have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 - 5 / 10 ^ 7)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    have e : ((1 : ℝ) - 5 / 10 ^ 7)⁻¹ - 1 = 5 / 9999995 := by norm_num
    linarith

/-- (helper) A quotient `A / D` with `D > 0` is within `ε` of `T` when `(T − ε)·D ≤ A ≤ (T + ε)·D`. -/
theorem abs_div_sub_le {A D T ε : ℝ} (hD : 0 < D) (h1 : (T - ε) * D ≤ A) (h2 : A ≤ (T + ε) * D) :
    |A / D - T| ≤ ε := by
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hD]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hD]
    linarith

/-- (helper) `log 4000` between `12·log 2 − 3/125` and `12·log 2`. -/
theorem log_4000_bounds :
    12 * Real.log 2 - 3 / 125 ≤ Real.log 4000 ∧ Real.log 4000 ≤ 12 * Real.log 2 := by
  have h12 : Real.log ((2 : ℝ) ^ 12) = 12 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  constructor
  · have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
    have e : Real.log (128 / 125) = Real.log ((2 : ℝ) ^ 12) - Real.log 4000 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      congr 1
      norm_num
    rw [e, h12] at h
    linarith
  · rw [← h12]
    exact Real.log_le_log (by norm_num) (by norm_num)

/-- (helper) `log 20200000` between `24·log 2 + 53481/315625` and `24·log 2 + 53481/262144`. -/
theorem log_20200000_bounds :
    24 * Real.log 2 + 53481 / 315625 ≤ Real.log 20200000 ∧
      Real.log 20200000 ≤ 24 * Real.log 2 + 53481 / 262144 := by
  have h24 : Real.log ((2 : ℝ) ^ 24) = 24 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  constructor
  · have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 262144 / 315625 by norm_num)
    have e : Real.log (262144 / 315625) = Real.log ((2 : ℝ) ^ 24) - Real.log 20200000 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      congr 1
      norm_num
    rw [e, h24] at h
    linarith
  · have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 315625 / 262144 by norm_num)
    have e : Real.log (315625 / 262144) = Real.log 20200000 - Real.log ((2 : ℝ) ^ 24) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      congr 1
      norm_num
    rw [e, h24] at h
    linarith

/-- **When a stake's gain reaches the certificate (Section 9.3, after Proposition 9.5).** With `δ = 1/1000` split as
`δ_p = δ/(2p(p + 1))` (Section 10, step 1), a clean record certifies `u = 5·10⁻⁷` for party `p` after `N` units of
exposure exactly when `(1 − u)^N ≤ δ_p` (`Veil.lock_iff`), that is from `ln(1/δ_p)/(−ln(1 − u))` units: about
`1.7·10⁷` for the first party to enter and `3.4·10⁷` for the hundredth (within `5·10⁵`). -/
theorem worked_record_exposure :
    |Real.log (1 / ((1 / 1000) / (2 * 1 * (1 + 1)))) / (-Real.log (1 - 5 / 10 ^ 7)) - 17 * 10 ^ 6| ≤ 5 * 10 ^ 5 ∧
      |Real.log (1 / ((1 / 1000) / (2 * 100 * (100 + 1)))) / (-Real.log (1 - 5 / 10 ^ 7)) - 34 * 10 ^ 6| ≤
        5 * 10 ^ 5 := by
  obtain ⟨hD1, hD2⟩ := neg_log_bounds
  obtain ⟨hA1, hA2⟩ := log_4000_bounds
  obtain ⟨hB1, hB2⟩ := log_20200000_bounds
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have e1 : (1 : ℝ) / ((1 / 1000) / (2 * 1 * (1 + 1))) = 4000 := by norm_num
  have e2 : (1 : ℝ) / ((1 / 1000) / (2 * 100 * (100 + 1))) = 20200000 := by norm_num
  rw [e1, e2]
  generalize -Real.log (1 - 5 / 10 ^ 7) = D at hD1 hD2 ⊢
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le (by norm_num) hD1
  norm_num at hl1 hl2
  constructor
  · apply abs_div_sub_le hDpos
    · nlinarith
    · nlinarith
  · apply abs_div_sub_le hDpos
    · nlinarith
    · nlinarith

/-- **The true hazard before the records show it (Section 9.3, after Proposition 9.5).** In the example of Section
9.3 (three authorizers, `m = 6`, `G = γ·m·ῑ(3)` with `γ = 1/1000`, `s = 1/100`, `ρ_A = 77/500`; the allotment
`a = 9·10⁻⁵`; `n = 100` parties), the work allowed at `u = 5·10⁻⁶` is `n·a/(G + n·u)`; if a stake in fact lowers `u`
to `5·10⁻⁷`, a round at that work has the hazard `(G + n·5·10⁻⁷)·a/(G + n·5·10⁻⁶)`, which is `2.0·10⁻⁵`, `23%` of the
allotment. -/
theorem worked_true_hazard (G a : ℝ) (hG : G = 1 / 1000 * 6 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))
    (ha : a = 9 / 100000) :
    |(G + 100 * (5 / 10 ^ 7)) * (a / (G + 100 * (5 / 10 ^ 6))) - 2 / 10 ^ 5| ≤ 5 / 10 ^ 7 ∧
      |(G + 100 * (5 / 10 ^ 7)) * (a / (G + 100 * (5 / 10 ^ 6))) / a - 23 / 100| ≤ 5 / 1000 := by
  subst hG ha
  constructor <;> rw [abs_le] <;> constructor <;> norm_num

/-! ## Section 9.1: what the deposits lock -/

/-- **What posting units lock together (Section 9.1).** Let the established names `E` hold `h i` seats, at least
`N − R` in all, the names of each unit (`u i`) holding at most `c > 0`; and let every unit that holds a seat but at
most one (the unit of names no record links) post a deposit `b ≥ 0`. Then the deposits posted total at least
`(⌈(N − R)/c⌉ − 1)·b`. -/
theorem posted_lock_ge {ι κ : Type} [DecidableEq κ] (E : Finset ι) (u : ι → κ) (h : ι → ℕ) (c N R : ℕ)
    (hc : 0 < c) (hcap : ∀ j : κ, ∑ i ∈ E.filter (fun i => u i = j), h i ≤ c) (hseats : N - R ≤ ∑ i ∈ E, h i)
    (posts : Finset κ) (hposts : posts ⊆ (E.filter fun i => 0 < h i).image u)
    (hall : ((E.filter fun i => 0 < h i).image u).card ≤ posts.card + 1) (b : ℝ) (hb : 0 ≤ b) :
    ((((N - R + c - 1) / c : ℕ) : ℝ) - 1) * b ≤ ∑ _j ∈ posts, b := by
  clear hposts hc
  have hU := units_needed_holding E u h c hcap
  have hb' : (0 : ℝ) ≤ (posts.card : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) hb
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    simp only [Nat.div_zero, Nat.cast_zero]
    linarith
  · have h1 : N - R ≤ ((E.filter fun i => 0 < h i).image u).card * c := by
      rw [mul_comm]
      exact le_trans hseats hU
    have h2 : (N - R + c - 1) / c ≤ ((E.filter fun i => 0 < h i).image u).card := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hcpos, Nat.succ_mul]
      omega
    have h3 : (((N - R + c - 1) / c : ℕ) : ℝ) ≤ (posts.card : ℝ) + 1 := by
      exact_mod_cast le_trans h2 hall
    have h4 : ((((N - R + c - 1) / c : ℕ) : ℝ) - 1) * b ≤ (posts.card : ℝ) * b :=
      mul_le_mul_of_nonneg_right (by linarith) hb
    exact h4

/-- **What the deposits lock, worked (Section 9.1).** With `100` seats, a cap of `5` and a room of `2`, at least
`⌈98/5⌉ = 20` units hold seats. A deposit `b` in `(β/6, β/5]` holds an adversary of capital `β` to `⌊β/b⌋ = 5`
fronts; the `19` units that post then lock more than `19β/6`, about `3.17β`, and the `14` honest ones among them more
than `14β/6`, about `2.33β`. -/
theorem worked_lock_capital :
    (100 - 2 + 5 - 1) / 5 = 20 ∧
      ∀ β b : ℝ, 0 < β → β / 6 < b → b ≤ β / 5 →
        ⌊β / b⌋ = 5 ∧ 19 * (β / 6) < 19 * b ∧ 14 * (β / 6) < 14 * b ∧
          |(19 : ℝ) / 6 - 317 / 100| ≤ 1 / 200 ∧ |(14 : ℝ) / 6 - 233 / 100| ≤ 1 / 200 := by
  refine ⟨by norm_num, fun β b hβ h1 h2 => ?_⟩
  have hb : 0 < b := lt_trans (by positivity) h1
  refine ⟨?_, by linarith, by linarith, by rw [abs_le]; constructor <;> norm_num,
    by rw [abs_le]; constructor <;> norm_num⟩
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hb]
    push_cast
    linarith
  · rw [div_lt_iff₀ hb]
    push_cast
    linarith

/-- **Deposits and authorizers for full service, worked (Section 9.1).** With the inputs of Section 7 (`γ = 1/1000`,
`s = 1/100`, `ρ_A = 77/500`), the allotment `9·10⁻⁵`, `D = 1`, `ξ = 0` and `U = 0` (so `c = 1`), `A = a/(γ·ῑ(k))` with
`ῑ(k) = s + (1 − s)·ρ_A^k`. One authorizer leaves `A = 0.554 < c`, so no deposit gives full service
(`Veil.no_full_service`); with two, three and four, `J = ⌊A/D − c⌋` is `1`, `5` and `7`, so full service needs a
deposit above `β/2`, `β/6` and `β/8` (`Veil.full_service_iff`). -/
theorem worked_entry :
    (9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 1)) < 1 ∧
      |(9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 1)) - 554 / 1000| ≤ 5 / 10000 ∧
      ⌊(9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) - 1⌋ = 1 ∧
      ⌊(9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3)) - 1⌋ = 5 ∧
      ⌊(9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 4)) - 1⌋ = 7 := by
  refine ⟨by norm_num, by rw [abs_le]; constructor <;> norm_num, ?_, ?_, ?_⟩ <;>
    · rw [Int.floor_eq_iff]
      constructor <;> norm_num

/-! ## Section 9.4: holds, lifetimes, gambles, one floor -/

/-- The chain of an honest party's holds, a hold read per party, as at (a held party opens no new work and is not
referred again). State `0` is free; state `i ≥ 1` is the `i`-th round of a hold of `d ≥ 1` rounds. A free party is
referred, and held from the next round, with chance `p` (`ψ·π_H`); a held party is not referred again, and its hold ends
after `d` rounds. -/
def holdStep (d : ℕ) (p : ℝ) (i j : Fin (d + 1)) : ℝ :=
  if (i : ℕ) = 0 then (if (j : ℕ) = 0 then 1 - p else if (j : ℕ) = 1 then p else 0)
  else if (i : ℕ) = d then (if (j : ℕ) = 0 then 1 else 0)
  else (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)

/-- (helper) A sum over `Fin (d + 1)` of `a` at `0` and `c` elsewhere is `a + d·c`. -/
theorem sum_zero_else (d : ℕ) (a c : ℝ) :
    ∑ i : Fin (d + 1), (if (i : ℕ) = 0 then a else c) = a + d * c := by
  rw [Fin.sum_univ_succ]
  simp

/-- (helper) The mass entering the free state: what stays, and what leaves the last round of a hold. -/
theorem holdStep_col_zero (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (x : Fin (d + 1) → ℝ) (j : Fin (d + 1)) (hj : (j : ℕ) = 0) :
    ∑ i, x i * holdStep d p i j = x 0 * (1 - p) + x (Fin.last d) := by
  have hd0 : d ≠ 0 := by omega
  have hne : (0 : Fin (d + 1)) ≠ Fin.last d := by
    intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_last] at h'
    exact hd0 h'.symm
  rw [Fintype.sum_eq_add (0 : Fin (d + 1)) (Fin.last d) hne]
  · simp [holdStep, hj, hd0]
  · rintro i ⟨hi0, hid⟩
    have h1 : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
    have h2 : (i : ℕ) ≠ d := fun h => hid (Fin.ext (by rw [Fin.val_last]; exact h))
    simp [holdStep, h1, h2, hj]

/-- (helper) The mass entering the first round of a hold: the referred share of the free state. -/
theorem holdStep_col_one (d : ℕ) (p : ℝ) (x : Fin (d + 1) → ℝ) (j : Fin (d + 1)) (hj : (j : ℕ) = 1) :
    ∑ i, x i * holdStep d p i j = x 0 * p := by
  rw [Fintype.sum_eq_single (0 : Fin (d + 1))]
  · simp [holdStep, hj]
  · intro i hi
    have h1 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have hj0 : (j : ℕ) ≠ 0 := by omega
    unfold holdStep
    rw [if_neg h1]
    by_cases h2 : (i : ℕ) = d
    · rw [if_pos h2, if_neg hj0, mul_zero]
    · rw [if_neg h2, if_neg (by omega), mul_zero]

/-- (helper) The mass entering a later round of a hold: all of the round before. -/
theorem holdStep_col_succ (d : ℕ) (p : ℝ) (x : Fin (d + 1) → ℝ) (m : ℕ) (hm : m + 1 + 1 < d + 1) :
    ∑ i, x i * holdStep d p i ⟨m + 1 + 1, hm⟩ = x ⟨m + 1, by omega⟩ := by
  rw [Fintype.sum_eq_single (⟨m + 1, by omega⟩ : Fin (d + 1))]
  · have h2 : m + 1 ≠ d := by omega
    simp [holdStep, h2]
  · intro i hi
    have h0 : (i : ℕ) ≠ m + 1 := fun h => hi (Fin.ext h)
    have hj0 : ((⟨m + 1 + 1, hm⟩ : Fin (d + 1)) : ℕ) ≠ 0 := Nat.succ_ne_zero (m + 1)
    have hj1 : ((⟨m + 1 + 1, hm⟩ : Fin (d + 1)) : ℕ) ≠ 1 := by
      show m + 1 + 1 ≠ 1
      omega
    unfold holdStep
    by_cases h1 : (i : ℕ) = 0
    · rw [if_pos h1, if_neg hj0, if_neg hj1, mul_zero]
    · rw [if_neg h1]
      by_cases h2 : (i : ℕ) = d
      · rw [if_pos h2, if_neg hj0, mul_zero]
      · have h3 : ¬ (((⟨m + 1 + 1, hm⟩ : Fin (d + 1)) : ℕ) = (i : ℕ) + 1) := by
          show ¬ (m + 1 + 1 = (i : ℕ) + 1)
          omega
        rw [if_neg h2, if_neg h3, mul_zero]

/-- (helper) Under stationarity every state of a hold carries `p` times the mass of the free state. -/
theorem hold_tail (d : ℕ) (p : ℝ) (x : Fin (d + 1) → ℝ) (hstat : ∀ j, ∑ i, x i * holdStep d p i j = x j)
    (i : Fin (d + 1)) : x i = if (i : ℕ) = 0 then x 0 else x 0 * p := by
  have hx : ∀ m : ℕ, ∀ hm : m + 1 < d + 1, x ⟨m + 1, hm⟩ = x 0 * p := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact (hstat ⟨0 + 1, hm⟩).symm.trans (holdStep_col_one d p x ⟨0 + 1, hm⟩ rfl)
    | succ m ih =>
      intro hm
      refine (hstat ⟨m + 1 + 1, hm⟩).symm.trans ?_
      rw [holdStep_col_succ d p x m hm]
      exact ih (by omega)
  by_cases hi : (i : ℕ) = 0
  · rw [if_pos hi]
    have e : i = 0 := Fin.ext hi
    rw [e]
  · rw [if_neg hi]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hlt : m + 1 < d + 1 := by
      have := i.isLt
      omega
    have e : i = ⟨m + 1, hlt⟩ := Fin.ext hm
    rw [e]
    exact hx m hlt

/-- (helper) Under stationarity and total mass `1`, the free state's mass times `1 + d·p` is `1`. -/
theorem hold_free (d : ℕ) (p : ℝ) (x : Fin (d + 1) → ℝ) (hsum : ∑ i, x i = 1)
    (hstat : ∀ j, ∑ i, x i * holdStep d p i j = x j) : x 0 * (1 + d * p) = 1 := by
  have e : ∑ i, x i = x 0 + d * (x 0 * p) := by
    rw [Finset.sum_congr rfl (fun i _ => hold_tail d p x hstat i)]
    exact sum_zero_else d (x 0) (x 0 * p)
  rw [hsum] at e
  linarith

/-- **The share of rounds held: the chain's stationary law (Section 9.4, "The hold at referral").** A held party opens no
new work, so where referrals arise only from new work it is not referred again while held. For `d ≥ 1` and a
chance `p ∈ [0, 1]`, the chain has exactly one stationary law: `1/(1 + d·p)` on the free state and `p/(1 + d·p)` on
each state of a hold. -/
theorem hold_stationary_iff (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin (d + 1) → ℝ) :
    ((∑ i, x i = 1) ∧ ∀ j, ∑ i, x i * holdStep d p i j = x j) ↔
      x = fun i : Fin (d + 1) => if (i : ℕ) = 0 then 1 / (1 + d * p) else p / (1 + d * p) := by
  clear hp1
  have hd0 : d ≠ 0 := by omega
  have hden : (1 : ℝ) + d * p ≠ 0 := by
    have h1 : (0 : ℝ) ≤ d * p := mul_nonneg (Nat.cast_nonneg d) hp0
    linarith
  constructor
  · rintro ⟨hsum, hstat⟩
    have h0 := hold_free d p x hsum hstat
    have hx0 : x 0 = 1 / (1 + d * p) := by
      rw [eq_div_iff hden]
      exact h0
    funext i
    rw [hold_tail d p x hstat i, hx0]
    by_cases hi : (i : ℕ) = 0
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi]
      ring
  · intro hxdef
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (1 + d * p) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = p / (1 + d * p) := ⟨_, rfl⟩
    rw [← ha, ← hc] at hxdef
    have hac : c = a * p := by
      rw [ha, hc]
      ring
    have ha1 : a + d * c = 1 := by
      rw [ha, hc]
      field_simp
    have hxi : ∀ i : Fin (d + 1), x i = if (i : ℕ) = 0 then a else c := fun i => by rw [hxdef]
    have e0 : ((0 : Fin (d + 1)) : ℕ) = 0 := rfl
    have eL : ((Fin.last d : Fin (d + 1)) : ℕ) ≠ 0 := by
      rw [Fin.val_last]
      exact hd0
    refine ⟨?_, fun j => ?_⟩
    · rw [Finset.sum_congr rfl (fun i _ => hxi i), sum_zero_else]
      exact ha1
    · by_cases hj0 : (j : ℕ) = 0
      · rw [holdStep_col_zero d hd p x j hj0, hxi 0, hxi (Fin.last d), hxi j, if_pos e0, if_neg eL, if_pos hj0,
          hac]
        ring
      · by_cases hj1 : (j : ℕ) = 1
        · rw [holdStep_col_one d p x j hj1, hxi 0, hxi j, if_pos e0, if_neg hj0, hac]
        · obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 + 1 := ⟨(j : ℕ) - 2, by omega⟩
          have hmlt : m + 1 + 1 < d + 1 := by
            have := j.isLt
            omega
          have ej : j = ⟨m + 1 + 1, hmlt⟩ := Fin.ext hm
          have e1 : ((⟨m + 1, by omega⟩ : Fin (d + 1)) : ℕ) ≠ 0 := Nat.succ_ne_zero m
          have e2 : ((⟨m + 1 + 1, hmlt⟩ : Fin (d + 1)) : ℕ) ≠ 0 := Nat.succ_ne_zero (m + 1)
          rw [ej, holdStep_col_succ d p x m hmlt, hxi ⟨m + 1, by omega⟩, hxi ⟨m + 1 + 1, hmlt⟩, if_neg e1, if_neg e2]

/-- **The share of rounds held (Section 9.4, "The hold at referral").** Where referrals arise only from new work,
so that a held party is not referred again while held: under the stationary law the party is held in
the share `d·p/(1 + d·p)` of rounds. -/
theorem hold_share (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin (d + 1) → ℝ)
    (hsum : ∑ i, x i = 1) (hstat : ∀ j, ∑ i, x i * holdStep d p i j = x j) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => (i : ℕ) ≠ 0), x i = d * p / (1 + d * p) := by
  clear hd hp0 hp1
  have h0 := hold_free d p x hsum hstat
  have hden : (1 : ℝ) + d * p ≠ 0 := by
    intro h
    rw [h, mul_zero] at h0
    exact zero_ne_one h0
  have hx0 : x 0 = 1 / (1 + d * p) := by
    rw [eq_div_iff hden]
    exact h0
  rw [Finset.sum_filter]
  have e : ∀ i : Fin (d + 1), (if (i : ℕ) ≠ 0 then x i else 0) = if (i : ℕ) = 0 then 0 else x 0 * p := by
    intro i
    rw [hold_tail d p x hstat i]
    by_cases hi : (i : ℕ) = 0
    · simp [hi]
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => e i), sum_zero_else, hx0]
  field_simp
  ring

/-- **The share held, worked (Section 9.4).** Where referrals arise only from new work, so
that a held party is not referred again while held. At `k = 2` authorizers, with the adversary's share `q̄ = 6/100`, honest
wrongful refusal `f = 1/100`, adversarial seats refusing every honest request (`f_A = q̄ + (1 − q̄)·f`), a request
refused with chance `ψ = 1 − (1 − f_A)²` and trials of five rounds: with every refusal referred (`π_H = 1`) the share
held is `0.40`; with referral that reads evidence (`π_H = 1/100`), `0.007`. -/
theorem worked_hold_share (ψ : ℝ) (hψ : ψ = 1 - (1 - (6 / 100 + (1 - 6 / 100) * (1 / 100))) ^ 2) :
    |5 * (ψ * 1) / (1 + 5 * (ψ * 1)) - 40 / 100| ≤ 5 / 1000 ∧
      |5 * (ψ * (1 / 100)) / (1 + 5 * (ψ * (1 / 100))) - 7 / 1000| ≤ 5 / 10000 := by
  subst hψ
  constructor <;> rw [abs_le] <;> constructor <;> norm_num

/-- **Holds and the eligible pool, worked (Section 9.4, after Proposition 9.6).** With `A = 6` adversarial seats of
`N' = 100` and `k = 2`, the per-draw bound `A/(N' − h − k + 1)` is `2/33`, `6/89`, `3/26` and `2/13` with `0`, `10`,
`47` and `60` honest seats held. With `N = 100`, `Q = 67` and a coalition of `32`: two silent honest seats let it block
every entry (`N − Q + 1 − 2 ≤ 32`); a quorum recomputed as two thirds of the `95` seats left, `⌈190/3⌉ = 64`, has the
harmful level `32`; and of `90` seats left, `Q = 60`, two conflicting entries pass from `2·60 − 90 = 30`. -/
theorem worked_hold_pool :
    (6 : ℝ) / (100 - 0 - 2 + 1) = 2 / 33 ∧ (6 : ℝ) / (100 - 10 - 2 + 1) = 6 / 89 ∧
      (6 : ℝ) / (100 - 47 - 2 + 1) = 3 / 26 ∧ (6 : ℝ) / (100 - 60 - 2 + 1) = 2 / 13 ∧
      100 - 67 + 1 - 2 ≤ 32 ∧ (2 * 95 + 2) / 3 = 64 ∧ harmfulLevel 95 64 = 32 ∧
      (2 * 90 + 2) / 3 = 60 ∧ 2 * 60 - 90 = 30 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    by norm_num⟩
  unfold harmfulLevel
  norm_num

/-- **No fixed lifetime, worked (Section 9.4).** In the round of Section 10 (`Veil.Worked.worked_round_cap`:
`c = γ·ῑ(2)`, `a = 9·10⁻⁵`, `m = 6`, `n = 100`, records `10⁻⁷` for 90 parties and `10⁻⁵` for 10, the no-record bound
`u₀ = 10⁻⁵`), a lifetime that keeps half the parties without a record makes the common cap
`a/(c·m + 100·(u₀ + 10⁻⁷)/2)`, `0.128`; a lifetime of `100` rounds sends one newcomer a round through the room,
charged at `c + u₀`, and every position is `a/(c·m + U + (c + u₀))`, `0.255` (each to three decimals). -/
theorem worked_lifetime (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * 6 + 100 * ((1 / 10 ^ 5 + 1 / 10 ^ 7) / 2)) - 128 / 1000| ≤ 5 / 10000 ∧
      |a / (c * 6 + U + 1 * (c + 1 / 10 ^ 5)) - 255 / 1000| ≤ 5 / 10000 := by
  subst hc hU ha
  constructor <;> rw [abs_le] <;> constructor <;> norm_num

/-- **A route no check sees, worked (Section 9.4, after Proposition 9.9).** With `p̄_c = 0`, at the exit pay `6`, a
route paying `10` with `p_w = 3/10` that leaves the exit's value when it fails beats honesty by
`p_w·(Ḡ − X) = 6/5`. -/
theorem worked_unseen_route : (3 / 10 : ℝ) * (10 - 6) = 6 / 5 := by
  norm_num

/-- **One floor, counted once (Section 9.4).** If each of `n` other projects backed by the same deposit is charged
independently, project `i` with chance `p i`, the floor is still there for this project's charge only when none of
them is charged, which has chance `∏ (1 − p i)`. -/
theorem floor_still_there {n : ℕ} (p : Fin n → ℝ) :
    ∑ ω : Fin n → Bool, bernWeight p ω * (if ∀ i, ω i = false then 1 else 0) = ∏ i, (1 - p i) := by
  exact sum_bern_none p

/-- **One floor, counted once, worked (Section 9.4).** With `99` other projects each charged with chance `1/10`, the
floor is still there with chance `0.9^99`, `3.0·10⁻⁵` to two digits. -/
theorem worked_floor_shared : |(9 / 10 : ℝ) ^ 99 - 3 / 10 ^ 5| ≤ 5 / 10 ^ 7 := by
  rw [abs_le]
  constructor <;> norm_num

/-! ## Proposition 9.10: reports -/

/-- **Proposition 9.10(a), reports.** A confirmed defect costs its party `S` when found otherwise, which happens with
chance `pv` while `S` can still be taken; a report costs the reporter `r` instead; making the defect gains `g`. The
options are not making it (worth `0`), making and concealing it (`g − pv·S`) and making and reporting it (`g − r`).
Reporting beats concealing, and not making beats making and reporting, exactly when `g < r < pv·S`. -/
theorem report_window_iff (g r pv S : ℝ) :
    (g - pv * S < g - r ∧ g - r < 0) ↔ (g < r ∧ r < pv * S) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Proposition 9.10(a), the window is open.** Some report cost `r` meets the condition exactly when `g < pv·S`. -/
theorem report_window_nonempty_iff (g pv S : ℝ) : (∃ r, g < r ∧ r < pv * S) ↔ g < pv * S := by
  constructor
  · rintro ⟨r, h1, h2⟩
    linarith
  · intro h
    exact ⟨(g + pv * S) / 2, by linarith, by linarith⟩

/-- **Proposition 9.10(a), the chance is a lower bound.** If the defect is in fact found otherwise with chance
`p ≥ pv` and `S ≥ 0`, a report cost below `pv·S` is below the expected loss of concealing, `p·S`. -/
theorem report_beats_concealing_of_le (r pv p S : ℝ) (hp : pv ≤ p) (hS : 0 ≤ S) (hr : r < pv * S) : r < p * S := by
  have h1 := mul_le_mul_of_nonneg_right hp hS
  linarith

/-- **Proposition 9.10(a), a reward for reporting one's own fault.** A reward `B ≥ 0` paid with the report turns the
value of making and reporting into `g + B − r`. Reporting then beats concealing, and not making beats making and
reporting, exactly when `g + B < r < pv·S + B`: the least report cost that deters making the defect rises by `B`. -/
theorem report_reward_window_iff (g r pv S B : ℝ) :
    (g - pv * S < g + B - r ∧ g + B - r < 0) ↔ (g + B < r ∧ r < pv * S + B) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Proposition 9.10(a), a reward raises the window's lower end.** Every report cost that deters making the defect
under a reward `B ≥ 0` deters it without one, and with `B > 0` and `g < pv·S` some report cost in the window without a
reward no longer deters making the defect with one. -/
theorem report_reward_raises_floor (g pv S B : ℝ) (hB : 0 ≤ B) :
    (∀ r, g + B - r < 0 → g - r < 0) ∧
      (0 < B → g < pv * S → ∃ r, (g < r ∧ r < pv * S) ∧ ¬ (g + B - r < 0)) := by
  refine ⟨fun r h => by linarith, fun _ hg => ?_⟩
  by_cases hc : g + B < pv * S
  · exact ⟨g + B, ⟨by linarith, hc⟩, by linarith⟩
  · push_neg at hc
    exact ⟨(g + pv * S) / 2, ⟨by linarith, by linarith⟩, by linarith⟩

/-- **Proposition 9.10(b), only the first report lowers a loss.** For two parties answerable for one defect and
weighing their losses jointly, concealing (expected joint loss `2·pv·S`) beats a report by one of them (`r + S`)
exactly when `pv < (r + S)/(2S)`. -/
theorem first_report_conceal_iff (pv r S : ℝ) (hS : 0 < S) :
    2 * (pv * S) < r + S ↔ pv < (r + S) / (2 * S) := by
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * S)]
  constructor <;> intro h <;> linarith

/-- **Proposition 9.10(b), the threshold exceeds one half.** For `r > 0` and `S > 0`, `(r + S)/(2S) > 1/2`. -/
theorem first_report_threshold (r S : ℝ) (hr : 0 < r) (hS : 0 < S) : 1 / 2 < (r + S) / (2 * S) := by
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * S)]
  linarith

/-- **Proposition 9.10(b), every party may join.** If each answerable party that joins the report within its window
pays `r`, the pair pays `2r` against `2·pv·S`, and making the defect gains it `2g` against `2r`: the pair meets the
condition of (a) exactly when one party does. -/
theorem joint_report_window_iff (g r pv S : ℝ) :
    (2 * r < 2 * (pv * S) ∧ 2 * g < 2 * r) ↔ (g < r ∧ r < pv * S) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Proposition 9.10(c), after a report.** After a report costing `r` the party can still lose `Z − r`, and
Proposition 9.8 (`Veil.gamble_iff`) applies with `Z − r` for `Z`: a route that succeeds unseen with chance `pw` and
pays `G`, is caught with chance `pc` and loses `min P (Z − r)`, and otherwise leaves `F`, is worth more than the
honest route, worth `A`, exactly when `pc·min P (Z − r) < pw·G + (1 − pw − pc)·F − A`. -/
theorem report_gamble_iff (pw pc G F A Z P r : ℝ) :
    A + (Z - r) < pw * (G + (Z - r)) + (1 - pw - pc) * (F + (Z - r)) + pc * ((Z - r) - min P (Z - r)) ↔
      pc * min P (Z - r) < pw * G + (1 - pw - pc) * F - A := by
  constructor <;> intro h <;> linarith

/-- **Proposition 9.10(c), a report never closes the region of gambles.** With `pc ≥ 0` and a report cost `r ≥ 0`, a
route that beats honesty before the report (`pc·min P Z < Ψ`) beats it after. -/
theorem report_widens_gamble (pc P Z r Ψ : ℝ) (hpc : 0 ≤ pc) (hr : 0 ≤ r) (h : pc * min P Z < Ψ) :
    pc * min P (Z - r) < Ψ := by
  have h1 : min P (Z - r) ≤ min P Z := min_le_min (le_refl P) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 hpc
  linarith

/-- **Reports, worked (Section 9.4, after Proposition 9.10).** On Section 9.4's example, `S = 15`. If making a defect
gains `2`, a report cost works only if `pv > 2/15`; under a rule in which only the first report counts, a pair
answerable for one defect conceals whenever `pv < (3 + 15)/30 = 0.6` at `r = 3` and `pv < (6 + 15)/30 = 0.7` at
`r = 6`; after a report costing `1`, `14` remains, and the route of that example (`Ψ = 3`, `p_c = 1/5`) gains
`3 − 14/5 = 1/5`. -/
theorem worked_reports :
    (∀ pv : ℝ, (2 : ℝ) < pv * 15 ↔ 2 / 15 < pv) ∧ ((3 : ℝ) + 15) / (2 * 15) = 3 / 5 ∧
      ((6 : ℝ) + 15) / (2 * 15) = 7 / 10 ∧ (3 : ℝ) - 1 / 5 * min 15 (15 - 1) = 1 / 5 := by
  refine ⟨fun pv => ?_, by norm_num, by norm_num, ?_⟩
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 15)]
  · rw [min_eq_right (by norm_num)]
    norm_num

end

end Veil.Reports
