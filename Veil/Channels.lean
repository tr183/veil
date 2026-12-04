/-
veil: how much a count, a template or a gate lets through (Sections 10 and 11). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Channels_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Mathlib v4.36.0 has no Shannon entropy, so this module defines it for finite laws, in bits, from mathlib's
`Real.negMulLog` (`x ↦ −x·log x`): `bits q = Σ_y −q y·log₂ q y`, and the information a message `Y` carries about a
secret `S` with joint law `P` is `I(S; Y) = H(S) + H(Y) − H(S, Y)`. The paper's "carries at most `log₂ C` bits" is read
as this mutual information.
-/
import Mathlib

open scoped BigOperators

namespace Veil.Channels

noncomputable section

/-- Shannon entropy in bits of a finite law `q`. -/
def bits {β : Type} [Fintype β] (q : β → ℝ) : ℝ :=
  ∑ y, Real.negMulLog (q y) / Real.log 2

/-- The information, in bits, that the message carries about the secret under the joint law `P s y`:
`H(S) + H(Y) − H(S, Y)`. -/
def info {σ β : Type} [Fintype σ] [Fintype β] (P : σ → β → ℝ) : ℝ :=
  bits (fun s => ∑ y, P s y) + bits (fun y => ∑ s, P s y) - bits (fun sy : σ × β => P sy.1 sy.2)

/-- (helper) For nonnegative terms, `negMulLog (Σ_y f y) ≤ Σ_y negMulLog (f y)`: each `f y ≤ Σ f`, so
`log (f y) ≤ log (Σ f)`. -/
theorem negMulLog_sum_le {β : Type} [Fintype β] (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) :
    Real.negMulLog (∑ y, f y) ≤ ∑ y, Real.negMulLog (f y) := by
  have hT : ∀ y, f y ≤ ∑ z, f z := fun y =>
    Finset.single_le_sum (f := f) (fun z _ => hf z) (Finset.mem_univ y)
  have key : ∀ y, -(f y * Real.log (∑ z, f z)) ≤ Real.negMulLog (f y) := by
    intro y
    rcases (hf y).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp [Real.negMulLog]
    · have hlog : Real.log (f y) ≤ Real.log (∑ z, f z) := Real.log_le_log hpos (hT y)
      have hm := mul_le_mul_of_nonneg_left hlog hpos.le
      unfold Real.negMulLog
      linarith
  have e : Real.negMulLog (∑ y, f y) = ∑ y, -(f y * Real.log (∑ z, f z)) := by
    unfold Real.negMulLog
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  rw [e]
  exact Finset.sum_le_sum fun y _ => key y

/-- (helper) A law on `β` has entropy (in nats) at most `log (card β)`: `−q log q − q log N ≤ 1/N − q` for each
point, from `log x ≤ x − 1`. -/
theorem entropy_le_log_card {β : Type} [Fintype β] (q : β → ℝ) (hq : ∀ y, 0 ≤ q y)
    (h1 : ∑ y, q y = 1) : ∑ y, Real.negMulLog (q y) ≤ Real.log (Fintype.card β) := by
  have hne : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ∑ y, q y = 0 := by simp
    linarith
  have hN : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have key : ∀ y, Real.negMulLog (q y) ≤
      q y * Real.log (Fintype.card β) + (1 / (Fintype.card β : ℝ) - q y) := by
    intro y
    rcases (hq y).eq_or_lt with h0 | hpos
    · rw [← h0]
      have h3 : (0 : ℝ) ≤ 1 / (Fintype.card β : ℝ) := by positivity
      simp only [Real.negMulLog, neg_zero, zero_mul, sub_zero, zero_add]
      exact h3
    · have hx : 0 < 1 / ((Fintype.card β : ℝ) * q y) := by positivity
      have hl := Real.log_le_sub_one_of_pos hx
      have e : Real.log (1 / ((Fintype.card β : ℝ) * q y)) =
          -(Real.log (Fintype.card β) + Real.log (q y)) := by
        rw [one_div, Real.log_inv, Real.log_mul hN.ne' hpos.ne']
      rw [e] at hl
      have hm := mul_le_mul_of_nonneg_left hl hpos.le
      have e2 : q y * (1 / ((Fintype.card β : ℝ) * q y) - 1) = 1 / (Fintype.card β : ℝ) - q y := by
        field_simp
      rw [e2] at hm
      unfold Real.negMulLog
      linarith
  have hsum : ∑ y, (q y * Real.log (Fintype.card β) + (1 / (Fintype.card β : ℝ) - q y)) =
      Real.log (Fintype.card β) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, h1, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN.ne']
    ring
  rw [← hsum]
  exact Finset.sum_le_sum fun y _ => key y

/-- **A channel of at most `C` values carries at most `log₂ C` bits (Section 11).** Whatever the joint law of a secret
and a message, if the message takes values in a set of at most `C` elements its readers can tell apart, it carries at
most `log₂ C` bits about the secret. -/
theorem info_le_log_card {σ β : Type} [Fintype σ] [Fintype β] (P : σ → β → ℝ) (C : ℕ)
    (hP0 : ∀ s y, 0 ≤ P s y) (hP1 : ∑ s, ∑ y, P s y = 1) (hC : Fintype.card β ≤ C) :
    info P ≤ Real.logb 2 C := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ∑ s, ∑ y, P s y = 0 := by simp
    linarith
  have hcard : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hS : bits (fun s => ∑ y, P s y) ≤ bits (fun sy : σ × β => P sy.1 sy.2) := by
    unfold bits
    rw [← Finset.sum_div, ← Finset.sum_div, Fintype.sum_prod_type]
    apply div_le_div_of_nonneg_right _ hl2.le
    exact Finset.sum_le_sum fun s _ => negMulLog_sum_le (fun y => P s y) (fun y => hP0 s y)
  have hY : bits (fun y => ∑ s, P s y) ≤ Real.logb 2 C := by
    unfold bits
    rw [← Finset.sum_div, ← Real.log_div_log]
    apply div_le_div_of_nonneg_right _ hl2.le
    have h1 : ∑ y, ∑ s, P s y = 1 := by
      rw [Finset.sum_comm]
      exact hP1
    refine (entropy_le_log_card _ (fun y => Finset.sum_nonneg fun s _ => hP0 s y) h1).trans ?_
    exact Real.log_le_log hcard (by exact_mod_cast hC)
  unfold info
  linarith

/-- **A count over `n` items tells at most `log₂(n + 1)` bits (Section 10).** Whatever law the items planted among `n`
follow, a count of passes (a value in `0, …, n`) carries at most `log₂(n + 1)` bits about which were planted. -/
theorem count_info_le (n : ℕ) (P : (Fin n → Bool) → Fin (n + 1) → ℝ) (hP0 : ∀ s y, 0 ≤ P s y)
    (hP1 : ∑ s, ∑ y, P s y = 1) :
    info P ≤ Real.logb 2 (n + 1) := by
  have h := info_le_log_card P (n + 1) hP0 hP1 (by simp)
  push_cast at h
  exact h

/-- (helper) `2^n` points of weight `2^{-n}` have `n` bits. -/
theorem bits_const (n : ℕ) :
    ∑ _s : Fin n → Bool, Real.negMulLog ((1 : ℝ) / 2 ^ n) / Real.log 2 = n := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have e : Real.negMulLog ((1 : ℝ) / 2 ^ n) = (1 / 2 ^ n) * (n * Real.log 2) := by
    unfold Real.negMulLog
    rw [one_div, Real.log_inv, Real.log_pow]
    ring
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, e]
  push_cast
  field_simp

/-- **Item by item, `n` bits (Section 10).** With the planted set uniform over all `2^n` subsets and the feedback
reporting every item, the feedback carries exactly `n` bits. -/
theorem itemwise_info (n : ℕ) :
    info (fun s y : Fin n → Bool => if s = y then (1 : ℝ) / 2 ^ n else 0) = n := by
  have hS : ∀ s : Fin n → Bool, ∑ y, (if s = y then (1 : ℝ) / 2 ^ n else 0) = 1 / 2 ^ n := fun s => by simp
  have hY : ∀ y : Fin n → Bool, ∑ s, (if s = y then (1 : ℝ) / 2 ^ n else 0) = 1 / 2 ^ n := fun y => by simp
  have hJ : ∀ s : Fin n → Bool,
      ∑ y, Real.negMulLog (if s = y then (1 : ℝ) / 2 ^ n else 0) / Real.log 2 =
        Real.negMulLog ((1 : ℝ) / 2 ^ n) / Real.log 2 := by
    intro s
    rw [Finset.sum_eq_single s]
    · simp
    · intro y _ hys
      simp [Ne.symm hys]
    · intro h
      exact absurd (Finset.mem_univ s) h
  unfold info bits
  rw [Fintype.sum_prod_type]
  simp only [hS, hY, hJ]
  rw [bits_const]
  ring

/-- What the recipient of a typed channel receives: some number `j ≤ n_r` of records, each giving every one of the
`m_f` fields of the template, in the template's order, one of `V` values (an absent value read as zero). -/
abbrev Filing (nr mf V : ℕ) := Σ j : Fin (nr + 1), Fin j → Fin mf → Fin V

/-- **The typed channel's count (Section 11).** For `V ≥ 1`, there are at most `(n_r + 1)·V^{m_f·n_r}` filings a
recipient can tell apart. -/
theorem filing_card_le (nr mf V : ℕ) (hV : 1 ≤ V) :
    Fintype.card (Filing nr mf V) ≤ (nr + 1) * V ^ (mf * nr) := by
  have h : ∀ j : Fin (nr + 1), Fintype.card (Fin j → Fin mf → Fin V) ≤ V ^ (mf * nr) := by
    intro j
    have e : Fintype.card (Fin j → Fin mf → Fin V) = (V ^ mf) ^ (j : ℕ) := by simp
    rw [e, ← pow_mul]
    exact Nat.pow_le_pow_right hV (Nat.mul_le_mul_left mf (Nat.lt_succ_iff.mp j.isLt))
  have hsum : ∑ _j : Fin (nr + 1), V ^ (mf * nr) = (nr + 1) * V ^ (mf * nr) := by simp
  rw [← hsum]
  show Fintype.card (Σ j : Fin (nr + 1), Fin j → Fin mf → Fin V) ≤ _
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum fun j _ => h j

/-- **A typed channel carries at most `n_r·m_f·log₂ V + log₂(n_r + 1)` bits (Section 11).** Whatever the holder knows
and however it names or orders fields, what the recipient receives is a filing, so for `V ≥ 1` it carries at most
`n_r·m_f·log₂ V` bits in the values and `log₂(n_r + 1)` in how many records are filed. -/
theorem typed_channel_bits {σ : Type} [Fintype σ] (nr mf V : ℕ) (hV : 1 ≤ V) (P : σ → Filing nr mf V → ℝ)
    (hP0 : ∀ s y, 0 ≤ P s y) (hP1 : ∑ s, ∑ y, P s y = 1) :
    info P ≤ nr * mf * Real.logb 2 V + Real.logb 2 (nr + 1) := by
  have h := info_le_log_card P ((nr + 1) * V ^ (mf * nr)) hP0 hP1 (filing_card_le nr mf V hV)
  refine h.trans (le_of_eq ?_)
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have hn1 : ((nr : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [Real.logb_mul hn1 (pow_pos hV' _).ne', Real.logb_pow]
  push_cast
  ring

/-- **The typed channel, worked (Section 11).** Four fields of `10,000` values carry about `53` bits a record
(`4·log₂ 10⁴ = 53.15`); seven billion parameters at `16` bits take about `2.1 × 10⁹` records at that rate; and a key of
`256` bits takes five records: four records give at most `5·(10⁴)^{16} < 2^{256}` filings, five give
`(10⁴)^{20} ≥ 2^{256}` filings with five records alone. -/
theorem worked_typed_channel :
    |4 * Real.logb 2 (10 ^ 4) - 53| ≤ 1 / 2 ∧
      |7 * 10 ^ 9 * 16 / (4 * Real.logb 2 (10 ^ 4)) - 21 / 10 * 10 ^ 9| ≤ 5 * 10 ^ 7 ∧
      (4 + 1) * (10 ^ 4) ^ (4 * 4) < 2 ^ 256 ∧ 2 ^ 256 ≤ (10 ^ 4) ^ (4 * 5) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : (105 : ℝ) * Real.log 2 ≤ 32 * Real.log 10 := by
    have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 105 ≤ 10 ^ 32 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have hb : (32 : ℝ) * Real.log 10 ≤ 107 * Real.log 2 := by
    have h := Real.log_le_log (by positivity) (show (10 : ℝ) ^ 32 ≤ 2 ^ 107 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have hx : Real.logb 2 (10 ^ 4) = 4 * Real.log 10 / Real.log 2 := by
    rw [← Real.log_div_log, Real.log_pow]
    push_cast
    ring
  have hlo : (105 : ℝ) / 8 ≤ Real.logb 2 (10 ^ 4) := by
    rw [hx, le_div_iff₀ hl2]
    linarith
  have hhi : Real.logb 2 (10 ^ 4) ≤ 107 / 8 := by
    rw [hx, div_le_iff₀ hl2]
    linarith
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · generalize Real.logb 2 (10 ^ 4) = x at hlo hhi ⊢
    rw [abs_le]
    constructor <;> linarith
  · generalize Real.logb 2 (10 ^ 4) = x at hlo hhi ⊢
    have hpos : 0 < 4 * x := by linarith
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hpos]
      norm_num
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
      norm_num
      linarith

end

end Veil.Channels
