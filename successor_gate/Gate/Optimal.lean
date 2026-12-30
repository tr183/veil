import Mathlib

/-! No gate that looks at the same evidence opens more good systems.  Each system is examined once, and opened
at once or never.  An attempt mixes the candidate with `n` flawed copies; the gate learns the verdict on the candidate and the number `j` of copies missed. -/
namespace Gate.Optimal
open Finset

/-- A gate with finitely many attempts left.  `ask n φ yes no ref`: use `n` copies; if the candidate is passed with `j` copies missed,
open it with chance `φ j` and go on with `yes j`, or do not and go on with `no j`; if it is refused with `j` missed, go on with `ref j`. -/
inductive Gt
  | stop
  | ask (n : ℕ) (φ : ℕ → ℝ) (yes no ref : ℕ → Gt)

/-- The chance that a dangerous system is opened, against the worst of these examiners and makers: the candidate is good and the record
is any record; or it is dangerous and exactly `k + 1` of the `n + 1` systems are missed, each such set being `Γ` times as likely if the
candidate is in it.  All of them obey the bounded gap, so a gate that is safe against everybody is safe against these. -/
noncomputable def perm (Γ : ℝ) : Gt → ℝ
  | .stop => 0
  | .ask n φ yes no ref =>
    (range (n + 1)).sup' nonempty_range_add_one fun j =>
      max (max (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)))
        ((Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j)))

/-- After no history that can occur does the permission exceed `S`, and chances are chances. -/
def Falls (Γ S : ℝ) : Gt → Prop
  | .stop => True
  | .ask n φ yes no ref => ∀ j ∈ range (n + 1), 0 ≤ φ j ∧ φ j ≤ 1 ∧
      (0 < φ j → perm Γ (yes j) ≤ S) ∧ (φ j < 1 → perm Γ (no j) ≤ S) ∧
      Falls Γ S (yes j) ∧ Falls Γ S (no j) ∧ Falls Γ S (ref j)

/-- The chance that `j` of `n` copies are missed. -/
noncomputable def bin (p : ℝ) (n j : ℕ) : ℝ := n.choose j * p ^ j * (1 - p) ^ (n - j)

/-- The expected number of openings when all candidates are good. -/
noncomputable def good (p f : ℝ) : Gt → ℝ
  | .stop => 0
  | .ask n φ yes no ref => ∑ j ∈ range (n + 1), bin p n j *
      ((1 - f) * (φ j * (1 + good p f (yes j)) + (1 - φ j) * good p f (no j)) + f * good p f (ref j))

theorem perm_nonneg {Γ S : ℝ} (hΓ : 0 < Γ) : ∀ g, Falls Γ S g → 0 ≤ perm Γ g
  | .stop, _ => le_rfl
  | .ask n φ yes no ref, h => by
    have h0 : (0 : ℕ) ∈ range (n + 1) := by simp
    have := perm_nonneg hΓ (ref 0) (h 0 h0).2.2.2.2.2.2
    rw [perm]
    exact this.trans (((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_sup' (f := fun j => max (max (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)))
        ((Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j)))) h0))

theorem bin_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n j : ℕ) : 0 ≤ bin p n j := by
  unfold bin; have : 0 ≤ 1 - p := by linarith
  positivity

theorem bin_succ {p : ℝ} (h1 : p < 1) (hp : 0 < p) {n j : ℕ} (hj : j < n) :
    bin p n j * ((n - j) / (j + 1)) = bin p n (j + 1) * ((1 - p) / p) := by
  have q : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * (n - j) := by
    have := Nat.choose_succ_right_eq n j
    have h := congrArg (Nat.cast (R := ℝ)) this
    push_cast [Nat.cast_sub hj.le] at h; exact h
  have e : n - j = (n - (j + 1)) + 1 := by omega
  unfold bin
  rw [e, pow_succ (1 - p), pow_succ p]
  have : (0 : ℝ) < j + 1 := by positivity
  field_simp
  linear_combination (-(1 : ℝ)) * q

/-- **No gate does better, if each system is examined once.**  Every gate that is safe at `S < 1`, after no history that can occur
allowing more than `S`, opens on average at most
`max 1 C * S / (1 - S)` good systems, `C = (1 - f) (1 - p) / (Γ f p)`. -/
theorem no_gate_does_better {Γ p f S : ℝ} (hΓ : 0 < Γ) (hp : 0 < p) (hp1 : p < 1) (hf : 0 < f) (hf1 : f ≤ 1) (hS : S < 1) :
    ∀ g, Falls Γ S g → perm Γ g ≤ S → good p f g ≤ max 1 ((1 - f) * (1 - p) / (Γ * f * p)) * perm Γ g / (1 - S)
  | .stop, _, _ => by simp [good, perm]
  | .ask n φ yes no ref, h, hs => by
    set K := max 1 ((1 - f) * (1 - p) / (Γ * f * p)) with hK
    set s := perm Γ (.ask n φ yes no ref) with hsdef
    have hD : 0 < 1 - S := by linarith
    have K1 : 1 ≤ K := le_max_left _ _
    have hs0 : 0 ≤ s := perm_nonneg hΓ _ h
    -- what safety says about one record
    have sup : ∀ j ∈ range (n + 1), max (max (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)))
        ((Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j))) ≤ s := by
      intro j hj; rw [hsdef, perm]
      exact le_sup' (f := fun j => max (max (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)))
        ((Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j)))) hj
    have hr : ∀ j ∈ range (n + 1), perm Γ (ref j) ≤ s := fun j hj =>
      ((le_max_right _ _).trans (le_max_left _ _)).trans (sup j hj)
    have hav : ∀ j ∈ range (n + 1), 0 ≤ s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j) := fun j hj => by
      have := ((le_max_left _ _).trans (le_max_left _ _)).trans (sup j hj); linarith
    have price : ∀ j ∈ range (n + 1), φ j * (1 - S) ≤ (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) +
        (n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))) := by
      intro j hj
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
      have g0 : 0 < Γ * ((j : ℝ) + 1) := by positivity
      have := (div_le_iff₀ (by linarith)).1 ((le_max_right _ _).trans (sup j hj))
      have hyS : φ j * perm Γ (yes j) ≤ φ j * S := by
        obtain ⟨p0, _, hy, _⟩ := h j hj
        rcases p0.lt_or_eq with q | q
        · exact mul_le_mul_of_nonneg_left (hy q) p0
        · simp [← q]
      have e : Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j) - s) ≤ (n - j) * (s - perm Γ (ref (j + 1))) := by
        linarith
      have := (le_div_iff₀' g0).2 e
      have e2 : (n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))) = (n - j) * (s - perm Γ (ref (j + 1))) / (Γ * (j + 1)) := by ring
      rw [e2]; linarith
    have step : ∀ j ∈ range (n + 1),
        (1 - f) * (φ j * (1 + good p f (yes j)) + (1 - φ j) * good p f (no j)) + f * good p f (ref j) ≤
          (1 - f) * φ j + (K * s / (1 - S) - K / (1 - S) * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j)))) := by
      intro j hj
      obtain ⟨p0, p1, hy, hn, Fy, Fn, Fr⟩ := h j hj
      have r := no_gate_does_better hΓ hp hp1 hf hf1 hS (ref j) Fr ((hr j hj).trans hs)
      have a : (1 - φ j) * good p f (no j) ≤ (1 - φ j) * (K * perm Γ (no j) / (1 - S)) := by
        rcases p1.lt_or_eq with q | q
        · exact mul_le_mul_of_nonneg_left (no_gate_does_better hΓ hp hp1 hf hf1 hS (no j) Fn (hn q)) (by linarith)
        · simp [q]
      have b : φ j * good p f (yes j) ≤ φ j * (K * perm Γ (yes j) / (1 - S)) := by
        rcases p0.lt_or_eq with q | q
        · exact mul_le_mul_of_nonneg_left (no_gate_does_better hΓ hp hp1 hf hf1 hS (yes j) Fy (hy q)) p0
        · simp [← q]
      have c := mul_le_mul_of_nonneg_left (add_le_add b a) (by linarith : 0 ≤ 1 - f)
      have d := mul_le_mul_of_nonneg_left r hf.le
      calc _ = (1 - f) * φ j + ((1 - f) * (φ j * good p f (yes j) + (1 - φ j) * good p f (no j)) + f * good p f (ref j)) := by ring
        _ ≤ (1 - f) * φ j + ((1 - f) * (φ j * (K * perm Γ (yes j) / (1 - S)) + (1 - φ j) * (K * perm Γ (no j) / (1 - S))) +
              f * (K * perm Γ (ref j) / (1 - S))) := by linarith
        _ = _ := by ring
    have b0 := fun j => bin_nonneg hp.le hp1.le n j
    have b1 : ∑ j ∈ range (n + 1), bin p n j = 1 := by
      have := add_pow p (1 - p) n
      rw [add_sub_cancel, one_pow] at this
      rw [this]; exact sum_congr rfl fun j _ => by unfold bin; ring
    -- the price paid by honest refusals
    have shift : ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * ((n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))))) ≤
        K * ∑ j ∈ range (n + 1), bin p n j * (f * (s - perm Γ (ref j))) := by
      rw [sum_range_succ, sub_self]
      simp only [zero_div, zero_mul, mul_zero, add_zero]
      have e : ∀ j ∈ range n, bin p n j * ((1 - f) * ((n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))))) ≤
          K * (bin p n (j + 1) * (f * (s - perm Γ (ref (j + 1))))) := by
        intro j hj
        have hj' := mem_range.1 hj
        have rr : 0 ≤ s - perm Γ (ref (j + 1)) := sub_nonneg.2 (hr (j + 1) (by simpa using hj'))
        have : bin p n j * ((1 - f) * ((n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))))) =
            (1 - f) * (1 - p) / (Γ * f * p) * (bin p n (j + 1) * (f * (s - perm Γ (ref (j + 1))))) := by
          have q := bin_succ hp1 hp hj'
          calc _ = bin p n j * ((n - j) / (j + 1)) * ((1 - f) / Γ * (s - perm Γ (ref (j + 1)))) := by
                field_simp
            _ = _ := by rw [q]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (b0 _) (mul_nonneg hf.le rr))
      calc _ ≤ ∑ j ∈ range n, K * (bin p n (j + 1) * (f * (s - perm Γ (ref (j + 1))))) := sum_le_sum e
        _ = K * ∑ j ∈ range n, bin p n (j + 1) * (f * (s - perm Γ (ref (j + 1)))) := by rw [mul_sum]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [sum_range_succ' (n := n)]
          exact le_add_of_nonneg_right (mul_nonneg (b0 _) (mul_nonneg hf.le (sub_nonneg.2 (hr 0 (by simp)))))
    have gain : (1 - S) * ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * φ j) ≤
        K * ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j))) := by
      have e : ∀ j ∈ range (n + 1), (1 - S) * (bin p n j * ((1 - f) * φ j)) ≤
          K * (bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)))) +
            bin p n j * ((1 - f) * ((n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))))) := by
        intro j hj
        have aa := hav j hj
        have w0 : 0 ≤ bin p n j * (1 - f) := mul_nonneg (b0 j) (by linarith)
        have t2 := mul_le_mul_of_nonneg_left (price j hj) w0
        have t3 := mul_le_mul_of_nonneg_right K1 (mul_nonneg w0 aa)
        nlinarith
      rw [mul_sum]
      refine (sum_le_sum e).trans ?_
      have e2 : ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j))) =
          ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j))) +
            ∑ j ∈ range (n + 1), bin p n j * (f * (s - perm Γ (ref j))) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => mul_add _ _ _
      rw [sum_add_distrib, ← mul_sum, e2, mul_add]
      exact add_le_add le_rfl shift
    rw [good]
    calc _ ≤ ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * φ j + (K * s / (1 - S) -
              K / (1 - S) * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j))))) :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (step j hj) (b0 j)
      _ = K * s / (1 - S) * ∑ j ∈ range (n + 1), bin p n j + (∑ j ∈ range (n + 1), bin p n j * ((1 - f) * φ j) -
            K / (1 - S) * ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j)))) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
      _ ≤ K * s / (1 - S) := by
          rw [b1, mul_one]
          have : ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * φ j) ≤ K / (1 - S) *
              ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j))) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hD]; linarith
          linarith

/-- The gate of Theorem 7 attains it: `x` is the expected number of good openings before the first strike, `n = Γ (1 - S) / S`. -/
theorem attained {Γ p f S x : ℝ} {n : ℕ} (hΓ : 0 < Γ) (hp : 0 < p) (hp1 : p < 1) (hf : 0 < f) (hS : 0 < S) (hS1 : S < 1)
    (hn : (n : ℝ) = Γ * (1 - S) / S) (hn0 : n ≠ 0)
    (hx : x = (1 - f) * (1 - p) ^ n * (1 + x) + (1 - (1 - f) * (1 - p) ^ n - f * (n * p * (1 - p) ^ (n - 1))) * x) :
    x = (1 - f) * (1 - p) / (Γ * f * p) * S / (1 - S) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have q : 0 < (1 - p) ^ k := pow_pos (by linarith) k
  have h1 : f * (((k + 1 : ℕ) : ℝ) * p * (1 - p) ^ k) * x = (1 - f) * (1 - p) ^ (k + 1) := by
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hx; linarith
  rw [Nat.succ_eq_add_one] at hn
  rw [hn, pow_succ] at h1
  have hD : 0 < 1 - S := by linarith
  have h2 : f * (Γ * (1 - S) / S * p) * x = (1 - f) * (1 - p) := by
    apply mul_right_cancel₀ q.ne'; linear_combination h1
  field_simp at h2 ⊢
  linear_combination h2

end Gate.Optimal
