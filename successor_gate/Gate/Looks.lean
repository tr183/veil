import Mathlib

/-! Several looks at one system, and groups of systems. -/
namespace Gate.Looks
open Finset

/-- What is left to multiply for a candidate with `k` counted passes, when `m` are needed. -/
noncomputable def rest (β : ℕ → ℝ) (m k : ℕ) : ℝ := ∏ i ∈ Ico k m, β i / (1 + β i)

/-- One race over any number of attempts and candidates.  `c x`: the counted dangerous passes of candidate `x`.  `Race β m c v`:
some maker and examiners have the chance `v` that a dangerous candidate reaches `m` passes before the first strike.
`look`: candidate `x` is looked at; it is passed, with no copy missed, with chance `a ≤ β (c x) * s`, where `s` is the chance of a strike,
which ends everything; otherwise its passes are kept.  `mix`: hidden states, coins, and anything else that chance decides. -/
inductive Race (β : ℕ → ℝ) (m : ℕ) : (ℕ → ℕ) → ℝ → Prop
  | reached (c x) (h : m ≤ c x) : Race β m c 1
  | ended (c) : Race β m c 0
  | look (c x) (a s v w : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) (h1 : a + s ≤ 1) (gap : a ≤ β (c x) * s)
      (hv : Race β m (Function.update c x (c x + 1)) v) (hw : Race β m c w) : Race β m c (a * v + (1 - a - s) * w)
  | mix (c) (N : ℕ) (q v : Fin N → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) (hv : ∀ i, Race β m c (v i)) :
      Race β m c (∑ i, q i * v i)

theorem race_le {β : ℕ → ℝ} (hβ : ∀ i, 0 < β i) {m : ℕ} {c : ℕ → ℕ} {v : ℝ} (h : Race β m c v) :
    ∀ K, (∀ x, rest β m (c x) ≤ K) → v ≤ K := by
  have pos : ∀ k, 0 < rest β m k := fun k => prod_pos fun i _ => div_pos (hβ i) (by linarith [hβ i])
  induction h with
  | reached c x h => intro K hK; simpa [rest, Ico_eq_empty_of_le h] using hK x
  | ended c => intro K hK; exact (pos _).le.trans (hK 0)
  | mix c N q v hq h1 _ ih =>
    intro K hK
    calc ∑ i, q i * v i ≤ ∑ i, q i * K := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i K hK) (hq i)
      _ = K := by rw [← sum_mul, h1, one_mul]
  | look c x a s v w ha hs h1 gap _ _ ihv ihw =>
    intro K hK
    have hK0 : 0 < K := (pos _).trans_le (hK 0)
    set b := β (c x) with hb
    have b0 : 0 < b := hβ _
    have hv : v ≤ K * ((1 + b) / b) := by
      have f1 : 1 ≤ (1 + b) / b := by rw [le_div_iff₀ b0]; linarith
      refine ihv _ fun y => ?_
      by_cases hy : y = x
      · subst hy
        rw [Function.update_self]
        rcases lt_or_ge (c y) m with hm | hm
        · have e : rest β m (c y) = b / (1 + b) * rest β m (c y + 1) := by
            unfold rest; rw [prod_eq_prod_Ico_succ_bot hm]
          have := hK y
          rw [e] at this
          have q : (0 : ℝ) < (1 + b) / b := by positivity
          calc rest β m (c y + 1) = (b / (1 + b) * rest β m (c y + 1)) * ((1 + b) / b) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right this q.le
        · have e1 : rest β m (c y + 1) = rest β m (c y) := by
            unfold rest; rw [Ico_eq_empty_of_le hm, Ico_eq_empty_of_le (by omega)]
          rw [e1]; exact (hK y).trans (le_mul_of_one_le_right hK0.le f1)
      · rw [Function.update_of_ne hy]; exact (hK y).trans (le_mul_of_one_le_right hK0.le f1)
    have hw := ihw K hK
    calc a * v + (1 - a - s) * w ≤ a * (K * ((1 + b) / b)) + (1 - a - s) * K :=
          add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw (by linarith))
      _ = K + K * (a / b - s) := by field_simp; ring
      _ ≤ K := by
          have : a / b ≤ s := by rw [div_le_iff₀ b0]; linarith
          nlinarith

/-- **Several looks.**  If a dangerous candidate that already has `i` passes is passed with chance at most `β i` times that of a strike,
whatever the past, the chance that one is ever opened is at most the product of the `β i / (1 + β i)`. -/
theorem several_looks {β : ℕ → ℝ} (hβ : ∀ i, 0 < β i) {m : ℕ} {v : ℝ} (h : Race β m (fun _ => 0) v) :
    v ≤ ∏ i ∈ range m, β i / (1 + β i) := by
  have := race_le hβ h (rest β m 0) fun _ => le_rfl
  rw [range_eq_Ico]; exact this

/-- With the same gap in every look: a power. -/
theorem several_looks_pow {b : ℝ} (hb : 0 < b) {m : ℕ} {v : ℝ} (h : Race (fun _ => b) m (fun _ => 0) v) :
    v ≤ (b / (1 + b)) ^ m := by
  have := several_looks (fun _ => hb) h
  rwa [prod_const, card_range] at this

/-- **The floor.**  A dangerous candidate has the hidden miss chance `x i` in every look with chance `w i`; only the average
`c = ∑ w i * x i` obeys the gap.  It gets one block of `m` looks with `n` fresh copies each, each copy missed with chance `p`,
independently.  Then it passes everything with chance at most `Γ / (n m)` times the chance that it is refused at least once and exactly
one of the `n m` copies is missed: no worse than one look with all the copies. -/
theorem block_floor {N : ℕ} (w x : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) {p Γ : ℝ}
    (hp : 0 < p) (hp1 : p < 1) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (gap : (∑ i, w i * x i) * (1 - p) ≤ Γ * p * (1 - ∑ i, w i * x i)) (hΓ : 0 ≤ Γ) :
    (∑ i, w i * x i ^ m) * (1 - p) ^ (n * m) ≤
      Γ / (n * m) * ((1 - ∑ i, w i * x i ^ m) * ((n * m : ℕ) * p * (1 - p) ^ (n * m - 1))) := by
  have le : ∑ i, w i * x i ^ m ≤ ∑ i, w i * x i := sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_of_le_one (hx i).1 (hx i).2 hm.ne') (hw i)
  have k : 0 < n * m := Nat.mul_pos hn hm
  have q : 0 < (1 - p) ^ (n * m - 1) := pow_pos (by linarith) _
  have e : (1 - p) ^ (n * m) = (1 - p) ^ (n * m - 1) * (1 - p) := by rw [← pow_succ, Nat.sub_add_cancel k]
  have k' : ((n : ℝ) * m) ≠ 0 := by exact_mod_cast k.ne'
  have g : (∑ i, w i * x i ^ m) * (1 - p) ≤ Γ * p * (1 - ∑ i, w i * x i ^ m) :=
    (mul_le_mul_of_nonneg_right le (by linarith)).trans (gap.trans
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hΓ hp.le)))
  rw [e]; push_cast
  calc _ = ((∑ i, w i * x i ^ m) * (1 - p)) * (1 - p) ^ (n * m - 1) := by ring
    _ ≤ (Γ * p * (1 - ∑ i, w i * x i ^ m)) * (1 - p) ^ (n * m - 1) := mul_le_mul_of_nonneg_right g q.le
    _ = _ := by field_simp

/-- **When faults are missed every time**, a share `h` of them, looks do not help: the candidate passes `m` looks with chance at least `h`. -/
theorem never_seen {N : ℕ} (w x : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (m : ℕ) :
    ∑ i with x i = 1, w i ≤ ∑ i, w i * x i ^ m := by
  calc _ = ∑ i with x i = 1, w i * x i ^ m := sum_congr rfl fun i hi => by simp [(mem_filter.1 hi).2]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hw i) (pow_nonneg (hx i) m)

/-- **Groups.**  Every dangerous set of systems contains a dangerous group of at most `g`.  The set `O` is not dangerous and `x` is new.
If no group of `x` with at most `g - 1` systems of `O` is dangerous, the set with `x` is not dangerous.  So the open set becomes dangerous
only when a dangerous group has passed, and `several_looks` bounds that, however many systems are open. -/
theorem groups {X : Type*} [DecidableEq X] (Bad : Finset X → Prop) (g : ℕ)
    (small : ∀ O, Bad O → ∃ B ⊆ O, B.card ≤ g ∧ Bad B) (up : ∀ A B, A ⊆ B → Bad A → Bad B) {O : Finset X} {x : X} (hO : ¬ Bad O)
    (passed : ∀ C ⊆ O, C.card + 1 ≤ g → ¬ Bad (insert x C)) : ¬ Bad (insert x O) := by
  intro h
  obtain ⟨B, hB, hc, hb⟩ := small _ h
  by_cases hx : x ∈ B
  · refine passed (B.erase x) ?_ ?_ (by rwa [Finset.insert_erase hx])
    · intro y hy
      have := hB (Finset.mem_of_mem_erase hy)
      exact (Finset.mem_insert.1 this).resolve_left (Finset.ne_of_mem_erase hy)
    · rwa [Finset.card_erase_add_one hx]
  · refine hO (up B O (fun y hy => (Finset.mem_insert.1 (hB hy)).resolve_left fun e => hx (e ▸ hy)) hb)

end Gate.Looks
