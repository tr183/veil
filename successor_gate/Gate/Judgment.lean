import Mathlib
/-! What a clean record of past generations says about the next ones. -/
open Finset
namespace Gate.Judgment
variable {N : ℕ} [NeZero N]

/-- The failure set `A` moved by `c` places. -/
def shift (c : ZMod N) (A : Finset (ZMod N)) : Finset (ZMod N) :=
  A.map (Equiv.addRight c).toEmbedding

/-- The generations still to come: `L`. A law on failure sets is a function `p`. The chance that the
record so far is clean and some coming generation fails. -/
noncomputable def cleanThenFail (p : Finset (ZMod N) → ℝ) (L : Finset (ZMod N)) : ℝ :=
  ∑ A with (A.Nonempty ∧ A ⊆ L), p A

omit [NeZero N] in
theorem shift_nonempty (c : ZMod N) (A : Finset (ZMod N)) : (shift c A).Nonempty ↔ A.Nonempty := by
  simp [shift]

/-- A nonempty failure set fits into `L` under at most `#L` of the `N` shifts. -/
theorem few_shifts (A L : Finset (ZMod N)) (hA : A.Nonempty) :
    #{c : ZMod N | shift c A ⊆ L} ≤ #L := by
  obtain ⟨a, ha⟩ := hA
  refine card_le_card_of_injOn (fun c => a + c) (fun c hc => ?_) (fun x _ y _ h => by simpa using h)
  have hc' : shift c A ⊆ L := by simpa using hc
  exact hc' (by simp only [shift, mem_map_equiv]; simpa using ha)

/-- **A clean record.** If the order of the generations carries no information (the law is unchanged by
shifts, as it is when they are exchangeable), the chance that all but the generations in `L` are clean
and one in `L` fails is at most `#L / N`: `m / (n + m)` for `m` to come after `n` clean ones. -/
theorem clean_record (p : Finset (ZMod N) → ℝ) (hp : ∀ A, 0 ≤ p A) (h1 : ∑ A, p A = 1)
    (hinv : ∀ c A, p (shift c A) = p A) (L : Finset (ZMod N)) :
    cleanThenFail p L ≤ (#L : ℝ) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have inj : ∀ c : ZMod N, Function.Bijective (shift c) := by
    intro c
    refine Finite.injective_iff_bijective.mp ?_
    exact Finset.map_injective _
  have each : ∀ c : ZMod N, cleanThenFail p L
      = ∑ A, if (A.Nonempty ∧ shift c A ⊆ L) then p A else 0 := by
    intro c
    unfold cleanThenFail
    rw [sum_filter]
    refine (Fintype.sum_bijective (shift c) (inj c) _ _ fun A => ?_).symm
    simp only [shift_nonempty, hinv]
  have tot : (N : ℝ) * cleanThenFail p L
      = ∑ A, ∑ c : ZMod N, if (A.Nonempty ∧ shift c A ⊆ L) then p A else 0 := by
    rw [sum_comm, ← sum_congr rfl fun c _ => each c]
    simp [ZMod.card]
  have bound : (N : ℝ) * cleanThenFail p L ≤ #L := by
    rw [tot]
    calc _ ≤ ∑ A, (#L : ℝ) * p A := sum_le_sum fun A _ => ?_
      _ = #L := by rw [← mul_sum, h1, mul_one]
    by_cases hA : A.Nonempty
    · simp only [hA, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast few_shifts A L hA) (hp A)
    · simp only [hA, false_and, ite_false, sum_const_zero]
      exact mul_nonneg (by positivity) (hp A)
  rw [le_div_iff₀ hN]; linarith

/-- The same for exchangeable generations: the law is unchanged by every reordering. -/
theorem clean_record_exchangeable (p : Finset (ZMod N) → ℝ) (hp : ∀ A, 0 ≤ p A) (h1 : ∑ A, p A = 1)
    (hinv : ∀ (σ : Equiv.Perm (ZMod N)) A, p (A.map σ.toEmbedding) = p A) (L : Finset (ZMod N)) :
    cleanThenFail p L ≤ (#L : ℝ) / N :=
  clean_record p hp h1 (fun c A => hinv (Equiv.addRight c) A) L

/-- The law with exactly one failure, equally likely to be at any generation. -/
noncomputable def oneFailure (A : Finset (ZMod N)) : ℝ := if #A = 1 then 1 / N else 0

theorem oneFailure_sum : ∑ A : Finset (ZMod N), oneFailure A = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold oneFailure
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : #{A : Finset (ZMod N) | #A = 1} = N := by
    have h := card_powersetCard 1 (univ : Finset (ZMod N))
    rw [card_univ, ZMod.card, Nat.choose_one_right] at h
    refine Eq.trans ?_ h
    congr 1; ext A; simp [mem_powersetCard]
  rw [this]; field_simp

omit [NeZero N] in
/-- It is unchanged by every reordering of the generations, so it is exchangeable. -/
theorem oneFailure_exchangeable (σ : Equiv.Perm (ZMod N)) (A : Finset (ZMod N)) :
    oneFailure (A.map σ.toEmbedding) = oneFailure A := by simp [oneFailure]

/-- **The bound is attained.** -/
theorem attained (L : Finset (ZMod N)) : cleanThenFail oneFailure L = (#L : ℝ) / N := by
  unfold cleanThenFail oneFailure
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : #{A ∈ ({A | A.Nonempty ∧ A ⊆ L} : Finset (Finset (ZMod N))) | #A = 1} = #L := by
    have h := card_powersetCard 1 L
    rw [Nat.choose_one_right] at h
    rw [← h]; congr 1; ext A
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨card_pos.mp (by omega), h2⟩, h3⟩
  rw [this]; ring

/-- The chance that every generation outside `L` is clean, whatever comes in `L`. -/
noncomputable def clean (p : Finset (ZMod N) → ℝ) (L : Finset (ZMod N)) : ℝ := ∑ A with A ⊆ L, p A

/-- **Once the record is seen, it proves nothing by itself.** Under the exchangeable law with one failure, a
clean record is always followed by a failure: the two chances are equal, and above zero if `L` is not empty. -/
theorem seen_record_proves_nothing (L : Finset (ZMod N)) (hL : L.Nonempty) :
    cleanThenFail oneFailure L = clean oneFailure L ∧ 0 < clean oneFailure L := by
  have e : cleanThenFail oneFailure L = clean oneFailure L := by
    unfold cleanThenFail clean
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases hA : A.Nonempty
    · simp [hA]
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA; simp [oneFailure]
  refine ⟨e, ?_⟩
  rw [← e, attained]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact div_pos (by exact_mod_cast hL.card_pos) hN

/-- With the chance of no failure at all taken out: the joint chance is at most `(1 - p ∅) * (#L / N)`. -/
theorem clean_record_sub (p : Finset (ZMod N) → ℝ) (hp : ∀ A, 0 ≤ p A) (h1 : ∑ A, p A = 1)
    (hinv : ∀ c A, p (shift c A) = p A) (L : Finset (ZMod N)) :
    cleanThenFail p L ≤ (1 - p ∅) * ((#L : ℝ) / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have split : ∑ A, (if A = ∅ then 0 else p A) = 1 - p ∅ := by
    have : ∀ A, (if A = ∅ then (0 : ℝ) else p A) = p A - if A = ∅ then p A else 0 := by
      intro A; split_ifs <;> ring
    simp_rw [this, sum_sub_distrib, h1]
    simp
  have he : ∀ c (A : Finset (ZMod N)), shift c A = ∅ ↔ A = ∅ := by intro c A; simp [shift]
  have same : cleanThenFail p L = cleanThenFail (fun A => if A = ∅ then 0 else p A) L := by
    unfold cleanThenFail
    refine sum_congr rfl fun A hA => ?_
    have : A.Nonempty := (mem_filter.mp hA).2.1
    simp [this.ne_empty]
  have hle : p ∅ ≤ 1 := h1 ▸ single_le_sum (fun A _ => hp A) (mem_univ ∅)
  rcases hle.eq_or_lt with h | h
  · have z : ∀ A, (if A = ∅ then (0 : ℝ) else p A) = 0 := by
      have s0 : ∑ A, (if A = ∅ then (0 : ℝ) else p A) = 0 := by rw [split, h]; ring
      intro A
      exact (sum_eq_zero_iff_of_nonneg fun A _ => by split_ifs; exacts [le_rfl, hp A]).mp s0 A (mem_univ A)
    rw [same]; unfold cleanThenFail; simp only [z, sum_const_zero, h]; simp
  · have hd : 0 < 1 - p ∅ := by linarith
    have := clean_record (fun A => (if A = ∅ then 0 else p A) / (1 - p ∅))
      (fun A => div_nonneg (by split_ifs; exacts [le_rfl, hp A]) hd.le)
      (by rw [← sum_div, split, div_self hd.ne']) (fun c A => by simp only [he, hinv]) L
    have e : cleanThenFail (fun A => (if A = ∅ then 0 else p A) / (1 - p ∅)) L
        = cleanThenFail p L / (1 - p ∅) := by
      rw [same]; unfold cleanThenFail; rw [sum_div]
    rw [e, div_le_iff₀ hd] at this
    linarith

/-- The record is clean when nothing fails, or when only later generations fail. -/
theorem clean_split (p : Finset (ZMod N) → ℝ) (L : Finset (ZMod N)) :
    clean p L = cleanThenFail p L + p ∅ := by
  unfold clean cleanThenFail
  rw [sum_filter, sum_filter]
  have : ∀ A, (if A ⊆ L then p A else 0)
      = (if (A.Nonempty ∧ A ⊆ L) then p A else 0) + if A = ∅ then p A else 0 := by
    intro A
    rcases A.eq_empty_or_nonempty with h | h
    · subst h; simp
    · simp [h, h.ne_empty]
  simp_rw [this, sum_add_distrib]
  simp

/-- **A seen record and one judgment.** Let `q` be at most the chance, judged before the record, that no generation
fails. Given a clean record, some later generation fails with chance at most `(1-q)ρ / ((1-q)ρ + q)`, `ρ = #L / N`. -/
theorem given_record (p : Finset (ZMod N) → ℝ) (hp : ∀ A, 0 ≤ p A) (h1 : ∑ A, p A = 1)
    (hinv : ∀ c A, p (shift c A) = p A) (L : Finset (ZMod N)) {q : ℝ} (hq : 0 < q) (hq' : q ≤ p ∅) :
    cleanThenFail p L / clean p L
      ≤ (1 - q) * ((#L : ℝ) / N) / ((1 - q) * ((#L : ℝ) / N) + q) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hρ : 0 ≤ (#L : ℝ) / N := by positivity
  have hJ : 0 ≤ cleanThenFail p L := sum_nonneg fun A _ => hp A
  have hle : p ∅ ≤ 1 := h1 ▸ single_le_sum (fun A _ => hp A) (mem_univ ∅)
  have hb : cleanThenFail p L ≤ (1 - q) * ((#L : ℝ) / N) :=
    (clean_record_sub p hp h1 hinv L).trans (mul_le_mul_of_nonneg_right (by linarith) hρ)
  rw [clean_split, div_le_div_iff₀ (by linarith) (by nlinarith)]
  have : cleanThenFail p L * q ≤ (1 - q) * ((#L : ℝ) / N) * p ∅ :=
    mul_le_mul hb hq' hq.le (hJ.trans hb)
  nlinarith

/-- No failure at all with chance `q`, else one failure, equally likely anywhere. -/
noncomputable def mixed (q : ℝ) (A : Finset (ZMod N)) : ℝ := (if A = ∅ then q else 0) + (1 - q) * oneFailure A

omit [NeZero N] in
theorem mixed_exchangeable (q : ℝ) (σ : Equiv.Perm (ZMod N)) (A : Finset (ZMod N)) :
    mixed q (A.map σ.toEmbedding) = mixed q A := by simp [mixed, oneFailure]

theorem mixed_law {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (∀ A : Finset (ZMod N), 0 ≤ mixed q A) ∧ ∑ A : Finset (ZMod N), mixed q A = 1 := by
  constructor
  · intro A
    have : 0 ≤ oneFailure A := by unfold oneFailure; split_ifs <;> positivity
    unfold mixed
    have h2 : 0 ≤ (1 - q) * oneFailure A := mul_nonneg (by linarith) this
    split_ifs <;> linarith
  · unfold mixed
    rw [sum_add_distrib, ← mul_sum, oneFailure_sum]; simp

/-- **`given_record` is attained** by that law. -/
theorem given_record_attained (q : ℝ) (L : Finset (ZMod N)) :
    mixed q (∅ : Finset (ZMod N)) = q ∧
    cleanThenFail (mixed q) L / clean (mixed q) L
      = (1 - q) * ((#L : ℝ) / N) / ((1 - q) * ((#L : ℝ) / N) + q) := by
  have e0 : mixed q (∅ : Finset (ZMod N)) = q := by simp [mixed, oneFailure]
  have e1 : cleanThenFail (mixed q) L = (1 - q) * ((#L : ℝ) / N) := by
    rw [← attained L]
    unfold cleanThenFail
    rw [mul_sum]
    refine sum_congr rfl fun A hA => ?_
    have : A.Nonempty := (mem_filter.mp hA).2.1
    simp [mixed, this.ne_empty]
  exact ⟨e0, by rw [clean_split, e0, e1]⟩

/-- **How far a seen record carries,** with an even judgment, budget 1/1000 and stop failing 1/100: `m ≤ n / 8`. -/
theorem example_eighth {n m : ℝ} (hm : 0 ≤ m) (hn : 0 < n) :
    (1 / 100 : ℝ) * ((1 - 1 / 2) * (m / (n + m)) / ((1 - 1 / 2) * (m / (n + m)) + 1 / 2)) ≤ 1 / 1000
      ↔ m ≤ n / 8 := by
  have h : 0 < n + m := by linarith
  have h2 : 0 < n + 2 * m := by linarith
  have e : (1 - 1 / 2 : ℝ) * (m / (n + m)) / ((1 - 1 / 2) * (m / (n + m)) + 1 / 2) = m / (n + 2 * m) := by
    field_simp; ring
  rw [e, ← mul_div_assoc, div_le_iff₀ h2]
  constructor <;> intro k <;> linarith

end Gate.Judgment
