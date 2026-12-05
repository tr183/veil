/-
veil: standby seats drawn from the eligible pool, one reserve shared by obligations, slots fixed per class
(package W19). PROOFS, 5 December 2026.
The definitions and statements are those of statements/Panels4_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a
replay.
What is here: Proposition 13.15 parts 4 and 5 (the skip rule draws uniformly from the eligible pool; one filling is
dominated by draws without replacement at a floor; any sequence of appointments, with silencing and redraws, is
bounded by `C(n, j) ∏_{l<j} (A − l)/e_min`) and the worked numbers of Section 13 at the eligible pool of `32`
(and `182`), with the resampling figure `0.2279` proved the best silencing adversary's chance in a game over all
strategies; Proposition 13.16(4) (one reserve shared by obligations that meet the same outage: the condition, the
least joint reserve, at most the sum apart, equal to it on a product of outages) and its worked `16`, `10`, `16`;
Proposition 13.17(4) (slots committed before the outage serve a class exactly when they lie in every outage's set);
and Proposition 10.20(b) (the rise a joining fallback causes in a shared reserve lies between its charge before the
outage and its reserve apart; a schedule admitted with its fallback's charge keeps the ledger viable exactly when it
fits in what is free, composed with Proposition 5.3's commitment game and, through `Veil.Viability.viable_ledger`,
Theorem 5.1).
Model. The beacon's order is a uniformly random permutation of the registered pool (`Fin P`), a standby's rank being
`σ x`; appointments are a process of `Veil.Ledger` (laws given the past; a history here is listed oldest first and the
law reads it newest first, `h.reverse`), with the outcome of each appointment carrying whatever the adversary and the
beacon chose. Chances are real numbers; the hypergeometric tail is the exact rational law of draws without
replacement, defined draw by draw and checked against the closed form of release 21 (`Veil.Panels3.twoHidden`).
-/
import Veil.Ledger
import Veil.Panels3
import Veil.Viability

open scoped BigOperators NNReal

namespace Veil.Panels4

open Finset

/-! ## Proposition 13.15(4): the skip rule draws uniformly from the eligible pool -/

section Skip

variable {P : ℕ}

/-- **Proposition 13.15(4), the skip rule's draw.** With the beacon's order a uniform permutation `σ` of the `P`
registered standbys (standby `x` has rank `σ x`), the chance that the appointment takes `y`: that `y` is in the
eligible pool `E` (no seat held, every unit below its cap under every count, fixed before the beacon's output) and
comes before every other member of `E`. -/
noncomputable def skipChance (E : Finset (Fin P)) (y : Fin P) : ℝ :=
  ((univ.filter fun σ : Equiv.Perm (Fin P) => y ∈ E ∧ ∀ z ∈ E, σ y ≤ σ z).card : ℝ) /
    (Fintype.card (Equiv.Perm (Fin P)) : ℝ)

/-- **Proposition 13.15(4), a marked standby appointed.** The chance, over the beacon's uniform order, that the first
member of the eligible pool `E` is in `M`, the standbys of units the counts miss. -/
noncomputable def markedChance (E M : Finset (Fin P)) : ℝ :=
  ((univ.filter fun σ : Equiv.Perm (Fin P) => ∃ y ∈ E ∩ M, ∀ z ∈ E, σ y ≤ σ z).card : ℝ) /
    (Fintype.card (Equiv.Perm (Fin P)) : ℝ)

/-- (helper) A swap of two members of `E` maps `E` into itself. -/
theorem swap_mem {E : Finset (Fin P)} {y y' z : Fin P} (hy : y ∈ E) (hy' : y' ∈ E) (hz : z ∈ E) :
    Equiv.swap y y' z ∈ E := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

/-- (helper) Each member of `E` is first in as many orders as any other. -/
theorem first_card_eq {E : Finset (Fin P)} {y y' : Fin P} (hy : y ∈ E) (hy' : y' ∈ E) :
    (univ.filter fun σ : Equiv.Perm (Fin P) => ∀ z ∈ E, σ y ≤ σ z).card =
      (univ.filter fun σ : Equiv.Perm (Fin P) => ∀ z ∈ E, σ y' ≤ σ z).card := by
  apply Finset.card_bij' (fun σ _ => σ * Equiv.swap y y') (fun σ _ => σ * Equiv.swap y y')
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    intro z hz
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
    exact hσ _ (swap_mem hy hy' hz)
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    intro z hz
    have := hσ _ (swap_mem hy hy' hz)
    simpa only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_self] using this
  · intro σ _
    simp [mul_assoc, Equiv.swap_mul_self]
  · intro σ _
    simp [mul_assoc, Equiv.swap_mul_self]

/-- (helper) Every order has exactly one first member of a nonempty `E`. -/
theorem first_unique (E T : Finset (Fin P)) (hT : T ⊆ E) (σ : Equiv.Perm (Fin P)) :
    (if ∃ y ∈ T, ∀ z ∈ E, σ y ≤ σ z then (1 : ℕ) else 0) =
      ∑ y ∈ T, if ∀ z ∈ E, σ y ≤ σ z then 1 else 0 := by
  split_ifs with h
  · obtain ⟨y₀, hy₀, h₀⟩ := h
    rw [Finset.sum_eq_single_of_mem y₀ hy₀]
    · exact (ite_eq_left_iff.mpr fun h => absurd h₀ h).symm
    · intro y hy hne
      refine ite_eq_right_iff.mpr fun hy1 => absurd ?_ hne
      apply σ.injective
      exact le_antisymm (hy1 y₀ (hT hy₀)) (h₀ y (hT hy))
  · simp only [not_exists, not_and, not_forall, not_le] at h
    symm
    apply Finset.sum_eq_zero
    intro y hy
    refine ite_eq_right_iff.mpr fun hy1 => ?_
    obtain ⟨z, hz, hlt⟩ := h y hy
    exact absurd (hy1 z hz) (not_le.mpr hlt)

/-- (helper) The orders in which some member of `T ⊆ E` is first number the sum over `T`. -/
theorem first_card_sum (E T : Finset (Fin P)) (hT : T ⊆ E) :
    (univ.filter fun σ : Equiv.Perm (Fin P) => ∃ y ∈ T, ∀ z ∈ E, σ y ≤ σ z).card =
      ∑ y ∈ T, (univ.filter fun σ : Equiv.Perm (Fin P) => ∀ z ∈ E, σ y ≤ σ z).card := by
  rw [Finset.card_filter]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => first_unique E T hT σ

/-- (helper) The count of orders in which a given member of `E` is first. -/
theorem first_card_mul (E : Finset (Fin P)) {y : Fin P} (hy : y ∈ E) :
    E.card * (univ.filter fun σ : Equiv.Perm (Fin P) => ∀ z ∈ E, σ y ≤ σ z).card =
      Fintype.card (Equiv.Perm (Fin P)) := by
  have h := first_card_sum E E (subset_refl E)
  have hall : (univ.filter fun σ : Equiv.Perm (Fin P) => ∃ y ∈ E, ∀ z ∈ E, σ y ≤ σ z) = univ := by
    apply Finset.filter_true_of_mem
    intro σ _
    obtain ⟨y₀, hy₀, h₀⟩ := E.exists_min_image (fun x => σ x) ⟨y, hy⟩
    exact ⟨y₀, hy₀, h₀⟩
  rw [hall, Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl (fun y' hy' => first_card_eq hy' hy), Finset.sum_const, smul_eq_mul]

/-- **Proposition 13.15(4), the draw is uniform over the eligible pool.** Over a uniform order of the `P` registered
standbys, the skip rule appoints each member of the eligible pool `E` with chance `1/e`, `e = |E|`, however many
registered standbys it skips. -/
theorem skip_uniform (E : Finset (Fin P)) {y : Fin P} (hy : y ∈ E) :
    skipChance E y = 1 / (E.card : ℝ) := by
  unfold skipChance
  have hE : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.mpr ⟨y, hy⟩
  have hm := first_card_mul E hy
  have hf : (univ.filter fun σ : Equiv.Perm (Fin P) => y ∈ E ∧ ∀ z ∈ E, σ y ≤ σ z) =
      univ.filter fun σ : Equiv.Perm (Fin P) => ∀ z ∈ E, σ y ≤ σ z := by
    simp [hy]
  rw [hf, ← hm]
  push_cast
  have hc : (0 : ℝ) < ((univ.filter fun σ : Equiv.Perm (Fin P) => ∀ z ∈ E, σ y ≤ σ z).card : ℝ) := by
    have : 0 < Fintype.card (Equiv.Perm (Fin P)) := Fintype.card_pos
    rw [← hm] at this
    exact_mod_cast Nat.pos_of_mul_pos_left this
  field_simp

/-- **Proposition 13.15(4), the marked share is that of the eligible pool.** The chance that the appointment brings a
marked standby is `|E ∩ M|/|E|`. -/
theorem marked_eq (E M : Finset (Fin P)) (hE : E.Nonempty) :
    markedChance E M = ((E ∩ M).card : ℝ) / (E.card : ℝ) := by
  unfold markedChance
  obtain ⟨y, hy⟩ := hE
  rw [first_card_sum E (E ∩ M) Finset.inter_subset_left]
  have hm := first_card_mul E hy
  rw [Finset.sum_congr rfl (fun y' hy' => first_card_eq (Finset.inter_subset_left hy') hy), Finset.sum_const,
    smul_eq_mul, ← hm]
  have hE : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.mpr ⟨y, hy⟩
  have hc : (0 : ℝ) < ((univ.filter fun σ : Equiv.Perm (Fin P) => ∀ z ∈ E, σ y ≤ σ z).card : ℝ) := by
    have : 0 < Fintype.card (Equiv.Perm (Fin P)) := Fintype.card_pos
    rw [← hm] at this
    exact_mod_cast Nat.pos_of_mul_pos_left this
  push_cast
  field_simp

/-- **Proposition 13.15(4).** Let at most `A` registered standbys be marked (`M`), let `H` be the standbys holding
seats, `m` the marked among them, and let the eligible pool `E` (fixed before the beacon's output) hold no standby
holding a seat. The appointment brings a marked standby with chance at most `(A − m)/e`, `e = |E|`; and exactly
`(A − m)/e` when `A` are marked and every marked standby holding no seat is eligible. Given everything before the
appointment, the pool, the marks and the seats are fixed and the beacon's order is independent of them, so this is
the conditional chance given the past. -/
theorem skip_marked_le (E M H : Finset (Fin P)) (A m : ℕ) (hEH : Disjoint E H) (hM : M.card ≤ A)
    (hm : (H ∩ M).card = m) (hE : E.Nonempty) :
    markedChance E M ≤ ((A : ℝ) - m) / (E.card : ℝ) ∧
      (M.card = A → M \ H ⊆ E → markedChance E M = ((A : ℝ) - m) / (E.card : ℝ)) := by
  rw [marked_eq E M hE]
  have hE0 : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.mpr hE
  have hsd : (M \ H).card + m = M.card := by
    rw [← hm, Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter M H
  have hsub : E ∩ M ⊆ M \ H := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_sdiff]
    exact ⟨hx.2, fun hxH => Finset.disjoint_left.mp hEH hx.1 hxH⟩
  refine ⟨?_, fun hMA hfree => ?_⟩
  · apply div_le_div_of_nonneg_right _ hE0.le
    have h1 := Finset.card_le_card hsub
    have : ((E ∩ M).card : ℝ) + m ≤ A := by exact_mod_cast (by omega : (E ∩ M).card + m ≤ A)
    linarith
  · have heq : E ∩ M = M \ H := by
      apply Finset.Subset.antisymm hsub
      intro x hx
      exact Finset.mem_inter.mpr ⟨hfree hx, (Finset.mem_sdiff.mp hx).1⟩
    rw [heq]
    congr 1
    have : ((M \ H).card : ℝ) + m = A := by exact_mod_cast (by omega : (M \ H).card + m = A)
    linarith

end Skip

/-! ## Proposition 13.15(5a): one filling, against draws without replacement at a floor -/

section Fill

/-- **Proposition 13.15(5), the law of draws without replacement, draw by draw.** `hypTail j n a c k` is the chance
that, with `c` marked already counted, `k` more draws without replacement from `n` items of which `a` are marked bring
the count to `j` or more: each draw is marked with chance `a/n`. Where `n ≤ a` (every item left marked, or none left)
the draw is counted as marked. From a start `n = F`, `a = A ≤ F`, `c = 0` and `k ≤ F` draws, only states with `a ≤ n`
occur, and this is the hypergeometric tail `Σ_{i ≥ j} C(A, i) C(F − A, k − i)/C(F, k)`. -/
def hypTail (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℚ
  | _, _, c, 0 => if j ≤ c then 1 else 0
  | n, a, c, k + 1 =>
    if n ≤ a then hypTail j (n - 1) (a - 1) (c + 1) k
    else (a : ℚ) / n * hypTail j (n - 1) (a - 1) (c + 1) k + ((n - a : ℕ) : ℚ) / n * hypTail j (n - 1) a c k

/-- **Proposition 13.15(5), the chance of an event after `k` more appointments.** Appointments are a process `P` of
`Veil.Ledger` on outcomes `α` (each outcome carries the standby appointed and whatever the adversary chose); a history
`h` here lists the appointments oldest first, and the law reads it newest first. `seqChance P E k h` is the chance,
from `h`, that the history after `k` more appointments satisfies `E`. -/
noncomputable def seqChance {α : Type} [Fintype α] (P : Veil.Process α) (E : List α → Prop) : ℕ → List α → ℝ
  | 0, h => by classical exact if E h then 1 else 0
  | k + 1, h => ∑ x, P.law h.reverse x * seqChance P E k (h ++ [x])

/-- (helper) `hypTail` at no further draws. -/
theorem hypTail_zero (j n a c : ℕ) : hypTail j n a c 0 = if j ≤ c then 1 else 0 := by
  simp [hypTail]

/-- (helper) `hypTail` one draw on. -/
theorem hypTail_succ (j n a c k : ℕ) : hypTail j n a c (k + 1) =
    if n ≤ a then hypTail j (n - 1) (a - 1) (c + 1) k
    else (a : ℚ) / n * hypTail j (n - 1) (a - 1) (c + 1) k + ((n - a : ℕ) : ℚ) / n * hypTail j (n - 1) a c k := by
  simp [hypTail]

/-- (helper) A larger count already made never lowers the tail. -/
theorem hypTail_count_mono (j : ℕ) : ∀ k n a c, hypTail j n a c k ≤ hypTail j n a (c + 1) k := by
  intro k
  induction k with
  | zero =>
    intro n a c
    simp only [hypTail_zero]
    split_ifs with h1 h2 h2
    · exact le_refl _
    · omega
    · norm_num
    · exact le_refl _
  | succ k ih =>
    intro n a c
    rw [hypTail_succ, hypTail_succ]
    split_ifs with h
    · exact ih _ _ _
    · have h1 : (0 : ℚ) ≤ (a : ℚ) / n := by positivity
      have h2 : (0 : ℚ) ≤ ((n - a : ℕ) : ℚ) / n := by positivity
      have := ih (n - 1) (a - 1) (c + 1)
      have := ih (n - 1) a c
      nlinarith

/-- (helper) Moving one marked item from those left to those counted never lowers the tail. -/
theorem hypTail_shift_mono (j : ℕ) : ∀ k n a c, hypTail j n a c k ≤ hypTail j n (a - 1) (c + 1) k := by
  intro k
  induction k with
  | zero =>
    intro n a c
    simp only [hypTail_zero]
    split_ifs with h1 h2 h2
    · exact le_refl _
    · omega
    · norm_num
    · exact le_refl _
  | succ k ih =>
    intro n a c
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; exact hypTail_count_mono j _ _ _ _
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    set X := hypTail j (n - 1) b (c + 1) k with hX
    have hXZ : X ≤ hypTail j (n - 1) (b - 1) (c + 1 + 1) k := ih (n - 1) b (c + 1)
    have hYX : hypTail j (n - 1) (b + 1) c k ≤ X := by
      have := ih (n - 1) (b + 1) c
      simpa [Nat.add_sub_cancel] using this
    -- the left side is at most `X`
    have hL : hypTail j n (b + 1) c (k + 1) ≤ X := by
      rw [hypTail_succ]
      split_ifs with h
      · simp [X]
      · have hn : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
        have hsub : ((n - (b + 1) : ℕ) : ℚ) = n - (b + 1) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsub, Nat.add_sub_cancel]
        have h2 : (0 : ℚ) ≤ ((n : ℚ) - (b + 1)) / n := by
          apply div_nonneg _ hn.le
          have : ((b + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast (by omega : b + 1 ≤ n)
          push_cast at this; linarith
        have : ((b + 1 : ℕ) : ℚ) / n * X + ((n : ℚ) - (b + 1)) / n * hypTail j (n - 1) (b + 1) c k ≤
            ((b + 1 : ℕ) : ℚ) / n * X + ((n : ℚ) - (b + 1)) / n * X := by
          have := mul_le_mul_of_nonneg_left hYX h2
          linarith
        refine this.trans (le_of_eq ?_)
        field_simp
        push_cast
        ring
    -- the right side is at least `X`
    have hR : X ≤ hypTail j n b (c + 1) (k + 1) := by
      rw [hypTail_succ]
      split_ifs with h
      · exact hXZ
      · have hn : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
        have hsub : ((n - b : ℕ) : ℚ) = n - b := by rw [Nat.cast_sub (by omega)]
        rw [hsub]
        have h1 : (0 : ℚ) ≤ (b : ℚ) / n := by positivity
        have : (b : ℚ) / n * X + ((n : ℚ) - b) / n * X ≤
            (b : ℚ) / n * hypTail j (n - 1) (b - 1) (c + 1 + 1) k + ((n : ℚ) - b) / n * X := by
          have := mul_le_mul_of_nonneg_left hXZ h1
          linarith
        refine le_trans (le_of_eq ?_) this
        field_simp
        ring
    exact hL.trans hR

/-- (helper) A chance of an event after more appointments is nonnegative. -/
theorem seqChance_nonneg {α : Type} [Fintype α] (P : Veil.Process α) (E : List α → Prop) :
    ∀ k h, 0 ≤ seqChance P E k h := by
  intro k
  induction k with
  | zero => intro h; simp only [seqChance]; split_ifs <;> norm_num
  | succ k ih =>
    intro h
    simp only [seqChance]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg _ _) (ih _)

/-- (helper) The induction of part 5(a): from any history, the chance is at most the tail of draws without
replacement from what the floor leaves. -/
theorem fill_tail_le_aux {α : Type} [Fintype α] (P : Veil.Process α) (mark : α → Bool) (F A j : ℕ)
    (hp : ∀ h : List α, ((F - h.length : ℕ) : ℝ) * (∑ x, if mark x then P.law h.reverse x else 0) ≤
      ((A - h.countP mark : ℕ) : ℝ)) :
    ∀ k h, seqChance P (fun g => j ≤ g.countP mark) k h ≤
      (hypTail j (F - h.length) (A - h.countP mark) (h.countP mark) k : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro h
    simp only [seqChance, hypTail_zero]
    split_ifs <;> norm_num
  | succ k ih =>
    intro h
    set n := F - h.length with hn
    set c := h.countP mark with hc
    set a := A - c with ha
    set p : ℝ := ∑ x, if mark x then P.law h.reverse x else 0 with hpdef
    set T1 : ℝ := (hypTail j (n - 1) (a - 1) (c + 1) k : ℝ)
    set T0 : ℝ := (hypTail j (n - 1) a c k : ℝ)
    have hchild : ∀ x, seqChance P (fun g => j ≤ g.countP mark) k (h ++ [x]) ≤ if mark x then T1 else T0 := by
      intro x
      have := ih (h ++ [x])
      have hl : F - (h ++ [x]).length = n - 1 := by simp [hn]; omega
      by_cases hx : mark x
      · have hcx : (h ++ [x]).countP mark = c + 1 := by simp [hc, hx]
        rw [hl, hcx, show A - (c + 1) = a - 1 by omega] at this
        simpa [hx] using this
      · have hcx : (h ++ [x]).countP mark = c := by simp [hc, hx]
        rw [hl, hcx] at this
        simpa [hx] using this
    have hsum : seqChance P (fun g => j ≤ g.countP mark) (k + 1) h ≤ p * T1 + (1 - p) * T0 := by
      simp only [seqChance]
      calc ∑ x, P.law h.reverse x * seqChance P (fun g => j ≤ g.countP mark) k (h ++ [x])
          ≤ ∑ x, P.law h.reverse x * (if mark x then T1 else T0) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hchild x) (P.nonneg _ _)
        _ = p * T1 + (1 - p) * T0 := by
            have htot := P.total h.reverse
            have hq : (1 - p) = ∑ x, if mark x then 0 else P.law h.reverse x := by
              rw [← htot, hpdef, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
            rw [hq, hpdef, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun x _ => by split_ifs; exact P.nonneg _ _; exact le_refl 0
    have hp1 : p ≤ 1 := by
      rw [← P.total h.reverse]
      exact Finset.sum_le_sum fun x _ => by split_ifs; exact le_refl _; exact P.nonneg _ _
    have hT : T0 ≤ T1 := by simp only [T0, T1]; exact_mod_cast hypTail_shift_mono j k (n - 1) a c
    refine hsum.trans ?_
    rw [hypTail_succ]
    split_ifs with hna
    · nlinarith
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hpa : p ≤ (a : ℝ) / n := by
        rw [le_div_iff₀ hn0]
        have := hp h
        rw [← hn, ← hc, ← hpdef] at this
        linarith
      have hsub : ((n - a : ℕ) : ℝ) = n - a := by rw [Nat.cast_sub (by omega)]
      push_cast
      rw [hsub]
      have : p * T1 + (1 - p) * T0 ≤ (a : ℝ) / n * T1 + (1 - (a : ℝ) / n) * T0 := by nlinarith
      refine this.trans (le_of_eq ?_)
      field_simp
      simp only [T0, T1]

/-- **Proposition 13.15(5a).** Let `s` appointments be made from no standby holding a seat, with none leaving a seat
between them, so that the marked among the first `i` all hold seats at the `(i+1)`-th; let `A` standbys at most be
marked and the `(i+1)`-th appointment's eligible pool have at least `F − i` members on every path. By part 4 the
`(i+1)`-th is then marked, given the past `h` (`i = |h|`), with chance `p(h) ≤ (A − m)/e ≤ (A − m)/(F − i)`, `m` the
marked so far: the premise `hp`, stated multiplied out so that it says nothing once `F − i` is `0`. Then the chance
that `j` or more of the `s` are marked is at most `hypTail j F A 0 s`, the chance that `j` or more of `s` draws
without replacement from `F` items, `A` of them marked, are marked. The appointments may adapt to everything before
them (the outcome type carries it), and eligibility may change within the filling. -/
theorem fill_tail_le {α : Type} [Fintype α] (P : Veil.Process α) (mark : α → Bool) (F A j s : ℕ)
    (hp : ∀ h : List α, ((F - h.length : ℕ) : ℝ) * (∑ x, if mark x then P.law h.reverse x else 0) ≤
      ((A - h.countP mark : ℕ) : ℝ)) :
    seqChance P (fun g => j ≤ g.countP mark) s [] ≤ (hypTail j F A 0 s : ℝ) := by
  simpa using fill_tail_le_aux P mark F A j hp s []

/-- **Proposition 13.15(5a), the premise from part 4.** If an appointment's chance of a marked standby is at most
`(A − m)/e` (part 4, `skip_marked_le`) with an eligible pool `e ≥ F − i > 0`, then `(F − i)·p ≤ A − m`, the premise of
`fill_tail_le`. -/
theorem fill_premise (p : ℝ) (A m e Fi : ℕ) (hp0 : 0 ≤ p) (hm : m ≤ A) (he : Fi ≤ e) (he0 : 0 < e)
    (hp : p ≤ ((A : ℝ) - m) / e) : (Fi : ℝ) * p ≤ ((A - m : ℕ) : ℝ) := by
  rw [Nat.cast_sub hm]
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  rw [le_div_iff₀ he'] at hp
  have : (Fi : ℝ) ≤ e := by exact_mod_cast he
  nlinarith

end Fill

/-! ## Proposition 13.15(5b): any sequence of appointments, whatever is silenced -/

section Sequence

variable {α : Type} [Fintype α]

/-- **Proposition 13.15(5b), the marked standbys holding seats.** `held h` is the set of appointments (counted from
`0`, oldest first) whose standbys hold seats after the history `h`; the marked among them are counted. -/
def markedHeld (mark : α → Bool) (held : List α → Finset ℕ) (h : List α) : ℕ :=
  ((held h).filter fun i => (h[i]?).any mark).card

/-- **Proposition 13.15(5b), the event.** At some moment of the history `h` (after its first `t` appointments, with
whatever left seats by then), `j` or more marked standbys hold seats at once. -/
def EverAtOnce (mark : α → Bool) (held : List α → Finset ℕ) (j : ℕ) (h : List α) : Prop :=
  ∃ t ≤ h.length, j ≤ markedHeld mark held (h.take t)

/-- (helper) The appointments `S` were each marked and, at each, the earlier ones of `S` held seats. -/
def chainEvent (mark : α → Bool) (held : List α → Finset ℕ) (S : Finset ℕ) (h : List α) : Prop :=
  ∀ i ∈ S, (h[i]?).any mark = true ∧ ∀ i' ∈ S, i' < i → i' ∈ held (h.take i)

omit [Fintype α] in
/-- (helper) If `j` marked hold seats at once, the `j` appointments that brought them form a chain. -/
theorem ever_chain (mark : α → Bool) (held : List α → Finset ℕ)
    (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k)) (j : ℕ) (H : List α)
    (hE : EverAtOnce mark held j H) :
    ∃ S ∈ (range H.length).powersetCard j, chainEvent mark held S H := by
  obtain ⟨t, ht, hj⟩ := hE
  unfold markedHeld at hj
  obtain ⟨S, hSX, hcard⟩ := Finset.exists_subset_card_eq hj
  have hlen : (H.take t).length = t := by simp [ht]
  have hmem : ∀ i ∈ S, i ∈ held (H.take t) ∧ i < t ∧ (H[i]?).any mark = true := by
    intro i hi
    have := hSX hi
    rw [Finset.mem_filter] at this
    have hit : i < t := hlen ▸ hheld_lt _ _ this.1
    refine ⟨this.1, hit, ?_⟩
    have h2 := this.2
    rwa [List.getElem?_take, ite_eq_left hit] at h2
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨fun i hi => ?_, hcard⟩, fun i hi => ⟨(hmem i hi).2.2, fun i' hi' hlt => ?_⟩⟩
  · exact Finset.mem_range.mpr (lt_of_lt_of_le (hmem i hi).2.1 ht)
  · have := hheld_prefix (H.take t) i i' (hmem i' hi').1 hlt (by rw [hlen]; exact (hmem i hi).2.1.le)
    rwa [List.take_take, Nat.min_eq_left (hmem i hi).2.1.le] at this

/-- (helper) An event that fails on every extension has chance `0`. -/
theorem seqChance_dead (P : Veil.Process α) (E : List α → Prop) :
    ∀ k h, (∀ g, ¬ E (h ++ g)) → seqChance P E k h = 0 := by
  intro k
  induction k with
  | zero =>
    intro h hd
    have := hd []
    simp only [List.append_nil] at this
    simp [seqChance, this]
  | succ k ih =>
    intro h hd
    simp only [seqChance]
    apply Finset.sum_eq_zero
    intro x _
    rw [ih (h ++ [x]) (fun g => by simpa [List.append_assoc] using hd ([x] ++ g)), mul_zero]

/-- (helper) The union bound over a family of events covering `E` at every leaf. -/
theorem seqChance_union (P : Veil.Process α) (E : List α → Prop) {ι : Type} (T : Finset ι)
    (F : ι → List α → Prop) :
    ∀ k h, (∀ g, g.length = h.length + k → E g → ∃ S ∈ T, F S g) →
      seqChance P E k h ≤ ∑ S ∈ T, seqChance P (F S) k h := by
  intro k
  induction k with
  | zero =>
    intro h hc
    classical
    simp only [seqChance]
    split_ifs with hE
    · obtain ⟨S, hS, hF⟩ := hc h (by simp) hE
      refine le_trans ?_ (Finset.single_le_sum (f := fun S => if F S h then (1 : ℝ) else 0)
        (fun S _ => by split_ifs <;> norm_num) hS)
      simp [hF]
    · exact Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num
  | succ k ih =>
    intro h hc
    simp only [seqChance]
    calc ∑ x, P.law h.reverse x * seqChance P E k (h ++ [x])
        ≤ ∑ x, P.law h.reverse x * ∑ S ∈ T, seqChance P (F S) k (h ++ [x]) := by
          apply Finset.sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ (P.nonneg _ _)
          exact ih _ fun g hg => hc g (by simp at hg ⊢; omega)
      _ = ∑ S ∈ T, ∑ x, P.law h.reverse x * seqChance P (F S) k (h ++ [x]) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm

/-- (helper) The members of `S` before position `L + 1`. -/
theorem filter_lt_succ_card (S : Finset ℕ) (L : ℕ) :
    (S.filter (· < L + 1)).card = (S.filter (· < L)).card + if L ∈ S then 1 else 0 := by
  have h1 : S.filter (· < L + 1) = S.filter (· < L) ∪ S.filter (· = L) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hi : i ∈ S
    · simp only [hi, true_and]; omega
    · simp [hi]
  rw [h1, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun i _ h2 h3 => by omega),
    Finset.filter_eq' S L]
  split_ifs <;> simp

/-- (helper) The chain of a set `S` of appointments: from a history with `r` of its members already made, the chance
is at most `∏_{r ≤ l < |S|} (A − l)/e_min`. -/
theorem chain_le (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ) (e : List α → ℕ) (A emin : ℕ)
    (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤ ((A - markedHeld mark held h : ℕ) : ℝ) / e h)
    (S : Finset ℕ) :
    ∀ k h, seqChance P (chainEvent mark held S) k h ≤
      ∏ l ∈ Ico (S.filter (· < h.length)).card S.card, ((A - l : ℕ) : ℝ) / emin := by
  have hf : ∀ l, (0 : ℝ) ≤ ((A - l : ℕ) : ℝ) / emin := fun l => by positivity
  intro k
  induction k with
  | zero =>
    intro h
    classical
    simp only [seqChance]
    split_ifs with hE
    · have : S.filter (· < h.length) = S := by
        apply Finset.filter_true_of_mem
        intro i hi
        have := (hE i hi).1
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at this
        simp at this
      rw [this, Finset.Ico_self, Finset.prod_empty]
    · exact Finset.prod_nonneg fun l _ => hf l
  | succ k ih =>
    intro h
    set L := h.length with hL
    set r := (S.filter (· < L)).card with hr
    have hchild : ∀ x, (S.filter (· < (h ++ [x]).length)).card = r + if L ∈ S then 1 else 0 := by
      intro x; simp only [List.length_append, List.length_singleton]; rw [filter_lt_succ_card]
    simp only [seqChance]
    by_cases hLS : L ∈ S
    · -- an appointment of the chain
      by_cases hG : ∀ i' ∈ S, i' < L → i' ∈ held h ∧ (h[i']?).any mark = true
      · have hrlt : r < S.card := by
          apply Finset.card_lt_card
          exact Finset.filter_ssubset.2 ⟨L, hLS, lt_irrefl L⟩
        have hmr : r ≤ markedHeld mark held h := by
          apply Finset.card_le_card
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact hG i hi.1 hi.2
        have hbound : ∀ x, P.law h.reverse x * seqChance P (chainEvent mark held S) k (h ++ [x]) ≤
            (if mark x then P.law h.reverse x else 0) *
              ∏ l ∈ Ico (r + 1) S.card, ((A - l : ℕ) : ℝ) / emin := by
          intro x
          by_cases hx : mark x
          · rw [ite_eq_left hx]
            apply mul_le_mul_of_nonneg_left _ (P.nonneg _ _)
            have := ih (h ++ [x])
            rwa [hchild, ite_eq_left hLS] at this
          · rw [ite_eq_right hx, zero_mul]
            rw [seqChance_dead P _ k (h ++ [x]) (fun g hc => ?_), mul_zero]
            have := (hc L hLS).1
            rw [List.append_assoc, List.getElem?_append_right (by omega), hL, Nat.sub_self] at this
            simp [hx] at this
        calc ∑ x, P.law h.reverse x * seqChance P (chainEvent mark held S) k (h ++ [x])
            ≤ ∑ x, (if mark x then P.law h.reverse x else 0) *
                ∏ l ∈ Ico (r + 1) S.card, ((A - l : ℕ) : ℝ) / emin := Finset.sum_le_sum fun x _ => hbound x
          _ = (∑ x, if mark x then P.law h.reverse x else 0) *
                ∏ l ∈ Ico (r + 1) S.card, ((A - l : ℕ) : ℝ) / emin := by rw [Finset.sum_mul]
          _ ≤ ((A - r : ℕ) : ℝ) / emin * ∏ l ∈ Ico (r + 1) S.card, ((A - l : ℕ) : ℝ) / emin := by
              apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun l _ => hf l)
              refine (hp h).trans ?_
              have he0 : (0 : ℝ) < emin := by exact_mod_cast hemin
              have hee : (emin : ℝ) ≤ e h := by exact_mod_cast he h
              have hnum : ((A - markedHeld mark held h : ℕ) : ℝ) ≤ ((A - r : ℕ) : ℝ) := by
                exact_mod_cast Nat.sub_le_sub_left hmr A
              calc ((A - markedHeld mark held h : ℕ) : ℝ) / e h ≤ ((A - r : ℕ) : ℝ) / e h :=
                    div_le_div_of_nonneg_right hnum (he0.le.trans hee)
                _ ≤ ((A - r : ℕ) : ℝ) / emin := div_le_div_of_nonneg_left (by positivity) he0 hee
          _ = ∏ l ∈ Ico r S.card, ((A - l : ℕ) : ℝ) / emin := (Finset.prod_eq_prod_Ico_succ_bot hrlt _).symm
      · -- an earlier member of the chain was not marked or no longer holds its seat
        have hdead : ∀ x, seqChance P (chainEvent mark held S) k (h ++ [x]) = 0 := by
          intro x
          apply seqChance_dead
          intro g hc
          simp only [not_forall, not_and_or] at hG
          obtain ⟨i', hi', hlt, hbad⟩ := hG
          have hget : ((h ++ [x] ++ g)[i']?) = h[i']? := by
            rw [List.append_assoc, List.getElem?_append_left (by omega)]
          rcases hbad with hnh | hnm
          · apply hnh
            have := (hc L hLS).2 i' hi' hlt
            rwa [List.append_assoc, hL, List.take_left'] at this
          · apply hnm
            have := (hc i' hi').1
            rwa [hget] at this
        simp only [hdead, mul_zero, Finset.sum_const_zero]
        exact Finset.prod_nonneg fun l _ => hf l
    · -- not an appointment of the chain
      calc ∑ x, P.law h.reverse x * seqChance P (chainEvent mark held S) k (h ++ [x])
          ≤ ∑ x, P.law h.reverse x * ∏ l ∈ Ico r S.card, ((A - l : ℕ) : ℝ) / emin := by
            apply Finset.sum_le_sum
            intro x _
            apply mul_le_mul_of_nonneg_left _ (P.nonneg _ _)
            have := ih (h ++ [x])
            rwa [hchild, ite_eq_right hLS, add_zero] at this
        _ = ∏ l ∈ Ico r S.card, ((A - l : ℕ) : ℝ) / emin := by
            rw [← Finset.sum_mul, P.total, one_mul]

/-- **Proposition 13.15(5b).** Over any `n` appointments of a process `P` (each outcome carrying the standby appointed
and whatever the adversary chose, silencing included), with `held` the appointments whose standbys hold seats after
a history (a standby holds its seat from its appointment until it leaves: `hheld_lt`, `hheld_prefix`), let each
appointment's eligible pool `e h` have at least `e_min > 0` members, and, by part 4, let it bring a marked standby with
chance at most `(A − m)/e`, `m` the marked holding seats. Then the chance that at some moment `j` or more marked
standbys hold seats at once is at most `C(n, j) ∏_{l<j} (A − l)/e_min`, whatever standbys leave seats between the
appointments and whoever silences them. -/
theorem sequence_union_bound (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ)
    (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k))
    (e : List α → ℕ) (A emin n j : ℕ) (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤ ((A - markedHeld mark held h : ℕ) : ℝ) / e h) :
    seqChance P (EverAtOnce mark held j) n [] ≤ (n.choose j : ℝ) * ∏ l ∈ range j, ((A - l : ℕ) : ℝ) / emin := by
  refine (seqChance_union P _ ((range n).powersetCard j) (chainEvent mark held) n []
    (fun g hg hE => ?_)).trans ?_
  · simp only [List.length_nil, zero_add] at hg
    have := ever_chain mark held hheld_lt hheld_prefix j g hE
    rwa [hg] at this
  · calc ∑ S ∈ (range n).powersetCard j, seqChance P (chainEvent mark held S) n []
        ≤ ∑ S ∈ (range n).powersetCard j, ∏ l ∈ range j, ((A - l : ℕ) : ℝ) / emin := by
          apply Finset.sum_le_sum
          intro S hS
          have := chain_le P mark held e A emin hemin he hp S n []
          rw [(Finset.mem_powersetCard.mp hS).2] at this
          have h0 : (S.filter (· < ([] : List α).length)).card = 0 := by simp
          rwa [h0, ← Finset.range_eq_Ico] at this
      _ = (n.choose j : ℝ) * ∏ l ∈ range j, ((A - l : ℕ) : ℝ) / emin := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]

end Sequence

/-! ## Proposition 13.15: the worked numbers at the eligible pool -/

section Worked

/-- **Section 13's resampling adversary, as `examples/standby_pool.py` part D computes it.** `resampleV j r̄ n pm pu hm
hu` is the dynamic program's value with `n` appointments left, `pm` marked and `pu` unmarked standbys eligible,
`hm` marked and `hu` unmarked holding seats, at most `r̄` holding at once: before each appointment the adversary,
knowing the marks, silences any holders (who leave and are not returned), then the beacon draws uniformly from the
eligible; the value is the largest chance of `j` or more marked holding at once. That it is the best adversary's
chance is `resample_optimal`: no strategy does better (`stratVal`), and one attains it. -/
def resampleV (j rbar : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, _, _, hm, _ => if j ≤ hm then 1 else 0
  | left + 1, pm, pu, hm, hu =>
    if j ≤ hm then 1 else
    ((List.range (hm + 1)).flatMap fun dm => (List.range (hu + 1)).map fun du => (hm - dm, hu - du)).foldl
      (fun best q => if rbar ≤ q.1 + q.2 ∨ pm + pu = 0 then best else
        max best ((pm : ℚ) / (pm + pu) * resampleV j rbar left (pm - 1) pu (q.1 + 1) q.2 +
          (pu : ℚ) / (pm + pu) * resampleV j rbar left pm (pu - 1) q.1 (q.2 + 1))) 0

set_option maxRecDepth 100000 in
/-- **Proposition 13.15, the worked numbers at the eligible pool** (`examples/relief_deadline.py`,
`examples/standby_pool.py`). With `5` standbys of one unit the counts miss: two at once from all `50` registered,
`2/245`; from `20` eligible holding all five, `1/19`; from the `32` eligible of the example (the caps skip the `18`
standbys of the six capped units), two at once `5/248`, five at once `1028/6293`, fourteen `1339/1798`; with a pool of
`200`, `182` eligible, two at once `10/16471` and fourteen `139033/2883511`. Each equals the closed form
`1 − (C(e − 5, r) + 5·C(e − 5, r − 1))/C(e, r)` of release 21 (`Veil.Panels3.twoHidden`). -/
theorem worked_standby_eligible :
    hypTail 2 50 5 0 2 = 2 / 245 ∧ hypTail 2 20 5 0 2 = 1 / 19 ∧ hypTail 2 32 5 0 2 = 5 / 248 ∧
    hypTail 2 32 5 0 5 = 1028 / 6293 ∧ hypTail 2 32 5 0 14 = 1339 / 1798 ∧
    hypTail 2 182 5 0 2 = 10 / 16471 ∧ hypTail 2 182 5 0 14 = 139033 / 2883511 ∧
    Veil.Panels3.twoHidden 50 2 = 2 / 245 ∧ Veil.Panels3.twoHidden 20 2 = 1 / 19 ∧
    Veil.Panels3.twoHidden 32 2 = 5 / 248 ∧ Veil.Panels3.twoHidden 32 5 = 1028 / 6293 ∧
    Veil.Panels3.twoHidden 32 14 = 1339 / 1798 ∧ Veil.Panels3.twoHidden 182 2 = 10 / 16471 ∧
    Veil.Panels3.twoHidden 182 14 = 139033 / 2883511 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [Veil.Panels3.twoHidden, Veil.Panels3.choose_eval]
    norm_num [Nat.descFactorial, Nat.factorial]

/-- **Proposition 13.15, the printed digits.** `5/248 = 0.0202`, `2/245 = 0.0082`, `1028/6293 = 0.1634`,
`1339/1798 = 0.7447`, `10/16471 = 0.0006`, `139033/2883511 = 0.0482`, each to the four places printed. -/
theorem worked_standby_digits :
    ((0.02015 : ℚ) ≤ 5 / 248 ∧ (5 / 248 : ℚ) < 0.02025) ∧ ((0.00815 : ℚ) ≤ 2 / 245 ∧ (2 / 245 : ℚ) < 0.00825) ∧
    ((0.16335 : ℚ) ≤ 1028 / 6293 ∧ (1028 / 6293 : ℚ) < 0.16345) ∧
    ((0.74465 : ℚ) ≤ 1339 / 1798 ∧ (1339 / 1798 : ℚ) < 0.74475) ∧
    ((0.00055 : ℚ) ≤ 10 / 16471 ∧ (10 / 16471 : ℚ) < 0.00065) ∧
    ((0.04815 : ℚ) ≤ 139033 / 2883511 ∧ (139033 / 2883511 : ℚ) < 0.04825) := by
  norm_num

set_option maxRecDepth 100000 in
/-- **Section 13's resampling figure and part 5(b)'s bound.** Among `32` eligible, `5` marked, at most two holding at
once, the dynamic program gives `5737/25172 = 0.2279` over six appointments and `5/248` over two (one filling); part
5(b) at `n = 6`, `j = 2`, `A = 5` and `e_min = 32 − 6 + 1 = 27` (silenced standbys are not returned to the pool) gives
`C(6, 2)·(5/27)(4/27) = 100/243 = 0.4115`, above the dynamic program's value. -/
theorem worked_resample :
    resampleV 2 2 6 5 27 0 0 = 5737 / 25172 ∧ resampleV 2 2 2 5 27 0 0 = 5 / 248 ∧
    ((0.22785 : ℚ) ≤ 5737 / 25172 ∧ (5737 / 25172 : ℚ) < 0.22795) ∧
    ((Nat.choose 6 2 : ℝ) * ∏ l ∈ range 2, ((5 - l : ℕ) : ℝ) / 27 = 100 / 243) ∧
    ((0.41145 : ℝ) ≤ 100 / 243 ∧ (100 / 243 : ℝ) < 0.41155) ∧ ((5737 / 25172 : ℝ) ≤ 100 / 243) := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num, ?_, by norm_num, by norm_num⟩
  simp [Finset.prod_range_succ, Nat.choose]
  norm_num

set_option maxRecDepth 100000 in
/-- **The least eligible pool for two at once within `1/1000`** (`examples/relief_deadline.py`). With five marked, two
at once are both marked with chance at most `1/1000` from an eligible pool of `142`, and above it from every pool of
`5` to `141`. -/
theorem least_eligible_pool :
    hypTail 2 142 5 0 2 ≤ 1 / 1000 ∧ ∀ e ∈ Finset.Icc 5 141, 1 / 1000 < hypTail 2 e 5 0 2 := by
  decide +kernel

/-- **The resampling game, played by a strategy.** The adversary knows the marks and, before each appointment, picks
the holders to keep, `st h left pm pu hm hu = (hm', hu')` with `hm' ≤ hm` and `hu' ≤ hu` (the others are silenced,
leave and are not returned), from the history `h` of the beacon's draws (`true` for a marked standby) and the state;
the beacon then draws uniformly from the `pm + pu` eligible, and the drawn standby holds a seat. At most `r̄` hold at
once: an appointment is made only if fewer than `r̄` are kept and someone is eligible; a choice outside these rules
ends the game (it brings no appointment, so it is never better than a lawful one). `stratVal` is the chance, under
the strategy, that `j` or more marked standbys hold seats at once within `n` appointments. -/
def stratVal (j rbar : ℕ) (st : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List Bool → ℚ
  | 0, _, _, hm, _, _ => if j ≤ hm then 1 else 0
  | left + 1, pm, pu, hm, hu, h =>
    if j ≤ hm then 1 else
    if (st h (left + 1) pm pu hm hu).1 ≤ hm ∧ (st h (left + 1) pm pu hm hu).2 ≤ hu ∧
        ¬ (rbar ≤ (st h (left + 1) pm pu hm hu).1 + (st h (left + 1) pm pu hm hu).2 ∨ pm + pu = 0) then
      (pm : ℚ) / (pm + pu) * stratVal j rbar st left (pm - 1) pu ((st h (left + 1) pm pu hm hu).1 + 1)
          (st h (left + 1) pm pu hm hu).2 (h ++ [true]) +
        (pu : ℚ) / (pm + pu) * stratVal j rbar st left pm (pu - 1) (st h (left + 1) pm pu hm hu).1
          ((st h (left + 1) pm pu hm hu).2 + 1) (h ++ [false])
    else 0

/-- (helper) The silencing options of `resampleV`. -/
theorem mem_opts (hm hu : ℕ) (q : ℕ × ℕ) :
    q ∈ ((List.range (hm + 1)).flatMap fun dm => (List.range (hu + 1)).map fun du => (hm - dm, hu - du)) ↔
      q.1 ≤ hm ∧ q.2 ≤ hu := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨dm, -, du, -, rfl⟩
    exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hm - q.1, by omega, hu - q.2, by omega, by ext <;> simp <;> omega⟩

/-- (helper) A fold of `max` over the lawful options is at least its start and at least every lawful option. -/
theorem foldl_max_ge {X : Type} (bad : X → Prop) [DecidablePred bad] (g : X → ℚ) :
    ∀ (l : List X) (b : ℚ), b ≤ l.foldl (fun best q => if bad q then best else max best (g q)) b ∧
      ∀ q ∈ l, ¬ bad q → g q ≤ l.foldl (fun best q => if bad q then best else max best (g q)) b := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons x l ih =>
    intro b
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hx : bad x
    · rw [ite_eq_left hx]
      refine ⟨(ih b).1, ?_⟩
      rintro q (rfl | hq) hb
      · exact absurd hx hb
      · exact (ih b).2 q hq hb
    · rw [ite_eq_right hx]
      refine ⟨(le_max_left _ _).trans (ih _).1, ?_⟩
      rintro q (rfl | hq) hb
      · exact (le_max_right _ _).trans (ih _).1
      · exact (ih _).2 q hq hb

/-- (helper) A fold of `max` over the lawful options is its start or some lawful option's value. -/
theorem foldl_max_att {X : Type} (bad : X → Prop) [DecidablePred bad] (g : X → ℚ) :
    ∀ (l : List X) (b : ℚ), l.foldl (fun best q => if bad q then best else max best (g q)) b = b ∨
      ∃ q ∈ l, ¬ bad q ∧ l.foldl (fun best q => if bad q then best else max best (g q)) b = g q := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons x l ih =>
    intro b
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hx : bad x
    · rw [ite_eq_left hx]
      rcases ih b with h | ⟨q, hq, hb, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, Or.inr hq, hb, h⟩
    · rw [ite_eq_right hx]
      rcases ih (max b (g x)) with h | ⟨q, hq, hb, h⟩
      · rw [h]
        rcases max_choice b (g x) with hm | hm
        · exact Or.inl hm
        · exact Or.inr ⟨x, Or.inl rfl, hx, hm⟩
      · exact Or.inr ⟨q, Or.inr hq, hb, h⟩

/-- (helper) No strategy beats the dynamic program. -/
theorem strat_le (j rbar : ℕ) (st : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) :
    ∀ n pm pu hm hu h, stratVal j rbar st n pm pu hm hu h ≤ resampleV j rbar n pm pu hm hu := by
  intro n
  induction n with
  | zero => intro pm pu hm hu h; simp [stratVal, resampleV]
  | succ n ih =>
    intro pm pu hm hu h
    simp only [stratVal, resampleV]
    split_ifs with hj hv
    · exact le_refl _
    · obtain ⟨h1, h2, h3⟩ := hv
      set q := st h (n + 1) pm pu hm hu
      have hge := (foldl_max_ge (fun q : ℕ × ℕ => rbar ≤ q.1 + q.2 ∨ pm + pu = 0)
        (fun q => (pm : ℚ) / (pm + pu) * resampleV j rbar n (pm - 1) pu (q.1 + 1) q.2 +
          (pu : ℚ) / (pm + pu) * resampleV j rbar n pm (pu - 1) q.1 (q.2 + 1)) _ 0).2 q
        ((mem_opts hm hu q).mpr ⟨h1, h2⟩) h3
      refine le_trans ?_ hge
      have c1 : (0 : ℚ) ≤ (pm : ℚ) / (pm + pu) := by positivity
      have c2 : (0 : ℚ) ≤ (pu : ℚ) / (pm + pu) := by positivity
      have := ih (pm - 1) pu (q.1 + 1) q.2 (h ++ [true])
      have := ih pm (pu - 1) q.1 (q.2 + 1) (h ++ [false])
      gcongr
    · exact (foldl_max_ge (fun q : ℕ × ℕ => rbar ≤ q.1 + q.2 ∨ pm + pu = 0)
        (fun q => (pm : ℚ) / (pm + pu) * resampleV j rbar n (pm - 1) pu (q.1 + 1) q.2 +
          (pu : ℚ) / (pm + pu) * resampleV j rbar n pm (pu - 1) q.1 (q.2 + 1)) _ 0).1

/-- (helper) The greedy strategy: keep the holders that attain the dynamic program's value. -/
noncomputable def greedy (j rbar : ℕ) : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | _, 0, _, _, hm, _ => (hm, 0)
  | _, n + 1, pm, pu, hm, hu =>
    by classical exact
      if hq : ∃ q ∈ ((List.range (hm + 1)).flatMap fun dm => (List.range (hu + 1)).map fun du => (hm - dm, hu - du)),
          ¬ (rbar ≤ q.1 + q.2 ∨ pm + pu = 0) ∧
          (pm : ℚ) / (pm + pu) * resampleV j rbar n (pm - 1) pu (q.1 + 1) q.2 +
            (pu : ℚ) / (pm + pu) * resampleV j rbar n pm (pu - 1) q.1 (q.2 + 1) = resampleV j rbar (n + 1) pm pu hm hu
      then Classical.choose hq else (hm + 1, 0)

/-- (helper) The greedy strategy attains the dynamic program's value. -/
theorem greedy_eq (j rbar : ℕ) :
    ∀ n pm pu hm hu h, stratVal j rbar (greedy j rbar) n pm pu hm hu h = resampleV j rbar n pm pu hm hu := by
  intro n
  induction n with
  | zero => intro pm pu hm hu h; simp [stratVal, resampleV]
  | succ n ih =>
    intro pm pu hm hu h
    by_cases hj : j ≤ hm
    · simp [stratVal, resampleV, hj]
    classical
    by_cases hq : ∃ q ∈ ((List.range (hm + 1)).flatMap fun dm => (List.range (hu + 1)).map fun du => (hm - dm, hu - du)),
          ¬ (rbar ≤ q.1 + q.2 ∨ pm + pu = 0) ∧
          (pm : ℚ) / (pm + pu) * resampleV j rbar n (pm - 1) pu (q.1 + 1) q.2 +
            (pu : ℚ) / (pm + pu) * resampleV j rbar n pm (pu - 1) q.1 (q.2 + 1) = resampleV j rbar (n + 1) pm pu hm hu
    · have hg : greedy j rbar h (n + 1) pm pu hm hu = Classical.choose hq := by
        simp only [greedy]; rw [dite_eq_left hq]
      obtain ⟨hmem, hbad, hval⟩ := Classical.choose_spec hq
      have hmem' := (mem_opts hm hu _).mp hmem
      rw [← hval]
      simp only [stratVal, hg]
      rw [ite_eq_right hj, ite_eq_left ⟨hmem'.1, hmem'.2, hbad⟩, ih, ih]
    · have hg : greedy j rbar h (n + 1) pm pu hm hu = (hm + 1, 0) := by
        simp only [greedy]; rw [dite_eq_right hq]
      have hz : resampleV j rbar (n + 1) pm pu hm hu = 0 := by
        rcases foldl_max_att (fun q : ℕ × ℕ => rbar ≤ q.1 + q.2 ∨ pm + pu = 0)
          (fun q => (pm : ℚ) / (pm + pu) * resampleV j rbar n (pm - 1) pu (q.1 + 1) q.2 +
            (pu : ℚ) / (pm + pu) * resampleV j rbar n pm (pu - 1) q.1 (q.2 + 1))
          ((List.range (hm + 1)).flatMap fun dm => (List.range (hu + 1)).map fun du => (hm - dm, hu - du)) 0
          with h0 | ⟨q, hqm, hqb, hqv⟩
        · simp only [resampleV, ite_eq_right hj]; exact h0
        · exact absurd ⟨q, hqm, hqb, by simp only [resampleV, ite_eq_right hj] at hqv ⊢; exact hqv.symm⟩ hq
      rw [hz]
      simp only [stratVal, hg]
      rw [ite_eq_right hj, ite_eq_right (by omega)]

/-- **The dynamic program is the best adversary's chance.** For every number of appointments and every state, no
strategy of the resampling game (`stratVal`) reaches `j` marked at once with a larger chance than `resampleV`, and some
strategy attains it, whatever the history. -/
theorem resample_optimal (j rbar n pm pu hm hu : ℕ) :
    (∀ st h, stratVal j rbar st n pm pu hm hu h ≤ resampleV j rbar n pm pu hm hu) ∧
      ∃ st : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ, ∀ h,
        stratVal j rbar st n pm pu hm hu h = resampleV j rbar n pm pu hm hu := by
  exact ⟨fun st h => strat_le j rbar st n pm pu hm hu h, ⟨greedy j rbar, fun h => greedy_eq j rbar n pm pu hm hu h⟩⟩

set_option maxRecDepth 100000 in
/-- **Section 13's `0.2279` is the best silencing adversary's chance.** Among `32` eligible standbys, `5` marked, with
at most two holding at once, no strategy brings two marked to hold seats at once within six appointments with chance
above `5737/25172`, and some strategy attains it. -/
theorem worked_resample_optimal :
    (∀ st h, stratVal 2 2 st 6 5 27 0 0 h ≤ 5737 / 25172) ∧
      ∃ st : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ, stratVal 2 2 st 6 5 27 0 0 [] = 5737 / 25172 := by
  have hv : resampleV 2 2 6 5 27 0 0 = 5737 / 25172 := by decide +kernel
  obtain ⟨h1, st, h2⟩ := resample_optimal 2 2 6 5 27 0 0
  exact ⟨fun st h => hv ▸ h1 st h, st, hv ▸ h2 []⟩

end Worked

/-! ## Proposition 13.16(4): one reserve shared by obligations that meet the same outage -/

section Joint

variable {ι σ β ρ : Type*} [Fintype ι]

/-- **Proposition 13.16(4), one reserve kept.** Obligations `i ∈ ι` share the admitted set of outages `σ`, one outage
for all of them; obligation `i` sees the class `obs i s` of the outage when it must choose, has its charge `c i` before
the outage is known and the charge `v i j s` of route `j` in outage `s`; `eligJ` says when a choice of one route for
each obligation can run and meet its deadlines in `s`, together. The rules `rules i` (one route for each class of
obligation `i`) keep every admitted outage within the reserve `R`, held once and debited by each route as it runs,
when in every outage their choice is eligible and the charges, with the `c i`, sum to at most `R`. -/
def JointKeeps (R : ℝ) (c : ι → ℝ) (obs : ι → σ → β) (eligJ : (ι → ρ) → σ → Prop) (v : ι → ρ → σ → ℝ)
    (rules : ι → β → ρ) : Prop :=
  ∀ s, eligJ (fun i => rules i (obs i s)) s ∧ ∑ i, c i + ∑ i, v i (rules i (obs i s)) s ≤ R

/-- **Proposition 13.16(4), the condition.** Rules keep every admitted outage within `R` exactly when their choice is
eligible in every outage and `R ≥ Σ_i c_i + max_{s ∈ S} Σ_i v_{i ρ_i(B_i(s))}(s)`. -/
theorem joint_keeps_iff [Fintype σ] [Nonempty σ] (R : ℝ) (c : ι → ℝ) (obs : ι → σ → β)
    (eligJ : (ι → ρ) → σ → Prop) (v : ι → ρ → σ → ℝ) (rules : ι → β → ρ) :
    JointKeeps R c obs eligJ v rules ↔ (∀ s, eligJ (fun i => rules i (obs i s)) s) ∧
      ∑ i, c i + univ.sup' univ_nonempty (fun s => ∑ i, v i (rules i (obs i s)) s) ≤ R := by
  constructor
  · intro h
    refine ⟨fun s => (h s).1, ?_⟩
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := σ))
      (fun s => ∑ i, v i (rules i (obs i s)) s)
    rw [hs₀]
    exact (h s₀).2
  · rintro ⟨he, hR⟩ s
    refine ⟨he s, le_trans ?_ hR⟩
    have := Finset.le_sup' (fun s => ∑ i, v i (rules i (obs i s)) s) (mem_univ s)
    linarith

/-- **Proposition 13.16(4), the least joint reserve exists.** With finitely many outages, classes and routes, if some
rules make an eligible choice in every outage, there is a least reserve `R₀` (namely `Σ_i c_i + min_ρ max_s Σ_i v`)
such that rules keep every admitted outage within `R` exactly when `R ≥ R₀`. -/
theorem joint_least_exists [Fintype σ] [Nonempty σ] [Fintype β] [Fintype ρ] [DecidableEq ι] [DecidableEq β]
    (c : ι → ℝ) (obs : ι → σ → β) (eligJ : (ι → ρ) → σ → Prop) (v : ι → ρ → σ → ℝ)
    (helig : ∃ rules : ι → β → ρ, ∀ s, eligJ (fun i => rules i (obs i s)) s) :
    ∃ R₀ : ℝ, ∀ R, (∃ rules, JointKeeps R c obs eligJ v rules) ↔ R₀ ≤ R := by
  classical
  set El := (univ : Finset (ι → β → ρ)).filter fun rules => ∀ s, eligJ (fun i => rules i (obs i s)) s
  have hne : El.Nonempty := by
    obtain ⟨r, hr⟩ := helig
    exact ⟨r, Finset.mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  set worst : (ι → β → ρ) → ℝ := fun rules => univ.sup' univ_nonempty (fun s => ∑ i, v i (rules i (obs i s)) s)
  obtain ⟨r₀, hr₀, hmin⟩ := El.exists_min_image worst hne
  refine ⟨∑ i, c i + worst r₀, fun R => ⟨?_, fun hR => ⟨r₀, ?_⟩⟩⟩
  · rintro ⟨rules, hk⟩
    rw [joint_keeps_iff] at hk
    have := hmin rules (Finset.mem_filter.mpr ⟨mem_univ _, hk.1⟩)
    have h2 := hk.2
    simp only [worst] at this ⊢
    linarith
  · rw [joint_keeps_iff]
    exact ⟨(Finset.mem_filter.mp hr₀).2, hR⟩

/-- **Proposition 13.16(4), at most the sum apart.** Where routes eligible apart are eligible together (`hcomp`), if
each obligation alone keeps the reserve `R i` (part 1, `Veil.Panels3.fallback_reserve_iff`: some rule on its own
classes whose route is eligible and whose charge with `c i` is at most `R i` in every outage), the rules least apart
keep the shared reserve `Σ_i R i`: the least joint reserve is at most the sum of the least reserves apart. -/
theorem joint_le_sum_apart (c : ι → ℝ) (obs : ι → σ → β) (eligJ : (ι → ρ) → σ → Prop) (v : ι → ρ → σ → ℝ)
    (eligI : ι → ρ → σ → Prop) (hcomp : ∀ s (ch : ι → ρ), (∀ i, eligI i (ch i) s) → eligJ ch s) (R : ι → ℝ)
    (hR : ∀ i, ∃ r : β → ρ, ∀ s, eligI i (r (obs i s)) s ∧ c i + v i (r (obs i s)) s ≤ R i) :
    ∃ rules, JointKeeps (∑ i, R i) c obs eligJ v rules := by
  choose r hr using hR
  refine ⟨r, fun s => ⟨hcomp s _ fun i => (hr i s).1, ?_⟩⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (hr i s).2

/-- **Proposition 13.16(4), equal to the sum on a product.** Let the outages be a product, `s : ι → τ` with obligation
`i` meeting `s i`, its classes `o i`, eligibility `e i` and charges `w i` depending on its own coordinate alone, and a
choice eligible together exactly when each route is eligible for its own obligation. Then rules keep the shared
reserve `R` exactly when there are reserves `R i`, each kept by obligation `i` alone, with `Σ_i R i ≤ R`: the least
joint reserve is the sum of the least reserves apart. -/
theorem joint_product_iff {τ : Type*} [Fintype τ] [Nonempty τ] [DecidableEq ι] (R : ℝ) (c : ι → ℝ)
    (o : ι → τ → β) (e : ι → ρ → τ → Prop) (w : ι → ρ → τ → ℝ) :
    (∃ rules, JointKeeps R c (fun i (s : ι → τ) => o i (s i)) (fun ch s => ∀ i, e i (ch i) (s i))
        (fun i j s => w i j (s i)) rules) ↔
      ∃ Ri : ι → ℝ, (∀ i, ∃ r : β → ρ, ∀ t, e i (r (o i t)) t ∧ c i + w i (r (o i t)) t ≤ Ri i) ∧
        ∑ i, Ri i ≤ R := by
  constructor
  · rintro ⟨rules, hk⟩
    set f : ι → τ → ℝ := fun i t => w i (rules i (o i t)) t
    have hmax : ∀ i, ∃ t ∈ (univ : Finset τ), ∀ t' ∈ (univ : Finset τ), f i t' ≤ f i t :=
      fun i => Finset.exists_max_image univ (f i) univ_nonempty
    choose t₀ _ ht₀ using hmax
    refine ⟨fun i => c i + f i (t₀ i), fun i => ⟨rules i, fun t => ⟨?_, ?_⟩⟩, ?_⟩
    · exact (hk fun _ => t).1 i
    · have := ht₀ i t (mem_univ _)
      simp only [f] at this ⊢
      linarith
    · have := (hk t₀).2
      rw [Finset.sum_add_distrib]
      exact this
  · rintro ⟨Ri, hRi, hsum⟩
    obtain ⟨rules, hk⟩ := joint_le_sum_apart c (fun i (s : ι → τ) => o i (s i))
      (fun ch s => ∀ i, e i (ch i) (s i)) (fun i j s => w i j (s i)) (fun i j s => e i j (s i))
      (fun s ch h => h) Ri (fun i => by
        obtain ⟨r, hr⟩ := hRi i
        exact ⟨r, fun s => hr (s i)⟩)
    exact ⟨rules, fun s => ⟨(hk s).1, (hk s).2.trans hsum⟩⟩

/-- **Proposition 10.20(b), the rise a joining fallback causes, from above.** Obligations `ι` already share a reserve
and the schedule's obligations `κ` join it. Where routes eligible for each group are eligible together, if the
earlier ones keep `R₀` and the new ones alone keep `R₁`, all of them keep `R₀ + R₁`: the rise in the least joint
reserve is at most the joining obligations' own least reserve. -/
theorem joint_rise_le {κ : Type*} [Fintype κ] (c : ι ⊕ κ → ℝ) (obs : ι ⊕ κ → σ → β)
    (eligJ : (ι ⊕ κ → ρ) → σ → Prop) (v : ι ⊕ κ → ρ → σ → ℝ) (eligO : (ι → ρ) → σ → Prop)
    (eligN : (κ → ρ) → σ → Prop)
    (hcomp : ∀ s (ch : ι ⊕ κ → ρ), eligO (fun i => ch (Sum.inl i)) s → eligN (fun k => ch (Sum.inr k)) s →
      eligJ ch s)
    (R₀ R₁ : ℝ) (rO : ι → β → ρ) (rN : κ → β → ρ)
    (hO : JointKeeps R₀ (fun i => c (Sum.inl i)) (fun i => obs (Sum.inl i)) eligO (fun i => v (Sum.inl i)) rO)
    (hN : JointKeeps R₁ (fun k => c (Sum.inr k)) (fun k => obs (Sum.inr k)) eligN (fun k => v (Sum.inr k)) rN) :
    JointKeeps (R₀ + R₁) c obs eligJ v (Sum.elim rO rN) := by
  intro s
  refine ⟨hcomp s _ (hO s).1 (hN s).1, ?_⟩
  have h1 := (hO s).2
  have h2 := (hN s).2
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith

/-- **Proposition 10.20(b), the rise from below.** Where a choice that runs together runs for the earlier obligations
alone (`hres`) and charges are nonnegative, if all of them keep `R`, the earlier ones keep `R − Σ_k c_k`: the rise is
at least what the joining obligations charge before the outage is known. -/
theorem joint_rise_ge {κ : Type*} [Fintype κ] (c : ι ⊕ κ → ℝ) (obs : ι ⊕ κ → σ → β)
    (eligJ : (ι ⊕ κ → ρ) → σ → Prop) (v : ι ⊕ κ → ρ → σ → ℝ) (eligO : (ι → ρ) → σ → Prop)
    (hres : ∀ s (ch : ι ⊕ κ → ρ), eligJ ch s → eligO (fun i => ch (Sum.inl i)) s)
    (hv : ∀ k j s, 0 ≤ v (Sum.inr k) j s) (R : ℝ) (rules : ι ⊕ κ → β → ρ)
    (h : JointKeeps R c obs eligJ v rules) :
    JointKeeps (R - ∑ k, c (Sum.inr k)) (fun i => c (Sum.inl i)) (fun i => obs (Sum.inl i)) eligO
      (fun i => v (Sum.inl i)) (fun i => rules (Sum.inl i)) := by
  intro s
  refine ⟨hres s _ (h s).1, ?_⟩
  have h1 := (h s).2
  simp only [Fintype.sum_sum_type] at h1
  have h2 : 0 ≤ ∑ k, v (Sum.inr k) (rules (Sum.inr k) (obs (Sum.inr k) s)) s :=
    Finset.sum_nonneg fun k _ => hv _ _ _
  linarith

/-- **Proposition 13.16(4), the worked numbers** (`examples/joint_reserve.py`). Two obligations with `c_i = 0` and one
route each, charging `(2, 8)` and `(8, 2)` in two outages (`Veil.Panels3.exV2`): each needs `8` apart (`8` kept, `7`
not), `16` in all; one reserve held for both when they meet the same outage needs `10` (`10` kept, `9` not); when
each may meet a different outage during the promise (the product of the two), `16` again (`16` kept, `15` not). -/
theorem worked_joint_reserve :
    (∀ i : Fin 2, (∀ s, Veil.Panels3.exV2 i s ≤ 8) ∧ ¬ ∀ s, Veil.Panels3.exV2 i s ≤ 7) ∧
    JointKeeps (ρ := Unit) 10 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i s) (fun _ _ => ()) ∧
    ¬ JointKeeps (ρ := Unit) 9 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i s) (fun _ _ => ()) ∧
    JointKeeps (ρ := Unit) 16 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2 → Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i (s i)) (fun _ _ => ()) ∧
    ¬ JointKeeps (ρ := Unit) 15 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2 → Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i (s i)) (fun _ _ => ()) := by
  have hle : ∀ i t, Veil.Panels3.exV2 i t ≤ 8 := by
    intro i t; fin_cases i <;> fin_cases t <;> norm_num [Veil.Panels3.exV2]
  refine ⟨fun i => ⟨hle i, fun h => ?_⟩, fun s => ⟨trivial, ?_⟩, fun h => ?_, fun s => ⟨trivial, ?_⟩, fun h => ?_⟩
  · fin_cases i
    · have := h 1; norm_num [Veil.Panels3.exV2] at this
    · have := h 0; norm_num [Veil.Panels3.exV2] at this
  · fin_cases s <;> simp [Fin.sum_univ_two, Veil.Panels3.exV2] <;> norm_num
  · have := (h 0).2
    simp [Fin.sum_univ_two, Veil.Panels3.exV2] at this
    norm_num at this
  · simp only [Fin.sum_univ_two, Finset.sum_const_zero, zero_add]
    linarith [hle 0 (s 0), hle 1 (s 1)]
  · have := (h ![1, 0]).2
    simp [Fin.sum_univ_two, Veil.Panels3.exV2] at this
    norm_num at this


/-- **Proposition 10.20(b), admission with the fallback's charge (Proposition 5.3's commitment game,
`Veil.Viability.commitGame`).** The world state `r` lists what the decisions and reservations already admitted carry
in each coming round; the schedule carries its plans' certified hazards `d` (its reach `Σ_t C(e^S_t)` is `d.sum`)
and its fallback's charge `ΔR`, the reserve `R` of Proposition 13.16 or, where the fallback joins a shared reserve,
the rise it causes in their least joint reserve (`joint_rise_le`, `joint_rise_ge`). Listed in the admitted schedule
`d'` at whatever rounds, and charged in full (`d'.sum = d.sum + ΔR`), with the pause on every menu, the admission
passes the round's spend premise and leaves the ledger state viable (the allowance never overdrawn, on every path)
exactly when `r.sum + Σ_t C(e^S_t) + ΔR ≤ ℓ`: when the schedule and its charge fit in what is free of earlier
reservations. -/
theorem schedule_joint_admit (menu : List ℝ≥0 → Finset (List ℝ≥0)) (hpause : ∀ r, ([] : List ℝ≥0) ∈ menu r)
    (r d d' : List ℝ≥0) (ℓ ΔR : ℝ≥0) (hd' : d'.sum = d.sum + ΔR) :
    ((Veil.Viability.commitGame menu).hazard r d' ≤ ℓ ∧
      ∀ r' ∈ (Veil.Viability.commitGame menu).next r d',
        Veil.Viability.Viable (Veil.Viability.commitGame menu) r' (ℓ - (Veil.Viability.commitGame menu).hazard r d')) ↔
    r.sum + d.sum + ΔR ≤ ℓ := by
  rw [Veil.Viability.admit_viable_iff menu hpause r d' ℓ, hd', add_assoc]

/-- **Proposition 10.20(b), the bound of Theorem 5.1 left as it was.** Run the commitment game along a process: at
each history the world state `st h` is what is outstanding, the action `act h` is a schedule from the menu admitted
only when it fits (`(st h).sum + (act h).sum` within the allowance left, as `schedule_joint_admit` requires; the pause
always fits), and the next state is what both carry afterwards. If the start's outstanding reach fits in `ℓ₀` and each
round's certified hazard covers the chance of a harm in it where the certificate holds (Theorem 5.1's cover premise),
the chance of a harm within `T` rounds is at most the chance that the certificate fails within them plus `ℓ₀`
(`Veil.Viability.viable_ledger`). -/
theorem schedule_joint_ledger {α : Type} [Fintype α] (menu : List ℝ≥0 → Finset (List ℝ≥0))
    (hpause : ∀ r, ([] : List ℝ≥0) ∈ menu r) (P : Veil.Process α) (harm : List α → α → Bool)
    (cert : List α → Bool) (st act : List α → List ℝ≥0) (ℓ₀ : ℝ≥0)
    (hcover : ∀ h, Veil.Reach P h → cert h = true →
      Veil.harmNext P harm h ≤ (Veil.Viability.commitGame menu).hazard (st h) (act h))
    (hnext : ∀ h x, Veil.Reach P (x :: h) → cert (x :: h) = true →
      st (x :: h) = (Veil.Viability.addSched (st h) (act h)).tail)
    (htest : ∀ h, (st h).sum + (act h).sum ≤ Veil.Viability.gameLedger (Veil.Viability.commitGame menu) st act ℓ₀ h)
    (hstart : (st []).sum ≤ ℓ₀) (hcert : cert [] = true) (T : ℕ) :
    Veil.harmWithin P harm T [] ≤ Veil.failWithin P cert T [] + ℓ₀ := by
  refine Veil.Viability.viable_ledger (Veil.Viability.commitGame menu) P harm cert st act ℓ₀ hcover
    (fun h x hr hc => ?_) (fun h _ _ _ => ?_) ((Veil.Viability.commit_viable_iff menu hpause _ _).mpr hstart) hcert T
  · rw [hnext h x hr hc]
    exact Finset.mem_singleton_self _
  · exact (Veil.Viability.admit_viable_iff menu hpause (st h) (act h) _).mpr (htest h)

end Joint

/-! ## Proposition 13.17(4): slots committed before the outage shows itself -/

section Slots

/-- **Proposition 13.17(4).** Let the slots that can serve obligation `i` depend on the outage, `E i s`, and let slots
be committed before the outage shows itself. One assignment (injective: each obligation its own slot) serves every
outage of a class `B` the rule cannot yet tell apart exactly when it is an assignment for the sets
`⋂_{s ∈ B} E i s`; so part 1 (Hall's condition, `Veil.Panels3.slots_assignable_iff`) applies to those sets, class by
class: such an assignment exists exactly when every set `R` of obligations has at least `|R|` slots in
`⋃_{i ∈ R} ⋂_{s ∈ B} E i s`. Obligations sharing a reserve are matched together by taking `ι` to be all of them. -/
theorem class_slots_iff {ι σ α : Type*} [Fintype α] [DecidableEq α] (E : ι → σ → Finset α) (B : Finset σ) :
    ((∃ f : ι → α, Function.Injective f ∧ ∀ s ∈ B, ∀ i, f i ∈ E i s) ↔
      ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ B.inf (E i)) ∧
    ((∃ f : ι → α, Function.Injective f ∧ ∀ s ∈ B, ∀ i, f i ∈ E i s) ↔
      ∀ R : Finset ι, R.card ≤ (R.biUnion fun i => B.inf (E i)).card) := by
  have h1 : (∃ f : ι → α, Function.Injective f ∧ ∀ s ∈ B, ∀ i, f i ∈ E i s) ↔
      ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ B.inf (E i) := by
    simp only [Finset.mem_inf]
    exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, fun i s hs => h s hs i⟩, fun ⟨f, hf, h⟩ => ⟨f, hf, fun s hs i => h i s hs⟩⟩
  exact ⟨h1, h1.trans (Veil.Panels3.slots_assignable_iff _)⟩

end Slots

end Veil.Panels4
