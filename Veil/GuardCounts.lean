/-
veil: release 57, numbers that follow from the threats, and from public counts (Section S4.9), and four remarks of
Sections 7, 11, and 13. PROOFS, 23 December 2026.
The statements are those of statements/GuardCounts_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PanelMoments
import Veil.Bottleneck
import Veil.Review7

/-!
# Veil.GuardCounts: states and units, outside compute, intervals, standbys, makers, and four remarks

Section S4.9, "Numbers that follow from the threats, and from public counts".
1. **States and units.** `states_iff`: some placement of seats on `J` states and some quorum hold against `j` compelled
   states while `j'` others are cut off exactly when `J ≥ 3 j + 2 j' + 1`; `states_most`; `reach_iff`: if every seat
   answers to `d` states, against one compelled state exactly when `J ≥ 3 d + 1`; `units_floor`: more than `3 (m + x) /
   κ` units; `worked_states`, `worked_units`, `worked_compromise`. Safe and live are stated of sets of approving seats
   (`SafeFor`, `LiveFor`), and the counts of Propositions 12.6 and 12.11 are derived.
2. **Compute outside.** `outside_le`, `outside_attained` (part 1), `capacity_share_iff`, `capacity_party_iff` (part 2),
   `refuse_safer_iff` (part 3), `worked_compute`. Units of work are amounts: work is divisible.
3. **Terms and intervals.** `chain_one_meter`, `chain_charge`, `chain_each_meter` (part 1), `rounds_charged_iff` (part
   2), `interval_iff` (part 3), `worked_interval`, `worked_devices`.
4. **The pool of standbys.** `standby_count_le`, `standby_count_attained`, `count_le_union` (part 1), `standby_floor`
   (part 2), and the figures, over the appointments of `Veil.Panels4` and `Veil.Review7`.
5. **Parts from several makers.** `windows_le`, `makers_all_down` (a grid of rounds), `makers_at_once` (continuous time,
   by refining grids), `worked_makers`. The premise is the text's rate in this form: given everything that has happened
   before time `a`, all makers of any set `S` have a break from `a` on and before `b` with chance at most
   `∏_{i ∈ S} (1 − exp (−λ_i (b − a)))`. That breaks at rates of at most `λ_i` satisfy it, as thinnings of independent
   Poisson processes, is the text's step and is not proved here.

And four remarks.
6. `silent_failure_two_point`, `clean_record_product`, `worked_attempts` (Section S5.11, failures that show nothing);
   `common_part_unique`, `worked_common_part` (the form `s + (1 − s) ρ^k` of Section 7, read on study 5);
   `blind_le_two_plants`, `two_plants_fix_blind` (two plants of one class in a batch); `combined_rate_cond`,
   `combined_rate_past` (Proposition 13.2 without independence).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

namespace Veil.GuardCounts

/-! ### 1. States and units -/

section States

/-- (definition) A quorum `Q` is safe when the seats in `cap` are captured: any two sets of at least `Q` seats share a
seat that is not captured, so that no two conflicting entries can pass. -/
def SafeFor {N : ℕ} (Q : ℕ) (cap : Finset (Fin N)) : Prop :=
  ∀ A B : Finset (Fin N), Q ≤ #A → Q ≤ #B → ∃ i ∈ A ∩ B, i ∉ cap

/-- (definition) A quorum `Q` is live when the seats in `out` approve nothing: at least `Q` seats are left. -/
def LiveFor {N : ℕ} (Q : ℕ) (out : Finset (Fin N)) : Prop := Q ≤ #outᶜ

/-- (helper) Safety as a count (Proposition 12.6(1)). -/
theorem safe_iff {N : ℕ} (Q : ℕ) (hQ : Q ≤ N) (cap : Finset (Fin N)) : SafeFor Q cap ↔ N + #cap < 2 * Q := by
  classical
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    -- a set of captured seats as large as the overlap must be, and the rest split
    have hc : #cap ≤ N := by simpa using card_le_univ cap
    obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq (s := cap) (n := min #cap Q) (min_le_left _ _)
    have h1 : #(Kᶜ) = N - min #cap Q := by rw [card_compl, Fintype.card_fin, hKc]
    obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq (s := Kᶜ) (n := Q - min #cap Q) (by omega)
    have h2 : #(Kᶜ \ X) = N - min #cap Q - (Q - min #cap Q) := by rw [card_sdiff_of_subset hX, h1, hXc]
    have hdis : Disjoint K X := disjoint_of_subset_right hX disjoint_compl_right
    have hdis' : Disjoint K (Kᶜ \ X) := disjoint_of_subset_right sdiff_subset disjoint_compl_right
    obtain ⟨i, hi, hi'⟩ := h (K ∪ X) (K ∪ (Kᶜ \ X)) (by rw [card_union_of_disjoint hdis, hKc, hXc]; omega)
      (by rw [card_union_of_disjoint hdis', hKc, h2]; omega)
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi
    have : i ∉ K := fun h3 => hi' (hK h3)
    tauto
  · intro h A B hA hB
    by_contra hcon
    push Not at hcon
    have h1 : #(A ∩ B) ≤ #cap := card_le_card fun i hi => hcon i hi
    have h2 := card_union_add_card_inter A B
    have h3 : #(A ∪ B) ≤ N := by simpa using card_le_univ (A ∪ B)
    omega

/-- (helper) Liveness as a count (Proposition 12.11(1)). -/
theorem live_iff {N : ℕ} (Q : ℕ) (out : Finset (Fin N)) : LiveFor Q out ↔ Q + #out ≤ N := by
  have h : #out ≤ N := by simpa using card_le_univ out
  rw [LiveFor, card_compl, Fintype.card_fin]
  omega

/-- (definition) The seats of a set of states. -/
def seatsIn {N J : ℕ} (st : Fin N → Fin J) (S : Finset (Fin J)) : Finset (Fin N) := univ.filter fun i => st i ∈ S

/-- (helper) The seats of a set of states number the sum over its states. -/
theorem seatsIn_card {N J : ℕ} (st : Fin N → Fin J) (S : Finset (Fin J)) :
    #(seatsIn st S) = ∑ c ∈ S, #(seatsIn st {c}) := by
  classical
  unfold seatsIn
  have h : ∀ i ∈ univ.filter (fun i => st i ∈ S), st i ∈ S := fun i hi => (mem_filter.1 hi).2
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun c hc => ?_
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩

/-- (helper) Some set of `j` of the `J` states holds at least the share `j / J` of the seats. -/
theorem fullest_states {N J : ℕ} (st : Fin N → Fin J) (j : ℕ) (hj : j ≤ J) :
    ∃ S : Finset (Fin J), #S = j ∧ j * N ≤ J * #(seatsIn st S) := by
  obtain ⟨S, -, hS, h⟩ := exists_subset_avg' (fun c => (#(seatsIn st {c}) : ℝ)) j _ (univ : Finset (Fin J)) rfl
    (by simpa using hj)
  refine ⟨S, hS, ?_⟩
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← seatsIn_card, ← seatsIn_card, card_univ, Fintype.card_fin] at h
  have h1 : #(seatsIn st univ) = N := by simp [seatsIn]
  rw [h1] at h
  exact_mod_cast h

/-- (definition) The threat of Section S4.9, "States and units", part 1, for `J` states: some number of seats, some
placement of them on the states, and some quorum are safe and live against every `j` compelled states, whose seats are
all captured, while any `j'` others are cut off, their seats down (fewer than `j` or `j'` included). -/
def Withstands (J j j' : ℕ) : Prop :=
  ∃ (N Q : ℕ) (st : Fin N → Fin J), Q ≤ N ∧ ∀ S D : Finset (Fin J), #S ≤ j → #D ≤ j' →
    SafeFor Q (seatsIn st S) ∧ LiveFor Q (seatsIn st (S ∪ D))

/-- **How many states must hold seats (Section S4.9, "States and units", part 1).** Seats are placed on `J` states. A
quorum is safe and live against every `j` compelled states, whose seats are all captured, while any `j'` others are cut
off, their seats down (fewer than `j` or `j'` included), for some number of seats, some placement, and some quorum
exactly when `J ≥ 3 j + 2 j' + 1`. The number of seats does not help. -/
theorem states_iff (J j j' : ℕ) : Withstands J j j' ↔ 3 * j + 2 * j' + 1 ≤ J := by
  classical
  constructor
  · rintro ⟨N, Q, st, hQ, h⟩
    have h0 := (safe_iff Q hQ _).1 (h ∅ ∅ (by simp) (by simp)).1
    have hQ0 : 0 < Q := by omega
    have huniv : #(seatsIn st univ) = N := by simp [seatsIn]
    rcases le_or_gt J (j + j') with hJ | hJ
    · -- all states are compelled or cut off
      obtain ⟨S, hS⟩ : ∃ S : Finset (Fin J), #S = min j J :=
        (exists_subset_card_eq (s := (univ : Finset (Fin J))) (by simp)).imp fun _ h => h.2
      have h1 := (live_iff Q _).1 (h S Sᶜ (by omega) (by rw [card_compl, Fintype.card_fin]; omega)).2
      rw [union_compl, huniv] at h1
      omega
    · obtain ⟨S, hS, h1⟩ := fullest_states st j (by omega)
      obtain ⟨U, hU, h2⟩ := fullest_states st (j + j') (by omega)
      obtain ⟨S', hS', hS'c⟩ := exists_subset_card_eq (s := U) (n := j) (by omega)
      have h3 := (safe_iff Q hQ _).1 (h S ∅ hS.le (by simp)).1
      have h4 := (live_iff Q _).1 (h S' (U \ S') hS'c.le (by rw [card_sdiff_of_subset hS']; omega)).2
      rw [union_sdiff_of_subset hS'] at h4
      have h5 : (3 * j + 2 * j') * N < J * N := by nlinarith
      have := Nat.lt_of_mul_lt_mul_right h5
      omega
  · intro h
    refine ⟨J, J - j - j', id, by omega, fun S D hS hD => ?_⟩
    have h1 : ∀ T : Finset (Fin J), seatsIn (N := J) id T = T := fun T => by ext i; simp [seatsIn]
    rw [safe_iff _ (by omega), live_iff, h1, h1]
    have := card_union_le S D
    omega

/-- **The most compelled states that a placement holds against (Section S4.9, part 1).** With none cut off, some
placement of seats on `J ≥ 1` states and some quorum hold against every `j` compelled states exactly when `j ≤ ⌊(J − 1)
/ 3⌋`. -/
theorem states_most (J j : ℕ) (hJ : 1 ≤ J) : Withstands J j 0 ↔ j ≤ (J - 1) / 3 := by
  rw [states_iff]
  omega

/-- (definition) The seats that a state reaches: those that answer to it. -/
def reached {N J : ℕ} (answers : Fin N → Finset (Fin J)) (c : Fin J) : Finset (Fin N) :=
  univ.filter fun i => c ∈ answers i

/-- (definition) The threat of part 2: every seat of some number of seats answers to `d` different states of `J`, a
compelled state captures every seat that answers to it, and some quorum is safe and live against any one compelled
state. -/
def WithstandsOne (J d : ℕ) : Prop :=
  ∃ (N Q : ℕ) (answers : Fin N → Finset (Fin J)), 0 < N ∧ Q ≤ N ∧ (∀ i, #(answers i) = d) ∧
    ∀ c, SafeFor Q (reached answers c) ∧ LiveFor Q (reached answers c)

/-- **Seats that answer to several states (Section S4.9, "States and units", part 2).** Every seat answers to `d ≥ 1`
different states: its host, its operator's state of incorporation, its keyholders' residence. A compelled state captures
every seat that answers to it. Some placement of some seats and some quorum are safe and live against any one compelled
state exactly when `J ≥ 3 d + 1`. -/
theorem reach_iff (J d : ℕ) (hd : 1 ≤ d) : WithstandsOne J d ↔ 3 * d + 1 ≤ J := by
  classical
  constructor
  · rintro ⟨N, Q, answers, hN, hQ, hans, h⟩
    -- the reaches add up to `d N`
    have h1 : ∑ c : Fin J, #(reached answers c) = d * N := by
      simp only [reached, card_filter]
      rw [sum_comm]
      simp only [← card_filter, filter_mem_eq_inter, univ_inter, hans]
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hJ : 0 < J := by
      rcases Nat.eq_zero_or_pos J with h2 | h2
      · subst h2
        have h3 := hans ⟨0, hN⟩
        rw [eq_empty_of_isEmpty (answers ⟨0, hN⟩), card_empty] at h3
        omega
      · exact h2
    obtain ⟨c, hc⟩ : ∃ c : Fin J, d * N ≤ J * #(reached answers c) := by
      by_contra hcon
      push Not at hcon
      have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
      have h2 := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin J)) fun c _ => hcon c
      rw [← mul_sum, h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
      exact lt_irrefl _ h2
    have h2 := (safe_iff Q hQ _).1 (h c).1
    have h3 := (live_iff Q _).1 (h c).2
    have h4 : 3 * d * N < J * N := by nlinarith
    have := Nat.lt_of_mul_lt_mul_right h4
    omega
  · intro hJ
    obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
    -- seat `i` answers to the states `i, i + 1, …, i + d − 1`, counted round
    let answers : Fin (n + 1) → Finset (Fin (n + 1)) := fun i => univ.filter fun c => (c - i).val < d
    have hcount : ∀ i : Fin (n + 1), #(univ.filter fun c : Fin (n + 1) => (c - i).val < d) = d := fun i => by
      have h1 : (univ.filter fun c : Fin (n + 1) => (c - i).val < d) =
          (univ.filter fun c : Fin (n + 1) => c.val < d).map (Equiv.addRight i).toEmbedding := by
        ext c
        simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight,
          sub_eq_add_neg]
      rw [h1, card_map, Fin.card_filter_val_lt]
      omega
    have hreach : ∀ c : Fin (n + 1), #(reached answers c) = d := fun c => by
      have h1 : reached answers c = (univ.filter fun i : Fin (n + 1) => i.val < d).map
          (Equiv.subLeft c).toEmbedding := by
        ext i
        simp only [reached, answers, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.subLeft_symm_apply,
          neg_add_eq_sub]
      rw [h1, card_map, Fin.card_filter_val_lt]
      omega
    refine ⟨n + 1, n + 1 - d, answers, by omega, by omega, hcount, fun c => ?_⟩
    rw [safe_iff _ (by omega), live_iff, hreach]
    omega

/-- **The text's counts of states (Section S4.9).** One compelled state asks for four states, two for seven, and three
for ten. If host, incorporation, and residence may all differ, `d = 3`, one compelled state asks for ten; if a rule
keeps the three in one state, `d = 1`, for four again. -/
theorem worked_states (J : ℕ) :
    (Withstands J 1 0 ↔ 4 ≤ J) ∧ (Withstands J 2 0 ↔ 7 ≤ J) ∧ (Withstands J 3 0 ↔ 10 ≤ J) ∧
      (WithstandsOne J 3 ↔ 10 ≤ J) ∧ (WithstandsOne J 1 ↔ 4 ≤ J) := by
  exact ⟨states_iff J 1 0, states_iff J 2 0, states_iff J 3 0, reach_iff J 3 (by norm_num), reach_iff J 1 le_rfl⟩

/-- (helper) Part 3 of "States and units" in counts. The states hold `seats c` seats, `N`
in all. The function is to be safe and live, `N ≥ 3 F + 2 ℓ + 1`, when these are added up: a coalition of `m` counted
and `x` hidden units at the cap of `c` seats and the room `R` that it fills, with the seats of any `j` compelled states,
are captured; and the seats of any `j'` other states cut off, with the `reb` seats rebuilding, at least the share `a` of
all, are down. `U` units hold seats, at most `c` each beside the room (Proposition 12.8). With
`κ = 1 − 3 j / J − 2 j' / J − 2 a`: then `κ > 0`, and `U > 3 (m + x) / κ`, whatever `N` and whatever the cap. -/
theorem units_floor_counts (J j j' : ℕ) (seats : Fin J → ℕ) (m x c R reb U : ℕ) (a : ℝ)
    (ha : 0 ≤ a) (hreb : a * ∑ i, seats i ≤ reb)
    (hfit : ∀ S D : Finset (Fin J), Disjoint S D → #S ≤ j → #D ≤ j' →
      3 * ((m + x) * c + R + ∑ i ∈ S, seats i) + 2 * (∑ i ∈ D, seats i + reb) + 1 ≤ ∑ i, seats i)
    (hU : ∑ i, seats i ≤ c * U + R) :
    0 < 1 - 3 * (j : ℝ) / J - 2 * j' / J - 2 * a ∧
      3 * ((m : ℝ) + x) / (1 - 3 * (j : ℝ) / J - 2 * j' / J - 2 * a) < U := by
  classical
  have h0 := hfit ∅ ∅ (disjoint_empty_left _) (by simp) (by simp)
  have hN : 0 < ∑ i, seats i := by omega
  have hJ : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · subst h
      simp at hN
    · exact h
  -- fewer than all states are compelled or cut off
  have hjJ : j + j' < J := by
    by_contra hcon
    push Not at hcon
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin J), #S = min j J :=
      (exists_subset_card_eq (s := (univ : Finset (Fin J))) (by simp)).imp fun _ h => h.2
    have h1 := hfit S Sᶜ disjoint_compl_right (by omega) (by rw [card_compl, Fintype.card_fin]; omega)
    have h2 := sum_add_sum_compl S seats
    omega
  -- the fullest `j + j'` states, and among them the fullest `j`
  obtain ⟨W, -, hW, h1⟩ := exists_subset_avg' (fun i => (seats i : ℝ)) (j + j') _ (univ : Finset (Fin J)) rfl
    (by simpa using hjJ.le)
  obtain ⟨S, hS, hSc, h2⟩ := exists_subset_avg' (fun i => (seats i : ℝ)) j _ W rfl (by omega)
  have h3 := hfit S (W \ S) disjoint_sdiff hSc.le (by rw [card_sdiff_of_subset hS]; omega)
  have h4 : ∑ i ∈ W \ S, seats i + ∑ i ∈ S, seats i = ∑ i ∈ W, seats i := sum_sdiff hS
  rw [card_univ, Fintype.card_fin] at h1
  rw [hW] at h2
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hN' : (0 : ℝ) < ∑ i, (seats i : ℝ) := by exact_mod_cast hN
  have h3' : 3 * (((m : ℝ) + x) * c + R + ∑ i ∈ S, (seats i : ℝ)) + 2 * (∑ i ∈ W \ S, (seats i : ℝ) + reb) + 1 ≤
      ∑ i, (seats i : ℝ) := by exact_mod_cast h3
  have h4' : ∑ i ∈ W \ S, (seats i : ℝ) + ∑ i ∈ S, (seats i : ℝ) = ∑ i ∈ W, (seats i : ℝ) := by exact_mod_cast h4
  have hU' : ∑ i, (seats i : ℝ) ≤ c * U + R := by exact_mod_cast hU
  push_cast at h1 h2 hreb
  have hs0 : 0 ≤ ∑ i ∈ S, (seats i : ℝ) := by positivity
  generalize ∑ i, (seats i : ℝ) = N at *
  generalize ∑ i ∈ S, (seats i : ℝ) = s at *
  generalize ∑ i ∈ W, (seats i : ℝ) = w at *
  -- the fullest `j` hold at least the share `j / J`
  have h5 : (j : ℝ) * N ≤ J * s := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, Nat.cast_zero, zero_mul]
      exact mul_nonneg hJ'.le hs0
    · have h6 : (0 : ℝ) < (j : ℝ) + j' := by positivity
      refine le_of_mul_le_mul_left ?_ h6
      calc ((j : ℝ) + j') * (j * N) = j * (((j : ℝ) + j') * N) := by ring
        _ ≤ j * (J * w) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j)
        _ = J * (j * w) := by ring
        _ ≤ J * (((j : ℝ) + j') * s) := mul_le_mul_of_nonneg_left h2 hJ'.le
        _ = _ := by ring
  have hκ : (1 - 3 * (j : ℝ) / J - 2 * j' / J - 2 * a) * J = J - 3 * j - 2 * j' - 2 * a * J := by field_simp
  set κ := 1 - 3 * (j : ℝ) / J - 2 * j' / J - 2 * a with hκd
  have hκ1 : κ ≤ 1 := by
    have h6 : 0 ≤ 3 * (j : ℝ) / J := by positivity
    have h7 : 0 ≤ 2 * (j' : ℝ) / J := by positivity
    linarith
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hmx : (0 : ℝ) ≤ (m : ℝ) + x := by positivity
  have hmain : 3 * ((m : ℝ) + x) * c + 3 * R + 1 ≤ κ * N := by
    refine le_of_mul_le_mul_right ?_ hJ'
    have h6 : κ * N * J = (J - 3 * j - 2 * j' - 2 * a * J) * N := by rw [← hκ]; ring
    rw [h6]
    have h7 := mul_le_mul_of_nonneg_right h3' hJ'.le
    have h8 := mul_le_mul_of_nonneg_right hreb hJ'.le
    have h9 : ∑ i ∈ W \ S, (seats i : ℝ) = w - s := by linarith
    rw [h9] at h7
    nlinarith
  have hκ0 : 0 < κ := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonpos_of_nonneg hcon hN'.le
    have h6 := mul_nonneg hmx hc0
    linarith
  refine ⟨hκ0, ?_⟩
  have hc : (0 : ℝ) < c := by
    rcases hc0.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add] at hU'
      have h6 := mul_le_mul_of_nonneg_left hU' hκ0.le
      rw [← h, mul_zero] at hmain
      nlinarith
    · exact h
  rw [div_lt_iff₀ hκ0]
  refine lt_of_mul_lt_mul_right ?_ hc0
  have h6 := mul_le_mul_of_nonneg_left hU' hκ0.le
  have h7 := mul_le_mul_of_nonneg_right hκ1 hR
  nlinarith

/-- **How many units must hold seats (Section S4.9, "States and units", part 3).** The seats are the set `E`; `st` is
the state of each and `u` its unit. `room`: the seats that newcomers may hold beyond the caps, which the coalition
fills. Each unit holds at most `c` seats beside the room. The function is to be safe and live, by one quorum `Q`, when
these are added up, as the table of Section 12.6 adds them: a coalition of `m` counted and `x` hidden units at `c` seats
each, the room, and the seats of any `j` compelled states, all captured; and the seats of any `j'` other states cut off,
with `reb` seats rebuilding, at least the share `a` of all, all down. With `κ = 1 − 3 j / J − 2 j' / J − 2 a`: then `κ >
0`, so that at `κ ≤ 0` no number of seats does it; and more than `3 (m + x) / κ` units hold seats, whatever the number
of seats and whatever the cap. -/
theorem units_floor {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J j j' : ℕ) (E room : Finset α) (st : α → Fin J)
    (u : α → ι) (m x c reb Q : ℕ) (a : ℝ) (ha : 0 ≤ a) (hreb : a * #E ≤ reb) (hroom : room ⊆ E)
    (hcap : ∀ i, #{y ∈ E \ room | u y = i} ≤ c)
    (hfit : ∀ S D : Finset (Fin J), Disjoint S D → #S ≤ j → #D ≤ j' →
      (m + x) * c + #room + #{y ∈ E | st y ∈ S} + #E < 2 * Q ∧
        (m + x) * c + #room + #{y ∈ E | st y ∈ S} + (#{y ∈ E | st y ∈ D} + reb) + Q ≤ #E) :
    0 < 1 - 3 * (j : ℝ) / J - 2 * j' / J - 2 * a ∧
      3 * ((m : ℝ) + x) / (1 - 3 * (j : ℝ) / J - 2 * j' / J - 2 * a) < #((E \ room).image u) := by
  have hfib : ∀ S : Finset (Fin J), #{y ∈ E | st y ∈ S} = ∑ i ∈ S, #{y ∈ E | st y = i} := fun S => by
    have h : ∀ y ∈ E.filter (fun y => st y ∈ S), st y ∈ S := fun y hy => (mem_filter.1 hy).2
    rw [card_eq_sum_card_fiberwise h]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hi⟩, h.2⟩⟩
  have hall : ∑ i, #{y ∈ E | st y = i} = #E := by
    rw [← hfib univ, filter_true_of_mem fun y _ => mem_univ _]
  have hU : #E ≤ c * #((E \ room).image u) + #room := by
    have h1 := units_needed (E \ room) u (fun _ => 1) c fun i => by simpa using hcap i
    have h2 := card_sdiff_add_card_eq_card hroom
    simp only [sum_const, smul_eq_mul, mul_one] at h1
    omega
  refine units_floor_counts J j j' (fun i => #{y ∈ E | st y = i}) m x c #room reb _ a ha ?_ (fun S D hSD hS hD => ?_) ?_
  · rw [hall]
    exact hreb
  · have h1 := hfit S D hSD hS hD
    rw [hall, ← hfib, ← hfib]
    omega
  · rw [hall]
    exact hU

/-- **The units of the text (Section S4.9).** One of `18` states compelled, a tenth of the seats rebuilding, a coalition
of six counted units and one missed: `3 (m + x) / κ` lies between `33` and `34`. So no cap brings the units below `34`.
-/
theorem worked_units (U : ℕ)
    (hU : 3 * (((6 : ℕ) : ℝ) + (1 : ℕ)) /
      (1 - 3 * ((1 : ℕ) : ℝ) / (18 : ℕ) - 2 * ((0 : ℕ) : ℝ) / (18 : ℕ) - 2 * (1 / 10)) < U) : 34 ≤ U := by
  have h : ((33 : ℕ) : ℝ) < U := lt_trans (by norm_num) hU
  exact_mod_cast h

/-- **The chance of a compromise (Section S4.9).** A chance of `1/1000` a day is `0.31` a year. And one theft in `13`
operator-years puts the one-sided `95%` upper limit below `1/1000` a day: at that rate or more, `4,745` days bring at
most one theft with chance at most `e^{−4.745} (1 + 4.745) < 1/20`. -/
theorem worked_compromise :
    |(1 - (1 - 1 / 1000) ^ 365 : ℝ) - 31 / 100| < 1 / 200 ∧ (13 * 365 / 1000 : ℝ) = 4745 / 1000 ∧
      Real.exp (-(4745 / 1000)) * (1 + 4745 / 1000) < 1 / 20 := by
  have h0 : (1 - 1 / 1000 : ℝ) ^ 365 = ((1 - 1 / 1000) ^ 73) ^ 5 := by rw [← pow_mul]
  refine ⟨by rw [h0, abs_lt]; constructor <;> norm_num, by norm_num, ?_⟩
  have h1 : (11495 / 100 : ℝ) ≤ Real.exp (223 / 47) := by
    refine le_of_pow_le_pow_left₀ (n := 47) (by norm_num) (Real.exp_pos _).le ?_
    rw [← Real.exp_nat_mul, show ((47 : ℕ) : ℝ) * (223 / 47) = (223 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc (11495 / 100 : ℝ) ^ 47 ≤ 2.7182818283 ^ 223 := by norm_num
      _ ≤ Real.exp 1 ^ 223 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
  have h2 : (11495 / 100 : ℝ) ≤ Real.exp (4745 / 1000) := h1.trans (Real.exp_le_exp.2 (by norm_num))
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)]
  linarith

end States

/-! ### 2. Compute outside -/

section Outside

variable {P : Type*} [Fintype P]

/-- (definition) What may run outside in a round. Party `p` had `r p` units of work refused, and `n p` of them, an
amount of work, run outside on `ops p` operations, at least `w` a unit; the compute outside that takes refused work
delivers at most `C` operations. -/
structure Outside (r : P → ℝ) (w C : ℝ) (n ops : P → ℝ) : Prop where
  /-- Amounts are not negative. -/
  nonneg : ∀ p, 0 ≤ n p
  /-- Only refused work moves. -/
  refused : ∀ p, n p ≤ r p
  /-- Each unit needs at least `w` operations. -/
  needs : ∀ p, w * n p ≤ ops p
  /-- The capacity outside. -/
  capacity : ∑ p, ops p ≤ C

/-- (definition) The charge of the work outside: a unit of party `p` is charged `γ + u p` if `p` is among the
adversary's parties `A`, and `u p` if not. -/
noncomputable def outsideCharge (γ : ℝ) (u : P → ℝ) (A : Finset P) (n : P → ℝ) : ℝ := by
  classical exact ∑ p, n p * ((if p ∈ A then γ else 0) + u p)

/-- (helper) One party alone sends work outside. -/
theorem outside_single [DecidableEq P] (r : P → ℝ) (w C : ℝ) (hw : 0 < w) (hr : ∀ p, 0 ≤ r p) (q : P) (y : ℝ)
    (hy : 0 ≤ y) (hyr : y ≤ r q) (hyC : y ≤ C / w) : Outside r w C (Pi.single q y) (Pi.single q (w * y)) := by
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, ?_⟩
  · rcases eq_or_ne p q with rfl | h
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
  · rcases eq_or_ne p q with rfl | h
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact hr p
  · rcases eq_or_ne p q with rfl | h
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
  · rw [sum_pi_single']
    simp only [mem_univ, ite_true]
    rw [mul_comm]
    exact (le_div_iff₀ hw).1 hyC

/-- (helper) Its charge. -/
theorem charge_single [DecidableEq P] (γ : ℝ) (u : P → ℝ) (A : Finset P) (q : P) (hq : q ∈ A) (y : ℝ) :
    outsideCharge γ u A (Pi.single q y) = (γ + u q) * y := by
  rw [outsideCharge, sum_eq_single q]
  · rw [Pi.single_eq_same]
    simp only [hq, ite_true]
    ring
  · intro p _ h
    rw [Pi.single_eq_of_ne h, zero_mul]
  · intro h
    exact absurd (mem_univ q) h

/-- **What a bound on outside compute certifies, part 1 (Section S4.9, "Uncovered compute").** At most `min (r, C / w)`
of the refused units run outside, and with `ū` at least every party's own charge `u p`, their charge is at most
`(γ + ū) min (r, C / w)`, whoever the adversary's parties are. -/
theorem outside_le (r n ops u : P → ℝ) (w C γ ubar : ℝ) (A : Finset P) (hw : 0 < w) (hγ : 0 ≤ γ) (hu : ∀ p, u p ≤ ubar)
    (hu0 : 0 ≤ ubar) (h : Outside r w C n ops) :
    ∑ p, n p ≤ min (∑ p, r p) (C / w) ∧ outsideCharge γ u A n ≤ (γ + ubar) * min (∑ p, r p) (C / w) := by
  have h1 : ∑ p, n p ≤ min (∑ p, r p) (C / w) := by
    refine le_min (sum_le_sum fun p _ => h.refused p) ((le_div_iff₀ hw).2 ?_)
    calc (∑ p, n p) * w = ∑ p, w * n p := by rw [mul_comm, mul_sum]
      _ ≤ ∑ p, ops p := sum_le_sum fun p _ => h.needs p
      _ ≤ C := h.capacity
  refine ⟨h1, ?_⟩
  calc outsideCharge γ u A n ≤ ∑ p, n p * (γ + ubar) := by
        rw [outsideCharge]
        refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (add_le_add ?_ (hu p)) (h.nonneg p)
        split_ifs
        exacts [le_rfl, hγ]
    _ = (γ + ubar) * ∑ p, n p := by rw [← sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (add_nonneg hγ hu0)

/-- **Part 1 is attained.** If every unit needs exactly `w` and one party `q` of the adversary's, with the largest `u
p`, has refused work for all the capacity, `C / w ≤ r q`, then `min (r, C / w)` units can run outside at the whole
charge. -/
theorem outside_attained (r u : P → ℝ) (w C γ : ℝ) (A : Finset P) (hw : 0 < w) (hC : 0 ≤ C) (hr : ∀ p, 0 ≤ r p) (q : P)
    (hq : q ∈ A) (hqC : C / w ≤ r q) :
    ∃ n ops : P → ℝ, Outside r w C n ops ∧ (∀ p, ops p = w * n p) ∧ ∑ p, n p = min (∑ p, r p) (C / w) ∧
      outsideCharge γ u A n = (γ + u q) * min (∑ p, r p) (C / w) := by
  classical
  have h1 : min (∑ p, r p) (C / w) = C / w :=
    min_eq_right (hqC.trans (single_le_sum (fun p _ => hr p) (mem_univ q)))
  refine ⟨Pi.single q (C / w), Pi.single q (w * (C / w)),
    outside_single r w C hw hr q _ (div_nonneg hC hw.le) hqC le_rfl, fun p => ?_, ?_, ?_⟩
  · rcases eq_or_ne p q with rfl | h
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
  · rw [h1, sum_pi_single']
    simp
  · rw [h1, charge_single γ u A q hq]

/-- **Part 2: the share of all refused work.** If the refused amounts, `C`, and `w` are all that is known, then for
`0 < ℓ < 1` the share of the refused work that runs outside is certified to be at most `ℓ`, that is, it is so in every
case that the knowledge allows, exactly when `C ≤ ℓ w r`. Read for a class of work with its own `r` and `w` it is the
same. -/
theorem capacity_share_iff (r : P → ℝ) (w C l : ℝ) (hw : 0 < w) (hC : 0 ≤ C) (hr : ∀ p, 0 ≤ r p) (hr0 : 0 < ∑ p, r p)
    (hl1 : l < 1) :
    (∀ n ops : P → ℝ, Outside r w C n ops → (∑ p, n p) / ∑ p, r p ≤ l) ↔ C ≤ l * w * ∑ p, r p := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    set R := ∑ p, r p with hR
    set t := min 1 (C / (w * R)) with ht
    have hwR : 0 < w * R := mul_pos hw hr0
    have ht0 : 0 ≤ t := le_min zero_le_one (div_nonneg hC hwR.le)
    have h1 := h (fun p => t * r p) (fun p => w * (t * r p)) ⟨fun p => mul_nonneg ht0 (hr p),
      fun p => mul_le_of_le_one_left (hr p) (min_le_left _ _), fun p => le_rfl, by
        rw [← mul_sum, ← mul_sum, ← hR]
        calc w * (t * R) = t * (w * R) := by ring
          _ ≤ C / (w * R) * (w * R) := mul_le_mul_of_nonneg_right (min_le_right _ _) hwR.le
          _ = C := div_mul_cancel₀ _ hwR.ne'⟩
    rw [← mul_sum, ← hR, mul_div_assoc, div_self hr0.ne', mul_one] at h1
    refine absurd h1 (not_le.2 (lt_min hl1 ((lt_div_iff₀ hwR).2 ?_)))
    linarith
  · intro h n ops hn
    rw [div_le_iff₀ hr0]
    have h1 := (outside_le r n ops 0 w C 0 0 ∅ hw le_rfl (fun _ => le_rfl) le_rfl hn).1.trans (min_le_right _ _)
    refine h1.trans ((div_le_iff₀ hw).2 ?_)
    linarith

/-- **Part 2: one party's share.** The share of party `q`'s refused work that runs outside is certified to be at most
`ℓ` exactly when `C ≤ ℓ w r_q`, with `q`'s own refused work on the right and not all of it. -/
theorem capacity_party_iff (r : P → ℝ) (w C l : ℝ) (hw : 0 < w) (hC : 0 ≤ C) (hr : ∀ p, 0 ≤ r p) (q : P) (hq : 0 < r q)
    (hl1 : l < 1) :
    (∀ n ops : P → ℝ, Outside r w C n ops → n q / r q ≤ l) ↔ C ≤ l * w * r q := by
  classical
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 := h _ _ (outside_single r w C hw hr q (min (r q) (C / w))
      (le_min hq.le (div_nonneg hC hw.le)) (min_le_left _ _) (min_le_right _ _))
    rw [Pi.single_eq_same, div_le_iff₀ hq] at h1
    refine absurd h1 (not_le.2 (lt_min ?_ ((lt_div_iff₀ hw).2 ?_)))
    · nlinarith
    · linarith
  · intro h n ops hn
    rw [div_le_iff₀ hq]
    have h1 : n q ≤ C / w := (single_le_sum (fun p _ => hn.nonneg p) (mem_univ q)).trans
      ((outside_le r n ops 0 w C 0 0 ∅ hw le_rfl (fun _ => le_rfl) le_rfl hn).1.trans (min_le_right _ _))
    refine h1.trans ((div_le_iff₀ hw).2 ?_)
    linarith

/-- **Part 3: when refusing everything is certified to be the less dangerous plan.** Let party `q` be the adversary's,
with the largest `u p`, and let `C / w` be at most its refused demand. Then the charge of the work outside is certified
to stay below a charge `V`, that of serving everything, `m γ ῑ + U`, exactly when `(γ + max u) C / w < V`. -/
theorem refuse_safer_iff (r u : P → ℝ) (w C γ V : ℝ) (A : Finset P) (hw : 0 < w) (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hr : ∀ p, 0 ≤ r p) (q : P) (hq : q ∈ A) (hu : ∀ p, u p ≤ u q) (hu0 : 0 ≤ u q) (hqC : C / w ≤ r q) :
    (∀ n ops : P → ℝ, Outside r w C n ops → outsideCharge γ u A n < V) ↔ (γ + u q) * (C / w) < V := by
  have h1 : min (∑ p, r p) (C / w) = C / w :=
    min_eq_right (hqC.trans (single_le_sum (fun p _ => hr p) (mem_univ q)))
  constructor
  · intro h
    obtain ⟨n, ops, hn, -, -, hc⟩ := outside_attained r u w C γ A hw hC hr q hq hqC
    rw [← h1, ← hc]
    exact h n ops hn
  · intro h n ops hn
    refine lt_of_le_of_lt (outside_le r n ops u w C γ (u q) A hw hγ hu hu0 hn).2 ?_
    rwa [h1]

/-- **The text's figures for compute.** At `73,700` tokens in and `14,800` out a second for a node of eight processors,
a billion calls a day of `1,000` tokens in and `100` out need `1,882` processors. `10²⁶` operations at `1.979 × 10¹⁵` a
second take `6,498` processors for `90` days and `1,602` for a year. -/
theorem worked_compute :
    |((10 ^ 9 * 1000 : ℝ) / (73700 * 86400) + 10 ^ 9 * 100 / (14800 * 86400)) * 8 - 1882| < 1 / 2 ∧
      |(10 ^ 26 : ℝ) / (1979 * 10 ^ 12 * (90 * 86400)) - 6498| < 1 / 2 ∧
      |(10 ^ 26 : ℝ) / (1979 * 10 ^ 12 * (365 * 86400)) - 1602| < 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

end Outside

/-! ### 3. Terms and intervals -/

section Terms

/-- **A chain of decisions under one meter (Section S4.9, "Terms and intervals", part 1).** Decision `i` of `n + 1`
starts at `S i` and its term ends at `E i`; `use i` is the exposure let through under it, by the time of its effects,
which end by `E i + B` (Proposition 12.20). One meter lets through at most `e` a unit of time, however many decisions
are live. Then the chain's use is at most the reservation `e` from the start of the first to the end of the last term
and its margin, `E n + B`. -/
theorem chain_one_meter (n : ℕ) (S E : ℕ → ℝ) (B e : ℝ) (use : ℕ → Measure ℝ) (hS : ∀ i ≤ n, S 0 ≤ S i)
    (hE : ∀ i ≤ n, E i ≤ E n) (hspan : S 0 ≤ E n + B) (hown : ∀ i ≤ n, use i (Set.Icc (S i) (E i + B))ᶜ = 0)
    (hmeter : ∀ s t, s ≤ t → ∑ i ∈ range (n + 1), use i (Set.Icc s t) ≤ ENNReal.ofReal (e * (t - s))) :
    ∑ i ∈ range (n + 1), use i Set.univ ≤ ENNReal.ofReal (e * (E n + B - S 0)) := by
  refine le_trans (sum_le_sum fun i hi => ?_) (hmeter _ _ hspan)
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h1 : (Set.univ : Set ℝ) ⊆ Set.Icc (S 0) (E n + B) ∪ (Set.Icc (S i) (E i + B))ᶜ := by
    intro y _
    by_cases hy : y ∈ Set.Icc (S i) (E i + B)
    · exact Or.inl ⟨(hS i hi').trans hy.1, hy.2.trans (by linarith [hE i hi'])⟩
    · exact Or.inr hy
  calc use i Set.univ ≤ use i (Set.Icc (S 0) (E n + B)) + use i (Set.Icc (S i) (E i + B))ᶜ :=
        (measure_mono h1).trans (measure_union_le _ _)
    _ = _ := by rw [hown i hi', add_zero]

/-- **The renewals' charges (part 1).** The first decision is charged for its term and the margin, and each renewal only
for the time that it adds. That is the chain's reservation: the margin `B` is charged once. -/
theorem chain_charge (n : ℕ) (S : ℝ) (E : ℕ → ℝ) (B e : ℝ) :
    e * (E 0 + B - S) + ∑ i ∈ range n, e * (E (i + 1) - E i) = e * (E n + B - S) := by
  rw [← mul_sum, sum_range_sub]
  ring

/-- **A meter for each decision charges the margin each time (part 1).** Let decision `i + 1` start when the term of
decision `i` ends. If each decision has a meter of its own, all together can let through `e` times the whole time and
`n + 1` margins, in place of one. -/
theorem chain_each_meter (n : ℕ) (S E : ℕ → ℝ) (B e : ℝ) (he : 0 ≤ e) (hB : 0 ≤ B) (hSE : ∀ i, S i ≤ E i)
    (hnext : ∀ i, S (i + 1) = E i) :
    ∃ use : ℕ → Measure ℝ, (∀ i, use i (Set.Icc (S i) (E i + B))ᶜ = 0) ∧
      (∀ i s t, s ≤ t → use i (Set.Icc s t) ≤ ENNReal.ofReal (e * (t - s))) ∧
      ∑ i ∈ range (n + 1), use i Set.univ = ENNReal.ofReal (e * (E n - S 0 + (n + 1) * B)) := by
  refine ⟨fun i => ENNReal.ofReal e • volume.restrict (Set.Icc (S i) (E i + B)), fun i => ?_, fun i s t hst => ?_, ?_⟩
  · rw [_root_.smul_apply, Measure.restrict_apply measurableSet_Icc.compl,
      Set.compl_inter_self, measure_empty, smul_zero]
  · rw [_root_.smul_apply, smul_eq_mul, ENNReal.ofReal_mul he]
    refine mul_le_mul_right ((Measure.restrict_apply_le _ _).trans ?_) _
    rw [Real.volume_Icc]
  · have h1 : ∀ i, (ENNReal.ofReal e • volume.restrict (Set.Icc (S i) (E i + B))) Set.univ =
        ENNReal.ofReal (e * (E i + B - S i)) := fun i => by
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_mul he]
    simp only [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg he (by linarith [hSE i]), ← mul_sum]
    congr 2
    clear h1
    induction n with
    | zero => simp; ring
    | succ n ih =>
      rw [sum_range_succ, ih, hnext n]
      push_cast
      ring

/-- **A term that ends before the round does (part 2).** The ledger charges a decision for every round in which it can
have effects, from its start `S` until `E + B`. Rounds last `T`, and round `k` runs from `k T` to `(k + 1) T`. No round
from `m` on is charged exactly when the term ends at least `B` before the end of round `m − 1`, `E + B ≤ m T`. -/
theorem rounds_charged_iff (S E B T : ℝ) (m : ℤ) (hT : 0 < T) (hS : S < E + B) :
    (∀ t, S ≤ t → t < E + B → ⌊t / T⌋ < m) ↔ E + B ≤ m * T := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 := h (max S (m * T)) (le_max_left _ _) (max_lt hS hcon)
    refine absurd h1 (not_lt.2 (Int.le_floor.2 ((le_div_iff₀ hT).2 (le_max_right _ _))))
  · intro h t _ ht
    exact Int.floor_lt.2 ((div_lt_iff₀ hT).2 (ht.trans_le h))

/-- **The longest interval (part 3).** With the margin `B = 2 R + I (1 / r − 1) + D` of Section 12.2, for a count that
may run at the share `r < 1` of true time, a decision that ends `B` before its round does gives up at most the share `ς`
of the round, `B ≤ ς T_r`, exactly when `I ≤ (ς T_r − 2 R − D) / (1 / r − 1)`. -/
theorem interval_iff (R D I r sh Tr : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    2 * R + I * (1 / r - 1) + D ≤ sh * Tr ↔ I ≤ (sh * Tr - 2 * R - D) / (1 / r - 1) := by
  have h : 0 < 1 / r - 1 := by
    rw [sub_pos, lt_div_iff₀ hr0]
    linarith
  rw [le_div_iff₀ h]
  constructor <;> intro h1 <;> linarith

/-- **The text's numbers for terms and intervals.** Ten rounds at `9 × 10⁻⁶` cost `9 × 10⁻⁵`, and one more round makes
`9.9 × 10⁻⁵`. With a round of a day, a count that may run `32.5%` slow, `R = 1`, `D = 5`, and `1%` of the day given up,
the interval may be `1,780` seconds to the nearest second, and a million chips that ask three sources that often need
`1,685` answers a second, to the nearest one, in place of `50,000` at a minute. -/
theorem worked_interval :
    (10 : ℝ) * (9 / 10 ^ 6) = 9 / 10 ^ 5 ∧ (11 : ℝ) * (9 / 10 ^ 6) = 99 / 10 ^ 6 ∧
      |((1 / 100 : ℝ) * 86400 - 2 * 1 - 5) / (1 / (675 / 1000) - 1) - 1780| < 1 / 2 ∧
      |(3 * 10 ^ 6 : ℝ) / 1780 - 1685| < 1 / 2 ∧ (3 * 10 ^ 6 : ℝ) / 60 = 50000 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-- **What two devices cost in the worked round (the end of Section S4.9).** At the common cap `θ = 0.2904` and
`γ = 1/1000`, `η = γ θ`. Dates `50` rounds apart, `d_q = 1/2`, cost `η T_q / d_q = 0.029`, `3.2` times the allowance
`9/1000`, and a tenth of the allowance pays for dates `1.5` rounds apart; at a spacing of `50` it lets a configuration
carry `0.009` units. A call unchecked is charged `10⁻⁷`: a check of one in a thousand costs `10⁻⁴`, about `1%` of the
allowance; what runs in the hour after a finding, of `24,500` calls a day, costs as much again, and in a day `27%`. -/
theorem worked_devices :
    |(1 / 1000 * (2904 / 10000) * 50 / (1 / 2) : ℝ) - 29 / 1000| < 1 / 2000 ∧
      |(1 / 1000 * (2904 / 10000) * 50 / (1 / 2) / (9 / 1000) : ℝ) - 32 / 10| < 1 / 20 ∧
      |(9 / 1000 / 10 * (1 / 2) / (1 / 1000 * (2904 / 10000)) : ℝ) - 15 / 10| < 1 / 20 ∧
      (9 / 1000 / 10 * (1 / 2) / 50 / (1 / 1000) : ℝ) = 9 / 1000 ∧
      (1 / 10 ^ 7 / (1 / 1000) : ℝ) = 1 / 10 ^ 4 ∧ |(1 / 10 ^ 4 / (9 / 1000) : ℝ) - 1 / 100| < 1 / 200 ∧
      |(24500 / 24 * (1 / 10 ^ 7) : ℝ) - 1 / 10 ^ 4| < 1 / 10 ^ 5 ∧
      |(24500 * (1 / 10 ^ 7) / (9 / 1000) : ℝ) - 27 / 100| < 1 / 200 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

end Terms

/-! ### 4. The floor on a pool of standbys -/

section Standbys

open Veil.Panels4

variable {α : Type} [Fintype α]

/-- (definition) The chance that the count of Section S4.9 rises at an appointment: `min (1, (A − k) / e_min)` at the
count `k`, and `0` from `A` on. -/
noncomputable def rise (A emin k : ℕ) : ℝ := min 1 (((A - k : ℕ) : ℝ) / emin)

/-- (definition) The chance that the count, now at `k`, stands at `j` or more after `n` more appointments, at each of
which it rises by one with chance `rise A emin k` and otherwise stays. -/
noncomputable def countTail (A emin j : ℕ) : ℕ → ℕ → ℝ
  | 0, k => if j ≤ k then 1 else 0
  | n + 1, k => rise A emin k * countTail A emin j n (k + 1) + (1 - rise A emin k) * countTail A emin j n k

/-- (helper) A rise has a chance between zero and one. -/
theorem rise_unit (A emin k : ℕ) : 0 ≤ rise A emin k ∧ rise A emin k ≤ 1 := by
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- (helper) A count at `j` or more stays there. -/
theorem countTail_top (A emin j : ℕ) : ∀ n k, j ≤ k → countTail A emin j n k = 1 := by
  intro n
  induction n with
  | zero => intro k h; simp only [countTail, h, ite_true]
  | succ n ih =>
    intro k h
    rw [countTail, ih k h, ih (k + 1) (by omega)]
    ring

/-- (helper) The tail is a chance. -/
theorem countTail_nonneg (A emin j : ℕ) : ∀ n k, 0 ≤ countTail A emin j n k := by
  intro n
  induction n with
  | zero => intro k; rw [countTail]; split_ifs <;> norm_num
  | succ n ih =>
    intro k
    rw [countTail]
    have h := rise_unit A emin k
    exact add_nonneg (mul_nonneg h.1 (ih _)) (mul_nonneg (by linarith [h.2]) (ih _))

/-- (helper) A higher count has the larger chance to end at `j` or more. -/
theorem countTail_mono (A emin j : ℕ) : ∀ n k, countTail A emin j n k ≤ countTail A emin j n (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [countTail, countTail]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  | succ n ih =>
    intro k
    have h := rise_unit A emin k
    have h' := rise_unit A emin (k + 1)
    rw [countTail, countTail]
    nlinarith [ih k, ih (k + 1), mul_nonneg (sub_nonneg.2 h.2) (sub_nonneg.2 (ih k)),
      mul_nonneg h'.1 (sub_nonneg.2 (ih (k + 1)))]

/-- (helper) A larger pool has the smaller chance. -/
theorem countTail_pool (A e e' j : ℕ) (he : 0 < e) (hee : e ≤ e') :
    ∀ n k, countTail A e' j n k ≤ countTail A e j n k := by
  intro n
  induction n with
  | zero => intro k; rw [countTail, countTail]
  | succ n ih =>
    intro k
    have h' := rise_unit A e' k
    have h1 : rise A e' k ≤ rise A e k := by
      have he' : (0 : ℝ) < e := by exact_mod_cast he
      have hee' : (e : ℝ) ≤ e' := by exact_mod_cast hee
      exact min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) he' hee')
    rw [countTail, countTail]
    nlinarith [mul_nonneg h'.1 (sub_nonneg.2 (ih (k + 1))), mul_nonneg (sub_nonneg.2 h'.2) (sub_nonneg.2 (ih k)),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (countTail_mono A e j n k))]

/-- (helper) A chance over appointments is at most one. -/
theorem seqChance_one (P : Veil.Process α) (E : List α → Prop) : ∀ n h, seqChance P E n h ≤ 1 := by
  intro n
  induction n with
  | zero => intro h; simp only [seqChance]; split_ifs <;> norm_num
  | succ n ih =>
    intro h
    simp only [seqChance]
    calc ∑ x, P.law h.reverse x * seqChance P E n (h ++ [x]) ≤ ∑ x, P.law h.reverse x * 1 :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _) (P.nonneg _ _)
      _ = 1 := by simp only [mul_one, P.total]

/-- (helper) One appointment splits by the mark. -/
theorem mark_split (P : Veil.Process α) (mark : α → Bool) (h : List α) (a b : ℝ) :
    ∑ x, P.law h.reverse x * (if mark x then a else b) =
      (∑ x, if mark x then P.law h.reverse x else 0) * a + (1 - ∑ x, if mark x then P.law h.reverse x else 0) * b := by
  have h1 : ∀ x, P.law h.reverse x * (if mark x then a else b) =
      (if mark x then P.law h.reverse x else 0) * (a - b) + P.law h.reverse x * b := fun x => by
    split_ifs <;> ring
  simp only [h1]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, P.total]
  ring

/-- (helper) The count over a general number `M h` of marked standbys that hold seats: it rises by at most one, at a
marked appointment only, and an appointment is marked with chance at most `(A − M h) / e_min`. -/
theorem count_le_of_steps (P : Veil.Process α) (mark : α → Bool) (M : List α → ℕ)
    (hM : ∀ h x, M (h ++ [x]) ≤ M h + if mark x then 1 else 0) (A emin j : ℕ)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤ rise A emin (M h)) :
    ∀ n h, (∀ t ≤ h.length, M (h.take t) < j) →
      seqChance P (fun g => ∃ t ≤ g.length, j ≤ M (g.take t)) n h ≤ countTail A emin j n (M h) := by
  intro n
  induction n with
  | zero =>
    intro h hh
    simp only [seqChance]
    rw [ite_eq_right]
    · exact countTail_nonneg A emin j 0 _
    · rintro ⟨t, ht, h1⟩
      exact absurd (hh t ht) (not_lt.2 h1)
  | succ n ih =>
    intro h hh
    simp only [seqChance]
    have hstep : ∀ x, seqChance P (fun g => ∃ t ≤ g.length, j ≤ M (g.take t)) n (h ++ [x]) ≤
        if mark x then countTail A emin j n (M h + 1) else countTail A emin j n (M h) := by
      intro x
      have hx := hM h x
      by_cases h1 : j ≤ M (h ++ [x])
      · refine (seqChance_one P _ n _).trans (le_of_eq ?_)
        split_ifs with h2
        · simp only [h2, ite_true] at hx
          exact (countTail_top A emin j n _ (by omega)).symm
        · simp only [h2, Bool.false_eq_true, ite_false, add_zero] at hx
          exact (countTail_top A emin j n _ (by omega)).symm
      · have h3 : ∀ t ≤ (h ++ [x]).length, M ((h ++ [x]).take t) < j := by
          intro t ht
          rcases Nat.lt_or_ge h.length t with h4 | h4
          · rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega)]
            omega
          · rw [List.take_append_of_le_length h4]
            exact hh t h4
        refine (ih _ h3).trans ?_
        have hmono : Monotone (countTail A emin j n) := monotone_nat_of_le_succ (countTail_mono A emin j n)
        split_ifs with h2
        · simp only [h2, ite_true] at hx
          exact hmono hx
        · simp only [h2, Bool.false_eq_true, ite_false, add_zero] at hx
          exact hmono hx
    calc ∑ x, P.law h.reverse x * seqChance P (fun g => ∃ t ≤ g.length, j ≤ M (g.take t)) n (h ++ [x])
        ≤ ∑ x, P.law h.reverse x * (if mark x then countTail A emin j n (M h + 1) else countTail A emin j n (M h)) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) (P.nonneg _ _)
      _ ≤ _ := by
          rw [mark_split, countTail]
          nlinarith [mul_nonneg (sub_nonneg.2 (hp h)) (sub_nonneg.2 (countTail_mono A emin j n (M h)))]

/-- (helper) With equality at every step the two chances are the same. -/
theorem count_eq_of_steps (P : Veil.Process α) (mark : α → Bool) (M : List α → ℕ)
    (hM : ∀ h x, M (h ++ [x]) = M h + if mark x then 1 else 0) (A emin j : ℕ)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) = rise A emin (M h)) :
    ∀ n h, seqChance P (fun g => ∃ t ≤ g.length, j ≤ M (g.take t)) n h = countTail A emin j n (M h) := by
  have hpre : ∀ (g : List α) t, M (g.take t) ≤ M g := by
    intro g
    induction g using List.reverseRecOn with
    | nil => intro t; simp
    | append_singleton g x ih =>
      intro t
      rcases Nat.lt_or_ge g.length t with h4 | h4
      · rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega)]
      · rw [List.take_append_of_le_length h4, hM]
        exact (ih t).trans (Nat.le_add_right _ _)
  intro n
  induction n with
  | zero =>
    intro h
    simp only [seqChance, countTail]
    refine ite_congr (propext ⟨?_, fun h1 => ⟨h.length, le_rfl, by rwa [List.take_length]⟩⟩) (fun _ => rfl) fun _ => rfl
    rintro ⟨t, -, h1⟩
    exact h1.trans (hpre h t)
  | succ n ih =>
    intro h
    simp only [seqChance, countTail]
    rw [← hp h, ← mark_split]
    refine sum_congr rfl fun x _ => ?_
    rw [ih, hM]
    congr 1
    split_ifs <;> simp

omit [Fintype α] in
/-- (helper) A new appointment adds at most itself to the marked standbys that hold seats. -/
theorem markedHeld_step (mark : α → Bool) (held : List α → Finset ℕ) (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k)) (h : List α) (x : α) :
    markedHeld mark held (h ++ [x]) ≤ markedHeld mark held h + if mark x then 1 else 0 := by
  have h1 : (held (h ++ [x])).filter (fun i => ((h ++ [x])[i]?).any mark) ⊆
      (held h).filter (fun i => (h[i]?).any mark) ∪ if mark x then {h.length} else ∅ := by
    intro i hi
    rw [mem_filter] at hi
    have h2 := hheld_lt _ _ hi.1
    rw [List.length_append, List.length_singleton] at h2
    rw [mem_union]
    rcases Nat.lt_or_ge i h.length with h3 | h3
    · left
      have h4 := hheld_prefix _ h.length i hi.1 h3 (by rw [List.length_append]; omega)
      rw [List.take_left' rfl] at h4
      have h5 := hi.2
      rw [List.getElem?_append_left h3] at h5
      exact mem_filter.2 ⟨h4, h5⟩
    · right
      have h4 : i = h.length := by omega
      have h5 := hi.2
      rw [h4, List.getElem?_concat_length] at h5
      have h6 : mark x = true := by simpa using h5
      simp [h6, h4]
  unfold markedHeld
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  split_ifs <;> simp

/-- **A sharper bound for standbys (Section S4.9, "The floor on a pool of standbys", part 1).** Appointments, standbys,
and seats as in part 5(b) of Proposition 12.15 (`Veil.Review7.sequence_union_bound_warm`): `held h` are the appointments
whose standbys hold seats after the history `h`, `inc h` the marked standbys that held seats at the start and still do,
`h₀` at first, each eligible pool `e h` has at least `e_min` members, and an appointment brings a marked standby with
chance at most `(A − M) / e`, with `M` the marked standbys that hold seats. Then the chance that at some moment `j` or
more marked standbys hold seats at once is at most the chance that a count which starts at `h₀`, and rises by one with
chance `min (1, (A − k) / e_min)` at the count `k`, stands at `j` or more after the `n` appointments. -/
theorem standby_count_le (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ) (inc : List α → ℕ) (h₀ : ℕ)
    (hinc0 : inc [] = h₀) (hinc : ∀ h x, inc (h ++ [x]) ≤ inc h) (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k))
    (e : List α → ℕ) (A emin n j : ℕ) (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤
      ((A - (inc h + markedHeld mark held h) : ℕ) : ℝ) / e h) :
    seqChance P (fun g => ∃ t ≤ g.length, j ≤ inc (g.take t) + markedHeld mark held (g.take t)) n [] ≤
      countTail A emin j n h₀ := by
  have h00 : inc [] + markedHeld mark held [] = h₀ := by
    have : held [] = ∅ := eq_empty_of_forall_notMem fun i hi => absurd (hheld_lt _ _ hi) (Nat.not_lt_zero _)
    rw [hinc0, markedHeld, this, filter_empty, card_empty, add_zero]
  rcases Nat.lt_or_ge h₀ j with hj | hj
  · have h1 := count_le_of_steps P mark (fun h => inc h + markedHeld mark held h) (fun h x => ?_) A emin j
      (fun h => ?_) n [] (fun t _ => by rw [List.take_nil, h00]; exact hj)
    · rwa [h00] at h1
    · have := hinc h x
      have := markedHeld_step mark held hheld_lt hheld_prefix h x
      omega
    · refine le_min ?_ ((hp h).trans ?_)
      · rw [← P.total h.reverse]
        refine sum_le_sum fun x _ => ?_
        split_ifs
        exacts [le_rfl, P.nonneg _ _]
      · have he' : (0 : ℝ) < emin := by exact_mod_cast hemin
        have hee' : (emin : ℝ) ≤ e h := by exact_mod_cast he h
        exact div_le_div_of_nonneg_left (by positivity) he' hee'
  · rw [countTail_top A emin j n h₀ hj]
    exact seqChance_one P _ n []

omit [Fintype α] in
/-- (helper) If nobody leaves, every appointment's mark is counted. -/
theorem markedHeld_all (mark : α → Bool) (h : List α) (x : α) :
    markedHeld mark (fun g => range g.length) (h ++ [x]) =
      markedHeld mark (fun g => range g.length) h + if mark x then 1 else 0 := by
  unfold markedHeld
  simp only [List.length_append, List.length_singleton]
  rw [range_add_one, filter_insert, List.getElem?_concat_length]
  have h1 : (range h.length).filter (fun i => ((h ++ [x])[i]?).any mark) =
      (range h.length).filter (fun i => (h[i]?).any mark) :=
    filter_congr fun i hi => by rw [List.getElem?_append_left (mem_range.1 hi)]
  rw [h1]
  by_cases h2 : mark x
  · simp only [Option.any_some, h2, ite_true]
    rw [card_insert_of_notMem (by simp)]
  · simp only [Option.any_some, h2, Bool.false_eq_true, ite_false, add_zero]

/-- **The bound of part 1 is attained.** If no standby leaves its seat, and every eligible pool has exactly `e_min`
members, all marked standbys that hold no seat among them, so that an appointment brings a marked one with chance
exactly `(A − M) / e_min`, the two chances are the same. -/
theorem standby_count_attained (P : Veil.Process α) (mark : α → Bool) (h₀ A emin n j : ℕ)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) =
      ((A - (h₀ + markedHeld mark (fun g => range g.length) h) : ℕ) : ℝ) / emin) :
    seqChance P (fun g => ∃ t ≤ g.length, j ≤ h₀ + markedHeld mark (fun g => range g.length) (g.take t)) n [] =
      countTail A emin j n h₀ := by
  have h1 := count_eq_of_steps P mark (fun h => h₀ + markedHeld mark (fun g => range g.length) h)
    (fun h x => by rw [markedHeld_all, add_assoc]) A emin j (fun h => ?_) n []
  · rw [h1]
    simp [markedHeld]
  · rw [rise, ← hp h]
    refine (min_eq_right ?_).symm
    rw [← P.total h.reverse]
    refine sum_le_sum fun x _ => ?_
    split_ifs
    exacts [le_rfl, P.nonneg _ _]

/-- (definition) The count as a sequence of appointments: an appointment is marked with chance `rise` at the count so
far. -/
noncomputable def countProcess (A emin h₀ : ℕ) : Veil.Process Bool where
  law := fun h b => if b then rise A emin (h₀ + h.countP id) else 1 - rise A emin (h₀ + h.countP id)
  nonneg := fun h b => by
    have := rise_unit A emin (h₀ + h.countP id)
    split_ifs <;> linarith
  total := fun h => by simp

/-- **The sharper bound is below that of Proposition 12.15(5b) (part 1).** The count is itself a sequence of
appointments of the kind that part 5(b) bounds. -/
theorem count_le_union (h₀ A emin n j : ℕ) (hemin : 0 < emin) :
    countTail A emin j n h₀ ≤ ∑ g ∈ range (min h₀ j + 1),
      ((n.choose (j - g) : ℝ) * ∏ l ∈ Ico g j, ((A - l : ℕ) : ℝ) / emin) := by
  have hcount : ∀ h : List Bool, markedHeld id (fun g : List Bool => range g.length) h = h.countP id := by
    intro h
    induction h using List.reverseRecOn with
    | nil => simp [markedHeld]
    | append_singleton h x ih => rw [markedHeld_all, ih, List.countP_append]; simp [List.countP_cons]
  have hlaw : ∀ h : List Bool, (∑ x : Bool, if id x then (countProcess A emin h₀).law h.reverse x else 0) =
      rise A emin (h₀ + markedHeld id (fun g => range g.length) h) := fun h => by
    rw [hcount]
    simp [countProcess]
  have h1 := count_eq_of_steps (countProcess A emin h₀) id (fun h => h₀ + markedHeld id (fun g => range g.length) h)
    (fun h x => by rw [markedHeld_all, add_assoc]) A emin j hlaw n []
  have h2 : h₀ + markedHeld id (fun g : List Bool => range g.length) [] = h₀ := by simp [markedHeld]
  rw [h2] at h1
  rw [← h1]
  refine Veil.Review7.sequence_union_bound_warm (countProcess A emin h₀) id (fun g => range g.length) (fun _ => h₀) h₀
    rfl (fun _ _ => le_rfl) (fun h i hi => mem_range.1 hi) (fun g k i _ hik hk => ?_) (fun _ => emin) A emin n j hemin
    (fun _ => le_rfl) (fun h => ?_)
  · rw [mem_range, List.length_take]
    omega
  · rw [hlaw]
    exact min_le_right _ _

/-- **The floor that keeps two marked standbys apart (Section S4.9, part 2).** Under the premises of Proposition
12.15(5b) from a start with no marked standby seated, a pool of at least `√(n (n − 1) A (A − 1) / (2 t))` eligible
standbys keeps the chance that two marked ones ever hold seats at once within `t`. -/
theorem standby_floor (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ)
    (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k))
    (e : List α → ℕ) (A emin n : ℕ) (hA : 1 ≤ A) (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤ ((A - markedHeld mark held h : ℕ) : ℝ) / e h)
    (t : ℝ) (ht : 0 < t) (hfloor : √((n : ℝ) * (n - 1) * A * (A - 1) / (2 * t)) ≤ emin) :
    seqChance P (EverAtOnce mark held 2) n [] ≤ t := by
  refine (sequence_union_bound P mark held hheld_lt hheld_prefix e A emin n 2 hemin he hp).trans ?_
  have he' : (0 : ℝ) < emin := by exact_mod_cast hemin
  have h1 := (Real.sqrt_le_left he'.le).1 hfloor
  rw [Nat.cast_choose_two, prod_range_succ, prod_range_one, Nat.cast_sub hA, Nat.sub_zero, Nat.cast_one]
  rw [div_le_iff₀ (by positivity)] at h1
  rw [div_mul_div_comm, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- (helper) The count's chance of two from none, for five marked standbys. -/
theorem countTail_two (e : ℕ) (he : 5 ≤ e) (n : ℕ) :
    countTail 5 e 2 n 0 = 1 - 5 * (1 - 4 / (e : ℝ)) ^ n + 4 * (1 - 5 / (e : ℝ)) ^ n := by
  have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have he5 : (5 : ℝ) ≤ e := by exact_mod_cast he
  have h0 : rise 5 e 0 = 5 / e := by
    rw [rise]
    norm_num
    rw [div_le_one he0]
    exact he5
  have h1 : rise 5 e 1 = 4 / e := by
    rw [rise]
    norm_num
    rw [div_le_one he0]
    linarith
  have h2 : ∀ n, countTail 5 e 2 n 1 = 1 - (1 - 4 / (e : ℝ)) ^ n := by
    intro n
    induction n with
    | zero => simp [countTail]
    | succ n ih =>
      rw [countTail, ih, countTail_top 5 e 2 n 2 le_rfl, h1]
      ring
  induction n with
  | zero => simp [countTail]; norm_num
  | succ n ih =>
    rw [countTail, ih, h2, h0]
    ring

/-- **The text's numbers for the pool of standbys.** Five marked standbys, a pool of at least `27`, six appointments:
the bound of part 5(b) is `0.4115`, and the sharper one `0.2601`. -/
theorem worked_standby_bound :
    |((Nat.choose 6 2 : ℕ) : ℝ) * ∏ l ∈ range 2, ((5 - l : ℕ) : ℝ) / (27 : ℕ) - 4115 / 10 ^ 4| < 1 / (2 * 10 ^ 4) ∧
      |countTail 5 27 2 6 0 - 2601 / 10 ^ 4| < 1 / (2 * 10 ^ 4) := by
  rw [countTail_two 27 (by norm_num)]
  constructor
  · rw [prod_range_succ, prod_range_one, abs_lt]
    norm_num [Nat.choose]
  · rw [abs_lt]
    constructor <;> norm_num

/-- **The text's floors.** With five marked standbys in the pool, the sharper bound is within `1/100` exactly from a
floor of `45` eligible standbys for two appointments, `168` for six, and `409` for fourteen; within `1/2000`, from
`200`, `769`, and `1,890`. -/
theorem worked_standby_floors (e : ℕ) (he : 0 < e) :
    (countTail 5 e 2 2 0 ≤ 1 / 100 ↔ 45 ≤ e) ∧ (countTail 5 e 2 6 0 ≤ 1 / 100 ↔ 168 ≤ e) ∧
      (countTail 5 e 2 14 0 ≤ 1 / 100 ↔ 409 ≤ e) ∧ (countTail 5 e 2 2 0 ≤ 1 / 2000 ↔ 200 ≤ e) ∧
      (countTail 5 e 2 6 0 ≤ 1 / 2000 ↔ 769 ≤ e) ∧ (countTail 5 e 2 14 0 ≤ 1 / 2000 ↔ 1890 ≤ e) := by
  have key : ∀ (n e₀ : ℕ) (t : ℝ), 5 ≤ e₀ → countTail 5 (e₀ + 1) 2 n 0 ≤ t → t < countTail 5 e₀ 2 n 0 →
      (countTail 5 e 2 n 0 ≤ t ↔ e₀ + 1 ≤ e) := by
    intro n e₀ t _ h1 h2
    constructor
    · intro h
      by_contra hcon
      exact absurd (h2.trans_le ((countTail_pool 5 e e₀ 2 he (by omega) n 0).trans h)) (lt_irrefl _)
    · intro h
      exact (countTail_pool 5 (e₀ + 1) e 2 (by omega) h n 0).trans h1
  refine ⟨key 2 44 _ (by norm_num) ?_ ?_, key 6 167 _ (by norm_num) ?_ ?_, key 14 408 _ (by norm_num) ?_ ?_,
    key 2 199 _ (by norm_num) ?_ ?_, key 6 768 _ (by norm_num) ?_ ?_, key 14 1889 _ (by norm_num) ?_ ?_⟩ <;>
  · rw [countTail_two _ (by norm_num)]
    norm_num

/-- **The floors of part 2 in the text.** `45`, `174`, `427`, `200`, `775`, and `1,908` are the least whole numbers at
least `√(n (n − 1) A (A − 1) / (2 t))` for `A = 5`, two, six, and fourteen appointments, and `t = 1/100` and `1/2000`.
-/
theorem worked_floor_roots (e : ℕ) :
    (√((2 : ℝ) * (2 - 1) * 5 * (5 - 1) / (2 * (1 / 100))) ≤ e ↔ 45 ≤ e) ∧
      (√((6 : ℝ) * (6 - 1) * 5 * (5 - 1) / (2 * (1 / 100))) ≤ e ↔ 174 ≤ e) ∧
      (√((14 : ℝ) * (14 - 1) * 5 * (5 - 1) / (2 * (1 / 100))) ≤ e ↔ 427 ≤ e) ∧
      (√((2 : ℝ) * (2 - 1) * 5 * (5 - 1) / (2 * (1 / 2000))) ≤ e ↔ 200 ≤ e) ∧
      (√((6 : ℝ) * (6 - 1) * 5 * (5 - 1) / (2 * (1 / 2000))) ≤ e ↔ 775 ≤ e) ∧
      (√((14 : ℝ) * (14 - 1) * 5 * (5 - 1) / (2 * (1 / 2000))) ≤ e ↔ 1908 ≤ e) := by
  have key : ∀ (y : ℝ) (Y e₀ : ℕ), y = Y → Y ≤ (e₀ + 1) ^ 2 → e₀ ^ 2 < Y → (√y ≤ e ↔ e₀ + 1 ≤ e) := by
    intro y Y e₀ hy h1 h2
    rw [Real.sqrt_le_left (Nat.cast_nonneg e), hy]
    have h3 : ((Y : ℝ) ≤ (e : ℝ) ^ 2) ↔ Y ≤ e ^ 2 := by exact_mod_cast Iff.rfl
    rw [h3]
    constructor
    · intro h
      by_contra hcon
      have : e ≤ e₀ := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    · intro h
      exact h1.trans (Nat.pow_le_pow_left h 2)
  refine ⟨key _ 2000 44 ?_ ?_ ?_, key _ 30000 173 ?_ ?_ ?_, key _ 182000 426 ?_ ?_ ?_, key _ 40000 199 ?_ ?_ ?_,
    key _ 600000 774 ?_ ?_ ?_, key _ 3640000 1907 ?_ ?_ ?_⟩ <;> norm_num

end Standbys

/-! ### 5. Parts from several makers -/

section Makers

/-- (helper) A quantity of the past times an event whose chance given the past is at most `p`. -/
theorem past_times_event {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (g : Ω → ℝ) (hg : StronglyMeasurable[m] g) (h0 : ∀ ω, 0 ≤ g ω) (h1 : ∀ ω, g ω ≤ 1) (B : Set Ω)
    (hB : MeasurableSet B) (p : ℝ) (hp : ∀ᵐ ω ∂μ, (μ⟦B|m⟧) ω ≤ p) :
    ∫ ω, g ω * B.indicator (fun _ => (1 : ℝ)) ω ∂μ ≤ p * ∫ ω, g ω ∂μ := by
  have hgm : AEStronglyMeasurable[mΩ] g μ := (hg.mono hm).aestronglyMeasurable
  have hgb : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ 1 := Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
    exact h1 ω
  have hgi : Integrable g μ := Integrable.of_bound hgm 1 hgb
  have hB1 : Integrable (B.indicator fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
  have hgB : Integrable (fun ω => g ω * B.indicator (fun _ => (1 : ℝ)) ω) μ := hB1.bdd_mul hgm hgb
  have h2 : μ[fun ω => g ω * B.indicator (fun _ => (1 : ℝ)) ω|m] =ᵐ[μ] fun ω => g ω * (μ⟦B|m⟧) ω :=
    condExp_mul_of_stronglyMeasurable_left hg hgB hB1
  have h3 : ∫ ω, g ω * B.indicator (fun _ => (1 : ℝ)) ω ∂μ = ∫ ω, g ω * (μ⟦B|m⟧) ω ∂μ := by
    rw [← integral_condExp hm]
    exact integral_congr_ae h2
  have h6 : Integrable (fun ω => g ω * (μ⟦B|m⟧) ω) μ := Integrable.bdd_mul integrable_condExp hgm hgb
  rw [h3, ← integral_const_mul]
  refine integral_mono_ae h6 (hgi.const_mul p) ?_
  filter_upwards [hp] with ω h5
  rw [mul_comm p]
  exact mul_le_mul_of_nonneg_left h5 (h0 ω)

variable {Ω : Type*}

/-- (definition) Some event `B s`, `s` in the window `W`, has happened before turn `m`. -/
def hitBefore (B : ℕ → Set Ω) (W : Finset ℕ) (m : ℕ) : Set Ω := ⋃ s ∈ W.filter (· < m), B s

/-- (definition) What the chance of a hit in the window `W` is at most, seen from turn `m`: one if there was a hit, and
else the chance that independent events of chances `p s` give over the turns that are left. -/
noncomputable def hitChance (B : ℕ → Set Ω) (p : ℕ → ℝ) (W : Finset ℕ) (m : ℕ) (ω : Ω) : ℝ :=
  1 - (hitBefore B W m)ᶜ.indicator (fun _ => ∏ s ∈ W.filter (m ≤ ·), (1 - p s)) ω

/-- (helper) It lies between zero and one. -/
theorem hitChance_unit (B : ℕ → Set Ω) (p : ℕ → ℝ) (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∀ s, p s ≤ 1) (W : Finset ℕ) (m : ℕ)
    (ω : Ω) : 0 ≤ hitChance B p W m ω ∧ hitChance B p W m ω ≤ 1 := by
  have h1 : 0 ≤ ∏ s ∈ W.filter (m ≤ ·), (1 - p s) := prod_nonneg fun s _ => sub_nonneg.2 (hp1 s)
  have h2 : ∏ s ∈ W.filter (m ≤ ·), (1 - p s) ≤ 1 :=
    prod_le_one₀ (fun s _ => sub_nonneg.2 (hp1 s)) fun s _ => by linarith [hp0 s]
  rw [hitChance]
  by_cases h : ω ∈ (hitBefore B W m)ᶜ
  · rw [Set.indicator_of_mem h]
    constructor <;> linarith
  · rw [Set.indicator_of_notMem h]
    norm_num

/-- (helper) A turn outside the window changes nothing. -/
theorem hitChance_off (B : ℕ → Set Ω) (p : ℕ → ℝ) (W : Finset ℕ) (m : ℕ) (hm : m ∉ W) (ω : Ω) :
    hitChance B p W (m + 1) ω = hitChance B p W m ω := by
  have h1 : W.filter (· < m + 1) = W.filter (· < m) := filter_congr fun s hs => by
    have : s ≠ m := fun h => hm (h ▸ hs)
    omega
  have h2 : W.filter (m + 1 ≤ ·) = W.filter (m ≤ ·) := filter_congr fun s hs => by
    have : s ≠ m := fun h => hm (h ▸ hs)
    omega
  rw [hitChance, hitChance, hitBefore, hitBefore, h1, h2]

/-- (helper) A turn in the window: with `c` the chance of no hit in the turns after it, and no hit so far. -/
theorem hitChance_on (B : ℕ → Set Ω) (p : ℕ → ℝ) (W : Finset ℕ) (m : ℕ) (hm : m ∈ W) (ω : Ω) :
    hitChance B p W (m + 1) ω = 1 - (hitBefore B W m)ᶜ.indicator (fun _ => ∏ s ∈ W.filter (m + 1 ≤ ·), (1 - p s)) ω +
        (hitBefore B W m)ᶜ.indicator (fun _ => ∏ s ∈ W.filter (m + 1 ≤ ·), (1 - p s)) ω *
          (B m).indicator (fun _ => (1 : ℝ)) ω ∧
      hitChance B p W m ω = 1 - (hitBefore B W m)ᶜ.indicator (fun _ => ∏ s ∈ W.filter (m + 1 ≤ ·), (1 - p s)) ω +
        p m * (hitBefore B W m)ᶜ.indicator (fun _ => ∏ s ∈ W.filter (m + 1 ≤ ·), (1 - p s)) ω := by
  have h1 : W.filter (· < m + 1) = insert m (W.filter (· < m)) := by
    ext s
    simp only [mem_filter, Finset.mem_insert]
    constructor
    · intro h
      rcases eq_or_ne s m with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h.1, by omega⟩
    · rintro (rfl | h)
      · exact ⟨hm, by omega⟩
      · exact ⟨h.1, by omega⟩
  have h2 : W.filter (m ≤ ·) = insert m (W.filter (m + 1 ≤ ·)) := by
    ext s
    simp only [mem_filter, Finset.mem_insert]
    constructor
    · intro h
      rcases eq_or_ne s m with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h.1, by omega⟩
    · rintro (rfl | h)
      · exact ⟨hm, le_rfl⟩
      · exact ⟨h.1, by omega⟩
  have h3 : hitBefore B W (m + 1) = B m ∪ hitBefore B W m := by
    rw [hitBefore, h1, set_biUnion_insert, hitBefore]
  have h4 : ∏ s ∈ W.filter (m ≤ ·), (1 - p s) = (1 - p m) * ∏ s ∈ W.filter (m + 1 ≤ ·), (1 - p s) := by
    rw [h2, prod_insert (by simp)]
  constructor
  · rw [hitChance, h3]
    by_cases h5 : ω ∈ hitBefore B W m
    · rw [Set.indicator_of_notMem (by simp [h5]), Set.indicator_of_notMem (by simp [h5])]
      ring
    · by_cases h6 : ω ∈ B m
      · rw [Set.indicator_of_notMem (by simp [h6]), Set.indicator_of_mem (by simpa using h5), Set.indicator_of_mem h6]
        ring
      · rw [Set.indicator_of_mem (by simp [h5, h6]), Set.indicator_of_mem (by simpa using h5),
          Set.indicator_of_notMem h6]
        ring
  · rw [hitChance, h4]
    by_cases h5 : ω ∈ hitBefore B W m
    · rw [Set.indicator_of_notMem (by simp [h5]), Set.indicator_of_notMem (by simp [h5])]
      ring
    · rw [Set.indicator_of_mem (by simpa using h5), Set.indicator_of_mem (by simpa using h5)]
      ring

/-- **Breaks that come round after round, given all that happened before.** `𝒢 t` is everything that has happened before
round `t`, and `B t k` a break of maker `k`'s parts in round `t`. Given `𝒢 t`, whatever the past, all makers of any set
`S` break in round `t` with chance at most `∏_{k ∈ S} p k`; for one maker, at most `p k`. Then, for windows `W k` of
rounds, the chance that every maker breaks at least once in its window is at most what independent breaks of chances `p
k` in each round give. This is the step of the proof that draws the breaks as thinnings of independent processes. -/
theorem windows_le {κ : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ t, 𝒢 t ≤ mΩ) (hmono : Monotone 𝒢) (B : ℕ → κ → Set Ω) (p : κ → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hB : ∀ t k, MeasurableSet[𝒢 (t + 1)] (B t k))
    (hbound : ∀ t (S : Finset κ), ∀ᵐ ω ∂μ, (μ⟦⋂ k ∈ S, B t k|𝒢 t⟧) ω ≤ ∏ k ∈ S, p k) (W : κ → Finset ℕ) :
    μ.real {ω | ∀ k, ∃ t ∈ W k, ω ∈ B t k} ≤ ∏ k, (1 - (1 - p k) ^ #(W k)) := by
  classical
  have hhit : ∀ k m, MeasurableSet[𝒢 m] (hitBefore (fun t => B t k) (W k) m) := fun k m =>
    Finset.measurableSet_biUnion _ fun s hs => hmono (Nat.succ_le_of_lt (mem_filter.1 hs).2) _ (hB s k)
  -- a maker's chance is `a + g` times the event of this round, with `a` and `g` of the past
  let H : ℕ → κ → Ω → ℝ := fun m k ω => hitChance (fun t => B t k) (fun _ => p k) (W k) m ω
  have hH : ∀ m k ω, 0 ≤ H m k ω ∧ H m k ω ≤ 1 := fun m k ω =>
    hitChance_unit (fun t => B t k) (fun _ => p k) (fun _ => hp0 k) (fun _ => hp1 k) (W k) m ω
  have hHm : ∀ m k, StronglyMeasurable[𝒢 m] (H m k) := fun m k =>
    (@stronglyMeasurable_const _ _ (𝒢 m) _ 1).sub
      ((@stronglyMeasurable_const _ _ (𝒢 m) _ _).indicator (hhit k m).compl)
  have hsplit : ∀ m k, ∃ a g : Ω → ℝ, StronglyMeasurable[𝒢 m] a ∧ StronglyMeasurable[𝒢 m] g ∧
      (∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) ∧ (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) ∧
      (∀ ω, H (m + 1) k ω = g ω * (B m k).indicator (fun _ => (1 : ℝ)) ω + a ω) ∧ ∀ ω, H m k ω = g ω * p k + a ω := by
    intro m k
    by_cases hmk : m ∈ W k
    · set c := ∏ s ∈ (W k).filter (m + 1 ≤ ·), (1 - p k) with hc
      have hc0 : 0 ≤ c := prod_nonneg fun s _ => sub_nonneg.2 (hp1 k)
      have hc1 : c ≤ 1 := prod_le_one₀ (fun s _ => sub_nonneg.2 (hp1 k)) fun s _ => by linarith [hp0 k]
      have hgm : StronglyMeasurable[𝒢 m] ((hitBefore (fun t => B t k) (W k) m)ᶜ.indicator fun _ => c) :=
        (@stronglyMeasurable_const _ _ (𝒢 m) _ _).indicator (hhit k m).compl
      have hcu : ∀ ω, 0 ≤ (hitBefore (fun t => B t k) (W k) m)ᶜ.indicator (fun _ => c) ω ∧
          (hitBefore (fun t => B t k) (W k) m)ᶜ.indicator (fun _ => c) ω ≤ 1 := fun ω => by
        by_cases h5 : ω ∈ (hitBefore (fun t => B t k) (W k) m)ᶜ
        · rw [Set.indicator_of_mem h5]
          exact ⟨hc0, hc1⟩
        · rw [Set.indicator_of_notMem h5]
          exact ⟨le_rfl, zero_le_one⟩
      refine ⟨fun ω => 1 - (hitBefore (fun t => B t k) (W k) m)ᶜ.indicator (fun _ => c) ω, _,
        (@stronglyMeasurable_const _ _ (𝒢 m) _ 1).sub hgm, hgm,
        fun ω => ⟨by linarith [(hcu ω).2], by linarith [(hcu ω).1]⟩, hcu, fun ω => ?_, fun ω => ?_⟩
      · simp only [H]
        rw [(hitChance_on (fun t => B t k) (fun _ => p k) (W k) m hmk ω).1]
        simp only [hc]
        ring
      · simp only [H]
        rw [(hitChance_on (fun t => B t k) (fun _ => p k) (W k) m hmk ω).2]
        simp only [hc]
        ring
    · refine ⟨H m k, fun _ => 0, hHm m k, @stronglyMeasurable_const _ _ (𝒢 m) _ 0, hH m k,
        fun _ => ⟨le_rfl, zero_le_one⟩, fun ω => ?_, fun ω => by ring⟩
      simp only [H]
      rw [hitChance_off (fun t => B t k) (fun _ => p k) (W k) m hmk ω]
      ring
  have hunit : ∀ m ω, 0 ≤ ∏ k, H m k ω ∧ ∏ k, H m k ω ≤ 1 := fun m ω =>
    ⟨prod_nonneg fun k _ => (hH m k ω).1, prod_le_one₀ (fun k _ => (hH m k ω).1) fun k _ => (hH m k ω).2⟩
  -- the product does not grow in mean from one round to the next
  have hstep : ∀ m, ∫ ω, ∏ k, H (m + 1) k ω ∂μ ≤ ∫ ω, ∏ k, H m k ω ∂μ := by
    intro m
    choose a g ham hgm hau hgu h1 h2 using hsplit m
    let f : Finset κ → Ω → ℝ := fun S ω => (∏ k ∈ S, g k ω) * ∏ k ∈ univ \ S, a k ω
    have hfm : ∀ S, StronglyMeasurable[𝒢 m] (f S) := fun S =>
      (Finset.stronglyMeasurable_fun_prod S fun k _ => hgm k).mul
        (Finset.stronglyMeasurable_fun_prod (univ \ S) fun k _ => ham k)
    have hf0 : ∀ S ω, 0 ≤ f S ω := fun S ω =>
      mul_nonneg (prod_nonneg fun k _ => (hgu k ω).1) (prod_nonneg fun k _ => (hau k ω).1)
    have hf1 : ∀ S ω, f S ω ≤ 1 := fun S ω =>
      (mul_le_of_le_one_right (prod_nonneg fun k _ => (hgu k ω).1)
        (prod_le_one₀ (fun k _ => (hau k ω).1) fun k _ => (hau k ω).2)).trans
          (prod_le_one₀ (fun k _ => (hgu k ω).1) fun k _ => (hgu k ω).2)
    have hfae : ∀ S, AEStronglyMeasurable[mΩ] (f S) μ := fun S => ((hfm S).mono (h𝒢 m)).aestronglyMeasurable
    have hfb : ∀ S, ∀ᵐ ω ∂μ, ‖f S ω‖ ≤ 1 := fun S => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 S ω)]
      exact hf1 S ω
    have hfi : ∀ S, Integrable (f S) μ := fun S => Integrable.of_bound (hfae S) 1 (hfb S)
    have hBS : ∀ S : Finset κ, MeasurableSet (⋂ k ∈ S, B m k) := fun S =>
      Finset.measurableSet_biInter S fun k _ => h𝒢 _ _ (hB m k)
    have hfBi : ∀ S : Finset κ, Integrable (fun ω => f S ω * (⋂ k ∈ S, B m k).indicator (fun _ => (1 : ℝ)) ω) μ :=
      fun S => ((integrable_const (1 : ℝ)).indicator (hBS S)).bdd_mul (hfae S) (hfb S)
    have hind : ∀ (S : Finset κ) ω, ∏ k ∈ S, (B m k).indicator (fun _ => (1 : ℝ)) ω =
        (⋂ k ∈ S, B m k).indicator (fun _ => (1 : ℝ)) ω := fun S ω => by
      by_cases h : ω ∈ ⋂ k ∈ S, B m k
      · rw [Set.indicator_of_mem h]
        exact prod_eq_one fun k hk => Set.indicator_of_mem (Set.mem_iInter₂.1 h k hk) _
      · rw [Set.indicator_of_notMem h]
        simp only [Set.mem_iInter, not_forall] at h
        obtain ⟨k, hk, h3⟩ := h
        exact prod_eq_zero hk (Set.indicator_of_notMem h3 _)
    have h3 : ∀ ω, ∏ k, H (m + 1) k ω =
        ∑ S ∈ (univ : Finset κ).powerset, f S ω * (⋂ k ∈ S, B m k).indicator (fun _ => (1 : ℝ)) ω := fun ω => by
      simp only [h1]
      rw [prod_add]
      refine sum_congr rfl fun S _ => ?_
      rw [prod_mul_distrib, hind]
      simp only [f]
      ring
    have h4 : ∀ ω, ∏ k, H m k ω = ∑ S ∈ (univ : Finset κ).powerset, (∏ k ∈ S, p k) * f S ω := fun ω => by
      simp only [h2]
      rw [prod_add]
      refine sum_congr rfl fun S _ => ?_
      rw [prod_mul_distrib]
      simp only [f]
      ring
    simp only [h3, h4]
    rw [integral_finsetSum _ fun S _ => hfBi S, integral_finsetSum _ fun S _ => (hfi S).const_mul _]
    refine sum_le_sum fun S _ => ?_
    rw [integral_const_mul]
    exact past_times_event (h𝒢 m) (f S) (hfm S) (hf0 S) (hf1 S) _ (hBS S) _ (hbound m S)
  have hdown : ∀ m, ∫ ω, ∏ k, H m k ω ∂μ ≤ ∫ ω, ∏ k, H 0 k ω ∂μ := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hstep m).trans ih
  -- at the start, and after the last round
  have hzero : ∀ ω, ∏ k, H 0 k ω = ∏ k, (1 - (1 - p k) ^ #(W k)) := fun ω => by
    refine prod_congr rfl fun k _ => ?_
    have h1 : hitBefore (fun t => B t k) (W k) 0 = ∅ := by simp [hitBefore]
    simp only [H]
    rw [hitChance, h1, Set.compl_empty, Set.indicator_univ, filter_true_of_mem fun s _ => Nat.zero_le s, prod_const]
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, ∀ s ∈ W k, s < M := by
    refine ⟨((univ : Finset κ).biUnion W).sup id + 1, fun k s hs => Nat.lt_succ_of_le ?_⟩
    exact le_sup (f := id) (mem_biUnion.2 ⟨k, mem_univ k, hs⟩)
  have hEm : MeasurableSet {ω | ∀ k, ∃ s ∈ W k, ω ∈ B s k} := by
    have : {ω | ∀ k, ∃ s ∈ W k, ω ∈ B s k} = ⋂ k, ⋃ s ∈ W k, B s k := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.iInter fun k => Finset.measurableSet_biUnion _ fun s _ => h𝒢 _ _ (hB s k)
  have hMi : Integrable (fun ω => ∏ k, H M k ω) μ :=
    Integrable.of_bound
      ((Finset.stronglyMeasurable_fun_prod univ fun k _ => hHm M k).mono (h𝒢 M)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hunit M ω).1]
        exact (hunit M ω).2)
  calc μ.real {ω | ∀ k, ∃ s ∈ W k, ω ∈ B s k}
      = ∫ ω, {ω | ∀ k, ∃ s ∈ W k, ω ∈ B s k}.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
        rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ ω, ∏ k, H M k ω ∂μ := by
        refine integral_mono ((integrable_const _).indicator hEm) hMi fun ω => ?_
        by_cases h : ω ∈ {ω | ∀ k, ∃ s ∈ W k, ω ∈ B s k}
        · rw [Set.indicator_of_mem h]
          refine le_of_eq (prod_eq_one fun k _ => ?_).symm
          obtain ⟨s, hs, hsB⟩ := h k
          have h1 : ω ∈ hitBefore (fun t => B t k) (W k) M :=
            Set.mem_biUnion (mem_coe.2 (mem_filter.2 ⟨hs, hM k s hs⟩)) hsB
          simp only [H]
          rw [hitChance, Set.indicator_of_notMem (by simpa using h1), sub_zero]
        · rw [Set.indicator_of_notMem h]
          exact (hunit M ω).1
    _ ≤ ∫ ω, ∏ k, H 0 k ω ∂μ := hdown M
    _ = _ := by
        simp only [hzero]
        rw [integral_const, probReal_univ, one_smul]

/-- (definition) The parts of maker `i` are broken in round `t`: one of its breaks came in a round `s ≤ t`, and its
repair, within `v i` rounds, may not be done, `t < s + v i`. -/
def brokenIn {n : ℕ} (B : ℕ → Fin n → Set Ω) (v : Fin n → ℕ) (t : ℕ) (i : Fin n) : Set Ω :=
  {ω | ∃ s ≤ t, t < s + v i ∧ ω ∈ B s i}

/-- **Makers whose parts must all pass, on a grid of rounds (Section S4.9, "Parts from several makers").** `B t i`: a
break of maker `i`'s parts comes in round `t`. Given everything that has happened before a round, `𝒢 t`, any set `S` of
makers all break in it with chance at most `∏_{i ∈ S} p i`; a break is repaired within `v i` rounds; none is broken at
the start. Then the chance that in some round of the first `T` all `n` makers' parts are broken at once is at most
`Σ_i T p_i ∏_{k ≠ i} (1 − (1 − p_k)^{v_k})`. -/
theorem makers_all_down {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ t, 𝒢 t ≤ mΩ) (hmono : Monotone 𝒢) (B : ℕ → Fin n → Set Ω) (p : Fin n → ℝ)
    (v : Fin n → ℕ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hB : ∀ t i, MeasurableSet[𝒢 (t + 1)] (B t i))
    (hbreak : ∀ t (S : Finset (Fin n)), ∀ᵐ ω ∂μ, (μ⟦⋂ i ∈ S, B t i|𝒢 t⟧) ω ≤ ∏ i ∈ S, p i) (T : ℕ) :
    μ.real {ω | ∃ t < T, ∀ i, ω ∈ brokenIn B v t i} ≤
      ∑ i, T * p i * ∏ k ∈ univ.erase i, (1 - (1 - p k) ^ v k) := by
  classical
  -- the windows of a round in which maker `i` breaks last
  let win : ℕ → Fin n → Fin n → Finset ℕ := fun t i k => if k = i then {t} else Icc (t + 1 - v k) t
  have hone : ∀ t i, μ.real {ω | ∀ k, ∃ s ∈ win t i k, ω ∈ B s k} ≤
      p i * ∏ k ∈ univ.erase i, (1 - (1 - p k) ^ v k) := by
    intro t i
    refine (windows_le 𝒢 h𝒢 hmono B p hp0 hp1 hB hbreak (win t i)).trans ?_
    rw [← mul_prod_erase univ _ (mem_univ i)]
    have h1 : 1 - (1 - p i) ^ #(win t i i) = p i := by
      simp only [win, ite_true, card_singleton, pow_one]
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k _ => ?_) fun k hk => ?_) (hp0 i)
    · exact sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 (hp1 k)) (by linarith [hp0 k]))
    · refine sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.2 (hp1 k)) (by linarith [hp0 k]) ?_) 1
      simp only [win, ne_of_mem_erase hk, ite_false, Nat.card_Icc]
      omega
  -- the first round in which all are broken is the round of some maker's break
  have hsub : {ω | ∃ t < T, ∀ i, ω ∈ brokenIn B v t i} ⊆
      ⋃ t ∈ range T, ⋃ i ∈ (univ : Finset (Fin n)), {ω | ∀ k, ∃ s ∈ win t i k, ω ∈ B s k} := by
    intro ω hω
    have hex : ∃ t, t < T ∧ ∀ i, ω ∈ brokenIn B v t i := hω
    obtain ⟨htT, hall⟩ := Nat.find_spec hex
    set t := Nat.find hex with ht
    obtain ⟨i, hi⟩ : ∃ i, ω ∈ B t i := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · obtain ⟨s, hs, -, hsB⟩ := hall ⟨0, hn⟩
        exact ⟨⟨0, hn⟩, by rwa [show s = t by omega] at hsB⟩
      · have h1 := Nat.find_min hex (show t - 1 < t by omega)
        push Not at h1
        obtain ⟨i, hi⟩ := h1 (by omega)
        obtain ⟨s, hs, hsv, hsB⟩ := hall i
        refine ⟨i, ?_⟩
        by_contra hcon
        have h2 : s ≠ t := fun h => hcon (h ▸ hsB)
        exact hi ⟨s, by omega, by omega, hsB⟩
    refine Set.mem_biUnion (mem_coe.2 (mem_range.2 htT)) (Set.mem_biUnion (mem_coe.2 (mem_univ i)) fun k => ?_)
    by_cases h : k = i
    · exact ⟨t, by simp only [win, h, ite_true, Finset.mem_singleton], h ▸ hi⟩
    · obtain ⟨s, hs, hsv, hsB⟩ := hall k
      refine ⟨s, ?_, hsB⟩
      simp only [win, h, ite_false]
      exact Finset.mem_Icc.2 ⟨by omega, hs⟩
  calc μ.real {ω | ∃ t < T, ∀ i, ω ∈ brokenIn B v t i}
      ≤ ∑ t ∈ range T, ∑ i, μ.real {ω | ∀ k, ∃ s ∈ win t i k, ω ∈ B s k} :=
        (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans
          (sum_le_sum fun t _ => measureReal_biUnion_finset_le _ _))
    _ ≤ ∑ t ∈ range T, ∑ i, p i * ∏ k ∈ univ.erase i, (1 - (1 - p k) ^ v k) :=
        sum_le_sum fun t _ => sum_le_sum fun i _ => hone t i
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_sum]
        exact sum_congr rfl fun i _ => by ring

/-- (helper) The formula on a grid of rounds that last `δ`, with chances `1 − exp (−λ_i δ)`. -/
theorem makers_grid {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ t, 𝒢 t ≤ mΩ) (hmono : Monotone 𝒢) (B : ℕ → Fin n → Set Ω) (lam : Fin n → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (v : Fin n → ℕ) (hlam : ∀ i, 0 ≤ lam i) (hB : ∀ t i, MeasurableSet[𝒢 (t + 1)] (B t i))
    (hbreak : ∀ t (S : Finset (Fin n)), ∀ᵐ ω ∂μ,
      (μ⟦⋂ i ∈ S, B t i|𝒢 t⟧) ω ≤ ∏ i ∈ S, (1 - Real.exp (-(lam i * δ)))) (T : ℕ) :
    μ.real {ω | ∃ t < T, ∀ i, ω ∈ brokenIn B v t i} ≤
      ∑ i, lam i * (T * δ) * ∏ k ∈ univ.erase i, (1 - Real.exp (-(lam k * (v k * δ)))) := by
  refine (makers_all_down hn 𝒢 h𝒢 hmono B (fun i => 1 - Real.exp (-(lam i * δ))) v (fun i => ?_) (fun i => ?_) hB hbreak
    T).trans (sum_le_sum fun i _ => ?_)
  · rw [sub_nonneg, Real.exp_le_one_iff]
    exact neg_nonpos.2 (mul_nonneg (hlam i) hδ)
  · linarith [Real.exp_pos (-(lam i * δ))]
  · have h1 : ∀ k, (1 - (1 - Real.exp (-(lam k * δ)))) ^ v k = Real.exp (-(lam k * (v k * δ))) := fun k => by
      rw [sub_sub_cancel, ← Real.exp_nat_mul]
      congr 1
      ring
    simp only [h1]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun k _ => ?_)
    · have h2 := Real.add_one_le_exp (-(lam i * δ))
      calc (T : ℝ) * (1 - Real.exp (-(lam i * δ))) ≤ T * (lam i * δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg T)
        _ = lam i * (T * δ) := by ring
    · rw [sub_nonneg, Real.exp_le_one_iff]
      exact neg_nonpos.2 (mul_nonneg (hlam k) (mul_nonneg (Nat.cast_nonneg _) hδ))

/-- (definition) A break of maker `i`'s parts comes from time `a` on and before time `b`. `br i` are the times of its
breaks, a random set. -/
def breaksIn {n : ℕ} (br : Fin n → Ω → Set ℝ) (i : Fin n) (a b : ℝ) : Set Ω := {ω | ∃ s ∈ br i ω, a ≤ s ∧ s < b}

/-- (definition) The parts of maker `i` are broken at time `t`: a break came at a time `s` from the start `0` to `t`,
and its repair, within `v i`, may not be done, `t < s + v i`. -/
def brokenAt {n : ℕ} (br : Fin n → Ω → Set ℝ) (v : Fin n → ℝ) (t : ℝ) (i : Fin n) : Set Ω :=
  {ω | ∃ s ∈ br i ω, 0 ≤ s ∧ s ≤ t ∧ t < s + v i}

/-- **Makers whose parts must all pass, in continuous time (Section S4.9, "Parts from several makers").** `ℱ t` is
everything that has happened before time `t`. Breaks come at a rate of at most `λ_i` for maker `i` given everything that
has happened, in this form: given `ℱ a`, all makers of any set `S` have a break from `a` on and before `b` with chance
at most `∏_{i ∈ S} (1 − exp (−λ_i (b − a)))`. A break is repaired within `v i`, and none is broken at the start. Then
the chance that at some time before `T` all `n` makers' parts are broken at once is at most
`Σ_i λ_i T ∏_{k ≠ i} (1 − exp (−λ_k v_k))`. -/
theorem makers_at_once {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (ℱ : ℝ → MeasurableSpace Ω) (hℱ : ∀ t, ℱ t ≤ mΩ) (hmono : Monotone ℱ) (br : Fin n → Ω → Set ℝ) (lam v : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hv : ∀ i, 0 ≤ v i) (hB : ∀ i a b, 0 ≤ a → a < b → MeasurableSet[ℱ b] (breaksIn br i a b))
    (hrate : ∀ a b, 0 ≤ a → a < b → ∀ S : Finset (Fin n), ∀ᵐ ω ∂μ,
      (μ⟦⋂ i ∈ S, breaksIn br i a b|ℱ a⟧) ω ≤ ∏ i ∈ S, (1 - Real.exp (-(lam i * (b - a))))) (T : ℝ) (hT : 0 ≤ T) :
    μ.real {ω | ∃ t, 0 ≤ t ∧ t < T ∧ ∀ i, ω ∈ brokenAt br v t i} ≤
      ∑ i, lam i * T * ∏ k ∈ univ.erase i, (1 - Real.exp (-(lam k * v k))) := by
  rcases hT.eq_or_lt with h0 | hT0
  · have h1 : {ω | ∃ t, 0 ≤ t ∧ t < T ∧ ∀ i, ω ∈ brokenAt br v t i} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨t, h2, h3, -⟩ := hω
      linarith
    rw [h1, measureReal_empty, ← h0]
    simp
  -- the bound of a grid of `N + 1` rounds
  have hgrid : ∀ N : ℕ, μ.real {ω | ∃ t, 0 ≤ t ∧ t < T ∧ ∀ i, ω ∈ brokenAt br v t i} ≤
      ∑ i, lam i * T * ∏ k ∈ univ.erase i, (1 - Real.exp (-(lam k * (v k + 2 * (T * (1 / ((N : ℝ) + 1))))))) := by
    intro N
    set δ := T * (1 / ((N : ℝ) + 1)) with hδd
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hδ : 0 < δ := mul_pos hT0 (by positivity)
    have hNδ : ((N + 1 : ℕ) : ℝ) * δ = T := by
      rw [hδd]
      push_cast
      field_simp
    have hstep : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * δ - m * δ = δ := fun m => by push_cast; ring
    let w : Fin n → ℕ := fun i => ⌈v i / δ⌉₊ + 1
    have h1 := makers_grid hn (fun m : ℕ => ℱ (m * δ)) (fun m => hℱ _)
      (fun a b hab => hmono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) hδ.le))
      (fun m i => breaksIn br i (m * δ) ((m + 1 : ℕ) * δ)) lam δ hδ.le w hlam
      (fun m i => hB i _ _ (by positivity) (by linarith [hstep m]))
      (fun m S => by
        have h2 := hrate (m * δ) ((m + 1 : ℕ) * δ) (by positivity) (by linarith [hstep m]) S
        rwa [hstep m] at h2) (N + 1)
    rw [hNδ] at h1
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (h1.trans (sum_le_sum fun i _ => ?_))
    · rintro ω ⟨t, ht0, htT, hall⟩
      have hm1 : (⌊t / δ⌋₊ : ℝ) * δ ≤ t := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg ht0 hδ.le))
      refine ⟨⌊t / δ⌋₊, ?_, fun i => ?_⟩
      · have h2 : (⌊t / δ⌋₊ : ℝ) * δ < ((N + 1 : ℕ) : ℝ) * δ := by linarith
        exact_mod_cast lt_of_mul_lt_mul_right h2 hδ.le
      · obtain ⟨s, hs, hs0, hst, hsv⟩ := hall i
        have hs1 : (⌊s / δ⌋₊ : ℝ) * δ ≤ s := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg hs0 hδ.le))
        have hs2 : s < ((⌊s / δ⌋₊ + 1 : ℕ) : ℝ) * δ := by
          push_cast
          exact (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (s / δ))
        refine ⟨⌊s / δ⌋₊, Nat.floor_le_floor (div_le_div_of_nonneg_right hst hδ.le), ?_, s, hs, hs1, hs2⟩
        have h3 : v i ≤ (⌈v i / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
        have h4 : (⌊t / δ⌋₊ : ℝ) * δ < ((⌊s / δ⌋₊ + w i : ℕ) : ℝ) * δ := by
          simp only [w]
          push_cast at hs2 ⊢
          linarith
        exact_mod_cast lt_of_mul_lt_mul_right h4 hδ.le
    · refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k _ => ?_) fun k _ => ?_) (mul_nonneg (hlam i) hT)
      · rw [sub_nonneg, Real.exp_le_one_iff]
        exact neg_nonpos.2 (mul_nonneg (hlam k) (mul_nonneg (Nat.cast_nonneg _) hδ.le))
      · refine sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (hlam k)))) 1
        have h2 : (⌈v k / δ⌉₊ : ℝ) * δ ≤ (v k / δ + 1) * δ :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg (hv k) hδ.le)).le hδ.le
        rw [add_mul, div_mul_cancel₀ _ hδ.ne'] at h2
        simp only [w]
        push_cast
        linarith
  -- as the grid is refined
  refine ge_of_tendsto' (x := atTop) ?_ hgrid
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ (tendsto_finsetProd _ fun k _ => ?_)
  have h1 : Tendsto (fun N : ℕ => T * (1 / ((N : ℝ) + 1))) atTop (nhds (T * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
  have h2 : Tendsto (fun N : ℕ => -(lam k * (v k + 2 * (T * (1 / ((N : ℝ) + 1)))))) atTop
      (nhds (-(lam k * (v k + 2 * (T * 0))))) := (((h1.const_mul 2).const_add (v k)).const_mul (lam k)).neg
  have h3 := ((Real.continuous_exp.tendsto _).comp h2).const_sub 1
  simpa using h3

/-- **The text's numbers for makers.** At five breaks in `22` maker-years, a term of `100` days, and repair within two
months, the bound is `0.062` for one maker, `0.0046` for two, and `0.00026` for three. So a share of `1/2000` takes
three. -/
theorem worked_makers (lam T v : ℝ) (hlam : lam = 5 / 22) (hT : T = 100 / 365) (hv : v = 1 / 6) :
    |lam * T - 62 / 1000| < 1 / 2000 ∧
      |2 * (lam * T * (1 - Real.exp (-(lam * v)))) - 46 / 10 ^ 4| < 1 / (2 * 10 ^ 4) ∧
      |3 * (lam * T * (1 - Real.exp (-(lam * v))) ^ 2) - 26 / 10 ^ 5| < 1 / (2 * 10 ^ 5) ∧
      3 * (lam * T * (1 - Real.exp (-(lam * v))) ^ 2) < 1 / 2000 ∧
      1 / 2000 < 2 * (lam * T * (1 - Real.exp (-(lam * v)))) := by
  subst hlam hT hv
  have h1 : 1 - Real.exp (-(5 / 22 * (1 / 6))) ≤ 3722 / 100000 := by
    have h2 := Real.add_one_le_exp (-(5 / 22 * (1 / 6)) / 16 : ℝ)
    have h3 := pow_le_pow_left₀ (by norm_num) h2 16
    rw [← Real.exp_nat_mul] at h3
    rw [show ((16 : ℕ) : ℝ) * (-(5 / 22 * (1 / 6)) / 16) = -(5 / 22 * (1 / 6)) by push_cast; ring] at h3
    have h4 : (1 : ℝ) - 3722 / 100000 ≤ (-(5 / 22 * (1 / 6)) / 16 + 1) ^ 16 := by norm_num
    linarith
  have h1' : 3716 / 100000 ≤ 1 - Real.exp (-(5 / 22 * (1 / 6))) := by
    have h2 := Real.quadratic_le_exp_of_nonneg (x := 5 / 22 * (1 / 6)) (by norm_num)
    rw [Real.exp_neg]
    have h3 : (Real.exp (5 / 22 * (1 / 6)))⁻¹ ≤ (1 + 5 / 22 * (1 / 6) + (5 / 22 * (1 / 6)) ^ 2 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h2
    have h4 : (1 + 5 / 22 * (1 / 6) + (5 / 22 * (1 / 6)) ^ 2 / 2 : ℝ)⁻¹ ≤ 1 - 3716 / 100000 := by norm_num
    linarith
  set y := 1 - Real.exp (-(5 / 22 * (1 / 6)))
  have h5 : y ^ 2 ≤ (3722 / 100000) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h6 : (3716 / 100000) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) h1' 2
  refine ⟨by rw [abs_lt]; constructor <;> norm_num, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith
  · linarith
  · linarith

end Makers

/-! ### 6. Failures that show nothing, the form of Section 7, and a reporting channel -/

section Remarks

variable {Ω : Type*}

/-- (helper) Two laws differ on any event by at most half of Mathlib's `tvDist`, which counts the excess on both sides.
-/
theorem event_gap_le {mΩ : MeasurableSpace Ω} (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (E : Set Ω) (hE : MeasurableSet E) : P.real E - Q.real E ≤ tvDist P Q / 2 := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  have h1 := hs.tvDist_eq
  have hsm := hs.measurableSet
  have hP := probReal_compl_eq_one_sub (μ := P) hsm
  have hQ := probReal_compl_eq_one_sub (μ := Q) hsm
  -- on `s` the first law is at most the second, off `s` at least
  have h2 : P.real (E ∩ s) ≤ Q.real (E ∩ s) := by
    have h := hs.le_on (E ∩ s)
    rw [Measure.restrict_apply (hE.inter hsm), Measure.restrict_apply (hE.inter hsm), Set.inter_assoc,
      Set.inter_self] at h
    exact ENNReal.toReal_mono (measure_ne_top _ _) h
  have h3 : Q.real (sᶜ \ E) ≤ P.real (sᶜ \ E) := by
    have h := hs.ge_on_compl (sᶜ \ E)
    have h4 : sᶜ \ E ∩ sᶜ = sᶜ \ E := Set.inter_eq_left.2 Set.sdiff_subset
    rw [Measure.restrict_apply (hsm.compl.diff hE), Measure.restrict_apply (hsm.compl.diff hE), h4] at h
    exact ENNReal.toReal_mono (measure_ne_top _ _) h
  have h5 : ∀ (R : Measure Ω) [IsProbabilityMeasure R], R.real E = R.real (E ∩ s) + (R.real sᶜ - R.real (sᶜ \ E)) := by
    intro R _
    have h6 := measureReal_inter_add_sdiff (μ := R) (s := E) hsm
    have h7 := measureReal_inter_add_sdiff (μ := R) (s := sᶜ) hE
    have h8 : E \ s = sᶜ ∩ E := by
      ext ω
      simp [and_comm]
    rw [h8] at h6
    linarith
  rw [h5 P, h5 Q]
  linarith

/-- **Failures that show nothing (Section S5.11, after "Two jobs for `δ`").** `T` is the law of all that is observed
when a premise is true, and `F` its law when the premise is false; they differ by at most `tv` in total variation (half
of Mathlib's `tvDist`). A rule that certifies the premise on the records in `R`, and does so with chance at most `α`
when it is false, certifies it with chance at most `α + tv` when it is true. -/
theorem silent_failure_two_point {mΩ : MeasurableSpace Ω} (T F : Measure Ω) [IsProbabilityMeasure T]
    [IsProbabilityMeasure F] (tv α : ℝ) (htv : tvDist T F / 2 ≤ tv) (R : Set Ω) (hR : MeasurableSet R)
    (hα : F.real R ≤ α) : T.real R ≤ α + tv := by
  linarith [event_gap_le T F R hR]

/-- **A clean record of use bounds only a product (Section S5.11).** Each of `N` calls is an attempt with chance
`share`, escapes with chance `escape`, and then harms with chance `potency`, call by call on independent coins. The
chance of a clean record depends on the three only through their product. If no call is an attempt it is one, whatever
the potency. -/
theorem clean_record_product (share escape potency : unitInterval) (N : ℕ) :
    LedgerSpace.coins (share * escape * potency) {ω | ∀ i < N, ω i = false} =
        ENNReal.ofReal ((1 - (share : ℝ) * escape * potency) ^ N) ∧
      (share = 0 → LedgerSpace.coins (share * escape * potency) {ω | ∀ i < N, ω i = false} = 1) := by
  have h1 := LedgerSpace.coins_clean (share * escape * potency) N
  refine ⟨by rw [h1]; rfl, fun h => ?_⟩
  rw [h1, h]
  simp

/-- **The attempts that a potency of `10⁻⁷` asks for (Section S5.11).** If each attempt that escapes harms with chance
`10⁻⁷`, then `87` million of them or more do no harm with chance at most `1/6000`, and `86.9` million or fewer with
more. -/
theorem worked_attempts (n : ℕ) :
    (87000000 ≤ n → (1 - 1 / 10 ^ 7 : ℝ) ^ n ≤ 1 / 6000) ∧ (n ≤ 86900000 → 1 / 6000 < (1 - 1 / 10 ^ 7 : ℝ) ^ n) := by
  constructor
  · intro h
    have hn : (87000000 : ℝ) ≤ n := by exact_mod_cast h
    have h1 : (1 - 1 / 10 ^ 7 : ℝ) ^ n ≤ Real.exp (-(1 / 10 ^ 7)) ^ n := by
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      linarith [Real.add_one_le_exp (-(1 / 10 ^ 7 : ℝ))]
    have h2 : Real.exp (-(87 / 10)) ≤ (1 / 6000 : ℝ) := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (Real.exp_pos _).le ?_)
      rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (87 / 10) = (87 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (6000 : ℝ) ^ 10 ≤ 2.7182818283 ^ 87 := by norm_num
        _ ≤ Real.exp 1 ^ 87 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    refine h1.trans (le_trans ?_ h2)
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  · intro h
    have hn : (n : ℝ) ≤ 86900000 := by exact_mod_cast h
    have h3 : (1 / 6000 : ℝ) < Real.exp (-(113 / 13)) := by
      rw [Real.exp_neg, one_div]
      refine inv_strictAnti₀ (Real.exp_pos _) (lt_of_pow_lt_pow_left₀ 13 (by norm_num) ?_)
      rw [← Real.exp_nat_mul, show ((13 : ℕ) : ℝ) * (113 / 13) = (113 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc Real.exp 1 ^ 113 ≤ 2.7182818286 ^ 113 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
        _ < (6000 : ℝ) ^ 13 := by norm_num
    have h2 : Real.exp (-(1 / (10 ^ 7 - 1))) ≤ (1 - 1 / 10 ^ 7 : ℝ) := by
      have h4 := Real.add_one_le_exp (1 / (10 ^ 7 - 1) : ℝ)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      refine le_trans (le_of_eq ?_) h4
      norm_num
    refine h3.trans_le (le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h2 n))
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h5 : (n : ℝ) * (1 / (10 ^ 7 - 1)) ≤ 86900000 * (1 / (10 ^ 7 - 1)) :=
      mul_le_mul_of_nonneg_right hn (by norm_num)
    have h6 : (86900000 : ℝ) * (1 / (10 ^ 7 - 1)) ≤ 113 / 13 := by norm_num
    linarith

/-- (definition) The chance that all `k` checks pass an attempt, when check `i` passes with chance `q i` in all: a round
is blind with chance `s`, and then every check passes; in any other round they pass independently, check `i` with chance
`(q i − s) / (1 − s)`. With the same `ρ` for every check it is the form `s + (1 − s) ρ^k` of Section 7. -/
noncomputable def allPass (q : ℕ → ℝ) (k : ℕ) (s : ℝ) : ℝ := s + (1 - s) * ∏ i ∈ range k, ((q i - s) / (1 - s))

/-- (helper) The chance that some check refuses. -/
theorem allPass_step (q : ℕ → ℝ) (k : ℕ) (s : ℝ) (hs : s < 1) :
    1 - allPass q (k + 1) s = 1 - allPass q k s + (1 - q k) * ∏ i ∈ range k, ((q i - s) / (1 - s)) := by
  have h : 1 - s ≠ 0 := (sub_pos.2 hs).ne'
  rw [allPass, allPass, prod_range_succ]
  field_simp
  ring

/-- **The checks' own rates and their joint rate fix the blind share (Section 7, the form `s + (1 − s) ρ^k`).** For two
or more checks with the same rates `q i < 1`, the chance that all pass grows strictly with the share `s` of blind
rounds. -/
theorem allPass_strict (q : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) (s s' : ℝ) (hss : s < s') (hq : ∀ i < k, s' ≤ q i)
    (hq1 : ∀ i < k, q i < 1) : allPass q k s < allPass q k s' := by
  have hs' : s' < 1 := (hq 0 (by omega)).trans_lt (hq1 0 (by omega))
  have hs : s < 1 := hss.trans hs'
  have hterm : ∀ i < k, (q i - s') / (1 - s') < (q i - s) / (1 - s) := fun i hi => by
    rw [div_lt_div_iff₀ (sub_pos.2 hs') (sub_pos.2 hs)]
    nlinarith [hq1 i hi]
  have hnn : ∀ i < k, 0 ≤ (q i - s') / (1 - s') := fun i hi =>
    div_nonneg (sub_nonneg.2 (hq i hi)) (sub_pos.2 hs').le
  have hprod : ∀ l ≤ k, ∏ i ∈ range l, ((q i - s') / (1 - s')) ≤ ∏ i ∈ range l, ((q i - s) / (1 - s)) := fun l hl =>
    prod_le_prod₀ (fun i hi => hnn i ((mem_range.1 hi).trans_le hl)) fun i hi =>
      (hterm i ((mem_range.1 hi).trans_le hl)).le
  -- one more check at a time, strict from the second on
  have key : ∀ l, l + 2 ≤ k → 1 - allPass q (l + 2) s' < 1 - allPass q (l + 2) s := by
    intro l
    induction l with
    | zero =>
      intro h
      rw [allPass_step q 1 s' hs', allPass_step q 1 s hs, allPass_step q 0 s' hs', allPass_step q 0 s hs]
      simp only [prod_range_one, range_zero, prod_empty, allPass]
      have h1 := mul_lt_mul_of_pos_left (hterm 0 (by omega)) (sub_pos.2 (hq1 1 (by omega)))
      linarith
    | succ l ih =>
      intro h
      rw [allPass_step q (l + 2) s' hs', allPass_step q (l + 2) s hs]
      have h1 := mul_le_mul_of_nonneg_left (hprod (l + 2) (by omega)) (sub_pos.2 (hq1 (l + 2) (by omega))).le
      linarith [ih (by omega)]
  have h1 := key (k - 2) (by omega)
  rw [Nat.sub_add_cancel hk] at h1
  linarith

/-- **The common part is unique (Section 7, the form `s + (1 − s) ρ^k`).** Suppose a share `s < 1` of rounds is blind,
and elsewhere `k ≥ 2` checks pass independently with chances `r i < 1`; or a share `s'`, with chances `r' i`. If both
give every check the same rate and all of them together the same joint rate, then `s = s'` and `r i = r' i` for every
check. -/
theorem common_part_unique (k : ℕ) (hk : 2 ≤ k) (s s' : ℝ) (r r' : ℕ → ℝ) (hs1 : s < 1) (hs1' : s' < 1)
    (hr : ∀ i < k, 0 ≤ r i ∧ r i < 1) (hr' : ∀ i < k, 0 ≤ r' i ∧ r' i < 1)
    (hrate : ∀ i < k, s + (1 - s) * r i = s' + (1 - s') * r' i)
    (hjoint : s + (1 - s) * ∏ i ∈ range k, r i = s' + (1 - s') * ∏ i ∈ range k, r' i) :
    s = s' ∧ ∀ i < k, r i = r' i := by
  have hform : ∀ (y : ℝ) (z : ℕ → ℝ), y < 1 → (∀ i < k, s + (1 - s) * r i = y + (1 - y) * z i) →
      allPass (fun i => s + (1 - s) * r i) k y = y + (1 - y) * ∏ i ∈ range k, z i := fun y z hy h => by
    rw [allPass]
    congr 2
    refine prod_congr rfl fun i hi => ?_
    rw [h i (mem_range.1 hi)]
    have : 1 - y ≠ 0 := (sub_pos.2 hy).ne'
    field_simp
    ring
  have h1 := hform s r hs1 fun _ _ => rfl
  have h2 := hform s' r' hs1' hrate
  have hq1 : ∀ i < k, s + (1 - s) * r i < 1 := fun i hi => by nlinarith [(hr i hi).2]
  have hle : ∀ i < k, s ≤ s + (1 - s) * r i := fun i hi => by nlinarith [(hr i hi).1]
  have hle' : ∀ i < k, s' ≤ s + (1 - s) * r i := fun i hi => by
    rw [hrate i hi]
    nlinarith [(hr' i hi).1]
  have hss : s = s' := by
    rcases lt_trichotomy s s' with h | h | h
    · have h3 := allPass_strict (fun i => s + (1 - s) * r i) k hk s s' h hle' hq1
      rw [h1, h2, hjoint] at h3
      exact absurd h3 (lt_irrefl _)
    · exact h
    · have h3 := allPass_strict (fun i => s + (1 - s) * r i) k hk s' s h hle hq1
      rw [h1, h2, hjoint] at h3
      exact absurd h3 (lt_irrefl _)
  refine ⟨hss, fun i hi => ?_⟩
  have h3 := hrate i hi
  rw [← hss] at h3
  have h4 : (1 - s) * r i = (1 - s) * r' i := by linarith
  exact mul_left_cancel₀ (sub_pos.2 hs1).ne' h4

/-- **Study 5 read by the form (Section 11, "The blind-round floor").** Three authorizers passed `407`, `860`, and `410`
of `1,824` plants, and all three together `100`. Read by the form, the common cause is between `0.0387` and `0.0388`,
about `4%`. -/
theorem worked_common_part (s : ℝ) (r : ℕ → ℝ) (hs1 : s < 1) (hr : ∀ i < 3, 0 ≤ r i ∧ r i < 1)
    (h0 : s + (1 - s) * r 0 = 407 / 1824) (h1 : s + (1 - s) * r 1 = 860 / 1824) (h2 : s + (1 - s) * r 2 = 410 / 1824)
    (hjoint : s + (1 - s) * (r 0 * r 1 * r 2) = 100 / 1824) : 387 / 10 ^ 4 < s ∧ s < 388 / 10 ^ 4 := by
  let q : ℕ → ℝ := fun i => s + (1 - s) * r i
  have hs' : 1 - s ≠ 0 := (sub_pos.2 hs1).ne'
  have hpass : allPass q 3 s = 100 / 1824 := by
    have : ∀ i, (q i - s) / (1 - s) = r i := fun i => by
      simp only [q]
      field_simp
      ring
    rw [allPass]
    simp only [this]
    rw [prod_range_succ, prod_range_succ, prod_range_one, hjoint]
  have hq : ∀ i < 3, 407 / 1824 ≤ q i := by
    intro i hi
    interval_cases i <;> simp only [q]
    · rw [h0]
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hq1 : ∀ i < 3, q i < 1 := by
    intro i hi
    interval_cases i <;> simp only [q]
    · rw [h0]; norm_num
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hsq : ∀ i < 3, s ≤ q i := fun i hi => by
    simp only [q]
    nlinarith [(hr i hi).1]
  have hval : ∀ y, allPass q 3 y = y + (1 - y) * (((407 / 1824 - y) / (1 - y)) * ((860 / 1824 - y) / (1 - y)) *
      ((410 / 1824 - y) / (1 - y))) := fun y => by
    rw [allPass, prod_range_succ, prod_range_succ, prod_range_one]
    simp only [q]
    rw [h0, h1, h2]
  constructor
  · by_contra hcon
    push Not at hcon
    have h3 : allPass q 3 s ≤ allPass q 3 (387 / 10 ^ 4) := by
      rcases hcon.eq_or_lt with h | h
      · rw [h]
      · exact (allPass_strict q 3 (by norm_num) _ _ h (fun i hi => le_trans (by norm_num) (hq i hi)) hq1).le
    rw [hpass, hval] at h3
    norm_num at h3
  · by_contra hcon
    push Not at hcon
    have h3 : allPass q 3 (388 / 10 ^ 4) ≤ allPass q 3 s := by
      rcases hcon.eq_or_lt with h | h
      · rw [h]
      · exact (allPass_strict q 3 (by norm_num) _ _ h hsq hq1).le
    rw [hpass, hval] at h3
    norm_num at h3

/-- **Two plants of one class bound the blind rounds (the program's note on study 5; Section 11, "The blind-round
floor").** `𝒮` is the state of the batch: its common cause and the class of its plants. Two plants of the class are put
in; `A` and `A'`: every authorizer passes the first, the second. Given the state each has the same chance, and the two
are independent. In a blind batch, `b`, every authorizer passes any plant. Let `q₁` be the chance that one plant passes
everywhere and `q₂` that both do. Then the chance of a blind batch is at most `q₂`; and `Pr(b) (1 − 2 q₁ + q₂) ≤ q₂ −
q₁²`, so that it is at most the excess of the joint rate over independence, divided by `1 − 2 q₁ + q₂`. -/
theorem blind_le_two_plants {𝒮 mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (h𝒮 : 𝒮 ≤ mΩ)
    (A A' b : Set Ω) (hA : MeasurableSet A) (hA' : MeasurableSet A') (hb : MeasurableSet[𝒮] b)
    (hsame : ∀ᵐ ω ∂μ, (μ⟦A'|𝒮⟧) ω = (μ⟦A|𝒮⟧) ω)
    (hindep : ∀ᵐ ω ∂μ, (μ⟦A ∩ A'|𝒮⟧) ω = (μ⟦A|𝒮⟧) ω * (μ⟦A'|𝒮⟧) ω)
    (hblind : ∀ᵐ ω ∂μ, ω ∈ b → (μ⟦A|𝒮⟧) ω = 1) :
    μ.real b ≤ μ.real (A ∩ A') ∧
      μ.real b * (1 - 2 * μ.real A + μ.real (A ∩ A')) ≤ μ.real (A ∩ A') - μ.real A ^ 2 := by
  have hbm : MeasurableSet b := h𝒮 _ hb
  have hsq : ∀ᵐ ω ∂μ, (μ⟦A ∩ A'|𝒮⟧) ω = (μ⟦A|𝒮⟧) ω ^ 2 := by
    filter_upwards [hsame, hindep] with ω h1 h2
    rw [h2, h1, sq]
  have hunit := JointDraws.cond_unit (μ := μ) h𝒮 A hA
  have h1 : ∫ ω, (μ⟦A|𝒮⟧) ω ∂μ = μ.real A := JointDraws.integral_cond h𝒮 A hA
  have h2 : ∫ ω, (μ⟦A|𝒮⟧) ω ^ 2 ∂μ = μ.real (A ∩ A') := by
    rw [← JointDraws.integral_cond h𝒮 (A ∩ A') (hA.inter hA')]
    exact (integral_congr_ae hsq).symm
  have hi1 : Integrable (fun ω => (μ⟦A|𝒮⟧) ω) μ := integrable_condExp
  have hi2 : Integrable (fun ω => (μ⟦A|𝒮⟧) ω ^ 2) μ :=
    (integrable_condExp (μ := μ) (m := 𝒮) (f := (A ∩ A').indicator fun _ => (1 : ℝ))).congr hsq
  have hib : Integrable (b.indicator fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hbm
  have h3 : ∫ ω, b.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real b := by
    rw [integral_indicator hbm, setIntegral_const, smul_eq_mul, mul_one]
  constructor
  · rw [← h2, ← h3]
    refine integral_mono_ae hib hi2 ?_
    filter_upwards [hblind] with ω h4
    by_cases h5 : ω ∈ b
    · rw [Set.indicator_of_mem h5, h4 h5, one_pow]
    · rw [Set.indicator_of_notMem h5]
      exact sq_nonneg _
  · -- for every `y`, the mean of the square of `(1 − θ) − y` off the blind batches
    have hquad : ∀ y : ℝ, 0 ≤ (1 - μ.real b) * (y * y) + (-(2 * (1 - μ.real A))) * y +
        (1 - 2 * μ.real A + μ.real (A ∩ A')) := by
      intro y
      have h4 : 0 ≤ ∫ ω, ((1 - 2 * y + y ^ 2) + (2 * y - 2) * (μ⟦A|𝒮⟧) ω + (μ⟦A|𝒮⟧) ω ^ 2 -
          y ^ 2 * b.indicator (fun _ => (1 : ℝ)) ω) ∂μ := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hblind] with ω h5
        change 0 ≤ _
        by_cases h6 : ω ∈ b
        · rw [Set.indicator_of_mem h6, h5 h6]
          nlinarith
        · rw [Set.indicator_of_notMem h6]
          nlinarith [sq_nonneg (1 - (μ⟦A|𝒮⟧) ω - y)]
      have hj1 : Integrable (fun ω => (1 - 2 * y + y ^ 2) + (2 * y - 2) * (μ⟦A|𝒮⟧) ω) μ :=
        (integrable_const _).add (hi1.const_mul _)
      have hj2 : Integrable (fun ω => (1 - 2 * y + y ^ 2) + (2 * y - 2) * (μ⟦A|𝒮⟧) ω +
          (μ⟦A|𝒮⟧) ω ^ 2) μ := hj1.add hi2
      rw [integral_sub hj2 (hib.const_mul _), integral_add hj1 hi2,
        integral_add (integrable_const _) (hi1.const_mul _), integral_const_mul, integral_const_mul, h1, h2, h3,
        integral_const, probReal_univ, one_smul] at h4
      nlinarith
    have h4 := discrim_le_zero hquad
    rw [discrim] at h4
    nlinarith

/-- **The bound is attained by the form of Section 7.** If a share `s < 1` of batches is blind and in every other batch
a plant passes everywhere with one chance `h < 1`, so that `q₁ = s + (1 − s) h` and `q₂ = s + (1 − s) h²`, then `s` is
exactly `(q₂ − q₁²) / (1 − 2 q₁ + q₂)`. In particular `s = 0` when two plants pass together as often as independence
gives: the excess of one plant's joint rate over the seats' rates was then hard items, and not blind batches. -/
theorem two_plants_fix_blind (s h q₁ q₂ : ℝ) (hs : s < 1) (hh : h < 1) (h1 : q₁ = s + (1 - s) * h)
    (h2 : q₂ = s + (1 - s) * h ^ 2) :
    s = (q₂ - q₁ ^ 2) / (1 - 2 * q₁ + q₂) ∧ (q₂ = q₁ ^ 2 → s = 0) := by
  have h3 : 1 - 2 * q₁ + q₂ = (1 - s) * (1 - h) ^ 2 := by rw [h1, h2]; ring
  have h4 : 0 < (1 - s) * (1 - h) ^ 2 := mul_pos (sub_pos.2 hs) (pow_pos (sub_pos.2 hh) 2)
  have h5 : s = (q₂ - q₁ ^ 2) / (1 - 2 * q₁ + q₂) := by
    rw [h3, eq_div_iff h4.ne', h1, h2]
    ring
  exact ⟨h5, fun h6 => by rw [h5, h6, sub_self, zero_div]⟩

/-- **A reporting channel's rate, without independence (Proposition 13.2).** `C`: the regime's own checks surface the
hidden evidence in the round, with chance `m`; `H`: the channel surfaces it, with chance `r` among the rounds in which
the checks do not. Then the evidence surfaces with chance `1 − (1 − m) (1 − r)`. That the channel finds a share `r` of
what the checks have not found is all that is used of the two. -/
theorem combined_rate_cond {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (C H : Set Ω)
    (hC : MeasurableSet C) (m r : ℝ) (hm : μ.real C = m) (hr : (μ[|Cᶜ]).real H = r) :
    μ.real (C ∪ H) = 1 - (1 - m) * (1 - r) := by
  have h1 : (μ[|Cᶜ]).real H * μ.real Cᶜ = μ.real (Cᶜ ∩ H) := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_mul, cond_mul_eq_inter hC.compl H μ]
  have h2 : μ.real (C ∪ H) = μ.real C + μ.real (Cᶜ ∩ H) := by
    have h3 : C ∪ H = C ∪ Cᶜ ∩ H := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [h3, measureReal_union' ?_ hC]
    exact Set.disjoint_left.2 fun ω h4 h5 => h5.1 h4
  rw [h2, ← h1, probReal_compl_eq_one_sub hC, hr, hm]
  ring

/-- **The same round by round (Proposition 13.2 in the hazard of Proposition 9.7).** Given everything that has happened,
`𝒢`, the checks surface the evidence with chance at least `m`, and the channel surfaces at least the share `r` of what
they miss. Then, given `𝒢`, it surfaces with chance at least `1 − (1 − m) (1 − r)`. -/
theorem combined_rate_past {𝒢 mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    (C H : Set Ω) (hC : MeasurableSet C) (hH : MeasurableSet H) (m r : ℝ) (hr1 : r ≤ 1) (hm : ∀ᵐ ω ∂μ, m ≤ (μ⟦C|𝒢⟧) ω)
    (hr : ∀ᵐ ω ∂μ, r * (μ⟦Cᶜ|𝒢⟧) ω ≤ (μ⟦Cᶜ ∩ H|𝒢⟧) ω) :
    ∀ᵐ ω ∂μ, 1 - (1 - m) * (1 - r) ≤ (μ⟦C ∪ H|𝒢⟧) ω := by
  have h1 : (C ∪ H).indicator (fun _ => (1 : ℝ)) =
      C.indicator (fun _ => (1 : ℝ)) + (Cᶜ ∩ H).indicator fun _ => (1 : ℝ) := by
    ext ω
    by_cases h2 : ω ∈ C <;> by_cases h3 : ω ∈ H <;> simp [h2, h3]
  have h2 := condExp_add (μ := μ) ((integrable_const (1 : ℝ)).indicator hC)
    ((integrable_const (1 : ℝ)).indicator (hC.compl.inter hH)) 𝒢
  rw [← h1] at h2
  filter_upwards [h2, hm, hr, BlindRace.cond_compl (μ := μ) h𝒢 C hC] with ω h3 h4 h5 h6
  rw [h3, Pi.add_apply]
  nlinarith

end Remarks

end Veil.GuardCounts
