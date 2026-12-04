/-
veil: building the bottleneck. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Bottleneck_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs were first written by a blind reader that saw only the statements and
their intended text, then checked here: the word-for-word check, a build, the axiom audit and a replay.
Four groups. Quorums: a function held by N seats records an entry when at least Q seats approve; how many seats a
coalition needs to make two conflicting entries pass, or to block every entry. Seats under several counts at once,
and how many units must then hold seats. An outsider's catch-up time. The window for which a deposit stays locked
after its party leaves. Chances are real numbers; no probability theory is formalized.
-/
import Mathlib

open scoped BigOperators

namespace Veil

noncomputable section

/-- **Two quorums share an honest seat (B1).** Seats are the numbers below `N`. If a coalition `C` holds so few
seats that `|C| + N < 2Q`, any two sets `A` and `B` of at least `Q` seats share a seat outside the coalition. So, if
each honest seat approves at most one of two conflicting entries, the two cannot both pass. -/
theorem quorum_two_share (N Q : ℕ) (A B C : Finset ℕ) (hA : A ⊆ Finset.range N) (hB : B ⊆ Finset.range N)
    (hAQ : Q ≤ A.card) (hBQ : Q ≤ B.card) (hC : C.card + N < 2 * Q) :
    ∃ i ∈ A ∩ B, i ∉ C := by
  by_contra hcon
  have hsub : A ∩ B ⊆ C := fun i hi => by
    by_contra hi'
    exact hcon ⟨i, hi, hi'⟩
  have h1 : (A ∩ B).card ≤ C.card := Finset.card_le_card hsub
  have h2 : (A ∪ B).card ≤ (Finset.range N).card := Finset.card_le_card (Finset.union_subset hA hB)
  rw [Finset.card_range] at h2
  have h3 := Finset.card_union_add_card_inter A B
  omega

/-- **And a coalition at that size can split the honest seats (B1, attainment).** If `x ≤ N` and `2Q ≤ N + x`,
there are a coalition `C` of exactly `x` seats and two sets `A` and `B` of at least `Q` seats, all among the seats
below `N`, that meet only inside the coalition: with the honest seats split between them, two conflicting entries
both pass. -/
theorem quorum_split (N Q x : ℕ) (hx : x ≤ N) (hQ : 2 * Q ≤ N + x) :
    ∃ A B C : Finset ℕ, A ⊆ Finset.range N ∧ B ⊆ Finset.range N ∧ C ⊆ Finset.range N ∧
      C.card = x ∧ Q ≤ A.card ∧ Q ≤ B.card ∧ A ∩ B ⊆ C := by
  -- `b = N - max Q x`; `A` is the first `Q` seats, `B` the last `max Q x`, `C` the `x` seats from `b` on.
  refine ⟨Finset.range Q, Finset.Ico (N - (Q + (x - Q))) N,
    Finset.Ico (N - (Q + (x - Q))) (N - (Q + (x - Q)) + x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
    omega
  · rw [Nat.card_Ico]
    omega
  · exact (Finset.card_range Q).ge
  · rw [Nat.card_Ico]
    omega
  · intro i hi
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
    omega

/-- **Blocking (B1).** For a coalition `C` among the seats below `N`, the seats outside it number fewer than `Q`, so
that no entry can pass without the coalition, exactly when `N + 1 ≤ |C| + Q`. -/
theorem quorum_block_iff (N Q : ℕ) (C : Finset ℕ) (hC : C ⊆ Finset.range N) :
    (Finset.range N \ C).card < Q ↔ N + 1 ≤ C.card + Q := by
  have h1 := Finset.card_sdiff_add_card_eq_card hC
  rw [Finset.card_range] at h1
  omega

/-- The harmful level of a quorum `Q` among `N` seats: the fewest seats with which a coalition can make two
conflicting entries pass, `2Q − N`, or block every entry, `N − Q + 1` (natural subtraction). -/
def harmfulLevel (N Q : ℕ) : ℕ := min (2 * Q - N) (N - Q + 1)

/-- **No quorum's harmful level exceeds about a third (B2).** For every quorum `Q ≤ N`, three times the harmful level
is at most `N + 2`. -/
theorem harmful_level_third (N Q : ℕ) (hQ : Q ≤ N) : 3 * harmfulLevel N Q ≤ N + 2 := by
  unfold harmfulLevel
  rcases le_total (2 * Q - N) (N - Q + 1) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

/-- (helper) `harmful_level_third` without `Q ≤ N` when `N ≥ 1`: the premise `Q ≤ N` is needed only at `N = 0`. -/
theorem harmful_level_third_of_one_le (N Q : ℕ) (hN : 1 ≤ N) : 3 * harmfulLevel N Q ≤ N + 2 := by
  unfold harmfulLevel
  rcases le_total (2 * Q - N) (N - Q + 1) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

/-- (helper) At `N = 0` the premise `Q ≤ N` of `harmful_level_third` is needed: `Q = 1` breaks the bound. -/
theorem harmful_level_third_needs_hQ : ¬ (3 * harmfulLevel 0 1 ≤ 0 + 2) := by
  unfold harmfulLevel
  decide

/-- (helper) `harmful_level_third` is tight for every `N`: the quorum `(2N + 2)/3` (natural division) is at most `N`
and has harmful level `(N + 2)/3`, the largest natural number `h` with `3h ≤ N + 2`. -/
theorem harmful_level_third_tight (N : ℕ) :
    (2 * N + 2) / 3 ≤ N ∧ harmfulLevel N ((2 * N + 2) / 3) = (N + 2) / 3 := by
  unfold harmfulLevel
  constructor
  · omega
  · rcases le_total (2 * ((2 * N + 2) / 3) - N) (N - (2 * N + 2) / 3 + 1) with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega

/-- **When a quorum tolerates `f` captured seats (B2).** Some quorum `Q ≤ N` has harmful level at least `f + 1`
exactly when `3f + 1 ≤ N`. -/
theorem quorum_exists_iff (N f : ℕ) :
    (∃ Q ≤ N, f + 1 ≤ harmfulLevel N Q) ↔ 3 * f + 1 ≤ N := by
  constructor
  · rintro ⟨Q, hQ, hf⟩
    have := harmful_level_third N Q hQ
    omega
  · intro h
    refine ⟨N - f, Nat.sub_le N f, ?_⟩
    unfold harmfulLevel
    exact le_min (by omega) (by omega)

/-- **And the quorum `N − f` attains it (B2).** If `3f + 1 ≤ N`, the quorum `N − f` has harmful level at least
`f + 1`. -/
theorem quorum_attains (N f : ℕ) (h : 3 * f + 1 ≤ N) : f + 1 ≤ harmfulLevel N (N - f) := by
  unfold harmfulLevel
  exact le_min (by omega) (by omega)

/-- (helper) In `quorum_exists_iff` the bound `Q ≤ N` on the quorum is needed: at `N = 0`, `f = 0` the quorum `1`
has harmful level `1` by the formula, though `3f + 1 ≤ N` fails. -/
theorem quorum_exists_needs_le : 0 + 1 ≤ harmfulLevel 0 1 ∧ ¬ (3 * 0 + 1 ≤ 0) := by
  unfold harmfulLevel
  decide

/-- (helper) The seats of a set `S` of names past entry, each in a chosen unit under some count, number at most
`Σ_k |A k| · cap k`. -/
theorem seats_old_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (u : Fin n → ι → κ) (h : ι → ℕ) (new : Finset ι) (cap : Fin n → ℕ)
    (hcap : ∀ k : Fin n, ∀ j : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ new ∧ u k i = j), h i ≤ cap k)
    (S : Finset ι) (A : Fin n → Finset κ) (hS : ∀ i ∈ S, i ∉ new ∧ ∃ k, u k i ∈ A k) :
    ∑ i ∈ S, h i ≤ ∑ k, (A k).card * cap k := by
  calc ∑ i ∈ S, h i
      ≤ ∑ i ∈ S, ∑ k, ∑ j ∈ A k, (if u k i = j then h i else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨-, k, hk⟩ := hS i hi
        calc h i = (if u k i = u k i then h i else 0) := by simp
          _ ≤ ∑ j ∈ A k, (if u k i = j then h i else 0) :=
              Finset.single_le_sum (f := fun j => if u k i = j then h i else 0)
                (fun _ _ => Nat.zero_le _) hk
          _ ≤ ∑ k', ∑ j ∈ A k', (if u k' i = j then h i else 0) :=
              Finset.single_le_sum (f := fun k' => ∑ j ∈ A k', if u k' i = j then h i else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    _ = ∑ k, ∑ i ∈ S, ∑ j ∈ A k, (if u k i = j then h i else 0) := Finset.sum_comm
    _ = ∑ k, ∑ j ∈ A k, ∑ i ∈ S, (if u k i = j then h i else 0) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ ≤ ∑ k, ∑ j ∈ A k, cap k := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro j _
        refine le_trans ?_ (hcap k j)
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ i, (hS i hi.1).1, hi.2⟩
    _ = ∑ k, (A k).card * cap k := by simp [Finset.sum_const, smul_eq_mul]

/-- **Seats under several counts at once (B3).** Names `i` hold `h i` seats of one kind. Under each count `k`
(controlling party, jurisdiction, implementation, …) each name belongs to the unit `u k i`, and the names past entry
(not in `new`) of each unit hold at most `cap k` seats; the names in `new` (newcomers) hold at most `room` seats
together. A coalition `C` each of whose names past entry belongs, under some count `k`, to one of at most `m k`
chosen units `A k` holds at most `Σ_k m k · cap k + room` seats. -/
theorem seats_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (u : Fin n → ι → κ) (h : ι → ℕ) (new : Finset ι) (cap : Fin n → ℕ) (room : ℕ)
    (hcap : ∀ k : Fin n, ∀ j : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ new ∧ u k i = j), h i ≤ cap k)
    (hroom : ∑ i ∈ new, h i ≤ room)
    (C : Finset ι) (A : Fin n → Finset κ) (m : Fin n → ℕ) (hA : ∀ k, (A k).card ≤ m k)
    (hC : ∀ i ∈ C, i ∉ new → ∃ k, u k i ∈ A k) :
    ∑ i ∈ C, h i ≤ ∑ k, m k * cap k + room := by
  have hsplit : ∑ i ∈ C, h i
      = ∑ i ∈ C.filter (fun i => i ∈ new), h i + ∑ i ∈ C.filter (fun i => i ∉ new), h i :=
    (Finset.sum_filter_add_sum_filter_not C (fun i => i ∈ new) h).symm
  have hnew : ∑ i ∈ C.filter (fun i => i ∈ new), h i ≤ room :=
    le_trans (Finset.sum_le_sum_of_subset (fun i hi => (Finset.mem_filter.mp hi).2)) hroom
  have hold : ∑ i ∈ C.filter (fun i => i ∉ new), h i ≤ ∑ k, (A k).card * cap k :=
    seats_old_le u h new cap hcap _ A (fun i hi => by
      rw [Finset.mem_filter] at hi
      exact ⟨hi.2, hC i hi.1 hi.2⟩)
  have hm : ∑ k, (A k).card * cap k ≤ ∑ k, m k * cap k :=
    Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_right _ (hA k))
  omega

/-- **How many units must hold seats (B3).** If the names in `E` hold `h i` seats each and the names of each unit
`u i = j` hold at most `c` seats together, then the seats of `E` number at most `c` times the number of units that
hold them. So if they number at least `N − R`, at least `(N − R)/c` units hold seats. -/
theorem units_needed {ι κ : Type*} [DecidableEq κ] (E : Finset ι) (u : ι → κ) (h : ι → ℕ) (c : ℕ)
    (hcap : ∀ j : κ, ∑ i ∈ E.filter (fun i => u i = j), h i ≤ c) :
    ∑ i ∈ E, h i ≤ c * (E.image u).card := by
  calc ∑ i ∈ E, h i = ∑ j ∈ E.image u, ∑ i ∈ E.filter (fun i => u i = j), h i :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem u hi) h).symm
    _ ≤ ∑ j ∈ E.image u, c := Finset.sum_le_sum (fun j _ => hcap j)
    _ = c * (E.image u).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- (helper) The reading of `units_needed` in its docstring, for the units that hold at least one seat: the seats of
`E` number at most `c` times the number of units with a name in `E` that holds a seat. -/
theorem units_needed_holding {ι κ : Type*} [DecidableEq κ] (E : Finset ι) (u : ι → κ) (h : ι → ℕ) (c : ℕ)
    (hcap : ∀ j : κ, ∑ i ∈ E.filter (fun i => u i = j), h i ≤ c) :
    ∑ i ∈ E, h i ≤ c * ((E.filter (fun i => 0 < h i)).image u).card := by
  have hE : ∑ i ∈ E, h i = ∑ i ∈ E.filter (fun i => 0 < h i), h i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> omega
  rw [hE]
  apply units_needed
  intro j
  refine le_trans ?_ (hcap j)
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1.1, hi.2⟩

/-- **An outsider's catch-up (B4).** An outsider holds the share `φ` of capability (`0 < φ < 1`) and gains on the
insiders by the factor `1 + ζ` (`ζ > 0`) each generation. Its capability `φ(1 + ζ)^t` reaches that of the insiders,
`1 − φ`, at generation `t` exactly when `t ≥ ln((1 − φ)/φ)/ln(1 + ζ)`. -/
theorem catch_up_iff (φ ζ : ℝ) (t : ℕ) (h0 : 0 < φ) (h1 : φ < 1) (hζ : 0 < ζ) :
    1 - φ ≤ φ * (1 + ζ) ^ t ↔ Real.log ((1 - φ) / φ) / Real.log (1 + ζ) ≤ t := by
  have hb : 0 < Real.log (1 + ζ) := Real.log_pos (by linarith)
  have hq : 0 < (1 - φ) / φ := div_pos (by linarith) h0
  have hp : 0 < (1 + ζ) ^ t := pow_pos (by linarith) t
  rw [div_le_iff₀ hb, ← Real.log_pow, Real.log_le_log_iff hq hp, div_le_iff₀ h0,
    mul_comm ((1 + ζ) ^ t) φ]

/-- (helper) `catch_up_iff` without `φ < 1`: for `φ ≥ 1` both sides hold (Lean's `Real.log` of the negative number
`(1 − φ)/φ` is `log ((φ − 1)/φ) ≤ 0`), so the premise `φ < 1` is not needed. -/
theorem catch_up_iff_of_pos (φ ζ : ℝ) (t : ℕ) (h0 : 0 < φ) (hζ : 0 < ζ) :
    1 - φ ≤ φ * (1 + ζ) ^ t ↔ Real.log ((1 - φ) / φ) / Real.log (1 + ζ) ≤ t := by
  rcases lt_or_ge φ 1 with h1 | h1
  · exact catch_up_iff φ ζ t h0 h1 hζ
  · have hb : 0 < Real.log (1 + ζ) := Real.log_pos (by linarith)
    have hp : 0 < (1 + ζ) ^ t := pow_pos (by linarith) t
    have hl : Real.log ((1 - φ) / φ) ≤ 0 := by
      rw [show (1 - φ) / φ = -((φ - 1) / φ) by ring, Real.log_neg_eq_log]
      apply Real.log_nonpos (div_nonneg (by linarith) h0.le)
      rw [div_le_one h0]
      linarith
    constructor
    · intro _
      rw [div_le_iff₀ hb]
      have : (0 : ℝ) ≤ t * Real.log (1 + ζ) := mul_nonneg (Nat.cast_nonneg t) hb.le
      linarith
    · intro _
      have : 0 ≤ φ * (1 + ζ) ^ t := mul_nonneg h0.le hp.le
      linarith

/-- (helper) `catch_up_iff` needs `0 < φ`: at `φ = 0`, `ζ = 1`, `t = 0` the left side fails and the right side holds
(`Real.log (1/0) = Real.log 0 = 0`). -/
theorem catch_up_iff_needs_h0 :
    ¬ ((1 - (0 : ℝ) ≤ 0 * (1 + 1) ^ (0 : ℕ)) ↔
      Real.log ((1 - (0 : ℝ)) / 0) / Real.log (1 + 1) ≤ ((0 : ℕ) : ℝ)) := by
  norm_num

/-- (helper) `catch_up_iff` needs `0 < ζ`: at `φ = 1/4`, `ζ = 0`, `t = 0` the left side fails and the right side
holds (`Real.log 1 = 0` and division by zero gives `0`). -/
theorem catch_up_iff_needs_hζ :
    ¬ ((1 - (1 / 4 : ℝ) ≤ 1 / 4 * (1 + 0) ^ (0 : ℕ)) ↔
      Real.log ((1 - (1 / 4 : ℝ)) / (1 / 4)) / Real.log (1 + 0) ≤ ((0 : ℕ) : ℝ)) := by
  norm_num

/-- **The worked example (B4).** With `φ = 1/20` and `ζ = 3/10` the outsider has not caught up at generation 11 and
has at generation 12. -/
theorem catch_up_example :
    (1 / 20 : ℝ) * (13 / 10) ^ 11 < 1 - 1 / 20 ∧ 1 - 1 / 20 ≤ (1 / 20 : ℝ) * (13 / 10) ^ 12 := by
  constructor <;> norm_num

/-- **The lock window, exactly (B5).** Evidence of an earlier attempt surfaces in each round, until it does, with
chance `λ` (`0 < λ < 1`); the deposit stays locked `H` rounds after its party leaves. The evidence is still unsurfaced
when the lock ends with chance at most `(1 − λ)^H`, and this is at most `z > 0` exactly when
`H ≥ ln(1/z)/(−ln(1 − λ))`. -/
theorem lock_iff (lam z : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hz : 0 < z) (H : ℕ) :
    (1 - lam) ^ H ≤ z ↔ Real.log (1 / z) / (-Real.log (1 - lam)) ≤ H := by
  have ha : 0 < 1 - lam := by linarith
  have hd : 0 < -Real.log (1 - lam) := by
    have := Real.log_neg ha (by linarith : 1 - lam < 1)
    linarith
  rw [div_le_iff₀ hd, one_div, Real.log_inv, ← Real.log_le_log_iff (pow_pos ha H) hz, Real.log_pow]
  constructor <;> intro hh <;> linarith

/-- (helper) `lock_iff` needs `0 < λ`: at `λ = 0`, `z = 1/2`, `H = 0` the left side fails and the right side holds
(`Real.log 1 = 0` and division by zero gives `0`). -/
theorem lock_iff_needs_hl0 :
    ¬ ((1 - (0 : ℝ)) ^ (0 : ℕ) ≤ 1 / 2 ↔
      Real.log (1 / (1 / 2 : ℝ)) / (-Real.log (1 - 0)) ≤ ((0 : ℕ) : ℝ)) := by
  norm_num

/-- (helper) `lock_iff` needs `λ < 1`: at `λ = 1`, `z = 1/2`, `H = 0` the left side fails and the right side holds
(`Real.log 0 = 0`). -/
theorem lock_iff_needs_hl1 :
    ¬ ((1 - (1 : ℝ)) ^ (0 : ℕ) ≤ 1 / 2 ↔
      Real.log (1 / (1 / 2 : ℝ)) / (-Real.log (1 - 1)) ≤ ((0 : ℕ) : ℝ)) := by
  norm_num

/-- (helper) `lock_iff` needs `0 < z`: at `λ = 1/2`, `z = 0`, `H = 0` the left side fails and the right side holds
(`1/0 = 0` and `Real.log 0 = 0`). -/
theorem lock_iff_needs_hz :
    ¬ ((1 - (1 / 2 : ℝ)) ^ (0 : ℕ) ≤ 0 ↔
      Real.log (1 / (0 : ℝ)) / (-Real.log (1 - 1 / 2)) ≤ ((0 : ℕ) : ℝ)) := by
  norm_num

/-- (helper) `lock_simple` with `λ ≤ 1` in place of `λ < 1`. -/
theorem lock_simple_of_le_one (lam z : ℝ) (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hz : 0 < z) (H : ℕ)
    (hH : Real.log (1 / z) / lam ≤ H) :
    (1 - lam) ^ H ≤ z := by
  rw [div_le_iff₀ hl0, one_div, Real.log_inv] at hH
  have h1 : 1 - lam ≤ Real.exp (-lam) := by
    have := Real.add_one_le_exp (-lam)
    linarith
  calc (1 - lam) ^ H ≤ Real.exp (-lam) ^ H := pow_le_pow_left₀ (by linarith) h1 H
    _ = Real.exp (H * -lam) := (Real.exp_nat_mul (-lam) H).symm
    _ ≤ Real.exp (Real.log z) := Real.exp_le_exp.mpr (by linarith)
    _ = z := Real.exp_log hz

/-- **A simpler window is always enough (B5).** `H ≥ ln(1/z)/λ` gives `(1 − λ)^H ≤ z`. -/
theorem lock_simple (lam z : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hz : 0 < z) (H : ℕ)
    (hH : Real.log (1 / z) / lam ≤ H) :
    (1 - lam) ^ H ≤ z := by
  exact lock_simple_of_le_one lam z hl0 hl1.le hz H hH

/-- (helper) `lock_simple` needs `0 < λ`: at `λ = 0`, `z = 1/2`, `H = 0` the premise `hH` holds (division by zero
gives `0`) and the conclusion fails. -/
theorem lock_simple_needs_hl0 :
    Real.log (1 / (1 / 2 : ℝ)) / 0 ≤ ((0 : ℕ) : ℝ) ∧ ¬ ((1 - (0 : ℝ)) ^ (0 : ℕ) ≤ 1 / 2) := by
  norm_num

/-- (helper) `lock_simple` needs `0 < z`: at `λ = 1/2`, `z = 0`, `H = 0` the premise `hH` holds (`1/0 = 0` and
`Real.log 0 = 0`) and the conclusion fails. -/
theorem lock_simple_needs_hz :
    Real.log (1 / (0 : ℝ)) / (1 / 2) ≤ ((0 : ℕ) : ℝ) ∧ ¬ ((1 - (1 / 2 : ℝ)) ^ (0 : ℕ) ≤ 0) := by
  norm_num

/-- **A window set for the slowest rate covers every faster one (B5).** -/
theorem lock_anti (lam lam' : ℝ) (h0 : 0 ≤ lam) (hl : lam ≤ lam') (h1 : lam' ≤ 1) (H : ℕ) :
    (1 - lam') ^ H ≤ (1 - lam) ^ H := by
  exact pow_le_pow_left₀ (by linarith) (by linarith) H

/-- (helper) `lock_anti` without `0 ≤ λ`. -/
theorem lock_anti_of_le (lam lam' : ℝ) (hl : lam ≤ lam') (h1 : lam' ≤ 1) (H : ℕ) :
    (1 - lam') ^ H ≤ (1 - lam) ^ H :=
  pow_le_pow_left₀ (by linarith) (by linarith) H

/-- **The worked example (B5).** At `λ = 1/50` and `z = 1/20`, 149 rounds suffice and 148 do not. -/
theorem lock_example :
    ((49 : ℝ) / 50) ^ 149 ≤ 1 / 20 ∧ (1 : ℝ) / 20 < ((49 : ℝ) / 50) ^ 148 := by
  constructor <;> norm_num

/-- **What the lock catches (B5).** An attempt made `k ≥ H` rounds before the lock ends, found at once with chance
`p₀` or later at the rate `λ`, is found while the deposit is locked with chance `p₀ + (1 − p₀)(1 − (1 − λ)^k)`,
which is at least its value at `k = H`. -/
theorem lock_catch (p0 lam : ℝ) (H k : ℕ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hk : H ≤ k) :
    p0 + (1 - p0) * (1 - (1 - lam) ^ H) ≤ p0 + (1 - p0) * (1 - (1 - lam) ^ k) := by
  have hpow : (1 - lam) ^ k ≤ (1 - lam) ^ H := pow_le_pow_of_le_one (by linarith) (by linarith) hk
  have hp : 0 ≤ 1 - p0 := by linarith
  have := mul_le_mul_of_nonneg_left (show 1 - (1 - lam) ^ H ≤ 1 - (1 - lam) ^ k by linarith) hp
  linarith

/-- (helper) `lock_catch` without `0 ≤ p₀`. -/
theorem lock_catch_of_le_one (p0 lam : ℝ) (H k : ℕ) (h1 : p0 ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hk : H ≤ k) :
    p0 + (1 - p0) * (1 - (1 - lam) ^ H) ≤ p0 + (1 - p0) * (1 - (1 - lam) ^ k) := by
  have hpow : (1 - lam) ^ k ≤ (1 - lam) ^ H := pow_le_pow_of_le_one (by linarith) (by linarith) hk
  have hp : 0 ≤ 1 - p0 := by linarith
  have := mul_le_mul_of_nonneg_left (show 1 - (1 - lam) ^ H ≤ 1 - (1 - lam) ^ k by linarith) hp
  linarith

end

end Veil
