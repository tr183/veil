/-
veil: drawing authorizers, lineages, and the LP form of Top_m (Sections 6 and 7). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Draws_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
`draw_without_replacement_le` bounds a panel drawn without replacement by independent draws in the case in which every
honest seat passes independently with one common chance; the general case is the paper's Proposition 7.3, a bound in the
chances that distinct seats pass plants, which is not formalized here. Section 7 also gives an example of a drawing rule
that is much worse. Section 6 gives the deliberate term when work cannot move between lineages, and says that with every
lineage possibly adversarial the round is a weighted budget whose leximin allocation is the common cap; and it names the
`m`-th largest exposure as a minimizer of the linear-programming form of `Top_m`. `topSum` is that of `Veil.TopSum`.
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil.Draws

/-- (helper) The weight of the panels of `k` seats, from `S` adversarial and `n` honest ones, that pass, honest seats
passing with chance `θ` each: `W(S, n, k) = Σ_j C(S, j)·C(n, k − j)·θ^(k − j)`. -/
noncomputable def W (S n k : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (S.choose j : ℝ) * (n.choose (k - j) : ℝ) * θ ^ (k - j)

/-- (helper) Adding one honest seat (Pascal's rule): `W(S, n + 1, k + 1) = W(S, n, k + 1) + θ·W(S, n, k)`. -/
theorem W_succ (S n k : ℕ) (θ : ℝ) :
    W S (n + 1) (k + 1) θ = W S n (k + 1) θ + θ * W S n k θ := by
  have hA : ∑ j ∈ Finset.range (k + 1), (S.choose j : ℝ) * ((n + 1).choose (k + 1 - j) : ℝ) * θ ^ (k + 1 - j) =
      ∑ j ∈ Finset.range (k + 1), (S.choose j : ℝ) * (n.choose (k + 1 - j) : ℝ) * θ ^ (k + 1 - j) +
        θ * ∑ j ∈ Finset.range (k + 1), (S.choose j : ℝ) * (n.choose (k - j) : ℝ) * θ ^ (k - j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : k + 1 - j = (k - j) + 1 := by omega
    rw [e, Nat.choose_succ_succ', pow_succ]
    push_cast
    ring
  unfold W
  rw [Finset.sum_range_succ,
    Finset.sum_range_succ (fun j => (S.choose j : ℝ) * (n.choose (k + 1 - j) : ℝ) * θ ^ (k + 1 - j)), hA]
  simp only [Nat.sub_self, Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one]
  ring

/-- (helper) With no honest seat, `W(S, 0, k) = C(S, k)`. -/
theorem W_zero_left (S k : ℕ) (θ : ℝ) : W S 0 k θ = (S.choose k : ℝ) := by
  unfold W
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    have hpos : 0 < k - j := by
      have := Finset.mem_range.mp hj
      omega
    rw [Nat.choose_eq_zero_of_lt hpos]
    simp
  · intro hk
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

/-- (helper) A panel of no seats passes: `W(S, n, 0) = 1`. -/
theorem W_zero_right (S n : ℕ) (θ : ℝ) : W S n 0 θ = 1 := by
  unfold W
  simp

/-- (helper) The AM–GM step (Bernoulli's inequality): for `x, z ≥ 0`, `x^k·((k + 1)·z − k·x) ≤ z^(k + 1)`. -/
theorem amgm (x z : ℝ) (k : ℕ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    x ^ k * (((k : ℝ) + 1) * z - (k : ℝ) * x) ≤ z ^ (k + 1) := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
    · rw [zero_pow hk.ne', zero_mul]
      exact pow_nonneg hz _
  · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ z / x - 1 by
      have := div_nonneg hz hpos.le
      linarith) (k + 1)
    rw [show (1 : ℝ) + (z / x - 1) = z / x by ring, div_pow, le_div_iff₀ (pow_pos hpos _)] at hb
    have hzx : z / x * x = z := div_mul_cancel₀ z hpos.ne'
    have e2 : (1 + ((k + 1 : ℕ) : ℝ) * (z / x - 1)) * x ^ (k + 1) =
        x ^ k * (((k : ℝ) + 1) * z - (k : ℝ) * x) := by
      calc (1 + ((k + 1 : ℕ) : ℝ) * (z / x - 1)) * x ^ (k + 1)
          = x ^ k * x + ((k + 1 : ℕ) : ℝ) * (z / x * x - x) * x ^ k := by ring
        _ = x ^ k * (((k : ℝ) + 1) * z - (k : ℝ) * x) := by
          rw [hzx]
          push_cast
          ring
    rw [e2] at hb
    exact hb

/-- (helper) Maclaurin's inequality for `S` ones and `n` copies of `θ ≥ 0`: with `N = S + n > 0` seats and mean
`(S + n·θ)/N`, `W(S, n, k) ≤ C(N, k)·((S + n·θ)/N)^k`. -/
theorem W_le (S : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) : ∀ n k, 0 < S + n →
    W S n k θ ≤ ((S + n).choose k : ℝ) * (((S : ℝ) + n * θ) / ((S : ℝ) + n)) ^ k := by
  intro n
  induction n with
  | zero =>
    intro k hS0
    have hSpos : (0 : ℝ) < S := by exact_mod_cast hS0
    rw [W_zero_left]
    simp only [Nat.cast_zero, zero_mul, add_zero, div_self hSpos.ne', one_pow, mul_one, le_refl]
  | succ n ih =>
    intro k _
    rcases k with _ | k
    · rw [W_zero_right]
      simp
    · rw [W_succ]
      rcases Nat.eq_zero_or_pos (S + n) with h0 | hpos
      · have hS0 : S = 0 := by omega
        have hn0 : n = 0 := by omega
        subst hS0 hn0
        rw [W_zero_left, W_zero_left]
        rcases k with _ | k
        · simp
        · rw [Nat.choose_eq_zero_of_lt (show 0 < k + 1 + 1 by omega), Nat.choose_eq_zero_of_lt (show 0 < k + 1 by omega),
            Nat.choose_eq_zero_of_lt (show 0 + (0 + 1) < k + 1 + 1 by omega)]
          simp
      · have ih1 := ih (k + 1) hpos
        have ih0 := ih k hpos
        have hNpos : (0 : ℝ) < (S : ℝ) + n := by exact_mod_cast hpos
        have hsn : (0 : ℝ) ≤ (S : ℝ) + n * θ :=
          add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hθ0)
        obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((S : ℝ) + n * θ) / ((S : ℝ) + n) := ⟨_, rfl⟩
        obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ((S : ℝ) + ((n + 1 : ℕ) : ℝ) * θ) / ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) :=
          ⟨_, rfl⟩
        rw [← hx] at ih1 ih0
        rw [← hz]
        have hx0 : 0 ≤ x := by
          rw [hx]
          exact div_nonneg hsn hNpos.le
        have hz0 : 0 ≤ z := by
          rw [hz]
          exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hθ0)) (by positivity)
        have ix : x * ((S : ℝ) + n) = S + n * θ := by
          rw [hx]
          exact div_mul_cancel₀ _ hNpos.ne'
        have iz : z * ((S : ℝ) + n + 1) = S + (n + 1) * θ := by
          rw [hz]
          push_cast
          rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
          ring
        have hC' : (0 : ℝ) ≤ ((S + (n + 1)).choose (k + 1) : ℝ) := Nat.cast_nonneg _
        have hamgm := amgm x z k hx0 hz0
        have hstep1 := add_le_add ih1 (mul_le_mul_of_nonneg_left ih0 hθ0)
        rcases le_or_gt k (S + n) with hkN | hkN
        · have i1 : ((S + n).choose (k + 1) : ℝ) * ((S : ℝ) + n + 1) =
              ((S + (n + 1)).choose (k + 1) : ℝ) * ((S : ℝ) + n - k) := by
            have h1 := Nat.choose_mul_succ_eq (S + n) (k + 1)
            rw [show S + n + 1 - (k + 1) = S + n - k by omega, show S + n + 1 = S + (n + 1) by omega] at h1
            have h3 := congrArg (fun t : ℕ => (t : ℝ)) h1
            simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hkN] at h3
            linear_combination h3
          have i2 : ((S + n).choose k : ℝ) * ((S : ℝ) + n + 1) =
              ((S + (n + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
            have h1 := Nat.add_one_mul_choose_eq (S + n) k
            rw [show S + n + 1 = S + (n + 1) by omega] at h1
            have h3 := congrArg (fun t : ℕ => (t : ℝ)) h1
            simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h3
            linear_combination h3
          have key : ((S + n).choose (k + 1) : ℝ) * x ^ (k + 1) + θ * (((S + n).choose k : ℝ) * x ^ k) =
              ((S + (n + 1)).choose (k + 1) : ℝ) * (x ^ k * (((k : ℝ) + 1) * z - (k : ℝ) * x)) := by
            apply mul_left_cancel₀ (show ((S : ℝ) + n + 1) ≠ 0 by positivity)
            linear_combination x ^ (k + 1) * i1 + θ * x ^ k * i2 -
              ((S + (n + 1)).choose (k + 1) : ℝ) * x ^ k * ((k : ℝ) + 1) * iz +
              ((S + (n + 1)).choose (k + 1) : ℝ) * x ^ k * ((k : ℝ) + 1) * ix
          calc W S n (k + 1) θ + θ * W S n k θ
              ≤ ((S + n).choose (k + 1) : ℝ) * x ^ (k + 1) + θ * (((S + n).choose k : ℝ) * x ^ k) := hstep1
            _ = ((S + (n + 1)).choose (k + 1) : ℝ) * (x ^ k * (((k : ℝ) + 1) * z - (k : ℝ) * x)) := key
            _ ≤ ((S + (n + 1)).choose (k + 1) : ℝ) * z ^ (k + 1) := mul_le_mul_of_nonneg_left hamgm hC'
        · have c1 : (S + n).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have c0 : (S + n).choose k = 0 := Nat.choose_eq_zero_of_lt hkN
          rw [c1, c0] at hstep1
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at hstep1
          exact hstep1.trans (mul_nonneg hC' (pow_nonneg hz0 _))

/-- **Drawing without replacement, when honest seats pass independently with a common chance (Section 7, "The draw").**
A pool of `N` seats, `S ≤ N` of them adversarial; a panel of `k ≤ N` seats is drawn uniformly without replacement, so it
holds `j` adversarial seats with chance `C(S, j)·C(N − S, k − j)/C(N, k)`. Adversarial seats pass the attempt; honest
ones pass it independently, each with chance `θ ∈ [0, 1]`, given the round's state. All `k` pass with chance at most
`(S/N + (1 − S/N)·θ)^k`, the chance under `k` independent draws at the adversarial share `S/N`. This covers only the
case in which honest seats pass independently with a common chance `θ`. It is not the paper's Proposition 7.3, which
covers the general case (a bound in the chances `π_j` that `j` distinct seats pass a plant, with
`q̄_k = A/(N' − k + 1)`) and is not formalized here; the paper notes that estimates for distinct seats can break the
bound of Proposition 7.2 for panels that mix honest and adversarial seats. -/
theorem draw_without_replacement_le (N S k : ℕ) (θ : ℝ) (hS : S ≤ N) (hk : k ≤ N) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ j ∈ Finset.range (k + 1),
        ((S.choose j : ℝ) * ((N - S).choose (k - j) : ℝ) / (N.choose k : ℝ)) * θ ^ (k - j) ≤
      ((S : ℝ) / N + (1 - (S : ℝ) / N) * θ) ^ k := by
  clear hk hθ1
  obtain ⟨H, rfl⟩ : ∃ H, N = S + H := ⟨N - S, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hL : ∑ j ∈ Finset.range (k + 1),
      ((S.choose j : ℝ) * (H.choose (k - j) : ℝ) / ((S + H).choose k : ℝ)) * θ ^ (k - j) =
        W S H k θ / ((S + H).choose k : ℝ) := by
    unfold W
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  have hSN : (S : ℝ) / ((S + H : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right S H) (Nat.cast_nonneg _)
  have hbase : 0 ≤ (S : ℝ) / ((S + H : ℕ) : ℝ) + (1 - (S : ℝ) / ((S + H : ℕ) : ℝ)) * θ :=
    add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg (by linarith) hθ0)
  rcases Nat.eq_zero_or_pos (S + H) with h0 | hpos
  · rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      simp [W_zero_right]
    · rw [Nat.choose_eq_zero_of_lt (show S + H < k by omega), Nat.cast_zero, div_zero]
      exact pow_nonneg hbase _
  · have hNpos : (0 : ℝ) < (S : ℝ) + H := by exact_mod_cast hpos
    have hmean : (S : ℝ) / ((S + H : ℕ) : ℝ) + (1 - (S : ℝ) / ((S + H : ℕ) : ℝ)) * θ =
        ((S : ℝ) + H * θ) / ((S : ℝ) + H) := by
      push_cast
      field_simp
      ring
    rw [hmean]
    rcases Nat.eq_zero_or_pos ((S + H).choose k) with hC0 | hCpos
    · rw [hC0, Nat.cast_zero, div_zero]
      exact pow_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hθ0))
        hNpos.le) _
    · rw [div_le_iff₀ (by exact_mod_cast hCpos)]
      have hc := W_le S θ hθ0 H k hpos
      linarith [mul_comm (((S + H).choose k : ℝ)) ((((S : ℝ) + H * θ) / ((S : ℝ) + H)) ^ k)]

/-- **Other drawing rules can do much worse (Section 7, after Proposition 7.3).** A pool of `100` seats held by `20`
captured units of one seat each and `16` honest units of five. A panel of `13` that draws `13` distinct units uniformly
(of the `36`) and one seat from each has a captured majority (at least `7` captured) with chance `0.6934`; independent
draws at the captured share `1/5` give `0.0070`; uniform draws of `13` of the `100` seats give `0.0037` (to four
decimals). -/
theorem draw_example :
    |(∑ j ∈ Finset.Icc 7 13, ((20 : ℕ).choose j : ℝ) * ((16 : ℕ).choose (13 - j) : ℝ) / ((36 : ℕ).choose 13 : ℝ)) -
        6934 / 10000| ≤ 1 / 20000 ∧
      |(∑ j ∈ Finset.Icc 7 13, ((13 : ℕ).choose j : ℝ) * (1 / 5) ^ j * (4 / 5) ^ (13 - j)) - 70 / 10000| ≤
        1 / 20000 ∧
      |(∑ j ∈ Finset.Icc 7 13, ((20 : ℕ).choose j : ℝ) * ((80 : ℕ).choose (13 - j) : ℝ) / ((100 : ℕ).choose 13 : ℝ)) -
        37 / 10000| ≤ 1 / 20000 := by
  have hI : Finset.Icc 7 13 = ({7, 8, 9, 10, 11, 12, 13} : Finset ℕ) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hI]
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [Finset.sum_insert, Finset.sum_singleton, Nat.choose_eq_descFactorial_div_factorial, abs_le]

/-- **Work that cannot move between lineages (Section 6, after Proposition 6.3).** Parties `p` route fixed work
`x p l ≥ 0` to lineages `l`; party `p`'s total is `E p = Σ_l x p l` and lineage `l`'s total is `E^L l = Σ_p x p l`. An
adversary that holds a set `A` of at most `m` parties and a set `B` of at most `m_L` lineages controls the work of its
parties and the work of the other parties that runs on its lineages. For `c ≥ 0`, `m` at most the number of parties and
`m_L` at most the number of lineages, `c` times that work is at most `c·(Top_m(E) + Top_{m_L}(E^L))`. -/
theorem lineage_fixed_le {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    (x : ι → Λ → ℝ) (c : ℝ) (m mL : ℕ) (A : Finset ι) (B : Finset Λ) (hx : ∀ p l, 0 ≤ x p l) (hc : 0 ≤ c)
    (hm : m ≤ Fintype.card ι) (hmL : mL ≤ Fintype.card Λ) (hA : A.card ≤ m) (hB : B.card ≤ mL) :
    c * (∑ p ∈ A, ∑ l, x p l + ∑ l ∈ B, ∑ p ∈ Finset.univ \ A, x p l) ≤
      c * (topSum m (fun p => ∑ l, x p l) + topSum mL (fun l => ∑ p, x p l)) := by
  have hE : ∀ p, 0 ≤ ∑ l, x p l := fun p => Finset.sum_nonneg fun l _ => hx p l
  have hEL : ∀ l, 0 ≤ ∑ p, x p l := fun l => Finset.sum_nonneg fun p _ => hx p l
  obtain ⟨A', hAA', hA'⟩ := Finset.exists_superset_card_eq hA hm
  obtain ⟨B', hBB', hB'⟩ := Finset.exists_superset_card_eq hB hmL
  have h1 : ∑ p ∈ A, ∑ l, x p l ≤ ∑ p ∈ A', ∑ l, x p l :=
    Finset.sum_le_sum_of_subset_of_nonneg hAA' (fun p _ _ => hE p)
  have h2 := le_topSum m (fun p => ∑ l, x p l) A' hA'
  have h3 : ∑ l ∈ B, ∑ p ∈ Finset.univ \ A, x p l ≤ ∑ l ∈ B, ∑ p, x p l :=
    Finset.sum_le_sum fun l _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hx p l)
  have h4 : ∑ l ∈ B, ∑ p, x p l ≤ ∑ l ∈ B', ∑ p, x p l :=
    Finset.sum_le_sum_of_subset_of_nonneg hBB' (fun l _ _ => hEL l)
  have h5 := le_topSum mL (fun l => ∑ p, x p l) B' hB'
  exact mul_le_mul_of_nonneg_left (by linarith) hc

/-- (helper) The sorted values of `f` on `S` begin with the value of a party at which `f` is least on `S`. (As in `Veil.Program`.) -/
theorem sort_head {ι : Type} [DecidableEq ι] (f : ι → ℝ) (S : Finset ι) (r : ι) (hr : r ∈ S)
    (hmin : ∀ s ∈ S, f r ≤ f s) :
    (S.val.map f).sort (· ≤ ·) = f r :: ((S.erase r).val.map f).sort (· ≤ ·) := by
  have h1 : S.val.map f = f r ::ₘ (S.erase r).val.map f := by
    rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase (Finset.mem_val.mpr hr)]
  rw [h1]
  apply Multiset.sort_cons
  intro b hb
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hb
  exact hmin s (Finset.mem_of_mem_erase (Finset.mem_val.mp hs))

/-- (helper) Leximin from two facts, on a set `S` of `k` parties: if some party of `S` gets less under `e` than
under `x`, and every party of `S` that gets more under `e` is at the top level of `x` on `S`, then the sorted values
of `e` on `S` are lexicographically below those of `x`. (As in `Veil.Program`.) -/
theorem lex_on {ι : Type} [DecidableEq ι] (e x : ι → ℝ) : ∀ (k : ℕ) (S : Finset ι), S.card = k →
    (∃ q ∈ S, e q < x q) → (∀ p ∈ S, x p < e p → ∀ r ∈ S, x r ≤ x p) →
    List.Lex (· < ·) ((S.val.map e).sort (· ≤ ·)) ((S.val.map x).sort (· ≤ ·)) := by
  intro k
  induction k with
  | zero =>
    intro S hS hlow _
    obtain ⟨q, hq, _⟩ := hlow
    rw [Finset.card_eq_zero] at hS
    rw [hS] at hq
    simp at hq
  | succ k ih =>
    intro S hS hlow htop
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hr, hrmin⟩ := Finset.exists_min_image S x hne
    obtain ⟨pe, hpe, hpemin⟩ := Finset.exists_min_image S e hne
    rcases lt_or_ge (e pe) (x r) with hlt | hge
    · rw [sort_head x S r hr hrmin, sort_head e S pe hpe hpemin]
      exact List.Lex.rel hlt
    · have her : e r = x r := by
        refine le_antisymm ?_ (hge.trans (hpemin r hr))
        by_contra hgt
        push Not at hgt
        obtain ⟨q, hq, hql⟩ := hlow
        have h1 := htop r hr hgt q hq
        have h2 := hrmin q hq
        have h3 := hpemin q hq
        linarith
      have hemin : ∀ s ∈ S, e r ≤ e s := fun s hs => by
        rw [her]
        exact hge.trans (hpemin s hs)
      rw [sort_head x S r hr hrmin, sort_head e S r hr hemin, her]
      apply List.Lex.cons
      apply ih (S.erase r)
      · rw [Finset.card_erase_of_mem hr]
        omega
      · obtain ⟨q, hq, hql⟩ := hlow
        refine ⟨q, Finset.mem_erase.mpr ⟨fun hqr => ?_, hq⟩, hql⟩
        rw [hqr, her] at hql
        exact lt_irrefl _ hql
      · intro p hp hpx r' hr'
        exact htop p (Finset.mem_of_mem_erase hp) hpx r' (Finset.mem_of_mem_erase hr')

/-- **Every lineage possibly adversarial: a weighted budget (Section 6, after Proposition 6.3).** With `m_L = L` the
hazard of a round is `Σ_p v p·e p` with `v p = u p + c > 0`. Let `θ` be a tight cap for the allotment `a` (at least
every demand, or using the allotment exactly). Every allocation `e ≠ min(D, θ)` with `0 ≤ e ≤ D` within the allotment is
leximin-worse: its exposures, sorted from the least up, are lexicographically below those of the common cap. -/
theorem weighted_cap_leximin {ι : Type} [Fintype ι] (v D e : ι → ℝ) (a θ : ℝ) (hv : ∀ p, 0 < v p)
    (htight : (∀ q, D q ≤ θ) ∨ ∑ p, v p * min (D p) θ = a)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : ∑ p, v p * e p ≤ a) (hne : e ≠ fun p => min (D p) θ) :
    List.Lex (· < ·) ((Finset.univ.val.map e).sort (· ≤ ·))
      ((Finset.univ.val.map fun p => min (D p) θ).sort (· ≤ ·)) := by
  classical
  apply lex_on e (fun p => min (D p) θ) _ Finset.univ rfl
  · by_contra hno
    push Not at hno
    apply hne
    have hno' : ∀ q, min (D q) θ ≤ e q := fun q => hno q (Finset.mem_univ q)
    rcases htight with hall | hcap
    · funext p
      have h1 : min (D p) θ = D p := min_eq_left (hall p)
      exact le_antisymm (by rw [h1]; exact heD p) (hno' p)
    · have hnn : ∀ q ∈ Finset.univ, 0 ≤ v q * (e q - min (D q) θ) :=
        fun q _ => mul_nonneg (hv q).le (sub_nonneg.mpr (hno' q))
      have hsum : ∑ q, v q * (e q - min (D q) θ) = 0 := by
        apply le_antisymm
        · have hs : ∑ q, v q * (e q - min (D q) θ) = ∑ q, v q * e q - ∑ q, v q * min (D q) θ := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun q _ => by ring
          rw [hs, hcap]
          linarith
        · exact Finset.sum_nonneg hnn
      funext p
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum p (Finset.mem_univ p)
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (hv p).ne'
      · linarith
  · intro p _ hpx r _
    have hDp : min (D p) θ < D p := lt_of_lt_of_le hpx (heD p)
    have hθ : min (D p) θ = θ := by
      rcases min_choice (D p) θ with h | h
      · rw [h] at hDp
        exact absurd hDp (lt_irrefl _)
      · exact h
    show min (D r) θ ≤ min (D p) θ
    rw [hθ]
    exact min_le_right _ _

/-- (helper) Counting the parties whose exposure has a property counts the sorted exposures that have it. -/
theorem card_filter_sort {ι : Type} [Fintype ι] (e : ι → ℝ) (Q : ℝ → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun p => Q (e p))).card =
      (((Finset.univ.val.map e).sort (· ≤ ·)).filter (fun y => decide (Q y))).length := by
  rw [← Multiset.coe_card, ← Multiset.filter_coe, Multiset.sort_eq, Multiset.filter_map, Multiset.card_map]
  rfl

/-- **The `m`-th largest exposure is a minimizer of the LP form (Section 6, the linear-programming form of `Top_m`).**
For `0 < m ≤ n`, with `θ_m` the `m`-th largest exposure (the entry at index `n − m` of the exposures sorted from the
least up), `Top_m(e) = m·θ_m + Σ_p max(e p − θ_m, 0)`. (`Veil.topSum_le_lp` gives `≤` the right side at every `θ`, and
`Veil.topSum_eq_lp` that some `θ` attains it; this names the minimizer the text names.) -/
theorem topSum_eq_lp_at_mth {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (e : ι → ℝ) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) :
    topSum m e = m * ((Finset.univ.val.map e).sort (· ≤ ·)).getD (Fintype.card ι - m) 0 +
      ∑ p, max (e p - ((Finset.univ.val.map e).sort (· ≤ ·)).getD (Fintype.card ι - m) 0) 0 := by
  have hlen : ((Finset.univ.val.map e).sort (· ≤ ·)).length = Fintype.card ι := by
    rw [Multiset.length_sort, Multiset.card_map]
    rfl
  have hsorted := Multiset.pairwise_sort (Finset.univ.val.map e) (· ≤ ·)
  obtain ⟨L, hL⟩ : ∃ L, L = (Finset.univ.val.map e).sort (· ≤ ·) := ⟨_, rfl⟩
  rw [← hL] at hlen hsorted ⊢
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = L.getD (Fintype.card ι - m) 0 := ⟨_, rfl⟩
  rw [← hθ]
  have hi : Fintype.card ι - m < L.length := by omega
  have hθg : θ = L[Fintype.card ι - m] := by rw [hθ, List.getD_eq_getElem _ _ hi]
  have hle : ∀ i (hi' : i < L.length), i ≤ Fintype.card ι - m → L[i] ≤ θ := by
    intro i hi' hin
    rw [hθg]
    rcases hin.lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.mp hsorted i _ hi' hi hlt
    · subst heq
      exact le_rfl
  have hge : ∀ i (hi' : i < L.length), Fintype.card ι - m ≤ i → θ ≤ L[i] := by
    intro i hi' hin
    rw [hθg]
    rcases hin.lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.mp hsorted _ i hi hi' hlt
    · subst heq
      exact le_rfl
  have hcgt : (L.filter (fun y => decide (θ < y))).length ≤ m := by
    rw [← List.take_append_drop (Fintype.card ι - m + 1) L, List.filter_append, List.length_append]
    have h1 : (L.take (Fintype.card ι - m + 1)).filter (fun y => decide (θ < y)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hy
      rw [List.getElem_take]
      have := hle i (by simp at hi'; omega) (by simp at hi'; omega)
      simp only [decide_eq_true_eq, not_lt]
      exact this
    rw [h1, List.length_nil, zero_add]
    calc _ ≤ (L.drop (Fintype.card ι - m + 1)).length := List.length_filter_le _ _
      _ = L.length - (Fintype.card ι - m + 1) := List.length_drop
      _ ≤ m := by omega
  have hcge : m ≤ (L.filter (fun y => decide (θ ≤ y))).length := by
    rw [← List.take_append_drop (Fintype.card ι - m) L, List.filter_append, List.length_append]
    have h2 : (L.drop (Fintype.card ι - m)).filter (fun y => decide (θ ≤ y)) = L.drop (Fintype.card ι - m) := by
      rw [List.filter_eq_self]
      intro y hy
      obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hy
      rw [List.getElem_drop]
      have := hge (Fintype.card ι - m + i) (by simp at hi'; omega) (by omega)
      simpa using this
    rw [h2, List.length_drop]
    omega
  have hgt : (Finset.univ.filter (fun p => θ < e p)).card ≤ m := by
    rw [card_filter_sort e (fun y => θ < y), ← hL]
    exact hcgt
  have hge' : m ≤ (Finset.univ.filter (fun p => θ ≤ e p)).card := by
    rw [card_filter_sort e (fun y => θ ≤ y), ← hL]
    exact hcge
  have hsub : Finset.univ.filter (fun p => θ < e p) ⊆ Finset.univ.filter (fun p => θ ≤ e p) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.le⟩
  obtain ⟨A, hA1, hA2, hAcard⟩ := Finset.exists_subsuperset_card_eq hsub hgt hge'
  have hsplit : ∑ p, max (e p - θ) 0 = ∑ p ∈ A, (e p - θ) := by
    rw [← Finset.sum_add_sum_compl A]
    have h1 : ∑ p ∈ A, max (e p - θ) 0 = ∑ p ∈ A, (e p - θ) :=
      Finset.sum_congr rfl fun p hp => max_eq_left (by have := (Finset.mem_filter.mp (hA2 hp)).2; linarith)
    have h2 : ∑ p ∈ Aᶜ, max (e p - θ) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      apply max_eq_right
      have hn : ¬ θ < e p := fun h => (Finset.mem_compl.mp hp) (hA1 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩))
      linarith [not_lt.mp hn]
    rw [h1, h2, add_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_const, hAcard, nsmul_eq_mul] at hsplit
  apply le_antisymm (topSum_le_lp m e θ hm)
  have := le_topSum m e A hAcard
  linarith

end Veil.Draws
