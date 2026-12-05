/-
veil: where the tolerance comes from. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Values_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs were first written by a blind reader that saw only the statements and
their intended text, then checked here: the word-for-word check, a build, the axiom audit and a replay.
Honest demand the bottleneck refuses goes in part to routes it does not reach, where a unit of party `p`'s refused
demand carries hazard `h p`. The total hazard of an allocation is the certified hazard inside (`hazard`, from
`Veil.Round`) plus `h p` for each unit of demand left unserved. The statements give each party's best service at a
level `ν` (three tiers by record), the least total hazard when `ν` is chosen best, that withdrawing service from a
party whose own hazard is at least the outside's never raises the total, the value of a test of a stake, and the
falling steps of a composite's chance.
-/
import Veil.Round

open scoped BigOperators

namespace Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The least-hazard rule, the total hazard of an allocation.** The certified hazard inside, `hazard m c u e`, plus `h p` for each unit
of party `p`'s demand `D p` left unserved. -/
noncomputable def totalHazard (m : ℕ) (c : ℝ) (u h D e : ι → ℝ) : ℝ :=
  hazard m c u e + ∑ p, h p * (D p - e p)

/-- **The least-hazard rule, a party's tier at the level `ν`.** Not served if its own hazard `u` is at least the outside's `h`; served in
full (`D`) if `u + c < h`; otherwise served to `min D ν`. -/
noncomputable def tier (c ν u h D : ℝ) : ℝ :=
  if h ≤ u then 0 else if u + c < h then D else min D ν

/-- **The least-hazard rule, a party's part of the separated problem at the level `ν`.** `c·max (x − ν) 0 + (u − h)·x`. -/
noncomputable def partCost (c ν u h x : ℝ) : ℝ :=
  c * max (x - ν) 0 + (u - h) * x

/-- **The tier lies within demand (Proposition 10.6).** For `0 ≤ ν` and `0 ≤ D`, `0 ≤ tier c ν u h D ≤ D`. -/
theorem tier_mem (c ν u h D : ℝ) (hν : 0 ≤ ν) (hD : 0 ≤ D) :
    0 ≤ tier c ν u h D ∧ tier c ν u h D ≤ D := by
  unfold tier
  split_ifs with h1 h2
  · exact ⟨le_rfl, hD⟩
  · exact ⟨hD, le_rfl⟩
  · exact ⟨le_min hD hν, min_le_left _ _⟩

/-- **The tier is each party's best (Proposition 10.6).** For `0 ≤ c`, `0 ≤ ν` and `0 ≤ D`, the tier minimizes the
party's part over `0 ≤ x ≤ D`. -/
theorem tier_min (c ν u h D x : ℝ) (hc : 0 ≤ c) (hν : 0 ≤ ν) (hD : 0 ≤ D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    partCost c ν u h (tier c ν u h D) ≤ partCost c ν u h x := by
  unfold partCost tier
  split_ifs with h1 h2
  · -- not served: the part is `0` at `0` and at least `0` anywhere in `[0, D]`
    have e0 : max (0 - ν) 0 = 0 := max_eq_right (by linarith)
    rw [e0]
    have t1 : 0 ≤ c * max (x - ν) 0 := mul_nonneg hc (le_max_right _ _)
    have t2 : 0 ≤ (u - h) * x := mul_nonneg (by linarith) hx0
    linarith
  · -- served in full: the part falls with slope at most `c + u - h < 0`
    have hm1 : max (D - ν) 0 ≤ max (x - ν) 0 + (D - x) := by
      rcases le_total (D - ν) 0 with h3 | h3
      · rw [max_eq_right h3]
        have := le_max_right (x - ν) 0
        linarith
      · rw [max_eq_left h3]
        have := le_max_left (x - ν) 0
        linarith
    have hm2 := mul_le_mul_of_nonneg_left hm1 hc
    have hprod : 0 ≤ (h - (u + c)) * (D - x) := mul_nonneg (by linarith) (by linarith)
    linarith
  · -- served to `min D ν`: the part falls up to `ν` and does not fall after it
    have hmn : min D ν ≤ ν := min_le_right _ _
    have e0 : max (min D ν - ν) 0 = 0 := max_eq_right (by linarith)
    rw [e0, mul_zero, zero_add]
    replace h1 : u < h := not_le.mp h1
    replace h2 : h ≤ u + c := not_lt.mp h2
    rcases le_total x ν with hxν | hxν
    · have hx' : x ≤ min D ν := le_min hxD hxν
      have t1 : 0 ≤ c * max (x - ν) 0 := mul_nonneg hc (le_max_right _ _)
      have hprod : 0 ≤ (min D ν - x) * (h - u) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have hmin : min D ν = ν := min_eq_right (le_trans hxν hxD)
      rw [hmin, max_eq_left (by linarith : (0 : ℝ) ≤ x - ν)]
      have hprod : 0 ≤ (c + u - h) * (x - ν) := mul_nonneg (by linarith) (by linarith)
      linarith

/-- **Least total hazard (Proposition 10.6).** Let `0 ≤ c`, `m ≤ n` and every `D p ≥ 0`, and let `ν ≥ 0` minimize
`c·m·θ + Σ_p partCost c θ (u p) (h p) (tier c θ (u p) (h p) (D p))` over `θ ≥ 0`. Then serving every party its tier at
`ν` gives a total hazard at most that of every allocation `e` with `0 ≤ e ≤ D`. -/
theorem least_harm_le (m : ℕ) (c ν : ℝ) (u h D e : ι → ℝ) (hc : 0 ≤ c) (hm : m ≤ Fintype.card ι)
    (hD : ∀ p, 0 ≤ D p) (hν : 0 ≤ ν)
    (hmin : ∀ θ : ℝ, 0 ≤ θ →
      c * m * ν + ∑ p, partCost c ν (u p) (h p) (tier c ν (u p) (h p) (D p)) ≤
        c * m * θ + ∑ p, partCost c θ (u p) (h p) (tier c θ (u p) (h p) (D p)))
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    totalHazard m c u h D (fun p => tier c ν (u p) (h p) (D p)) ≤ totalHazard m c u h D e := by
  simp only [totalHazard, hazard]
  -- the tier allocation, bounded through the LP form of `Top_m` at the level `ν`
  have hL : c * topSum m (fun p => tier c ν (u p) (h p) (D p)) ≤
      c * ((m : ℝ) * ν + ∑ p, max (tier c ν (u p) (h p) (D p) - ν) 0) :=
    mul_le_mul_of_nonneg_left (topSum_le_lp m _ ν hm) hc
  have E1 : c * ∑ p, max (tier c ν (u p) (h p) (D p) - ν) 0 + ∑ p, u p * tier c ν (u p) (h p) (D p) +
        ∑ p, h p * (D p - tier c ν (u p) (h p) (D p)) =
      ∑ p, partCost c ν (u p) (h p) (tier c ν (u p) (h p) (D p)) + ∑ p, h p * D p := by
    simp only [partCost, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  -- the allocation `e`: its `Top_m` is attained in the LP form at some level, which may be taken `≥ 0`
  obtain ⟨θ₀, hθ₀⟩ := topSum_eq_lp m e hm
  have hθ₁ : topSum m e = (m : ℝ) * max θ₀ 0 + ∑ p, max (e p - max θ₀ 0) 0 := by
    rcases le_total 0 θ₀ with h0 | h0
    · rw [max_eq_left h0]
      exact hθ₀
    · rw [max_eq_right h0]
      apply le_antisymm (topSum_le_lp m e 0 hm)
      rw [hθ₀]
      have s1 : ∑ p, max (e p - 0) 0 = ∑ p, e p :=
        Finset.sum_congr rfl fun p _ => by rw [sub_zero, max_eq_left (he0 p)]
      have s2 : ∑ p, max (e p - θ₀) 0 = ∑ p, (e p - θ₀) :=
        Finset.sum_congr rfl fun p _ => max_eq_left (by linarith [he0 p])
      have s3 : ∑ p, (e p - θ₀) = ∑ p, e p - (Fintype.card ι : ℝ) * θ₀ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmn : (m : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
      have hprod : 0 ≤ ((Fintype.card ι : ℝ) - m) * (-θ₀) := mul_nonneg (by linarith) (by linarith)
      rw [s1, s2, s3]
      linarith
  have hθ0 : (0 : ℝ) ≤ max θ₀ 0 := le_max_right _ _
  have key := hmin (max θ₀ 0) hθ0
  have hT : ∑ p, partCost c (max θ₀ 0) (u p) (h p) (tier c (max θ₀ 0) (u p) (h p) (D p)) ≤
      ∑ p, partCost c (max θ₀ 0) (u p) (h p) (e p) :=
    Finset.sum_le_sum fun p _ =>
      tier_min c (max θ₀ 0) (u p) (h p) (D p) (e p) hc hθ0 (hD p) (he0 p) (heD p)
  have E2 : c * ∑ p, max (e p - max θ₀ 0) 0 + ∑ p, u p * e p + ∑ p, h p * (D p - e p) =
      ∑ p, partCost c (max θ₀ 0) (u p) (h p) (e p) + ∑ p, h p * D p := by
    simp only [partCost, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hθ₁]
  linarith

/-- **Withdrawing service from a party at least as hazardous as the outside (Proposition 10.6).** With `0 ≤ c`, if
`h q ≤ u q` and `0 ≤ e q`, setting party `q`'s exposure to `0` does not raise the total hazard. -/
theorem exclude_lowers (m : ℕ) (c : ℝ) (u h D e : ι → ℝ) (q : ι) (hc : 0 ≤ c) (hq : h q ≤ u q) (he : 0 ≤ e q) :
    totalHazard m c u h D (Function.update e q 0) ≤ totalHazard m c u h D e := by
  simp only [totalHazard, hazard]
  have hle : ∀ p, Function.update e q 0 p ≤ e p := by
    intro p
    by_cases hp : p = q
    · subst hp
      simp [he]
    · simp [hp]
  have hTop := mul_le_mul_of_nonneg_left (topSum_mono m _ _ hle) hc
  have hupd : ∀ p ∈ Finset.univ.erase q, Function.update e q 0 p = e p := fun p hp => by
    simp [Finset.ne_of_mem_erase hp]
  have hq0 : Function.update e q 0 q = 0 := by simp
  have a1 : u q * Function.update e q 0 q + ∑ p ∈ Finset.univ.erase q, u p * Function.update e q 0 p =
      ∑ p, u p * Function.update e q 0 p := Finset.add_sum_erase _ _ (Finset.mem_univ q)
  have a2 : u q * e q + ∑ p ∈ Finset.univ.erase q, u p * e p = ∑ p, u p * e p :=
    Finset.add_sum_erase _ _ (Finset.mem_univ q)
  have a3 : ∑ p ∈ Finset.univ.erase q, u p * Function.update e q 0 p = ∑ p ∈ Finset.univ.erase q, u p * e p :=
    Finset.sum_congr rfl fun p hp => by rw [hupd p hp]
  have b1 : h q * (D q - Function.update e q 0 q) +
        ∑ p ∈ Finset.univ.erase q, h p * (D p - Function.update e q 0 p) =
      ∑ p, h p * (D p - Function.update e q 0 p) := Finset.add_sum_erase _ _ (Finset.mem_univ q)
  have b2 : h q * (D q - e q) + ∑ p ∈ Finset.univ.erase q, h p * (D p - e p) = ∑ p, h p * (D p - e p) :=
    Finset.add_sum_erase _ _ (Finset.mem_univ q)
  have b3 : ∑ p ∈ Finset.univ.erase q, h p * (D p - Function.update e q 0 p) =
      ∑ p ∈ Finset.univ.erase q, h p * (D p - e p) :=
    Finset.sum_congr rfl fun p hp => by rw [hupd p hp]
  rw [hq0] at a1 b1
  have hprod : 0 ≤ (u q - h q) * e q := mul_nonneg (by linarith) he
  linarith

/-- **The value of a test of a stake (Section 9.3).** A stake worth `V` a round when it works, which it does with
chance `w`, costs `C ≥ 0` a round. Deciding with the test's answer is worth `w·max (V − C) 0` a round, deciding
without it `max (w·V − C) 0`. Their difference is `min (w·(V − C)) ((1 − w)·C)` if `C < V`, and `0` otherwise. -/
theorem voi_eq (w V C : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hC : 0 ≤ C) :
    w * max (V - C) 0 - max (w * V - C) 0 = if C < V then min (w * (V - C)) ((1 - w) * C) else 0 := by
  split_ifs with hCV
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ V - C)]
    rcases le_total (w * V - C) 0 with h1 | h1
    · have hle : w * (V - C) ≤ (1 - w) * C := by linarith
      rw [max_eq_right h1, min_eq_left hle]
      ring
    · have hle : (1 - w) * C ≤ w * (V - C) := by linarith
      rw [max_eq_left h1, min_eq_right hle]
      ring
  · replace hCV : V ≤ C := not_lt.mp hCV
    have hwV : w * V - C ≤ 0 := by
      rcases le_total 0 V with hV | hV
      · have hprod : 0 ≤ (1 - w) * V := mul_nonneg (by linarith) hV
        linarith
      · have hprod : 0 ≤ w * (-V) := mul_nonneg hw0 (by linarith)
        linarith
    rw [max_eq_right (by linarith : V - C ≤ 0), max_eq_right hwV]
    ring

/-- **A composite's chance falls by smaller steps (Section 10).** With `P k = C(S, k)/C(N, k)`, the chance that a
coalition holding `S` of `N` roles completes an outcome that needs `k` roles drawn without replacement: if `S < N` and
`k + 2 ≤ N`, the step from `k + 1` to `k + 2` is at most the step from `k` to `k + 1`. -/
theorem composite_steps (S N k : ℕ) (hS : S < N) (hk : k + 2 ≤ N) :
    (S.choose (k + 1) : ℝ) / N.choose (k + 1) - (S.choose (k + 2) : ℝ) / N.choose (k + 2) ≤
      (S.choose k : ℝ) / N.choose k - (S.choose (k + 1) : ℝ) / N.choose (k + 1) := by
  rcases le_or_gt S k with hSk | hSk
  · -- the coalition cannot hold `k + 1` roles: both later chances are `0`
    rw [Nat.choose_eq_zero_of_lt (by omega : S < k + 1), Nat.choose_eq_zero_of_lt (by omega : S < k + 2)]
    simp only [Nat.cast_zero, zero_div, sub_zero, sub_self]
    positivity
  · -- `k < S`: each chance is the one before times `(S − j)/(N − j)`
    have hA : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N)
    have hB : (0 : ℝ) < N.choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ N)
    have hC : (0 : ℝ) < N.choose (k + 2) := by exact_mod_cast Nat.choose_pos (by omega : k + 2 ≤ N)
    have ha : (0 : ℝ) ≤ S.choose k := Nat.cast_nonneg _
    have eS1 : (S.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = S.choose k * ((S : ℝ) - k) := by
      have h0 : S.choose (k + 1) * (k + 1) = S.choose k * (S - k) := Nat.choose_succ_right_eq S k
      have h' : ((S - k : ℕ) : ℝ) = (S : ℝ) - k := Nat.cast_sub (by omega)
      rw [← h']
      exact_mod_cast h0
    have eS2 : (S.choose (k + 2) : ℝ) * ((k : ℝ) + 2) = S.choose (k + 1) * ((S : ℝ) - k - 1) := by
      have h0 : S.choose (k + 2) * (k + 2) = S.choose (k + 1) * (S - (k + 1)) := Nat.choose_succ_right_eq S (k + 1)
      have h' : ((S - (k + 1) : ℕ) : ℝ) = (S : ℝ) - k - 1 := by
        rw [Nat.cast_sub (by omega : k + 1 ≤ S)]
        push_cast
        ring
      rw [← h']
      exact_mod_cast h0
    have eN1 : (N.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = N.choose k * ((N : ℝ) - k) := by
      have h0 : N.choose (k + 1) * (k + 1) = N.choose k * (N - k) := Nat.choose_succ_right_eq N k
      have h' : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := Nat.cast_sub (by omega)
      rw [← h']
      exact_mod_cast h0
    have eN2 : (N.choose (k + 2) : ℝ) * ((k : ℝ) + 2) = N.choose (k + 1) * ((N : ℝ) - k - 1) := by
      have h0 : N.choose (k + 2) * (k + 2) = N.choose (k + 1) * (N - (k + 1)) := Nat.choose_succ_right_eq N (k + 1)
      have h' : ((N - (k + 1) : ℕ) : ℝ) = (N : ℝ) - k - 1 := by
        rw [Nat.cast_sub (by omega : k + 1 ≤ N)]
        push_cast
        ring
      rw [← h']
      exact_mod_cast h0
    have hk' : (k : ℝ) + 2 ≤ N := by exact_mod_cast hk
    have hS' : (S : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : S + 1 ≤ N)
    set a := (S.choose k : ℝ) with ha_def
    set b := (S.choose (k + 1) : ℝ) with hb_def
    set c := (S.choose (k + 2) : ℝ) with hc_def
    set A := (N.choose k : ℝ) with hA_def
    set B := (N.choose (k + 1) : ℝ) with hB_def
    set C := (N.choose (k + 2) : ℝ) with hC_def
    -- the ratios: `P(k+1)·(N − k) = P(k)·(S − k)` and `P(k+2)·(N − k − 1) = P(k+1)·(S − k − 1)`
    have E1 : b / B * ((N : ℝ) - k) = a / A * ((S : ℝ) - k) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hB.ne' hA.ne']
      linear_combination B * eS1 - b * eN1
    have E2 : c / C * ((N : ℝ) - k - 1) = b / B * ((S : ℝ) - k - 1) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hC.ne' hB.ne']
      linear_combination C * eS2 - c * eN2
    -- the second difference times `(N − k)(N − k − 1)` is `P(k)·(N − S)(N − S − 1) ≥ 0`
    have G : (a / A - 2 * (b / B) + c / C) * (((N : ℝ) - k) * ((N : ℝ) - k - 1)) =
        a / A * (((N : ℝ) - S) * ((N : ℝ) - S - 1)) := by
      linear_combination ((S : ℝ) - k + 1 - 2 * ((N : ℝ) - k)) * E1 + ((N : ℝ) - k) * E2
    have hZ : 0 ≤ a / A * (((N : ℝ) - S) * ((N : ℝ) - S - 1)) :=
      mul_nonneg (div_nonneg ha hA.le) (mul_nonneg (by linarith) (by linarith))
    have hpos : 0 < ((N : ℝ) - k) * ((N : ℝ) - k - 1) := mul_pos (by linarith) (by linarith)
    by_contra hcon
    replace hcon := not_le.mp hcon
    have hneg : (a / A - 2 * (b / B) + c / C) * (((N : ℝ) - k) * ((N : ℝ) - k - 1)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hpos
    linarith

end Veil
