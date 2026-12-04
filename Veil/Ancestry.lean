/-
veil: configurations of different potency, ancestry from several lineages, and shared components (Section 6). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Ancestry_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The package already holds `Top_m` and its facts (`Veil.TopSum`), Propositions 6.1 to 6.3 (`Veil.Caps`, `Veil.TopSum`,
`Veil.Checks`), work fixed to lineages, the weighted budget and the LP form at the `m`-th exposure (`Veil.Draws`), and
the worked caps with one adversarial lineage (`Veil.Worked.worked_lineage`); `Veil.Levers` states the first part of
Proposition 6.5. This module states Proposition 6.4 (the least potent configuration) in full; Proposition 6.6 (ancestry
from several lineages); the form the round's program keeps with lineages; the union bound over several kinds of shared
component; the leximin allocation with a jurisdiction term; the parts of Proposition 6.5 not in `Veil.Levers`; and the
section's worked numbers. `topSum` is that of `Veil.TopSum`.
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil.Ancestry

open Veil

/-! ## Proposition 6.4 (the least potent configuration) -/

/-- **Proposition 6.4, the deliberate term.** Cap every party's exposure at `θ ≥ 0` on the main configuration and at
`θ_F ≥ 0` on a configuration `F`, with certified charges `c, c_F ≥ 0` a unit. Whatever the parties state, an adversary
holding a set `A` of at most `m` parties controls deliberate hazard `Σ_{p∈A} (c·e_p + c_F·e^F_p)` at most
`m·(c·θ + c_F·θ_F)`. -/
theorem least_potent_deliberate {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c cF θ θF : ℝ) (hc : 0 ≤ c)
    (hcF : 0 ≤ cF) (hθ : 0 ≤ θ) (hθF : 0 ≤ θF) (e eF : ι → ℝ) (he : ∀ p, e p ≤ θ) (heF : ∀ p, eF p ≤ θF)
    (A : Finset ι) (hA : A.card ≤ m) :
    ∑ p ∈ A, (c * e p + cF * eF p) ≤ m * (c * θ + cF * θF) := by
  have hK : 0 ≤ c * θ + cF * θF := by positivity
  calc ∑ p ∈ A, (c * e p + cF * eF p) ≤ ∑ p ∈ A, (c * θ + cF * θF) :=
        Finset.sum_le_sum fun p _ =>
          add_le_add (mul_le_mul_of_nonneg_left (he p) hc) (mul_le_mul_of_nonneg_left (heF p) hcF)
    _ = (A.card : ℝ) * (c * θ + cF * θF) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m * (c * θ + cF * θF) := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hK

/-- **Proposition 6.4, the round within its allotment.** Parties state demands `D_p` on the main configuration and
`D^F_p` on `F` and are served `min(D_p, θ)` and `min(D^F_p, θ_F)`; their records are `u_p` and `u_{F,p}`. If
`m·(c·θ + c_F·θ_F) + Σ_p (u_p·min(D_p, θ) + u_{F,p}·min(D^F_p, θ_F)) ≤ a`, then for every coalition `A` of at most `m`
parties the deliberate hazard it controls plus the parties' own hazard is within the allotment `a`. -/
theorem least_potent_within {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c cF θ θF a : ℝ) (hc : 0 ≤ c)
    (hcF : 0 ≤ cF) (hθ : 0 ≤ θ) (hθF : 0 ≤ θF) (u uF D DF : ι → ℝ)
    (hbudget : m * (c * θ + cF * θF) + ∑ p, (u p * min (D p) θ + uF p * min (DF p) θF) ≤ a)
    (A : Finset ι) (hA : A.card ≤ m) :
    ∑ p ∈ A, (c * min (D p) θ + cF * min (DF p) θF) + ∑ p, (u p * min (D p) θ + uF p * min (DF p) θF) ≤ a := by
  have h : ∑ p ∈ A, (c * min (D p) θ + cF * min (DF p) θF) ≤ m * (c * θ + cF * θF) :=
    least_potent_deliberate m c cF θ θF hc hcF hθ hθF (fun p => min (D p) θ) (fun p => min (DF p) θF)
      (fun p => min_le_right _ _) (fun p => min_le_right _ _) A hA
  linarith

/-- **Proposition 6.4, the price of a unit of the common level.** When demand does not bind, `D_p ≥ θ` and `D^F_p ≥ θ_F`
for every party, the left side of the allotment condition is `θ·(c·m + U) + θ_F·(c_F·m + U_F)`, with `U = Σ_p u_p` and
`U_F = Σ_p u_{F,p}`: a unit of the common level costs `c·m + U` on the main configuration and `c_F·m + U_F` on `F`. -/
theorem least_potent_unit_cost {ι : Type} [Fintype ι] (m : ℕ) (c cF θ θF : ℝ) (u uF D DF : ι → ℝ)
    (hD : ∀ p, θ ≤ D p) (hDF : ∀ p, θF ≤ DF p) :
    m * (c * θ + cF * θF) + ∑ p, (u p * min (D p) θ + uF p * min (DF p) θF) =
      θ * (c * m + ∑ p, u p) + θF * (cF * m + ∑ p, uF p) := by
  have h1 : ∀ p, min (D p) θ = θ := fun p => min_eq_right (hD p)
  have h2 : ∀ p, min (DF p) θF = θF := fun p => min_eq_right (hDF p)
  simp only [h1, h2]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- **The least potent configuration, worked.** In the round of Section 10 (`m = 6`, allotment `a = 9/100000`, ninety
records at `10⁻⁷` and ten at `10⁻⁵`, demand `1` a party, `c = γ·ῑ` with two authorizers), let `F` have a tenth of the
potency and three authorizers, `c_F = (γ/10)·(s + (1 − s)·ρ_A^3)`: `c_F` is `1.36·10⁻⁶` to the digits shown. With the
same records on `F`, every party is served `a/(c_F·m + U) = 0.768` when `F` can do all of the work; when it can do half
of each party's work, that half is served on `F` at cost `(1/2)·(c_F·m + U)` and the rest at the main configuration's
cap from what is left, `1/2 + min(1/2, (a − (1/2)(c_F·m + U))/(c·m + U)) = 0.601`; with no record on `F`, every party at
`u₀ = 10⁻⁵`, `a/(c_F·m + 100·u₀) = 0.089` (each to the digits shown). -/
theorem worked_configurations (c cF U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hcF : cF = 1 / 1000 / 10 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |cF - 136 / 100000000| ≤ 1 / 200000000 ∧
      |a / (cF * 6 + U) - 768 / 1000| ≤ 1 / 2000 ∧
      1 / 2 * (cF * 6 + U) ≤ a ∧
      |1 / 2 + min (1 / 2) ((a - 1 / 2 * (cF * 6 + U)) / (c * 6 + U)) - 601 / 1000| ≤ 1 / 2000 ∧
      |a / (cF * 6 + 100 * (1 / 10 ^ 5)) - 89 / 1000| ≤ 1 / 2000 := by
  have hm : (a - 1 / 2 * (cF * 6 + U)) / (c * 6 + U) ≤ 1 / 2 := by
    subst hc hcF hU ha
    norm_num
  rw [min_eq_right hm]
  subst hc hcF hU ha
  norm_num [abs_le]

/-! ## Proposition 6.6 (ancestry from several lineages) -/

/-- `σ_r = 1 − C(n_L − m_L, r)/C(n_L, r)`: the share of the work of configurations with `r` sources among `n_L`
lineages that `m_L` lineages drawn at random reach, on average. -/
noncomputable def sigmaShare (nL mL r : ℕ) : ℝ := 1 - ((nL - mL).choose r : ℝ) / (nL.choose r : ℝ)

/-- (helper) The sets of `m` lineages that miss `S` are the sets of `m` lineages outside `S`. -/
theorem miss_card (n m : ℕ) (S : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n)).powersetCard m).filter (fun M => ¬ (S ∩ M).Nonempty) =
      (Finset.univ \ S).powersetCard m := by
  ext M
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.not_nonempty_iff_eq_empty, Finset.subset_sdiff, ← Finset.disjoint_iff_inter_eq_empty]
  exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩

/-- (helper) Summed over the sets `M` of `m` of the `n` lineages, the work `E` of a configuration with sources `S` is
controlled `C(n, m) − C(n − |S|, m)` times. -/
theorem meet_sum (n m : ℕ) (S : Finset (Fin n)) (E : ℝ) :
    ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, (if (S ∩ M).Nonempty then E else 0) =
      ((n.choose m : ℝ) - ((n - S.card).choose m : ℝ)) * E := by
  have h1 : ∀ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      (if (S ∩ M).Nonempty then E else 0) = E - (if ¬ (S ∩ M).Nonempty then E else 0) := by
    intro M _
    by_cases h : (S ∩ M).Nonempty <;> simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_filter, miss_card,
    Finset.sum_const, Finset.sum_const, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ_sdiff, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- (helper) `C(n − r, m)·C(n, r) = C(n − m, r)·C(n, m)`: both count the ways to pick disjoint sets of `r` and `m`
of `n`. -/
theorem choose_swap (n m r : ℕ) :
    (n - r).choose m * n.choose r = (n - m).choose r * n.choose m := by
  have h1 := Nat.choose_mul (n := n) (k := r + m) (s := r) (by omega)
  have h2 := Nat.choose_mul (n := n) (k := r + m) (s := m) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at h1
  rw [Nat.add_sub_cancel] at h2
  calc (n - r).choose m * n.choose r = n.choose r * (n - r).choose m := Nat.mul_comm _ _
    _ = n.choose (r + m) * (r + m).choose m := h1.symm
    _ = n.choose m * (n - m).choose r := h2
    _ = (n - m).choose r * n.choose m := Nat.mul_comm _ _

/-- (helper) `σ_r·C(n, m) = C(n, m) − C(n − r, m)` for `r ≤ n`. -/
theorem sigma_mul (n m r : ℕ) (hr : r ≤ n) :
    sigmaShare n m r * (n.choose m : ℝ) = (n.choose m : ℝ) - ((n - r).choose m : ℝ) := by
  have hpos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have h' : ((n - r).choose m : ℝ) * (n.choose r : ℝ) = ((n - m).choose r : ℝ) * (n.choose m : ℝ) := by
    exact_mod_cast choose_swap n m r
  rw [sigmaShare, sub_mul, one_mul, div_mul_eq_mul_div, ← h', mul_div_assoc, div_self hpos.ne', mul_one]

/-- **Proposition 6.6(a), some lineages reach the average share.** Configurations `κ` (a finite type) carry work `E κ`
and derive from source sets `src κ` of the `n_L` lineages; an adversary holding a set `M` of lineages controls the work
of every configuration with a source in `M`. Whatever the routing, some set of exactly `m_L ≤ n_L` lineages controls at
least `Σ_κ σ_{r_κ}·E κ`, with `r_κ = |src κ|`. -/
theorem ancestry_lower {K : Type} [Fintype K] (nL mL : ℕ) (hmL : mL ≤ nL) (src : K → Finset (Fin nL))
    (E : K → ℝ) :
    ∃ M : Finset (Fin nL), M.card = mL ∧
      ∑ κ, sigmaShare nL mL (src κ).card * E κ ≤ ∑ κ, (if (src κ ∩ M).Nonempty then E κ else 0) := by
  classical
  have hPne : ((Finset.univ : Finset (Fin nL)).powersetCard mL).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hmL)
  have hcard : ((((Finset.univ : Finset (Fin nL)).powersetCard mL).card : ℕ) : ℝ) = (nL.choose mL : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ M ∈ (Finset.univ : Finset (Fin nL)).powersetCard mL,
      ∑ κ, (if (src κ ∩ M).Nonempty then E κ else 0) =
      (nL.choose mL : ℝ) * ∑ κ, sigmaShare nL mL (src κ).card * E κ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro κ _
    have hr : (src κ).card ≤ nL := by simpa using Finset.card_le_univ (src κ)
    rw [meet_sum, ← sigma_mul nL mL _ hr]
    ring
  have hle : ∑ _M ∈ (Finset.univ : Finset (Fin nL)).powersetCard mL, ∑ κ, sigmaShare nL mL (src κ).card * E κ ≤
      ∑ M ∈ (Finset.univ : Finset (Fin nL)).powersetCard mL, ∑ κ, (if (src κ ∩ M).Nonempty then E κ else 0) := by
    rw [Finset.sum_const, nsmul_eq_mul, hsum, hcard]
  obtain ⟨M, hM, hMle⟩ := Finset.exists_le_of_sum_le hPne hle
  exact ⟨M, (Finset.mem_powersetCard.mp hM).2, hMle⟩

/-- **Proposition 6.6(a), even routing.** If work `W` is routed evenly over the sets of `r ≤ n_L` lineages,
`W/C(n_L, r)` on each, every set `M` of exactly `m_L` lineages controls exactly `σ_r·W`. -/
theorem ancestry_even (nL mL r : ℕ) (hr : r ≤ nL) (W : ℝ) (M : Finset (Fin nL)) (hM : M.card = mL) :
    ∑ S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r,
        (if (S ∩ M).Nonempty then W / (nL.choose r : ℝ) else 0) = sigmaShare nL mL r * W := by
  have hpos : (0 : ℝ) < (nL.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hcomm : ∑ S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r,
      (if (S ∩ M).Nonempty then W / (nL.choose r : ℝ) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r,
      (if (M ∩ S).Nonempty then W / (nL.choose r : ℝ) else 0) :=
    Finset.sum_congr rfl fun S _ => by rw [Finset.inter_comm]
  rw [hcomm, meet_sum, hM, sigmaShare]
  field_simp

/-- (helper) The ratio `q_r = C(n − m, r)/C(n, r)` takes the step `q_{r+1}·(n − r) = q_r·(n − m − r)⁺`. -/
theorem ratio_step (n m r : ℕ) (hr : r + 1 ≤ n) :
    ((n - m).choose (r + 1) : ℝ) / (n.choose (r + 1) : ℝ) * ((n : ℝ) - r) =
      ((n - m).choose r : ℝ) / (n.choose r : ℝ) * ((n - m - r : ℕ) : ℝ) := by
  have hB : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hB' : (0 : ℝ) < (n.choose (r + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have h1 : ((n - m).choose (r + 1) : ℝ) * ((r : ℝ) + 1) = ((n - m).choose r : ℝ) * ((n - m - r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (n - m) r
  have h2 : (n.choose (r + 1) : ℝ) * ((r : ℝ) + 1) = (n.choose r : ℝ) * ((n : ℝ) - r) := by
    have h' : ((n - r : ℕ) : ℝ) = (n : ℝ) - r := Nat.cast_sub (by omega)
    rw [← h']
    exact_mod_cast Nat.choose_succ_right_eq n r
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hB'.ne' hB.ne']
  apply mul_right_cancel₀ (show ((r : ℝ) + 1) ≠ 0 by positivity)
  linear_combination ((n : ℝ) - r) * (n.choose r : ℝ) * h1 -
    ((n - m).choose r : ℝ) * ((n - m - r : ℕ) : ℝ) * h2

/-- (helper) For `m ≤ n`, `0 < n` and `r ≤ n`: `1 − r·m/n ≤ C(n − m, r)/C(n, r) ≤ (1 − m/n)^r`. -/
theorem ratio_bounds (n m : ℕ) (hm : m ≤ n) (hn : 0 < n) : ∀ r, r ≤ n →
    1 - (r : ℝ) * m / n ≤ ((n - m).choose r : ℝ) / (n.choose r : ℝ) ∧
      ((n - m).choose r : ℝ) / (n.choose r : ℝ) ≤ (1 - (m : ℝ) / n) ^ r := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hy1 : (m : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) hnR.le
  have hy0 : 0 ≤ (m : ℝ) / n := by positivity
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [mul_div_assoc] at ih1
    have hnr : (0 : ℝ) < (n : ℝ) - r := by
      have : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
      linarith
    have hstep := ratio_step n m r hr
    have hq0 : 0 ≤ ((n - m).choose r : ℝ) / (n.choose r : ℝ) := by positivity
    rw [Nat.cast_succ]
    rcases Nat.lt_or_ge r (n - m) with hlt | hge
    · have hd : ((n - m - r : ℕ) : ℝ) = (n : ℝ) - m - r := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hm]
      rw [hd] at hstep
      have hd0 : 0 ≤ (n : ℝ) - m - r := by
        have : (r : ℝ) + m < n := by exact_mod_cast (show r + m < n by omega)
        linarith
      constructor
      · rw [mul_div_assoc]
        have hA : (1 - (r : ℝ) * ((m : ℝ) / n)) * ((n : ℝ) - m - r) ≤
            ((n - m).choose r : ℝ) / (n.choose r : ℝ) * ((n : ℝ) - m - r) :=
          mul_le_mul_of_nonneg_right ih1 hd0
        have hB : (1 - (r : ℝ) * ((m : ℝ) / n)) * ((n : ℝ) - m - r) =
            (1 - ((r : ℝ) + 1) * ((m : ℝ) / n)) * ((n : ℝ) - r) + (r : ℝ) * ((m : ℝ) / n) * ((m : ℝ) - 1) := by
          field_simp
          ring
        have hpos : 0 ≤ (r : ℝ) * ((m : ℝ) / n) * ((m : ℝ) - 1) := by
          rcases Nat.eq_zero_or_pos m with h0 | h1
          · subst h0
            simp
          · have : (1 : ℝ) ≤ m := by exact_mod_cast h1
            have : 0 ≤ (m : ℝ) - 1 := by linarith
            positivity
        have hC : (1 - ((r : ℝ) + 1) * ((m : ℝ) / n)) * ((n : ℝ) - r) ≤
            ((n - m).choose (r + 1) : ℝ) / (n.choose (r + 1) : ℝ) * ((n : ℝ) - r) := by
          linarith
        exact le_of_mul_le_mul_right hC hnr
      · have hE : (n : ℝ) - m - r ≤ (1 - (m : ℝ) / n) * ((n : ℝ) - r) := by
          have h3 : (1 - (m : ℝ) / n) * ((n : ℝ) - r) - ((n : ℝ) - m - r) = (m : ℝ) / n * r := by
            field_simp
            ring
          have h4 : 0 ≤ (m : ℝ) / n * r := by positivity
          linarith
        have hF : ((n - m).choose r : ℝ) / (n.choose r : ℝ) * ((n : ℝ) - m - r) ≤
            (1 - (m : ℝ) / n) ^ r * ((n : ℝ) - m - r) := mul_le_mul_of_nonneg_right ih2 hd0
        have hG : (1 - (m : ℝ) / n) ^ r * ((n : ℝ) - m - r) ≤
            (1 - (m : ℝ) / n) ^ r * ((1 - (m : ℝ) / n) * ((n : ℝ) - r)) :=
          mul_le_mul_of_nonneg_left hE (pow_nonneg (by linarith) _)
        have hH : ((n - m).choose (r + 1) : ℝ) / (n.choose (r + 1) : ℝ) * ((n : ℝ) - r) ≤
            (1 - (m : ℝ) / n) ^ (r + 1) * ((n : ℝ) - r) := by
          have h5 := mul_assoc ((1 - (m : ℝ) / n) ^ r) (1 - (m : ℝ) / n) ((n : ℝ) - r)
          rw [pow_succ]
          linarith
        exact le_of_mul_le_mul_right hH hnr
    · have hd : ((n - m - r : ℕ) : ℝ) = 0 := by
        rw [show n - m - r = 0 by omega, Nat.cast_zero]
      rw [hd, mul_zero] at hstep
      have hq'0 : ((n - m).choose (r + 1) : ℝ) / (n.choose (r + 1) : ℝ) = 0 := by
        rcases mul_eq_zero.mp hstep with h | h
        · exact h
        · linarith
      rw [hq'0]
      constructor
      · have hm1 : 1 ≤ m := by omega
        have h3 : (r + 1) * m = r * m + m := by ring
        have h4 : r ≤ r * m := Nat.le_mul_of_pos_right r hm1
        have h5 : n ≤ (r + 1) * m := by omega
        have h6 : (n : ℝ) ≤ ((r : ℝ) + 1) * m := by exact_mod_cast h5
        rw [sub_nonpos, le_div_iff₀ hnR, one_mul]
        exact h6
      · exact pow_nonneg (by linarith) _

/-- **Proposition 6.6(b), bounds on the share.** For `m_L ≤ n_L` and `r ≤ n_L`: `1 − (1 − m_L/n_L)^r ≤ σ_r ≤ r·m_L/n_L`.
-/
theorem sigma_bounds (nL mL r : ℕ) (hmL : mL ≤ nL) (hr : r ≤ nL) :
    1 - (1 - (mL : ℝ) / nL) ^ r ≤ sigmaShare nL mL r ∧ sigmaShare nL mL r ≤ r * (mL : ℝ) / nL := by
  rcases Nat.eq_zero_or_pos nL with h0 | hn
  · subst h0
    have : r = 0 := by omega
    subst this
    simp [sigmaShare]
  · obtain ⟨h1, h2⟩ := ratio_bounds nL mL hmL hn r hr
    unfold sigmaShare
    constructor <;> linarith

/-- **Proposition 6.6(b), one lineage that may be adversarial.** With `m_L = 1`, `σ_r = r/n_L` for `r ≤ n_L`: a
configuration with `r` sources counts `r` times. -/
theorem sigma_one (nL r : ℕ) (hr : r ≤ nL) : sigmaShare nL 1 r = r / nL := by
  rcases Nat.eq_zero_or_pos nL with h0 | hn
  · subst h0
    have : r = 0 := by omega
    subst this
    simp [sigmaShare]
  · have hC : (0 : ℝ) < (nL.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
    have hnR : (0 : ℝ) < nL := by exact_mod_cast hn
    have h := choose_swap nL 1 r
    rw [Nat.choose_one_right, Nat.choose_one_right] at h
    have h' : ((nL : ℝ) - r) * (nL.choose r : ℝ) = ((nL - 1).choose r : ℝ) * nL := by
      have h2 : ((nL - r : ℕ) : ℝ) = (nL : ℝ) - r := Nat.cast_sub hr
      rw [← h2]
      exact_mod_cast h
    rw [sigmaShare, eq_div_iff hnR.ne', sub_mul, one_mul, div_mul_eq_mul_div, ← h', mul_div_assoc,
      div_self hC.ne', mul_one]
    ring

/-- (helper) The work an adversary holding parties `A` and the configurations with property `Q` controls: all of its
parties' work, and the work of the other parties on configurations with `Q`. -/
theorem split {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] (A : Finset ι) (ρ : ι → K → ℝ)
    (Q : K → Prop) [DecidablePred Q] :
    ∑ p, ∑ κ, (if p ∈ A ∨ Q κ then ρ p κ else 0) =
      ∑ p ∈ A, ∑ κ, ρ p κ + ∑ κ, (if Q κ then ∑ p ∈ Aᶜ, ρ p κ else 0) := by
  rw [← Finset.sum_add_sum_compl A]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro κ _
    rw [if_pos (Or.inl hp)]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro κ _
    by_cases hQ : Q κ
    · rw [if_pos hQ]
      apply Finset.sum_congr rfl
      intro p _
      rw [if_pos (Or.inr hQ)]
    · rw [if_neg hQ]
      apply Finset.sum_eq_zero
      intro p hp
      rw [if_neg]
      rintro (h | h)
      · exact (Finset.mem_compl.mp hp) h
      · exact hQ h

/-- **Proposition 6.6(c), with parties: the lower bound.** Parties `p` route work `ρ p κ` to configurations `κ`, each
derived from `r` of the `n_L` lineages; `E p = Σ_κ ρ p κ`. An adversary holding a set `A` of parties and a set `M` of
lineages controls the work of its parties and the work of the other parties on configurations with a source in `M`.
Whatever the routing, some `A` of exactly `m ≤ n` parties and `M` of exactly `m_L ≤ n_L` lineages control at least
`(1 − σ_r)·Top_m(E) + σ_r·Σ_p E p`. -/
theorem ancestry_parties_lower {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] (nL mL r m : ℕ)
    (hmL : mL ≤ nL) (hm : m ≤ Fintype.card ι) (src : K → Finset (Fin nL)) (hsrc : ∀ κ, (src κ).card = r)
    (ρ : ι → K → ℝ) :
    ∃ A : Finset ι, A.card = m ∧ ∃ M : Finset (Fin nL), M.card = mL ∧
      (1 - sigmaShare nL mL r) * topSum m (fun p => ∑ κ, ρ p κ) + sigmaShare nL mL r * ∑ p, ∑ κ, ρ p κ ≤
        ∑ p, ∑ κ, (if p ∈ A ∨ (src κ ∩ M).Nonempty then ρ p κ else 0) := by
  classical
  obtain ⟨A, hAc, hAs⟩ := exists_topSum_eq m (fun p => ∑ κ, ρ p κ) hm
  have hAs' : ∑ p ∈ A, ∑ κ, ρ p κ = topSum m (fun p => ∑ κ, ρ p κ) := hAs
  obtain ⟨M, hMc, hM⟩ := ancestry_lower nL mL hmL src (fun κ => ∑ p ∈ Aᶜ, ρ p κ)
  refine ⟨A, hAc, M, hMc, ?_⟩
  simp only [hsrc] at hM
  rw [← Finset.mul_sum] at hM
  rw [split A ρ (fun κ => (src κ ∩ M).Nonempty)]
  have htot : ∑ p, ∑ κ, ρ p κ = ∑ p ∈ A, ∑ κ, ρ p κ + ∑ κ, ∑ p ∈ Aᶜ, ρ p κ := by
    rw [← Finset.sum_add_sum_compl A, Finset.sum_comm (s := Aᶜ)]
  rw [htot, ← hAs']
  have key : ∀ s T X Y : ℝ, s * X ≤ Y → (1 - s) * T + s * (T + X) ≤ T + Y := by
    intro s T X Y h
    have : (1 - s) * T + s * (T + X) = T + s * X := by ring
    linarith
  exact key _ _ _ _ hM

/-- (helper) For nonnegative work and `|A| ≤ m ≤ n`: `Σ_{p∈A} E_p ≤ Top_m(E)`. -/
theorem sum_le_topSum {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (E : ι → ℝ) (hE : ∀ p, 0 ≤ E p) (A : Finset ι) (hA : A.card ≤ m) : ∑ p ∈ A, E p ≤ topSum m E := by
  obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq hA hm
  exact (Finset.sum_le_sum_of_subset_of_nonneg hAB fun p _ _ => hE p).trans (le_topSum m E B hB)

/-- **Proposition 6.6(c), even routing attains it.** If every party's work `E p ≥ 0` is routed evenly over the sets of
`r ≤ n_L` lineages, `E p/C(n_L, r)` on each, the routing carries all of it, and an adversary holding any set `A` of at
most `m ≤ n` parties and any set `M` of at most `m_L` lineages controls at most `(1 − σ_r)·Top_m(E) + σ_r·Σ_p E p`. -/
theorem ancestry_parties_even {ι : Type} [Fintype ι] [DecidableEq ι] (nL mL r m : ℕ) (hr : r ≤ nL)
    (hm : m ≤ Fintype.card ι) (E : ι → ℝ) (hE : ∀ p, 0 ≤ E p) (A : Finset ι) (hA : A.card ≤ m)
    (M : Finset (Fin nL)) (hM : M.card ≤ mL) :
    (∀ p, ∑ _S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r, E p / (nL.choose r : ℝ) = E p) ∧
      ∑ p, ∑ S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r,
          (if p ∈ A ∨ (S ∩ M).Nonempty then E p / (nL.choose r : ℝ) else 0) ≤
        (1 - sigmaShare nL mL r) * topSum m E + sigmaShare nL mL r * ∑ p, E p := by
  classical
  have hC : (0 : ℝ) < (nL.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hcardP : ((Finset.univ : Finset (Fin nL)).powersetCard r).card = nL.choose r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have part1 : ∀ p, ∑ _S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r, E p / (nL.choose r : ℝ) = E p := by
    intro p
    rw [Finset.sum_const, hcardP, nsmul_eq_mul]
    field_simp
  refine ⟨part1, ?_⟩
  have hinner : ∀ p, ∑ S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r,
      (if p ∈ A ∨ (S ∩ M).Nonempty then E p / (nL.choose r : ℝ) else 0) =
      if p ∈ A then E p else sigmaShare nL M.card r * E p := by
    intro p
    by_cases hp : p ∈ A
    · rw [if_pos hp]
      exact (Finset.sum_congr rfl fun S _ => if_pos (Or.inl hp)).trans (part1 p)
    · rw [if_neg hp]
      exact (Finset.sum_congr rfl fun S _ => by simp only [hp, false_or]).trans
        (ancestry_even nL M.card r hr (E p) M rfl)
  have htotal : ∑ p, ∑ S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r,
      (if p ∈ A ∨ (S ∩ M).Nonempty then E p / (nL.choose r : ℝ) else 0) =
      ∑ p ∈ A, E p + sigmaShare nL M.card r * ∑ p ∈ Aᶜ, E p := by
    rw [Finset.sum_congr rfl fun p _ => hinner p, ← Finset.sum_add_sum_compl A, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun p hp => if_pos hp
    · exact Finset.sum_congr rfl fun p hp => if_neg (Finset.mem_compl.mp hp)
  have hsplit : ∑ p, E p = ∑ p ∈ A, E p + ∑ p ∈ Aᶜ, E p := (Finset.sum_add_sum_compl A E).symm
  have hX : ∑ p ∈ A, E p ≤ topSum m E := sum_le_topSum m hm E hE A hA
  have hc0 : 0 ≤ ∑ p ∈ Aᶜ, E p := Finset.sum_nonneg fun p _ => hE p
  have hσσ : sigmaShare nL M.card r ≤ sigmaShare nL mL r := by
    unfold sigmaShare
    have h1 : ((nL - mL).choose r : ℝ) ≤ ((nL - M.card).choose r : ℝ) := by
      exact_mod_cast Nat.choose_le_choose r (by omega)
    have := (div_le_div_iff_of_pos_right hC).mpr h1
    linarith
  have hσ1 : sigmaShare nL mL r ≤ 1 := by
    unfold sigmaShare
    have : 0 ≤ ((nL - mL).choose r : ℝ) / (nL.choose r : ℝ) := by positivity
    linarith
  rw [htotal, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hσ1), mul_le_mul_of_nonneg_right hσσ hc0]

/-- **Ancestry, worked.** In the round of Section 10 (as in `worked_configurations`), with work moving freely and one
lineage that may be adversarial, a share `σ` of everyone's work gives the common cap `a/(c·(1 − σ)·m + U + c·σ·n)`,
`n = 100`, and `σ = r/n_L` for `r` sources (`sigma_one`). With two and three sources the cap is `0.1441` and `0.1151`
among twenty lineages, `0.0574` and `0.0409` among five, and `0.2414` and `0.2226` among a hundred (to the digits shown;
one source is `Veil.Worked.worked_lineage`). Keeping the cap within `10%` of `θ* = a/(c·m + U)` takes `92` lineages with
one source and `183` with two; within `5%`, `193` and `386`. -/
theorem worked_ancestry (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * (1 - 2 / 20) * 6 + U + c * (2 / 20) * 100) - 1441 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 3 / 20) * 6 + U + c * (3 / 20) * 100) - 1151 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 2 / 5) * 6 + U + c * (2 / 5) * 100) - 574 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 3 / 5) * 6 + U + c * (3 / 5) * 100) - 409 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 2 / 100) * 6 + U + c * (2 / 100) * 100) - 2414 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 3 / 100) * 6 + U + c * (3 / 100) * 100) - 2226 / 10000| ≤ 1 / 20000 ∧
      (∀ L : ℕ, 1 ≤ L →
        (9 / 10 * (a / (c * 6 + U)) ≤ a / (c * (1 - 1 / (L : ℝ)) * 6 + U + c * (1 / (L : ℝ)) * 100) ↔ 92 ≤ L)) ∧
      (∀ L : ℕ, 1 ≤ L →
        (9 / 10 * (a / (c * 6 + U)) ≤ a / (c * (1 - 2 / (L : ℝ)) * 6 + U + c * (2 / (L : ℝ)) * 100) ↔ 183 ≤ L)) ∧
      (∀ L : ℕ, 1 ≤ L →
        (19 / 20 * (a / (c * 6 + U)) ≤ a / (c * (1 - 1 / (L : ℝ)) * 6 + U + c * (1 / (L : ℝ)) * 100) ↔ 193 ≤ L)) ∧
      (∀ L : ℕ, 1 ≤ L →
        (19 / 20 * (a / (c * 6 + U)) ≤ a / (c * (1 - 2 / (L : ℝ)) * 6 + U + c * (2 / (L : ℝ)) * 100) ↔
          386 ≤ L)) := by
  have hc' : c = 836971 / 25000000000 := by rw [hc]; norm_num
  have hU' : U = 109 / 1000000 := by rw [hU]; norm_num
  subst hc' hU' ha
  have key : ∀ (t r : ℝ) (L : ℕ), 1 ≤ L → 0 ≤ r →
      (t * (9 / 100000 / (836971 / 25000000000 * 6 + 109 / 1000000)) ≤
          9 / 100000 / (836971 / 25000000000 * (1 - r / (L : ℝ)) * 6 + 109 / 1000000 +
            836971 / 25000000000 * (r / (L : ℝ)) * 100) ↔
        t * ((836971 / 25000000000 * 6 + 109 / 1000000) * L + 94 * (836971 / 25000000000) * r) ≤
          (836971 / 25000000000 * 6 + 109 / 1000000) * L) := by
    intro t r L hL hr
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    have hN1 : (0 : ℝ) < (836971 / 25000000000 * 6 + 109 / 1000000) * L := mul_pos (by norm_num) hLR
    have hN2 : (0 : ℝ) ≤ 94 * (836971 / 25000000000) * r := mul_nonneg (by norm_num) hr
    have hN : (0 : ℝ) < (836971 / 25000000000 * 6 + 109 / 1000000) * L + 94 * (836971 / 25000000000) * r := by
      linarith
    have hD : 836971 / 25000000000 * (1 - r / (L : ℝ)) * 6 + 109 / 1000000 +
        836971 / 25000000000 * (r / (L : ℝ)) * 100 =
        ((836971 / 25000000000 * 6 + 109 / 1000000) * L + 94 * (836971 / 25000000000) * r) / L := by
      field_simp
      ring
    rw [hD, div_div_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by norm_num) hN]
    constructor <;> intro h <;> linarith
  refine ⟨by norm_num [abs_le], by norm_num [abs_le], by norm_num [abs_le], by norm_num [abs_le],
    by norm_num [abs_le], by norm_num [abs_le], ?_, ?_, ?_, ?_⟩
  · intro L hL
    rw [key (9 / 10) 1 L hL (by norm_num)]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have : (L : ℝ) ≤ 91 := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith
    · intro h
      have : (92 : ℝ) ≤ L := by exact_mod_cast h
      linarith
  · intro L hL
    rw [key (9 / 10) 2 L hL (by norm_num)]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have : (L : ℝ) ≤ 182 := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith
    · intro h
      have : (183 : ℝ) ≤ L := by exact_mod_cast h
      linarith
  · intro L hL
    rw [key (19 / 20) 1 L hL (by norm_num)]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have : (L : ℝ) ≤ 192 := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith
    · intro h
      have : (193 : ℝ) ≤ L := by exact_mod_cast h
      linarith
  · intro L hL
    rw [key (19 / 20) 2 L hL (by norm_num)]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have : (L : ℝ) ≤ 385 := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith
    · intro h
      have : (386 : ℝ) ≤ L := by exact_mod_cast h
      linarith

/-! ## Lineages and shared components, after Proposition 6.3 -/

/-- **The round's program keeps its form.** When work moves freely among `n_L` lineages, `m_L` of them possibly
adversarial, the deliberate term `c(1 − m_L/n_L)·Top_m(e) + (c·m_L/n_L)·Σ_p e_p` plus the parties' own hazard
`Σ_p u_p e_p` is the round's hazard with `c(1 − m_L/n_L)` for `c` and `u_p + c·m_L/n_L` for `u_p`; with `c ≥ 0` and
`m_L ≤ n_L` the new charge is nonnegative; and when every lineage may be adversarial (`m_L = n_L > 0`) the deliberate
term is `c` times all the work. -/
theorem lineage_program_form {ι : Type} [Fintype ι] [DecidableEq ι] (m nL mL : ℕ) (c : ℝ) (u e : ι → ℝ) :
    (c * (1 - (mL : ℝ) / nL) * topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p + ∑ p, u p * e p =
        c * (1 - (mL : ℝ) / nL) * topSum m e + ∑ p, (u p + c * ((mL : ℝ) / nL)) * e p) ∧
      (0 ≤ c → mL ≤ nL → 0 ≤ c * (1 - (mL : ℝ) / nL)) ∧
      (0 < nL → mL = nL →
        c * (1 - (mL : ℝ) / nL) * topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p = c * ∑ p, e p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [add_assoc]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  · intro hc hmL
    apply mul_nonneg hc
    rcases Nat.eq_zero_or_pos nL with h0 | hn
    · subst h0
      simp
    · have : (mL : ℝ) / nL ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hmL) (by positivity)
      linarith
  · intro hn hmL
    rw [hmL, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    ring

/-- **Several kinds of shared component add a term each, by the union bound.** Work items `w` (a finite type) carry work
`x w ≥ 0`; item `w` is run by party `party w` and on unit `unit k w` of each kind `k` of shared component (`K` kinds:
lineages, tools, evaluators, jurisdictions, …; kind `k`'s units form a finite type `U k`). An adversary holding a set
`A` of at most `m ≤ n` parties and, for each kind `k`, a set `S k` of at most `m_k` of its units (`m_k` at most their
number) controls every item run by one of its parties or on one of its units. That work is at most
`Top_m(E) + Σ_k Top_{m_k}(E^k)`, with `E` the parties' totals and `E^k` the totals of kind `k`'s units. -/
theorem shared_kinds_le {ι Wk : Type} [Fintype ι] [DecidableEq ι] [Fintype Wk] {K : ℕ} {U : Fin K → Type}
    [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] (party : Wk → ι) (unit : (k : Fin K) → Wk → U k)
    (x : Wk → ℝ) (hx : ∀ w, 0 ≤ x w) (m : ℕ) (mk : Fin K → ℕ) (hm : m ≤ Fintype.card ι)
    (hmk : ∀ k, mk k ≤ Fintype.card (U k)) (A : Finset ι) (hA : A.card ≤ m) (S : (k : Fin K) → Finset (U k))
    (hS : ∀ k, (S k).card ≤ mk k) :
    ∑ w ∈ Finset.univ.filter (fun w => party w ∈ A ∨ ∃ k, unit k w ∈ S k), x w ≤
      topSum m (fun p => ∑ w ∈ Finset.univ.filter (fun w => party w = p), x w) +
        ∑ k, topSum (mk k) (fun v => ∑ w ∈ Finset.univ.filter (fun w => unit k w = v), x w) := by
  classical
  have hpt : ∀ w, (if party w ∈ A ∨ ∃ k, unit k w ∈ S k then x w else 0) ≤
      (if party w ∈ A then x w else 0) + ∑ k, (if unit k w ∈ S k then x w else 0) := by
    intro w
    have hnn : ∀ k, 0 ≤ (if unit k w ∈ S k then x w else 0) := fun k => by
      split_ifs
      · exact hx w
      · exact le_rfl
    have hsum0 : 0 ≤ ∑ k, (if unit k w ∈ S k then x w else 0) := Finset.sum_nonneg fun k _ => hnn k
    by_cases hp : party w ∈ A
    · rw [if_pos (Or.inl hp), if_pos hp]
      linarith
    · rw [if_neg hp, zero_add]
      by_cases hk : ∃ k, unit k w ∈ S k
      · rw [if_pos (Or.inr hk)]
        obtain ⟨k, hk⟩ := hk
        have h1 := Finset.single_le_sum (f := fun k => if unit k w ∈ S k then x w else 0)
          (fun k _ => hnn k) (Finset.mem_univ k)
        simp only [if_pos hk] at h1
        exact h1
      · rw [if_neg (fun h => h.elim hp hk)]
        exact hsum0
  have hP : ∑ w ∈ Finset.univ.filter (fun w => party w ∈ A), x w ≤
      topSum m (fun p => ∑ w ∈ Finset.univ.filter (fun w => party w = p), x w) := by
    rw [← Finset.sum_fiberwise_eq_sum_filter]
    exact sum_le_topSum m hm _ (fun p => Finset.sum_nonneg fun w _ => hx w) A hA
  have hK : ∀ k, ∑ w ∈ Finset.univ.filter (fun w => unit k w ∈ S k), x w ≤
      topSum (mk k) (fun v => ∑ w ∈ Finset.univ.filter (fun w => unit k w = v), x w) := by
    intro k
    rw [← Finset.sum_fiberwise_eq_sum_filter]
    exact sum_le_topSum (mk k) (hmk k) _ (fun v => Finset.sum_nonneg fun w _ => hx w) (S k) (hS k)
  calc ∑ w ∈ Finset.univ.filter (fun w => party w ∈ A ∨ ∃ k, unit k w ∈ S k), x w
        = ∑ w, (if party w ∈ A ∨ ∃ k, unit k w ∈ S k then x w else 0) := Finset.sum_filter _ _
    _ ≤ ∑ w, ((if party w ∈ A then x w else 0) + ∑ k, (if unit k w ∈ S k then x w else 0)) :=
        Finset.sum_le_sum fun w _ => hpt w
    _ = ∑ w, (if party w ∈ A then x w else 0) + ∑ k, ∑ w, (if unit k w ∈ S k then x w else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = ∑ w ∈ Finset.univ.filter (fun w => party w ∈ A), x w +
          ∑ k, ∑ w ∈ Finset.univ.filter (fun w => unit k w ∈ S k), x w := by
        simp only [Finset.sum_filter]
    _ ≤ _ := add_le_add hP (Finset.sum_le_sum fun k _ => hK k)

/-- The round's certified hazard with a term for jurisdictions: `c·(Top_m(e) + Top_{m_J}(e^J)) + Σ_p u_p·e_p`, where
`e^J j = Σ_{p hosted by j} e_p`. -/
noncomputable def hazardJ {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] (host : ι → J)
    (m mJ : ℕ) (c : ℝ) (u e : ι → ℝ) : ℝ :=
  c * (topSum m e + topSum mJ (fun j => ∑ p ∈ Finset.univ.filter (fun p => host p = j), e p)) + ∑ p, u p * e p

/-- (helper) The sorted values of `f` on `S` begin with the value of a party at which `f` is least on `S`. (As in
`Veil.Draws`.) -/
theorem blind_sort_head {ι : Type} [DecidableEq ι] (f : ι → ℝ) (S : Finset ι) (r : ι) (hr : r ∈ S)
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
of `e` on `S` are lexicographically below those of `x`. (Copied from release 9's Draws blind proofs.) -/
theorem blind_lex_on {ι : Type} [DecidableEq ι] (e x : ι → ℝ) : ∀ (k : ℕ) (S : Finset ι), S.card = k →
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
    · rw [blind_sort_head x S r hr hrmin, blind_sort_head e S pe hpe hpemin]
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
      rw [blind_sort_head x S r hr hrmin, blind_sort_head e S r hr hemin, her]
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

/-- (helper) Raising the largest entry of `x` raises `Top_m` by at least as much. (Copied from release 9's
`Veil.Round.topSum_raise_max`, with the section variables written out.) -/
theorem blind_topSum_raise_max {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (x y : ι → ℝ) (p : ι)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hx : ∀ q, x q ≤ x p) (hxy : ∀ q, x q ≤ y q) :
    topSum m x + (y p - x p) ≤ topSum m y := by
  obtain ⟨A, hA, hAx⟩ := exists_topSum_eq m x hm
  by_cases hp : p ∈ A
  · have h2 : y p - x p ≤ ∑ q ∈ A, (y q - x q) :=
      Finset.single_le_sum (f := fun q => y q - x q) (fun q _ => sub_nonneg.mpr (hxy q)) hp
    rw [Finset.sum_sub_distrib] at h2
    have h3 := le_topSum m y A hA
    linarith
  · obtain ⟨q, hq⟩ : A.Nonempty := Finset.card_pos.mp (by rw [hA]; exact hm0)
    have hpq : p ∉ A.erase q := fun h => hp (Finset.mem_of_mem_erase h)
    have hcard : (insert p (A.erase q)).card = m := by
      rw [Finset.card_insert_of_notMem hpq, Finset.card_erase_of_mem hq]
      omega
    have h1 := le_topSum m y _ hcard
    rw [Finset.sum_insert hpq] at h1
    have h2 : ∑ r ∈ A.erase q, x r ≤ ∑ r ∈ A.erase q, y r := Finset.sum_le_sum fun r _ => hxy r
    have h3 := Finset.sum_erase_add A x hq
    have h4 := hx q
    linarith

/-- **With a jurisdiction term the leximin allocation is still the cap.** Section 6 says that the program with this term
keeps a common cap as its leximin solution, and this statement is that claim. Let `c > 0`, every `u_p ≥ 0`, `0 < m ≤ n`,
and let the cap `θ` be tight: at least every demand, or `hazardJ (min(D, θ)) = a`. Every allocation `e ≠ min(D, θ)` with
`0 ≤ e ≤ D` within the allotment is leximin-worse: its exposures, sorted from the least up, are lexicographically below
those of `min(D, θ)`. -/
theorem jurisdiction_cap_leximin {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (host : ι → J) (m mJ : ℕ) (c a θ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι)
    (htight : (∀ q, D q ≤ θ) ∨ hazardJ host m mJ c u (fun p => min (D p) θ) = a)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazardJ host m mJ c u e ≤ a)
    (hne : e ≠ fun p => min (D p) θ) :
    List.Lex (· < ·) ((Finset.univ.val.map e).sort (· ≤ ·))
      ((Finset.univ.val.map fun p => min (D p) θ).sort (· ≤ ·)) := by
  classical
  apply blind_lex_on e (fun p => min (D p) θ) _ Finset.univ rfl
  · by_contra hno
    push Not at hno
    apply hne
    have hno' : ∀ q, min (D q) θ ≤ e q := fun q => hno q (Finset.mem_univ q)
    rcases htight with hall | hcap
    · funext p
      have h1 : min (D p) θ = D p := min_eq_left (hall p)
      exact le_antisymm (by rw [h1]; exact heD p) (hno' p)
    · funext p
      by_contra hp
      have hlt : min (D p) θ < e p := lt_of_le_of_ne (hno' p) (Ne.symm hp)
      have hDp : min (D p) θ < D p := lt_of_lt_of_le hlt (heD p)
      have hθ : min (D p) θ = θ := by
        rcases min_choice (D p) θ with h | h
        · rw [h] at hDp
          exact absurd hDp (lt_irrefl _)
        · exact h
      have hmax : ∀ q, min (D q) θ ≤ min (D p) θ := fun q => by
        rw [hθ]
        exact min_le_right _ _
      have h1 : topSum m (fun q => min (D q) θ) + (e p - min (D p) θ) ≤ topSum m e :=
        blind_topSum_raise_max m (fun q => min (D q) θ) e p hm0 hm hmax hno'
      have h2 : topSum mJ (fun j => ∑ q ∈ Finset.univ.filter (fun q => host q = j), min (D q) θ) ≤
          topSum mJ (fun j => ∑ q ∈ Finset.univ.filter (fun q => host q = j), e q) :=
        topSum_mono mJ _ _ fun j => Finset.sum_le_sum fun q _ => hno' q
      have h3 : ∑ q, u q * min (D q) θ ≤ ∑ q, u q * e q :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hno' q) (hu q)
      simp only [hazardJ] at he hcap
      have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc.le
      have h5 : 0 < c * (e p - min (D p) θ) := mul_pos hc (by linarith)
      linarith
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

/-- **Jurisdictions, worked.** In the round of Section 10 (as in `worked_configurations`), one state that may compel the
parties it hosts and hosts `h` of the `100` parties adds `c·h·θ` at a common level `θ`, so the cap is
`a/(c·(m + h) + U)`: `0.111` for `h = 15` and `0.032` for `h = 75`, against `θ* = a/(c·m + U) = 0.290`; and a regime
that kept the cap at `θ*` would spend `θ*·(c·(m + h) + U)/a`, `2.6` and `9.1` times its allotment (to the digits shown).
-/
theorem worked_jurisdiction (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * 6 + U) - 290 / 1000| ≤ 1 / 2000 ∧
      |a / (c * (6 + 15) + U) - 111 / 1000| ≤ 1 / 2000 ∧
      |a / (c * (6 + 75) + U) - 32 / 1000| ≤ 1 / 2000 ∧
      |a / (c * 6 + U) * (c * (6 + 15) + U) / a - 26 / 10| ≤ 1 / 20 ∧
      |a / (c * 6 + U) * (c * (6 + 75) + U) / a - 91 / 10| ≤ 1 / 20 := by
  subst hc hU ha
  norm_num [abs_le]

/-- **No discount by depth, worked.** In the round of Section 10, the adversarial lineage among twenty derives twenty
configurations that a rule counts as new lineages: the rule sets the cap for one adversarial lineage among forty,
`θ' = a/(c(1 − 1/40)·m + U + c·(1/40)·n)`, while the lineage holds twenty-one of the forty, so the certified hazard at
`θ'` is `θ'·(c(1 − 21/40)·m + U + c·(21/40)·n)`, `5.05` times the allotment (to the digits shown). A charge `ω^d` of the
origin's term with `ω = 4/5` at `d = 20` understates it by the factor `(5/4)^20`, `87` to the nearest whole number. -/
theorem worked_depth (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * (1 - 1 / 40) * 6 + U + c * (1 / 40) * 100) * (c * (1 - 21 / 40) * 6 + U + c * (21 / 40) * 100) / a -
        505 / 100| ≤ 1 / 200 ∧
      |(1 : ℝ) / (4 / 5) ^ 20 - 87| ≤ 1 / 2 := by
  subst hc hU ha
  norm_num [abs_le]

/-! ## Effects charged at every party; the parts of Proposition 6.5 not in `Veil.Levers` -/

/-- (helper) For nonnegative exposures, `Top_m(e) ≤ Σ_p e_p`. -/
theorem topSum_le_sum {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) :
    topSum m e ≤ ∑ p, e p := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, -, hA⟩ := exists_topSum_eq m e hm
    rw [← hA]
    exact Finset.sum_le_univ_sum_of_nonneg he
  · rw [topSum_of_lt e hm]
    exact Finset.sum_nonneg fun p _ => he p

/-- **Proposition 6.5, beyond the lineage term.** For a class with exposures `e ≥ 0` and `c ≥ 0`, the deliberate term
charged with `m = n`, `c·Σ_p e_p`, is at least the deliberate term of Proposition 6.3,
`c(1 − m_L/n_L)·Top_m(e) + (c·m_L/n_L)·Σ_p e_p`, for every `m` and every `m_L ≤ n_L`. (That it is at least
`c·Top_{m'}(e)` is `Veil.Levers.subset_sum_le_total`.) -/
theorem class_term_ge_lineage {ι : Type} [Fintype ι] [DecidableEq ι] (m nL mL : ℕ) (hmL : mL ≤ nL) (c : ℝ)
    (hc : 0 ≤ c) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) :
    c * (1 - (mL : ℝ) / nL) * topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p ≤ c * ∑ p, e p := by
  have hT : topSum m e ≤ ∑ p, e p := topSum_le_sum m e he
  have hx1 : (mL : ℝ) / nL ≤ 1 := by
    rcases Nat.eq_zero_or_pos nL with h0 | hn
    · subst h0
      simp
    · exact div_le_one_of_le₀ (by exact_mod_cast hmL) (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hT)]

/-- **Proposition 6.5, the class's common cap.** When a class charged at every party is served alone from an allotment
`a` at a common level `θ`, its certified hazard is `c·Top_n(θ) + Σ_p u_p·θ`, `n` the number of parties, and it is within
`a` exactly when `θ ≤ a/(c·n + U)`, `U = Σ_p u_p`, provided `c·n + U > 0`. -/
theorem class_cap {ι : Type} [Fintype ι] [DecidableEq ι] (c a θ : ℝ) (u : ι → ℝ)
    (hpos : 0 < c * Fintype.card ι + ∑ p, u p) :
    c * topSum (Fintype.card ι) (fun _ : ι => θ) + ∑ p, u p * θ ≤ a ↔
      θ ≤ a / (c * Fintype.card ι + ∑ p, u p) := by
  rw [topSum_const (ι := ι) (Fintype.card ι) θ le_rfl, ← Finset.sum_mul, le_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- **Coalitions beyond the count, and a class charged at every party, worked.** In the round of Section 10, at the
common cap `θ* = a/(c·m + U)`, `m = 6`, a true coalition of `m'` parties makes the certified hazard `θ*·(c·m' + U)`:
`1.54` times the allotment for `m' = 11` and `5.86` times for `m' = 51`. A class charged at every party has the common
level `a/(c·n + U) = 0.0260`, work `2.60`, which is `0.090` of the work at `m = 6`; a class that is a share `f` of every
party's demand, served at the common cap, takes `f·θ*·(c·n + U)/a` of the allotment when charged at every party, against
`f·θ*·(c·m + U)/a = f` at `m`: `0.112` instead of `0.010` for `f = 1%`, and `1.116` for `f = 10%` (each to the digits
shown). -/
theorem worked_class (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * 6 + U) * (c * 11 + U) / a - 154 / 100| ≤ 1 / 200 ∧
      |a / (c * 6 + U) * (c * 51 + U) / a - 586 / 100| ≤ 1 / 200 ∧
      |a / (c * 100 + U) - 260 / 10000| ≤ 1 / 20000 ∧
      |100 * (a / (c * 100 + U)) - 260 / 100| ≤ 1 / 200 ∧
      |(100 * (a / (c * 100 + U))) / (100 * (a / (c * 6 + U))) - 90 / 1000| ≤ 1 / 2000 ∧
      |1 / 100 * (a / (c * 6 + U)) * (c * 100 + U) / a - 112 / 1000| ≤ 1 / 2000 ∧
      1 / 100 * (a / (c * 6 + U)) * (c * 6 + U) / a = 1 / 100 ∧
      |1 / 10 * (a / (c * 6 + U)) * (c * 100 + U) / a - 1116 / 1000| ≤ 1 / 2000 := by
  subst hc hU ha
  norm_num [abs_le]

end Veil.Ancestry
