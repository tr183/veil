/-
veil: negative controls for `Veil.Install`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/InstallControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
The last section adds two statements the read proposed, `veto_beats_all_k_iff` and `no_split_attained`, which the
paper's wording of Proposition 10.10 (b) and (c) relies on.
-/
import Veil.Install

open scoped BigOperators
open Filter Topology

namespace Veil.InstallControls

open Veil.Install

/-! ## Top and bottom sums -/

/-- **Control for `topSum_add_const`: `hm` is needed.** One party, `m = 2`, `c = 1`, `v = 0`: no set of two parties
exists, so both top sums are `0`, but `m · c = 2`. -/
theorem topSum_add_const_needs_hm :
    ¬ ∀ (m : ℕ) (c : ℝ) (v : Fin 1 → ℝ), topSum m (fun p => c + v p) = m * c + topSum m v := by
  sorry

/-- **Control for `card_mul_topSum_ge`: `hm` is needed.** One party, `m = 2`, `v = 1`: `2 · 1 > 1 · 0`. -/
theorem card_mul_topSum_ge_needs_hm :
    ¬ ∀ (m : ℕ) (v : Fin 1 → ℝ), (m : ℝ) * ∑ p, v p ≤ (Fintype.card (Fin 1) : ℝ) * topSum m v := by
  sorry

/-- **Control for `card_mul_botSum_le`: `hm` is needed.** One party, `m = 2`, `v = −1`: `1 · 0 > 2 · (−1)`. -/
theorem card_mul_botSum_le_needs_hm :
    ¬ ∀ (m : ℕ) (v : Fin 1 → ℝ), (Fintype.card (Fin 1) : ℝ) * botSum m v ≤ (m : ℝ) * ∑ p, v p := by
  sorry

/-- **Control for `botSum_eq_sup_theta`: `hm` is needed.** No party, `m = 1`, `θ = 1`: `m θ − 0 = 1 > 0`. -/
theorem botSum_eq_sup_theta_needs_hm :
    ¬ ∀ (m : ℕ) (x : Fin 0 → ℝ), (∀ θ : ℝ, (m : ℝ) * θ - ∑ p, max (θ - x p) 0 ≤ botSum m x) ∧
      ∃ θ : ℝ, (m : ℝ) * θ - ∑ p, max (θ - x p) 0 = botSum m x := by
  sorry

/-! ## Proposition 10.9 -/

/-- **Control for `riskHazard_unit_tight`: `hle` is needed.** Two parties, `m = 1`, `g = 1`, `ib = 0`, `λ_A = 1`,
`λ_H = 0`, `u = uo = 0`, `e = (0, 1)`: the hazard is `1`, the formula gives `0`. -/
theorem riskHazard_unit_tight_needs_hle :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 2 → ℝ), m ≤ Fintype.card (Fin 2) → 0 ≤ g →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p + (g * (ib - lamA) * topSum m e + ∑ p, (u p - lamH * uo p) * e p) := by
  sorry

/-- **Control for `riskHazard_unit_tight`: `hg` is needed.** Two parties, `m = 1`, `g = −1`, `ib = 1`, `λ_A = 0`,
`λ_H = 0`, `u = uo = 0`, `e = (0, 1)`: the hazard is `0`, the formula gives `−1`. -/
theorem riskHazard_unit_tight_needs_hg :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 2 → ℝ), m ≤ Fintype.card (Fin 2) → lamA ≤ ib →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p + (g * (ib - lamA) * topSum m e + ∑ p, (u p - lamH * uo p) * e p) := by
  sorry

/-- **Control for `riskHazard_unit_tight`: `hm` is needed.** One party, `m = 2`, `g = ib = λ_A = 1`, the rest `0`:
the hazard is `0`, the formula gives `2`. -/
theorem riskHazard_unit_tight_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 1 → ℝ), 0 ≤ g → lamA ≤ ib →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p + (g * (ib - lamA) * topSum m e + ∑ p, (u p - lamH * uo p) * e p) := by
  sorry

/-- **Control for `riskHazard_unit_leaky`: `hlt` is needed.** Two parties, `m = 1`, `g = 1`, `ib = 1`, `λ_A = 0`,
`λ_H = 0`, `u = uo = 0`, `e = (0, 1)`: the hazard is `1`, the formula gives `0`. -/
theorem riskHazard_unit_leaky_needs_hlt :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 2 → ℝ), m ≤ Fintype.card (Fin 2) → 0 ≤ g →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p - g * (lamA - ib) * botSum m e + ∑ p, (u p - lamH * uo p) * e p := by
  sorry

/-- **Control for `riskHazard_unit_leaky`: `hg` is needed.** Two parties, `m = 1`, `g = −1`, `ib = 0`, `λ_A = 1`,
`λ_H = 0`, `u = uo = 0`, `e = (0, 1)`: the hazard is `0`, the formula gives `−1`. -/
theorem riskHazard_unit_leaky_needs_hg :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 2 → ℝ), m ≤ Fintype.card (Fin 2) → ib < lamA →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p - g * (lamA - ib) * botSum m e + ∑ p, (u p - lamH * uo p) * e p := by
  sorry

/-- **Control for `riskHazard_unit_leaky`: `hm` is needed.** One party, `m = 2`, `g = 1`, `ib = 0`, `λ_A = 1`, the
rest `0`: the hazard is `0`, the formula gives `2`. -/
theorem riskHazard_unit_leaky_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 1 → ℝ), 0 ≤ g → ib < lamA →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p - g * (lamA - ib) * botSum m e + ∑ p, (u p - lamH * uo p) * e p := by
  sorry

open Classical in
/-- **Control for `least_unit_leaky`: `hg` is needed.** One party, `m = 1`, `g = −1`, `ib = 0`, `lam = 1`,
`u = uo = 0`: the formula gives `−1`, but the named plan (serve all) has hazard `0`. -/
theorem least_unit_leaky_needs_hg :
    ¬ ∀ (m : ℕ) (g ib lam : ℝ) (u uo : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → ib < lam → (
      let a : Fin 1 → ℝ := fun p => u p - lam * uo p
      let gg : ℝ := g * (lam - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lam + lam * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard m g ib (fun _ => lam) u uo (fun _ => 1) e) ∧
      riskHazard m g ib (fun _ => lam) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  sorry

open Classical in
/-- **Control for `least_unit_leaky`: `hlt` is needed.** One party, `m = 1`, `g = 1`, `ib = 1`, `lam = 0`,
`u = uo = 0`: the formula gives `0`, but the named plan has hazard `1`. -/
theorem least_unit_leaky_needs_hlt :
    ¬ ∀ (m : ℕ) (g ib lam : ℝ) (u uo : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 ≤ g → (
      let a : Fin 1 → ℝ := fun p => u p - lam * uo p
      let gg : ℝ := g * (lam - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lam + lam * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard m g ib (fun _ => lam) u uo (fun _ => 1) e) ∧
      riskHazard m g ib (fun _ => lam) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  sorry

open Classical in
/-- **Control for `least_unit_leaky`: `hm` is needed.** One party, `m = 2`, `g = 1`, `ib = 1/2`, `lam = 1`,
`u = uo = 0`: the formula gives `1`, but every plan has hazard `0`. -/
theorem least_unit_leaky_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lam : ℝ) (u uo : Fin 1 → ℝ), 0 ≤ g → ib < lam → (
      let a : Fin 1 → ℝ := fun p => u p - lam * uo p
      let gg : ℝ := g * (lam - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lam + lam * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard m g ib (fun _ => lam) u uo (fun _ => 1) e) ∧
      riskHazard m g ib (fun _ => lam) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  sorry

/-- **Control for `riskHazard_avg`: `hm` is needed.** One party, `m = 2`, `g = λ_A = λ_H = 1`, the rest `0`, `e = 0`:
the bound is `2`, the hazard times `n` is `0`. -/
theorem riskHazard_avg_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH u0 uo0 : ℝ), 0 ≤ g → ∀ e : Fin 1 → ℝ,
      ((Fintype.card (Fin 1) : ℝ) - ∑ p, e p) * (m * g * lamA + lamH * ((Fintype.card (Fin 1) : ℝ) * uo0)) +
          (∑ p, e p) * (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) ≤
        (Fintype.card (Fin 1) : ℝ) *
          riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **Control for `riskHazard_const`: `hm` is needed.** One party, `m = 2`, `g = ib = x = 1`, the rest `0`: the
hazard is `0`, the formula gives `2`. -/
theorem riskHazard_const_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH u0 uo0 x : ℝ),
      riskHazard2 (ι := Fin 1) m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1)
          (fun _ => x) =
        (1 - x) * (m * g * lamA + lamH * ((Fintype.card (Fin 1) : ℝ) * uo0)) +
          x * (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) := by
  sorry

/-- **Control for `least_sym`: `hm` is needed.** One party, `m = 2`, `g = ib = lam = 1`, `u0 = uo0 = 0`, `e = 0`:
`min A R = 2`, the hazard is `0`. -/
theorem least_sym_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 : ℝ) (e : Fin 1 → ℝ), 0 < Fintype.card (Fin 1) → 0 ≤ g → (∀ p, 0 ≤ e p) →
      (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **Control for `least_sym`: `he1` is needed.** One party, `m = 1`, `g = 0`, `ib = 0`, `lam = 1`, `u0 = 0`,
`uo0 = 1`, `e = 2`: `min A R = 0`, the hazard is `−1`. -/
theorem least_sym_needs_he1 :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 < Fintype.card (Fin 1) →
      0 ≤ g → (∀ p, 0 ≤ e p) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **Control for `least_sym`: `he0` is needed.** One party, `m = 1`, `g = 0`, `ib = 0`, `lam = 0`, `u0 = 1`,
`uo0 = 0`, `e = −1`: `min A R = 0`, the hazard is `−1`. -/
theorem least_sym_needs_he0 :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 < Fintype.card (Fin 1) →
      0 ≤ g → (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **Control for `least_sym2`: `hm` is needed.** The instance of `least_sym_needs_hm`, with `λ_A = λ_H = 1`. -/
theorem least_sym2_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH u0 uo0 : ℝ) (e : Fin 1 → ℝ), 0 < Fintype.card (Fin 1) → 0 ≤ g →
      (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (m * g * lamA + lamH * ((Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **Control for `least_sym2`: `he1` is needed.** The instance of `least_sym_needs_he1`, with `λ_A = λ_H = 1`. -/
theorem least_sym2_needs_he1 :
    ¬ ∀ (m : ℕ) (g ib lamA lamH u0 uo0 : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) →
      0 < Fintype.card (Fin 1) → 0 ≤ g → (∀ p, 0 ≤ e p) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (m * g * lamA + lamH * ((Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **Control for `least_sym2`: `he0` is needed.** The instance of `least_sym_needs_he0`, with `λ_A = λ_H = 0`. -/
theorem least_sym2_needs_he0 :
    ¬ ∀ (m : ℕ) (g ib lamA lamH u0 uo0 : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) →
      0 < Fintype.card (Fin 1) → 0 ≤ g → (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (m * g * lamA + lamH * ((Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

open Classical in
/-- **Control for `least_unit_leaky2`: `hg` is needed.** The instance of `least_unit_leaky_needs_hg`, with
`λ_A = λ_H = 1`. -/
theorem least_unit_leaky2_needs_hg :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → ib < lamA → (
      let a : Fin 1 → ℝ := fun p => u p - lamH * uo p
      let gg : ℝ := g * (lamA - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lamA + lamH * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e) ∧
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  sorry

open Classical in
/-- **Control for `least_unit_leaky2`: `hlt` is needed.** The instance of `least_unit_leaky_needs_hlt`, with
`λ_A = λ_H = 0`. -/
theorem least_unit_leaky2_needs_hlt :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 ≤ g → (
      let a : Fin 1 → ℝ := fun p => u p - lamH * uo p
      let gg : ℝ := g * (lamA - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lamA + lamH * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e) ∧
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  sorry

open Classical in
/-- **Control for `least_unit_leaky2`: `hm` is needed.** The instance of `least_unit_leaky_needs_hm`, with
`λ_A = λ_H = 1`. -/
theorem least_unit_leaky2_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo : Fin 1 → ℝ), 0 ≤ g → ib < lamA → (
      let a : Fin 1 → ℝ := fun p => u p - lamH * uo p
      let gg : ℝ := g * (lamA - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lamA + lamH * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e) ∧
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  sorry

/-- **Control for `serve_all_least_of_margin`: `hg` is needed.** One party, `m = 1`, `g = −1`, `ib = 0`, `λ_A = 1`,
`λ_H = u = uo = 0`, `D = 1`, `e = 0`: serving all has hazard `0`, refusing has `−1`. -/
theorem serve_all_least_of_margin_needs_hg :
    ¬ ∀ (m : ℕ) (g ib : ℝ) (lamA lamH u uo D e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → (∀ p, e p ≤ D p) →
      (∀ p, g * max (ib - lamA p) 0 ≤ lamH p * uo p - u p) →
      riskHazard2 m g ib lamA lamH u uo D D ≤ riskHazard2 m g ib lamA lamH u uo D e := by
  sorry

/-- **Control for `serve_all_least_of_margin`: `he` is needed.** One party, `m = 1`, `g = ib = 0`,
`λ_A = λ_H = uo = 0`, `u = −1`, `D = 0`, `e = 1`: serving all has hazard `0`, the plan `e` has `−1`. -/
theorem serve_all_least_of_margin_needs_he :
    ¬ ∀ (m : ℕ) (g ib : ℝ) (lamA lamH u uo D e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 ≤ g →
      (∀ p, g * max (ib - lamA p) 0 ≤ lamH p * uo p - u p) →
      riskHazard2 m g ib lamA lamH u uo D D ≤ riskHazard2 m g ib lamA lamH u uo D e := by
  sorry

/-- **Control for `serve_all_least_of_margin`: `hmargin` is needed.** One party, `m = 1`, `g = ib = 0`,
`λ_A = λ_H = uo = 0`, `u = 1`, `D = 1`, `e = 0`: serving all has hazard `1`, refusing has `0`. -/
theorem serve_all_least_of_margin_needs_hmargin :
    ¬ ∀ (m : ℕ) (g ib : ℝ) (lamA lamH u uo D e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 ≤ g →
      (∀ p, e p ≤ D p) →
      riskHazard2 m g ib lamA lamH u uo D D ≤ riskHazard2 m g ib lamA lamH u uo D e := by
  sorry

/-! ## Proposition 10.10 -/

/-- **Control for `install_order`: `hA` is needed.** `A_V = 0`, `R_V = 5`, `A_C = 2`, `R_C = 6`: V is strictly safer
(`0 < 2`), but its refusal does not beat C's service. -/
theorem install_order_needs_hA :
    ¬ ∀ (AV AC RV RC : ℝ), RV ≤ RC →
      (min AV RV < min AC RC ↔ RV < AC ∧ RV < RC) ∧ (min AC RC < min AV RV ↔ AC < RV ∧ AC < AV) := by
  sorry

/-- **Control for `install_order`: `hR` is needed.** `A_C = 5`, `R_C = 0`, `A_V = 6`, `R_V = 3`: C is strictly safer
(`0 < 3`), but its service does not beat V's refusal. -/
theorem install_order_needs_hR :
    ¬ ∀ (AV AC RV RC : ℝ), AC ≤ AV →
      (min AV RV < min AC RC ↔ RV < AC ∧ RV < RC) ∧ (min AC RC < min AV RV ↔ AC < RV ∧ AC < AV) := by
  sorry

/-- **Control for `coverage_switch_iff`: `hpos` is needed.** `mγ = 1`, `n uo = −2`, `λ_V = 1`, `ib_C = 0`, `n u = 0`:
`−1 < 0`, but `1 < 0 / (−1)` is false. -/
theorem coverage_switch_iff_needs_hpos :
    ¬ ∀ (mg nu nuo lamV ibC : ℝ), lamV * (mg + nuo) < mg * ibC + nu ↔ lamV < (mg * ibC + nu) / (mg + nuo) := by
  sorry

/-- **Control for `no_split`: `hA` is needed.** `A x = −x`, `R x = x`, the single pair `(1, 0)`, corner `(0, 0)`:
the corner gives `0`, the pair `−1`. -/
theorem no_split_needs_hA :
    ¬ ∀ (A R : ℝ → ℝ), Monotone R → ∀ (S : Set (ℝ × ℝ)) (i0 l0 : ℝ), (∀ x ∈ S, i0 ≤ x.1) → (∀ x ∈ S, l0 ≤ x.2) →
      ∀ x ∈ S, min (A i0) (R l0) ≤ min (A x.1) (R x.2) := by
  sorry

/-- **Control for `no_split`: `hR` is needed.** `A x = x`, `R x = −x`, the single pair `(0, 1)`, corner `(0, 0)`. -/
theorem no_split_needs_hR :
    ¬ ∀ (A R : ℝ → ℝ), Monotone A → ∀ (S : Set (ℝ × ℝ)) (i0 l0 : ℝ), (∀ x ∈ S, i0 ≤ x.1) → (∀ x ∈ S, l0 ≤ x.2) →
      ∀ x ∈ S, min (A i0) (R l0) ≤ min (A x.1) (R x.2) := by
  sorry

/-- **Control for `no_split`: `hi` is needed.** `A = R = id`, the single pair `(0, 5)`, `i0 = 1` above it, `l0 = 5`:
the corner gives `1`, the pair `0`. -/
theorem no_split_needs_hi :
    ¬ ∀ (A R : ℝ → ℝ), Monotone A → Monotone R → ∀ (S : Set (ℝ × ℝ)) (i0 l0 : ℝ), (∀ x ∈ S, l0 ≤ x.2) →
      ∀ x ∈ S, min (A i0) (R l0) ≤ min (A x.1) (R x.2) := by
  sorry

/-- **Control for `no_split`: `hl` is needed.** `A = R = id`, the single pair `(5, 0)`, `i0 = 5`, `l0 = 1` above it. -/
theorem no_split_needs_hl :
    ¬ ∀ (A R : ℝ → ℝ), Monotone A → Monotone R → ∀ (S : Set (ℝ × ℝ)) (i0 l0 : ℝ), (∀ x ∈ S, i0 ≤ x.1) →
      ∀ x ∈ S, min (A i0) (R l0) ≤ min (A x.1) (R x.2) := by
  sorry

/-- **Control for `veto_beats_every_check`: `hmg` is needed.** `mγ = −1`, `n u = 1`, `n uo = 0`, `λ_V = 0`, `s = 0`,
`ib = 1`: the veto beats the floor (`0 < 1`) but not `ib` (`0 < 0` is false). -/
theorem veto_beats_every_check_needs_hmg :
    ¬ ∀ (mg nu nuo lamV s ib : ℝ), s ≤ ib → lamV * (mg + nuo) < mg * s + nu → lamV * (mg + nuo) < mg * ib + nu := by
  sorry

/-- **Control for `veto_beats_every_check`: `hs` is needed.** `mγ = 1`, `n u = n uo = 0`, `λ_V = 1/2`, `s = 1`,
`ib = 0`. -/
theorem veto_beats_every_check_needs_hs :
    ¬ ∀ (mg nu nuo lamV s ib : ℝ), 0 ≤ mg → lamV * (mg + nuo) < mg * s + nu → lamV * (mg + nuo) < mg * ib + nu := by
  sorry

/-- **Control for `veto_beats_every_check`: `hV` is needed.** `mγ = 1`, `n u = n uo = 0`, `λ_V = 1`, `s = ib = 0`. -/
theorem veto_beats_every_check_needs_hV :
    ¬ ∀ (mg nu nuo lamV s ib : ℝ), 0 ≤ mg → s ≤ ib → lamV * (mg + nuo) < mg * ib + nu := by
  sorry

/-- **Control for `veto_equiv_iota`: `hmg` is needed.** `mγ = 0`, `U = 1`, `Uo = 0`, `λ_V = 0`, `ib = 0`: `0 < 1`,
but `0 + (0 − 1)/0 = 0 < 0` is false. -/
theorem veto_equiv_iota_needs_hmg :
    ¬ ∀ (mg U Uo lamV ib : ℝ), lamV * (mg + Uo) < mg * ib + U ↔ lamV + (lamV * Uo - U) / mg < ib := by
  sorry

/-- **Control for `veto_worth_authorizers`: `hρ0` is needed.** `s = 0`, `ρ = 0`, `ι_V = 1/2`, `k = 0`: `1/2 < 1`, but
`log ρ = 0` and `0 < 0` is false. -/
theorem veto_worth_authorizers_needs_hρ0 :
    ¬ ∀ (s ρ ιV : ℝ) (k : ℕ), 0 ≤ s → s < 1 → ρ < 1 → s < ιV → ιV < 1 →
      (ιV < s + (1 - s) * ρ ^ k ↔ (k : ℝ) < Real.log ((ιV - s) / (1 - s)) / Real.log ρ) := by
  sorry

/-- **Control for `veto_worth_authorizers`: `hρ1` is needed.** `s = 0`, `ρ = 1`, `ι_V = 1/2`, `k = 0`. -/
theorem veto_worth_authorizers_needs_hρ1 :
    ¬ ∀ (s ρ ιV : ℝ) (k : ℕ), 0 ≤ s → s < 1 → 0 < ρ → s < ιV → ιV < 1 →
      (ιV < s + (1 - s) * ρ ^ k ↔ (k : ℝ) < Real.log ((ιV - s) / (1 - s)) / Real.log ρ) := by
  sorry

/-- **Control for `veto_worth_authorizers`: `hι0` is needed.** `s = ι_V = 0`, `ρ = 1/2`, `k = 0`: `0 < 1`, but
`log 0 = 0` and `0 < 0` is false. (At `ι_V = s` the veto beats every finite number of authorizers; the formula's
right side is `+∞` in the extended reals.) -/
theorem veto_worth_authorizers_needs_hι0 :
    ¬ ∀ (s ρ ιV : ℝ) (k : ℕ), 0 ≤ s → s < 1 → 0 < ρ → ρ < 1 → ιV < 1 →
      (ιV < s + (1 - s) * ρ ^ k ↔ (k : ℝ) < Real.log ((ιV - s) / (1 - s)) / Real.log ρ) := by
  sorry

/-- **Control for `veto_worth_authorizers`: `hs1` and `hι1` cannot both go.** Each is redundant given the other;
without both, `s = 2`, `ι_V = 5/2`, `ρ = 1/2`, `k = 0` gives false against true. -/
theorem veto_worth_authorizers_needs_hs1_or_hι1 :
    ¬ ∀ (s ρ ιV : ℝ) (k : ℕ), 0 ≤ s → 0 < ρ → ρ < 1 → s < ιV →
      (ιV < s + (1 - s) * ρ ^ k ↔ (k : ℝ) < Real.log ((ιV - s) / (1 - s)) / Real.log ρ) := by
  sorry

/-! ## Partial coverage and the service floor -/

/-- **Control for `partial_veto_floor`: `hT` is needed.** Two parties, `m = 1`, `T` both of them, `g = ib = λ_0 = 1`,
`λ = D = 1`, `e = 0`: `2 > 1`. -/
theorem partial_veto_floor_needs_hT :
    ¬ ∀ (m : ℕ) (g ib lam0 : ℝ) (lam D e : Fin 2 → ℝ) (T : Finset (Fin 2)), 0 ≤ g → (∀ p ∈ T, lam p = lam0) →
      (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
      g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  sorry

/-- **Control for `partial_veto_floor`: `hg` is needed.** One party, `g = −1`, `ib = 1`, `λ = λ_0 = 2`, `D = 1`,
`e = 0`: `−1 > −2`. -/
theorem partial_veto_floor_needs_hg :
    ¬ ∀ (m : ℕ) (g ib lam0 : ℝ) (lam D e : Fin 1 → ℝ) (T : Finset (Fin 1)), T.card = m →
      (∀ p ∈ T, lam p = lam0) → (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
      g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  sorry

/-- **Control for `partial_veto_floor`: `hlam` is needed.** One party, `g = ib = λ_0 = 1`, `λ = 0`, `D = 1`, `e = 0`:
`1 > 0`. -/
theorem partial_veto_floor_needs_hlam :
    ¬ ∀ (m : ℕ) (g ib lam0 : ℝ) (lam D e : Fin 1 → ℝ) (T : Finset (Fin 1)), T.card = m → 0 ≤ g →
      (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
      g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  sorry

/-- **Control for `partial_veto_floor`: `he0` is needed.** One party, `g = 1`, `ib = 2`, `λ = λ_0 = 1`, `D = 0`,
`e = −1`: `0 > −1`. -/
theorem partial_veto_floor_needs_he0 :
    ¬ ∀ (m : ℕ) (g ib lam0 : ℝ) (lam D e : Fin 1 → ℝ) (T : Finset (Fin 1)), T.card = m → 0 ≤ g →
      (∀ p ∈ T, lam p = lam0) → (∀ p, e p ≤ D p) →
      g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  sorry

/-- **Control for `partial_veto_floor`: `heD` is needed.** One party, `g = ib = 1`, `λ = λ_0 = 2`, `D = 0`, `e = 1`:
`0 > −1`. -/
theorem partial_veto_floor_needs_heD :
    ¬ ∀ (m : ℕ) (g ib lam0 : ℝ) (lam D e : Fin 1 → ℝ) (T : Finset (Fin 1)), T.card = m → 0 ≤ g →
      (∀ p ∈ T, lam p = lam0) → (∀ p, 0 ≤ e p) →
      g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  sorry

/-- **Control for `service_floor_ge`: `hg` is needed.** One party, `m = 1`, `g = −1`, `ib = 1`, `φ = 0`,
`λ = u = uo = 0`, `D = e = 1`: `0 > −1`. -/
theorem service_floor_ge_needs_hg :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ lam p) → (∀ p, 0 ≤ u p) →
      (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **Control for `service_floor_ge`: `hib` is needed.** One party, `m = 1`, `g = 1`, `ib = −1`, `φ = 0`,
`λ = u = uo = 0`, `D = e = 1`: `0 > −1`. -/
theorem service_floor_ge_needs_hib :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ φ → (∀ p, 0 ≤ lam p) → (∀ p, 0 ≤ u p) →
      (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **Control for `service_floor_ge`: `hlam` is needed.** One party, `m = 1`, `g = 1`, `ib = 0`, `φ = 0`, `λ = −1`,
`u = uo = 0`, `D = 1`, `e = 0`: `0 > −1`. -/
theorem service_floor_ge_needs_hlam :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ u p) →
      (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **Control for `service_floor_ge`: `hu` is needed.** One party, `m = 1`, `g = ib = φ = 0`, `λ = uo = 0`, `u = −1`,
`D = e = 1`: `0 > −1`. -/
theorem service_floor_ge_needs_hu :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ lam p) →
      (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **Control for `service_floor_ge`: `huo` is needed.** One party, `m = 1`, `g = ib = φ = 0`, `λ = 1`, `u = 0`,
`uo = −1`, `D = 1`, `e = 0`: `0 > −1`. -/
theorem service_floor_ge_needs_huo :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ lam p) →
      (∀ p, 0 ≤ u p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **Control for `service_floor_ge`: `hlo` is needed.** One party, `m = 1`, `g = ib = φ = 1`, `λ = u = uo = 0`,
`D = 1`, `e = 0`: `1 > 0`. -/
theorem service_floor_ge_needs_hlo :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ lam p) →
      (∀ p, 0 ≤ u p) → (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **Control for `service_floor_ge`: `hhi` is needed.** One party, `m = 1`, `g = 1`, `ib = φ = 0`, `λ = 1`,
`u = uo = 0`, `D = 0`, `e = 1`: `0 > −1`. -/
theorem service_floor_ge_needs_hhi :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ lam p) →
      (∀ p, 0 ≤ u p) → (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  sorry

/-- **Control for `least_sym_floor`: `hm` is needed.** One party, `m = 2`, `g = ib = lam = 1`, `u0 = uo0 = 0`,
`φ = 0`, `e = 0`: the bound is `2`, the hazard `0`. -/
theorem least_sym_floor_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 φ : ℝ) (e : Fin 1 → ℝ), 0 < Fintype.card (Fin 1) → 0 ≤ g → 0 ≤ φ → φ ≤ 1 →
      (∀ p, φ ≤ e p) → (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)
          ((1 - φ) * (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) +
            φ * (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **Control for `least_sym_floor`: `hlo` is needed.** One party, `m = 1`, `g = ib = φ = 1`, `lam = u0 = uo0 = 0`,
`e = 0`: the bound is `1`, the hazard `0`. -/
theorem least_sym_floor_needs_hlo :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 φ : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 < Fintype.card (Fin 1) →
      0 ≤ g → 0 ≤ φ → φ ≤ 1 → (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)
          ((1 - φ) * (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) +
            φ * (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **Control for `least_sym_floor`: `hhi` is needed.** One party, `m = 1`, `g = ib = u0 = φ = 0`, `lam = uo0 = 1`,
`e = 2`: the bound is `0`, the hazard `−1`. -/
theorem least_sym_floor_needs_hhi :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 φ : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 < Fintype.card (Fin 1) →
      0 ≤ g → 0 ≤ φ → φ ≤ 1 → (∀ p, φ ≤ e p) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)
          ((1 - φ) * (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) +
            φ * (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  sorry

/-- **Control for `service_threshold`: `h` is needed.** `R_V = A_V = 0`, `A_C = φ = 1`: `0 < 1`, but `1 < 1/0 = 0` is
false. -/
theorem service_threshold_needs_h :
    ¬ ∀ (AV AC RV φ : ℝ), (1 - φ) * RV + φ * AV < AC ↔ φ < (AC - RV) / (AV - RV) := by
  sorry

/-- **Control for `lex_second_key_only_ties`: `hxy` is needed.** Equal first keys and equal second keys: neither is
strictly before the other. -/
theorem lex_second_key_only_ties_needs_hxy :
    ¬ ∀ (h k₁ k₂ : Fin 1 → ℝ) (x y : Fin 1),
      toLex (h x, k₁ x) < toLex (h y, k₁ y) ∧ toLex (h x, k₂ x) < toLex (h y, k₂ y) := by
  sorry

/-! ## An unbounded horizon -/

/-- **Control for `floor_needs_serve_channel`: `hφ` is needed.** `φ = 0`, `H = 0`, `A = 1`. -/
theorem floor_needs_serve_channel_needs_hφ :
    ¬ ∀ (H A : ℕ → ℝ) (φ : ℝ), (∀ t, 0 ≤ A t) → (∀ t, φ * A t ≤ H t) → ¬ Summable A → ¬ Summable H := by
  sorry

/-- **Control for `floor_needs_serve_channel`: `hA` is needed.** `φ = 1`, `H = 0`, `A = −1`. -/
theorem floor_needs_serve_channel_needs_hA :
    ¬ ∀ (H A : ℕ → ℝ) (φ : ℝ), 0 < φ → (∀ t, φ * A t ≤ H t) → ¬ Summable A → ¬ Summable H := by
  sorry

/-- **Control for `floor_needs_serve_channel`: `hH` is needed.** `φ = 1`, `H = 0`, `A = 1`. -/
theorem floor_needs_serve_channel_needs_hH :
    ¬ ∀ (H A : ℕ → ℝ) (φ : ℝ), 0 < φ → (∀ t, 0 ≤ A t) → ¬ Summable A → ¬ Summable H := by
  sorry

/-- **Control for `floor_needs_serve_channel`: `hnot` is needed.** `φ = 1`, `H = A = 0`. -/
theorem floor_needs_serve_channel_needs_hnot :
    ¬ ∀ (H A : ℕ → ℝ) (φ : ℝ), 0 < φ → (∀ t, 0 ≤ A t) → (∀ t, φ * A t ≤ H t) → ¬ Summable H := by
  sorry

/-- **Control for `summable_min`: `hA` is needed.** `A = −1`, `R = 0`. -/
theorem summable_min_needs_hA :
    ¬ ∀ (A R : ℕ → ℝ), (∀ t, 0 ≤ R t) → (Summable A ∨ Summable R) → Summable (fun t => min (A t) (R t)) := by
  sorry

/-- **Control for `summable_min`: `hR` is needed.** `A = 0`, `R = −1`. -/
theorem summable_min_needs_hR :
    ¬ ∀ (A R : ℕ → ℝ), (∀ t, 0 ≤ A t) → (Summable A ∨ Summable R) → Summable (fun t => min (A t) (R t)) := by
  sorry

/-- **Control for `summable_min`: `h` is needed.** `A = R = 1`. -/
theorem summable_min_needs_h :
    ¬ ∀ (A R : ℕ → ℝ), (∀ t, 0 ≤ A t) → (∀ t, 0 ≤ R t) → Summable (fun t => min (A t) (R t)) := by
  sorry

/-- **Control for `valid_bound_ge`: `hd0` is needed.** `d = −1`, `E = 1`, `b = 1`: `1 − (−1) = 2 > 1`. -/
theorem valid_bound_ge_needs_hd0 :
    ¬ ∀ (d E b : ℝ), d < 1 → 0 < E → (∀ u : ℝ, 0 ≤ u → u < 1 → d < (1 - u) ^ E → u ≤ b) →
      1 - d ^ (1 / E) ≤ b := by
  sorry

/-- **Control for `valid_bound_ge`: `hd1` is needed.** `d = 1`, `E = 1`, `b = −1`: `hvalid` holds vacuously, and
`1 − 1 = 0 > −1`. -/
theorem valid_bound_ge_needs_hd1 :
    ¬ ∀ (d E b : ℝ), 0 < d → 0 < E → (∀ u : ℝ, 0 ≤ u → u < 1 → d < (1 - u) ^ E → u ≤ b) →
      1 - d ^ (1 / E) ≤ b := by
  sorry

/-- **Control for `valid_bound_ge`: `hvalid` is needed.** `d = 1/2`, `E = 1`, `b = 0`. -/
theorem valid_bound_ge_needs_hvalid :
    ¬ ∀ (d E b : ℝ), 0 < d → d < 1 → 0 < E → 1 - d ^ (1 / E) ≤ b := by
  sorry

/-- **Control for `clean_record_bound`: `hd0` is needed.** `d = −4`, `E = 1/2`: the left side is positive, the right
side is `1 − (−4)^2 = −15`. -/
theorem clean_record_bound_needs_hd0 :
    ¬ ∀ (d E : ℝ), d < 1 → 0 < E → Real.log (1 / d) / (E + Real.log (1 / d)) ≤ 1 - d ^ (1 / E) := by
  sorry

/-- **Control for `clean_record_bound`: `hd1` is needed.** `d = e`, `E = 1`: the left side is `−1/0 = 0`, the right
side `1 − e < 0`. -/
theorem clean_record_bound_needs_hd1 :
    ¬ ∀ (d E : ℝ), 0 < d → 0 < E → Real.log (1 / d) / (E + Real.log (1 / d)) ≤ 1 - d ^ (1 / E) := by
  sorry

/-- **Control for `clean_record_bound`: `hE` is needed.** `d = 1/2`, `E = 0`: the left side is `1`, the right side
`1 − d^0 = 0`. -/
theorem clean_record_bound_needs_hE :
    ¬ ∀ (d E : ℝ), 0 < d → d < 1 → Real.log (1 / d) / (E + Real.log (1 / d)) ≤ 1 - d ^ (1 / E) := by
  sorry

/-- **Control for `abel_dini`: `hunb` is needed** (by `abel_dini_needs_unbounded`). -/
theorem abel_dini_needs_hunb :
    ¬ ∀ (a : ℕ → ℝ) (c : ℝ), 0 < c → (∀ t, 0 ≤ a t) →
      ¬ Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  sorry

/-- **Control for `summable_of_bounded_use`: `hc` is needed.** `c = −1`, `a t = (1/2)^(t+1)`, `B = 1`: every term is
`−1`. -/
theorem summable_of_bounded_use_needs_hc :
    ¬ ∀ (a : ℕ → ℝ) (c B : ℝ), (∀ t, 0 ≤ a t) → (∀ t, ∑ i ∈ Finset.range (t + 1), a i ≤ B) →
      Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  sorry

/-- **Control for `summable_of_bounded_use`: `ha` is needed.** `c = 1`, `a = −1`, `B = 0`: the terms are `1/t`. -/
theorem summable_of_bounded_use_needs_ha :
    ¬ ∀ (a : ℕ → ℝ) (c B : ℝ), 0 < c → (∀ t, ∑ i ∈ Finset.range (t + 1), a i ≤ B) →
      Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  sorry

/-- **Control for `summable_of_bounded_use`: `hB` is needed.** `c = 1`, `a = 1`: the terms are `1/(t + 2)`. -/
theorem summable_of_bounded_use_needs_hB :
    ¬ ∀ (a : ℕ → ℝ) (c : ℝ), 0 < c → (∀ t, 0 ≤ a t) →
      Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  sorry

/-- **Control for `evidence_must_outgrow_use`: `hu0` is needed.** `u0 = 0`, `ū = 0`, `e = 1`, `L = K = 1`, `E0 = 0`. -/
theorem evidence_must_outgrow_use_needs_hu0 :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ), 0 < L → 0 ≤ E0 → 0 < K → (∀ t, 0 ≤ e t) →
      (∀ t, min u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t) →
      (∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), e i) →
      ¬ Summable (fun t => e t * ubar t) := by
  sorry

/-- **Control for `evidence_must_outgrow_use`: `hL` is needed.** `L = 0`, `ū = 0`, `e = 1`, `u0 = K = 1`, `E0 = 0`. -/
theorem evidence_must_outgrow_use_needs_hL :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ), 0 < u0 → 0 ≤ E0 → 0 < K → (∀ t, 0 ≤ e t) →
      (∀ t, min u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t) →
      (∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), e i) →
      ¬ Summable (fun t => e t * ubar t) := by
  sorry

/-- **Control for `evidence_must_outgrow_use`: `hK` is needed.** `K = −1`, `ū = 0`, `e = 1`, `u0 = L = 1`, `E0 = 0`:
the bound `1/(1 − (t + 1))` is at most `0`. -/
theorem evidence_must_outgrow_use_needs_hK :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ), 0 < u0 → 0 < L → 0 ≤ E0 → (∀ t, 0 ≤ e t) →
      (∀ t, min u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t) →
      (∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), e i) →
      ¬ Summable (fun t => e t * ubar t) := by
  sorry

/-- **Control for `evidence_must_outgrow_use`: `hbound` is needed.** `ū = 0`, `e = 1`, `u0 = L = K = 1`, `E0 = 0`. -/
theorem evidence_must_outgrow_use_needs_hbound :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ), 0 < u0 → 0 < L → 0 ≤ E0 → 0 < K → (∀ t, 0 ≤ e t) →
      (∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), e i) →
      ¬ Summable (fun t => e t * ubar t) := by
  sorry

/-- **Control for `evidence_must_outgrow_use`: `hunb` is needed.** `e = 0`, `ū = 1`, `u0 = L = K = 1`, `E0 = 0`. -/
theorem evidence_must_outgrow_use_needs_hunb :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ), 0 < u0 → 0 < L → 0 ≤ E0 → 0 < K → (∀ t, 0 ≤ e t) →
      (∀ t, min u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t) →
      ¬ Summable (fun t => e t * ubar t) := by
  sorry

/-- **Control for `quadratic_evidence_summable`: `hxs0` is needed.** `x = 0`, `L = n0 = 1`, `xs t = −(t + 1)`,
`r t = 1/(t + 1)^2`: the terms are `−1/(t + 1)`. -/
theorem quadratic_evidence_summable_needs_hxs0 :
    ¬ ∀ (x L n0 : ℝ) (xs r : ℕ → ℝ), 0 ≤ x → 0 ≤ L → 0 < n0 → (∀ t, xs t ≤ x) → (∀ t, 0 ≤ r t) →
      (∀ t, r t ≤ L / (n0 * ((t : ℝ) + 1) ^ 2)) →
      Summable (fun t => xs t * r t) ∧ ∑' t, xs t * r t ≤ x * L * (Real.pi ^ 2 / 6) / n0 := by
  sorry

/-- **Control for `quadratic_evidence_summable`: `hxs` is needed.** `x = 0`, `L = n0 = 1`, `xs t = t + 1`,
`r t = 1/(t + 1)^2`: the terms are `1/(t + 1)`. -/
theorem quadratic_evidence_summable_needs_hxs :
    ¬ ∀ (x L n0 : ℝ) (xs r : ℕ → ℝ), 0 ≤ x → 0 ≤ L → 0 < n0 → (∀ t, 0 ≤ xs t) → (∀ t, 0 ≤ r t) →
      (∀ t, r t ≤ L / (n0 * ((t : ℝ) + 1) ^ 2)) →
      Summable (fun t => xs t * r t) ∧ ∑' t, xs t * r t ≤ x * L * (Real.pi ^ 2 / 6) / n0 := by
  sorry

/-- **Control for `quadratic_evidence_summable`: `hr0` is needed.** `x = L = n0 = 1`, `xs = 1`, `r t = −1/(t + 1)`. -/
theorem quadratic_evidence_summable_needs_hr0 :
    ¬ ∀ (x L n0 : ℝ) (xs r : ℕ → ℝ), 0 ≤ x → 0 ≤ L → 0 < n0 → (∀ t, 0 ≤ xs t) → (∀ t, xs t ≤ x) →
      (∀ t, r t ≤ L / (n0 * ((t : ℝ) + 1) ^ 2)) →
      Summable (fun t => xs t * r t) ∧ ∑' t, xs t * r t ≤ x * L * (Real.pi ^ 2 / 6) / n0 := by
  sorry

/-- **Control for `quadratic_evidence_summable`: `hr` is needed.** `x = L = n0 = 1`, `xs = 1`, `r t = 1/(t + 1)`. -/
theorem quadratic_evidence_summable_needs_hr :
    ¬ ∀ (x L n0 : ℝ) (xs r : ℕ → ℝ), 0 ≤ x → 0 ≤ L → 0 < n0 → (∀ t, 0 ≤ xs t) → (∀ t, xs t ≤ x) →
      (∀ t, 0 ≤ r t) →
      Summable (fun t => xs t * r t) ∧ ∑' t, xs t * r t ≤ x * L * (Real.pi ^ 2 / 6) / n0 := by
  sorry

/-- **Control for `veto_threshold_exact`: `hf` is needed.** `f x = 1 − |x − 1|`, `c = 1/2`: `f < c` on `[0, 1/2)`
and on `(3/2, ∞)`, which is no interval `[0, t)`. -/
theorem veto_threshold_exact_needs_hf :
    ¬ ∀ (f : ℝ → ℝ), Continuous f → ∀ c : ℝ, f 0 < c → (∃ x, c ≤ f x) →
      ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → (f x < c ↔ x < t) := by
  sorry

/-- **Control for `veto_threshold_exact`: `hc` is needed.** `f x = 1` for `x > 1`, else `0`; `c = 1`: `f < c` on
`[0, 1]`, a closed interval. -/
theorem veto_threshold_exact_needs_hc :
    ¬ ∀ (f : ℝ → ℝ), Monotone f → ∀ c : ℝ, f 0 < c → (∃ x, c ≤ f x) →
      ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → (f x < c ↔ x < t) := by
  sorry

/-- **Control for `veto_threshold_exact`: `h0` is needed.** `f = id`, `c = 0`: no share beats the rival, and no
`t > 0` works. -/
theorem veto_threshold_exact_needs_h0 :
    ¬ ∀ (f : ℝ → ℝ), Monotone f → Continuous f → ∀ c : ℝ, (∃ x, c ≤ f x) →
      ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → (f x < c ↔ x < t) := by
  sorry

/-- **Control for `veto_threshold_exact`: `h1` is needed.** `f = 0`, `c = 1`: every share beats the rival, and no
finite `t` works. -/
theorem veto_threshold_exact_needs_h1 :
    ¬ ∀ (f : ℝ → ℝ), Monotone f → Continuous f → ∀ c : ℝ, f 0 < c →
      ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → (f x < c ↔ x < t) := by
  sorry

/-- **Control for `certified_total_summable`: `he` is needed.** `e = (−1, 0, 0, …)`, `ū = 0`, `u0 = 1`: `0 > −1`. -/
theorem certified_total_summable_needs_he :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 : ℝ), (∀ t, 0 ≤ ubar t) → (∀ t, ubar t ≤ u0) → Summable e →
      Summable (fun t => e t * ubar t) ∧ ∑' t, e t * ubar t ≤ u0 * ∑' t, e t := by
  sorry

/-- **Control for `certified_total_summable`: `hu` is needed.** `e t = (1/2)^t`, `ū t = −2^t`, `u0 = 0`: every term
is `−1`. -/
theorem certified_total_summable_needs_hu :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 : ℝ), (∀ t, 0 ≤ e t) → (∀ t, ubar t ≤ u0) → Summable e →
      Summable (fun t => e t * ubar t) ∧ ∑' t, e t * ubar t ≤ u0 * ∑' t, e t := by
  sorry

/-- **Control for `certified_total_summable`: `hle` is needed.** `e t = (1/2)^t`, `ū t = 2^t`, `u0 = 0`: every term
is `1`. -/
theorem certified_total_summable_needs_hle :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 : ℝ), (∀ t, 0 ≤ e t) → (∀ t, 0 ≤ ubar t) → Summable e →
      Summable (fun t => e t * ubar t) ∧ ∑' t, e t * ubar t ≤ u0 * ∑' t, e t := by
  sorry

/-- **Control for `certified_total_summable`: `hsum` is needed.** `e = ū = u0 = 1`. -/
theorem certified_total_summable_needs_hsum :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 : ℝ), (∀ t, 0 ≤ e t) → (∀ t, 0 ≤ ubar t) → (∀ t, ubar t ≤ u0) →
      Summable (fun t => e t * ubar t) ∧ ∑' t, e t * ubar t ≤ u0 * ∑' t, e t := by
  sorry

/-! ## Boundary cases of Proposition 10.10

At `mγ = 1`, `U = 0`, `s = 0.1`, `ρ = 0.5` and a rival hazard `0.1`, the veto matches the
infinite-review limit, while `0.1 + 0.9·0.5^k` exceeds it for every finite `k`. The first control shows that the
premise of `veto_beats_every_check` is sufficient and not necessary: at that boundary the veto beats every finite
number of authorizers, though it does not beat the floor strictly. `veto_beats_all_k_iff` gives
the exact condition. `no_split` gives a lower bound only; the second control shows that the corner value need not be
reached by any design without endpoint witnesses, and `no_split_attained` adds them. -/

/-- **Control at the boundary of Proposition 10.10(c): beating every finite `k` does not need `hV`.** The instance:
`mγ = 1`, `n u = n uo = 0`, `λ_V = s = 1/10`, `ρ = 1/2`. -/
theorem veto_every_k_without_strict_floor :
    ¬ ∀ (mg nu nuo lamV s ρ : ℝ), 0 < mg → 0 ≤ s → s < 1 → 0 < ρ → ρ < 1 →
      (∀ k : ℕ, lamV * (mg + nuo) < mg * (s + (1 - s) * ρ ^ k) + nu) → lamV * (mg + nuo) < mg * s + nu := by
  sorry

/-- **Proposition 10.10(c), exact form.** With `m γ > 0`, `s < 1` and `0 < ρ < 1`, the veto's refusal beats serving at
the escape chance `s + (1 − s) ρ^k` of every finite number `k` of authorizers exactly when it is at least as safe as
serving at the floor `s` (non-strict). -/
theorem veto_beats_all_k_iff (mg nu nuo lamV s ρ : ℝ) (hmg : 0 < mg) (hs1 : s < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ k : ℕ, lamV * (mg + nuo) < mg * (s + (1 - s) * ρ ^ k) + nu) ↔ lamV * (mg + nuo) ≤ mg * s + nu := by
  sorry

/-- **Control for `no_split` as an equality: endpoint witnesses are needed.** `A = R = id`, the single pair `(1, 1)`,
corner `(0, 0)`: the corner is a lower bound (`no_split` holds), but no design reaches it. -/
theorem no_split_needs_witnesses :
    ¬ ∀ (A R : ℝ → ℝ), Monotone A → Monotone R → ∀ (S : Set (ℝ × ℝ)) (i0 l0 : ℝ), (∀ x ∈ S, i0 ≤ x.1) →
      (∀ x ∈ S, l0 ≤ x.2) → S.Nonempty → ∃ x ∈ S, min (A x.1) (R x.2) ≤ min (A i0) (R l0) := by
  sorry

/-- **Proposition 10.10(b), attained.** If, besides the premises of `no_split`, the pure designs are achievable,
`(i0, lC) ∈ S` (all budget on checks) and `(iV, l0) ∈ S` (all budget on the veto), then the better of the two pure
designs reaches `min (A i0) (R l0)` and is at least as safe as every achievable pair. -/
theorem no_split_attained (A R : ℝ → ℝ) (hA : Monotone A) (hR : Monotone R) (S : Set (ℝ × ℝ)) (i0 l0 lC iV : ℝ)
    (hi : ∀ x ∈ S, i0 ≤ x.1) (hl : ∀ x ∈ S, l0 ≤ x.2) (hC : (i0, lC) ∈ S) (hV : (iV, l0) ∈ S) :
    min (min (A i0) (R lC)) (min (A iV) (R l0)) = min (A i0) (R l0) ∧
      ∀ x ∈ S, min (min (A i0) (R lC)) (min (A iV) (R l0)) ≤ min (A x.1) (R x.2) := by
  sorry

end Veil.InstallControls
