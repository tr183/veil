/-
veil: when restriction is unsafe (V7). PROOFS, 4 December 2026.
The statements are those of statements/Restriction_Statements.lean, word for word.
Restriction `R` (a lower cap, more authorizers, a larger deposit) lowers what honest parties are served through the
bottleneck. A share `φ R` of honest work leaves it for routes it does not reach, where its hazard per unit is `hout`;
the honest work that stays has hazard `hin R` per unit. The adversary does not leave: its harm is the larger of what
it can do through the bottleneck, `ain R`, and what it can do outside it, `aout`, which no setting of the bottleneck
changes. With honest work `Wh > 0`, the total hazard of a round is
`Wh·((1 − φ R)·hin R + φ R·hout) + max (ain R) aout`. `φ` is a free function: no statement here links it to the cap
or to the demand that leaves (`leavers_mono`, `leaving_demand_mono`), so that chain is a reading, not a theorem.
-/
import Mathlib

open scoped BigOperators

namespace Veil

/-- The hazard per unit of honest work when a share `φ` of it leaves for routes of hazard `hout` per unit and the
rest has hazard `h` per unit. -/
def honestHazard (φ h hout : ℝ) : ℝ := (1 - φ) * h + φ * hout

/-- **V7, the identity.** Moving from `(φ₁, h₁)` to `(φ₂, h₂)` (in either direction) changes the hazard per unit of honest work by
`(φ₂ − φ₁)(hout − h₁) − (1 − φ₂)(h₁ − h₂)`: the work that leaves adds the outside's excess over the old inside
hazard, and the work that stays gains the fall of the inside hazard. -/
theorem honestHazard_sub (φ₁ φ₂ h₁ h₂ hout : ℝ) :
    honestHazard φ₂ h₂ hout - honestHazard φ₁ h₁ hout = (φ₂ - φ₁) * (hout - h₁) - (1 - φ₂) * (h₁ - h₂) := by
  unfold honestHazard
  ring

/-- **V7, when tightening raises the hazard.** The hazard per unit of honest work rises from `(φ₁, h₁)` to
`(φ₂, h₂)` exactly when `(1 − φ₂)(h₁ − h₂) < (φ₂ − φ₁)(hout − h₁)`. -/
theorem tightening_raises_iff (φ₁ φ₂ h₁ h₂ hout : ℝ) :
    honestHazard φ₁ h₁ hout < honestHazard φ₂ h₂ hout ↔ (1 - φ₂) * (h₁ - h₂) < (φ₂ - φ₁) * (hout - h₁) := by
  rw [← sub_pos, honestHazard_sub, sub_pos]

/-- **V7, who leaves.** A party with demand `dem p`, served `min (dem p) θ` under the common cap `θ`, leaves when
that falls below its outside option `o p`. Lowering the cap from `θ₁` to `θ₂ ≤ θ₁` only adds leavers. -/
theorem leavers_mono {ι : Type*} [Fintype ι] (dem o : ι → ℝ) (θ₁ θ₂ : ℝ) (hθ : θ₂ ≤ θ₁) :
    Finset.univ.filter (fun p => min (dem p) θ₁ < o p) ⊆ Finset.univ.filter (fun p => min (dem p) θ₂ < o p) := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact lt_of_le_of_lt (min_le_min_left (dem p) hθ) hp

/-- **V7, the demand that leaves does not fall.** With demands `dem p ≥ 0`, lowering the cap from `θ₁` to
`θ₂ ≤ θ₁` does not lower the honest demand that leaves. -/
theorem leaving_demand_mono {ι : Type*} [Fintype ι] (dem o : ι → ℝ) (θ₁ θ₂ : ℝ) (hdem : ∀ p, 0 ≤ dem p)
    (hθ : θ₂ ≤ θ₁) :
    ∑ p ∈ Finset.univ.filter (fun p => min (dem p) θ₁ < o p), dem p ≤
      ∑ p ∈ Finset.univ.filter (fun p => min (dem p) θ₂ < o p), dem p := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (leavers_mono dem o θ₁ θ₂ hθ) (fun p _ _ => hdem p)

/-- **V7, the adversary's term stops falling.** If the adversary's harm through the bottleneck, `ain`, does not
rise with restriction and is at most its harm outside, `aout`, at `R₀`, then at every `R ≥ R₀` its harm is
`aout`. -/
theorem adversary_flat (ain : ℝ → ℝ) (aout R₀ : ℝ) (hmono : Antitone ain) (h0 : ain R₀ ≤ aout) (R : ℝ)
    (hR : R₀ ≤ R) :
    max (ain R) aout = aout := by
  exact max_eq_right ((hmono hR).trans h0)

/-- **V7, over-restriction.** Past `R₀`, moving from `R₁` to `R₂` (in either order) raises the total hazard of a round exactly
when `(1 − φ R₂)(hin R₁ − hin R₂) < (φ R₂ − φ R₁)(hout − hin R₁)`, for honest work `Wh > 0`. -/
theorem over_restriction_iff (φ hin ain : ℝ → ℝ) (hout aout Wh R₀ R₁ R₂ : ℝ) (hWh : 0 < Wh)
    (hmono : Antitone ain) (h0 : ain R₀ ≤ aout) (h01 : R₀ ≤ R₁) (h02 : R₀ ≤ R₂) :
    Wh * honestHazard (φ R₁) (hin R₁) hout + max (ain R₁) aout <
        Wh * honestHazard (φ R₂) (hin R₂) hout + max (ain R₂) aout ↔
      (1 - φ R₂) * (hin R₁ - hin R₂) < (φ R₂ - φ R₁) * (hout - hin R₁) := by
  rw [adversary_flat ain aout R₀ hmono h0 R₁ h01, adversary_flat ain aout R₀ hmono h0 R₂ h02,
    add_lt_add_iff_right, ← tightening_raises_iff]
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left h hWh.le
  · intro h
    exact mul_lt_mul_of_pos_left h hWh

/-- **V7, the marginal rate.** If `φ` and `hin` have derivatives `φ'` and `h'` at `R`, the hazard per unit of honest
work has derivative `φ'(hout − hin R) + (1 − φ R) h'` at `R`. -/
theorem honestHazard_hasDerivAt (φ hin : ℝ → ℝ) (φ' h' hout R : ℝ) (hφ : HasDerivAt φ φ' R)
    (hh : HasDerivAt hin h' R) :
    HasDerivAt (fun r => honestHazard (φ r) (hin r) hout) (φ' * (hout - hin R) + (1 - φ R) * h') R := by
  have a := (hφ.const_sub 1).mul hh
  have b := hφ.mul_const hout
  have c := a.add b
  unfold honestHazard
  convert c using 1
  ring

/-- **V7, an interior optimum.** At a local minimum `R` of the hazard per unit of honest work (a necessary condition
only; it holds at a local maximum too), where `φ` and `hin`
have derivatives `φ'` and `h'`, what the leaving work adds equals what the staying work gains:
`φ'(hout − hin R) = −(1 − φ R) h'`. -/
theorem interior_optimum (φ hin : ℝ → ℝ) (φ' h' hout R : ℝ) (hφ : HasDerivAt φ φ' R) (hh : HasDerivAt hin h' R)
    (hmin : IsLocalMin (fun r => honestHazard (φ r) (hin r) hout) R) :
    φ' * (hout - hin R) = -((1 - φ R) * h') := by
  have hd := honestHazard_hasDerivAt φ hin φ' h' hout R hφ hh
  have := hmin.hasDerivAt_eq_zero hd
  linarith

end Veil
