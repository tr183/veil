/-
veil: release 52, negative controls for `Veil.AdviseScale` (Propositions 10.32 and 10.34). PROOFS, 9 December 2026.
The statements are those of statements/AdviseScaleControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.AdviseScale

/-!
# Veil.AdviseScaleControls: negative controls for `Veil.AdviseScale`

Each control drops one premise and shows what goes wrong on a stated example: a route that is not monotone (a weight
below zero) breaks the gain cut, and with it the relaxation; a cut point above the top of a term's staircase makes
the steps add up to less than the drop; and a level that is not monotone on keys makes the block built one safeguard
at a time lose an option of the all-at-once build. `examples/advise.py scale` runs the last one in the engine.
-/

open Finset

namespace Veil.AdviseScaleControls

open Veil.AdviseScale

/-- **A route that is not monotone breaks the gain cut.** One term; the route `f x = −x` (weight `−1`, `A` the term,
`B` empty) decreases in it. At `g = 0` the cut claims `f ≥ 0` at every point of `[0, 1]`, since the term is never
below `g`; at `x = 1`, `f = −1`. -/
theorem gain_cut_needs_monotone :
    ¬ (prodRoute (-1) ({()} : Finset Unit) ∅ (fun _ => 0)
        - ∑ i ∈ ({()} : Finset Unit), slopeA (-1) {()} ∅ (fun _ => 0) i * max ((0 : ℝ) - 1) 0
        - ∑ j ∈ (∅ : Finset Unit), slopeB (-1) {()} ∅ (fun _ => 0) (fun _ => 0) j * max ((0 : ℝ) - 1) 0
        ≤ prodRoute (-1) ({()} : Finset Unit) ∅ (fun _ => 1)) := by
  norm_num [prodRoute, eitherOf, slopeA, slopeB, max_def]

/-- (helper) The staircase of the controls: a term at `1` without safeguards, `0` with one. -/
noncomputable def ctlA : Unit → ℕ → ℝ := fun _ k => if k = 0 then 1 else 0

/-- **Without monotone routes the program is not a relaxation.** The same route, `f x = −x`, on the staircase
`1 > 0`, with the cut at `g = 0`: every point of the program that meets the cut has `F ≥ 0`, so `0` is a lower bound
on the program; yet the configuration at the value `1` has the bound `−1`, below it. -/
theorem master_needs_monotone :
    (∀ F : ℝ, prodRoute (-1) ({()} : Finset Unit) ∅ (fun _ => 0)
        - ∑ t, ∑ k ∈ range 1, cutCoef (-1) {()} ∅ (fun _ => 0) (fun _ => 0) ctlA t k
            * (if ctlA t 0 ≤ ctlA t (k + 1) then 1 else 0) ≤ F → 0 ≤ F) ∧
      prodRoute (-1) ({()} : Finset Unit) ∅ (fun t => ctlA t 0) < 0 := by
  constructor
  · intro F hF
    simpa [prodRoute, eitherOf, cutCoef, Veil.AdviseScale.slope, slopeA, slopeB, ctlA] using hF
  · norm_num [prodRoute, eitherOf, ctlA]

/-- **A cut point above the staircase's top undercounts the drop.** On the staircase `1 > 0`, at the value `0`, from
`g = 2` (above the top, `1`): the one step adds up to `1`, but the drop from `g` is `2`, so a cut at such a point
would claim less than the route's fall and exclude configurations. -/
theorem staircase_needs_top :
    ∑ k ∈ range 1, (if ctlA () (k + 1) < 2 then min (ctlA () k) 2 - ctlA () (k + 1) else 0)
        * (if ctlA () 1 ≤ ctlA () (k + 1) then 1 else 0) = 1 ∧ max ((2 : ℝ) - ctlA () 1) 0 = 2 := by
  norm_num [ctlA, min_def, max_def]

/-- (helper) Two options of a block, as keys (cost, effect): cost `0` with the effect `1`, and cost `1` with the
effect `2`. -/
def ctlS : Finset (ℤ × ℤ) := {(0, 1), (1, 2)}

/-- (helper) A level that costs `1` and turns the effect `e` into `−e`: the joint term as a product with a part
`−1`. -/
def ctlF : ℤ × ℤ → ℤ × ℤ := fun x => (x.1 + 1, -x.2)

/-- **A level that is not monotone breaks the build one safeguard at a time.** The option (cost `1`, effect `2`) is
beaten by (cost `0`, effect `1`), so it is not kept; but under the level that turns `e` into `−e` it becomes (cost
`2`, effect `−2`), which nothing beats among all the combinations. Built one safeguard at a time, the block never has
it: the advice `examples/advise.py scale` shows lost (bound `0` at cost `2`). -/
theorem front_extend_needs_monotone :
    ¬ Monotone ctlF ∧ ((2, -2) : ℤ × ℤ) ∈ keep (grow ctlS {ctlF}) ∧
      ((2, -2) : ℤ × ℤ) ∉ keep (grow (keep ctlS) {ctlF}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h01 := h (show ((0 : ℤ), (1 : ℤ)) ≤ (1, 2) by simp [Prod.mk_le_mk])
    simp [ctlF, Prod.mk_le_mk] at h01
  · rw [mem_keep]
    constructor
    · simp [grow, ctlS, ctlF]
    · intro y hy hyx
      simp [grow, ctlS, ctlF] at hy
      rcases hy with rfl | rfl
      · simp [Prod.mk_le_mk] at hyx
      · exact le_refl _
  · intro h
    have hk : keep ctlS ⊆ {((0 : ℤ), (1 : ℤ))} := by
      intro x hx
      rw [mem_keep] at hx
      obtain ⟨hxS, hmin⟩ := hx
      simp only [ctlS, mem_insert, mem_singleton] at hxS ⊢
      rcases hxS with rfl | rfl
      · rfl
      · exfalso
        have h12 := hmin (0, 1) (by simp [ctlS]) (by simp [Prod.mk_le_mk])
        simp [Prod.mk_le_mk] at h12
    have hg := grow_subset {ctlF} hk (keep_subset _ h)
    simp [grow, ctlF] at hg

/-- **A route that falls in a part breaks the dynamic program's step.** Two parts, each with one choice of cost `0`
and value `0`, combined by `φ a c = −a`, which falls in the first part's value; budget `0`, and the value `−1`. The
split form of `read_once_split` reaches `−1` (a budget of `0` for each part, with `u₁ = 1 ≥ 0` and `u₂ = 0`), but
the one configuration has `φ 0 0 = 0 > −1`. -/
theorem read_once_needs_monotone :
    (∃ b₁ b₂ u₁ u₂ : ℝ, b₁ + b₂ ≤ 0 ∧ -u₁ ≤ -1 ∧ (∃ _c₁ : Unit, (0 : ℝ) ≤ b₁ ∧ (0 : ℝ) ≤ u₁) ∧
        (∃ _c₂ : Unit, (0 : ℝ) ≤ b₂ ∧ (0 : ℝ) ≤ u₂)) ∧
      ¬ ∃ _c₁ _c₂ : Unit, (0 : ℝ) + 0 ≤ 0 ∧ -(0 : ℝ) ≤ -1 := by
  refine ⟨⟨0, 0, 1, 0, by norm_num, by norm_num, ⟨(), le_rfl, by norm_num⟩, ⟨(), le_rfl, le_rfl⟩⟩, ?_⟩
  rintro ⟨_, _, _, h⟩
  norm_num at h

end Veil.AdviseScaleControls
