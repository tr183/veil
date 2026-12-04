/-
veil: Sections 5, 13 and 14: claims on effects, records, seats and service. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Effects_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Built against mathlib v4.36.0 and the modules `Veil.Ledger`, `Veil.Gate`, `Veil.TopSum`, `Veil.Bottleneck` and
`Veil.Viability`.
Contents. Section 5: Corollary 5.1 on the bottleneck's information (its first form; `Veil.Measured` states the second);
cover averaged over what the bottleneck cannot see; the charge for removal's lives; switching between stable rules; the
plan's worst case as an allowance; the reservation numbers. Section 13: what the record omits; requalification on a
calendar; no least reservation; rights that pass only downward; marks that follow routes; a captured layer; Proposition
13.5 (what a change of control carries); seats rebuilt before they fail; the worked numbers of offers, succession and
the bottleneck's counts. Section 14: a reporting channel's rate; the steps of the escape bound; Proposition 14.5 (check
and effect in one step); the worked numbers of order of service and of the defenses. The blind read changed one
statement: `rebuilt_seat_le` gains the premise `0 ≤ p`, without which it is false.
-/
import Veil.Viability
import Veil.Gate
import Veil.TopSum

open scoped BigOperators ENNReal NNReal

noncomputable section

open Classical

namespace Veil.Effects

open Veil.Viability

/-! ## Section 5 -/

/-- The chance of the history `h` under `P` (newest outcome first, as in `Veil.harmWithin`): the product of the law
along it. -/
def pathWeight {α : Type} [Fintype α] (P : Process α) : List α → ℝ
  | [] => 1
  | x :: h => pathWeight P h * P.law h x

/-- `fiberSum obs f hy`: the sum of `f` over the world's histories whose observed history is `hy`, when the
bottleneck sees `obs x` of each outcome `x`. -/
def fiberSum {α β : Type} [Fintype α] (obs : α → β) : (List α → ℝ) → List β → ℝ
  | f, [] => f []
  | f, y :: hy => fiberSum obs (fun hx => ∑ x ∈ Finset.univ.filter (fun x => obs x = y), f (x :: hx)) hy

/-- (helper) The chance of a history is nonnegative. -/
theorem pathWeight_nonneg {α : Type} [Fintype α] (P : Process α) : ∀ h : List α, 0 ≤ pathWeight P h := by
  intro h
  induction h with
  | nil =>
    show (0 : ℝ) ≤ 1
    norm_num
  | cons x h ih =>
    show 0 ≤ pathWeight P h * P.law h x
    exact mul_nonneg ih (P.nonneg h x)

/-- (helper) The chance of a harm in the next round is nonnegative. -/
theorem harmNext_nonneg {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (h : List α) :
    0 ≤ harmNext P harm h := by
  unfold harmNext
  exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)

/-- (helper) `fiberSum` at an observed history one round longer, unfolded. -/
theorem fiberSum_cons {α β : Type} [Fintype α] (obs : α → β) (f : List α → ℝ) (y : β) (hy : List β) :
    fiberSum obs f (y :: hy) =
      fiberSum obs (fun hx => ∑ x ∈ Finset.univ.filter (fun x => obs x = y), f (x :: hx)) hy := by
  rfl

/-- (helper) `fiberSum` depends only on the values at the histories behind the observed one. -/
theorem fiberSum_congr {α β : Type} [Fintype α] (obs : α → β) :
    ∀ (hy : List β) (f g : List α → ℝ), (∀ hx, hx.map obs = hy → f hx = g hx) →
      fiberSum obs f hy = fiberSum obs g hy := by
  intro hy
  induction hy with
  | nil =>
    intro f g h
    exact h [] rfl
  | cons y hy ih =>
    intro f g h
    rw [fiberSum_cons, fiberSum_cons]
    refine ih _ _ fun hx hhx => ?_
    refine Finset.sum_congr rfl fun x hx' => ?_
    have hxy : obs x = y := (Finset.mem_filter.mp hx').2
    exact h (x :: hx) (by rw [List.map_cons, hxy, hhx])

/-- (helper) `fiberSum` is monotone in the values at the histories behind the observed one. -/
theorem fiberSum_mono {α β : Type} [Fintype α] (obs : α → β) :
    ∀ (hy : List β) (f g : List α → ℝ), (∀ hx, hx.map obs = hy → f hx ≤ g hx) →
      fiberSum obs f hy ≤ fiberSum obs g hy := by
  intro hy
  induction hy with
  | nil =>
    intro f g h
    exact h [] rfl
  | cons y hy ih =>
    intro f g h
    rw [fiberSum_cons, fiberSum_cons]
    refine ih _ _ fun hx hhx => ?_
    refine Finset.sum_le_sum fun x hx' => ?_
    have hxy : obs x = y := (Finset.mem_filter.mp hx').2
    exact h (x :: hx) (by rw [List.map_cons, hxy, hhx])

/-- (helper) `fiberSum` of the zero function is zero. -/
theorem fiberSum_zero {α β : Type} [Fintype α] (obs : α → β) (hy : List β) :
    fiberSum obs (fun _ => (0 : ℝ)) hy = 0 := by
  induction hy with
  | nil => rfl
  | cons y hy ih =>
    rw [fiberSum_cons]
    simpa using ih

/-- (helper) `fiberSum` of a function that is nonnegative behind the observed history is nonnegative. -/
theorem fiberSum_nonneg {α β : Type} [Fintype α] (obs : α → β) (hy : List β) (f : List α → ℝ)
    (h : ∀ hx, hx.map obs = hy → 0 ≤ f hx) : 0 ≤ fiberSum obs f hy := by
  have h1 := fiberSum_mono obs hy (fun _ => 0) f h
  rwa [fiberSum_zero] at h1

/-- (helper) `fiberSum` passes through a finite sum. -/
theorem fiberSum_sum {α β ι : Type} [Fintype α] (obs : α → β) (s : Finset ι) :
    ∀ (hy : List β) (f : ι → List α → ℝ),
      fiberSum obs (fun hx => ∑ i ∈ s, f i hx) hy = ∑ i ∈ s, fiberSum obs (f i) hy := by
  intro hy
  induction hy with
  | nil =>
    intro f
    rfl
  | cons y hy ih =>
    intro f
    rw [fiberSum_cons]
    refine (fiberSum_congr obs hy _ _ fun hx _ => ?_).trans
      ((ih fun i hx => ∑ x ∈ Finset.univ.filter (fun x => obs x = y), f i (x :: hx)).trans ?_)
    · exact Finset.sum_comm
    · rfl

/-- (helper) The sum of `f` over the histories one round longer, split by what the bottleneck sees of the new
round. -/
theorem fiberSum_step {α β : Type} [Fintype α] [Fintype β] (P : Process α) (obs : α → β) (φ : List α → α → ℝ)
    (hy : List β) :
    fiberSum obs (fun hx => pathWeight P hx * ∑ x, P.law hx x * φ hx x) hy =
      ∑ y, fiberSum obs
        (fun hx => ∑ x ∈ Finset.univ.filter (fun x => obs x = y), pathWeight P (x :: hx) * φ hx x) hy := by
  refine (fiberSum_congr obs hy _ _ fun hx _ => ?_).trans
    (fiberSum_sum obs Finset.univ hy
      fun y hx => ∑ x ∈ Finset.univ.filter (fun x => obs x = y), pathWeight P (x :: hx) * φ hx x)
  show pathWeight P hx * ∑ x, P.law hx x * φ hx x =
    ∑ y, ∑ x ∈ Finset.univ.filter (fun x => obs x = y), pathWeight P (x :: hx) * φ hx x
  rw [Finset.mul_sum]
  refine ((Finset.sum_fiberwise Finset.univ obs fun x => pathWeight P hx * (P.law hx x * φ hx x)).symm).trans ?_
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  show pathWeight P hx * (P.law hx x * φ hx x) = pathWeight P hx * P.law hx x * φ hx x
  ring

/-- (helper) A sum over the outcomes seen as `y`, of values that agree behind the observed history with a function of
the longer history, is that function's `fiberSum` at the longer observed history. -/
theorem fiberSum_cons_congr {α β : Type} [Fintype α] (obs : α → β) (y : β) (hy : List β) (F : List α → α → ℝ)
    (g : List α → ℝ) (h : ∀ hx x, hx.map obs = hy → obs x = y → F hx x = g (x :: hx)) :
    fiberSum obs (fun hx => ∑ x ∈ Finset.univ.filter (fun x => obs x = y), F hx x) hy = fiberSum obs g (y :: hy) := by
  rw [fiberSum_cons]
  refine fiberSum_congr obs hy _ _ fun hx hhx => ?_
  refine Finset.sum_congr rfl fun x hx' => ?_
  exact h hx x hhx (Finset.mem_filter.mp hx').2

/-- (helper) The chance of an observed history is the sum of the chances of its one-round extensions. -/
theorem fiberWeight_split {α β : Type} [Fintype α] [Fintype β] (P : Process α) (obs : α → β) (hy : List β) :
    fiberSum obs (pathWeight P) hy = ∑ y, fiberSum obs (pathWeight P) (y :: hy) := by
  have h := fiberSum_step P obs (fun _ _ => (1 : ℝ)) hy
  have e1 : fiberSum obs (fun hx => pathWeight P hx * ∑ x, P.law hx x * (1 : ℝ)) hy =
      fiberSum obs (pathWeight P) hy := by
    refine fiberSum_congr obs hy _ _ fun hx _ => ?_
    show pathWeight P hx * ∑ x, P.law hx x * (1 : ℝ) = pathWeight P hx
    simp only [mul_one]
    rw [P.total, mul_one]
  rw [e1] at h
  rw [h]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact fiberSum_cons_congr obs y hy _ _ fun hx x _ _ => mul_one _

/-- (helper) The step of the ledger's induction for one observed outcome, in numbers: `Wy` the chance of the longer
observed history, `Fh` and `Ff` the harm and failure chances behind it, `r` what remains after the debit. -/
theorem ledger_step_num (hb gb : Prop) [Decidable hb] [Decidable gb] (Wy Fh Ff r : ℝ) (hW : 0 ≤ Wy) (hF : 0 ≤ Ff)
    (hH : Fh ≤ Wy) (hr : 0 ≤ r) (hih : gb → Fh ≤ Ff + r * Wy) :
    (if hb then Wy else Fh) ≤ (if hb then Wy else 0) + (if gb then Ff else Wy) + r * Wy := by
  have h0 := mul_nonneg hr hW
  by_cases h1 : hb
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : gb
    · rw [if_pos h2]
      linarith
    · rw [if_neg h2]
      linarith
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : gb
    · rw [if_pos h2]
      linarith [hih h2]
    · rw [if_neg h2]
      linarith

/-- (helper) Theorem 1 summed over the world's histories behind each observed history: at every observed history
where the certificates hold, the chance of that history and a harm within `n` rounds is at most the chance of that
history and a failure within them, plus what remains of the allowance times the chance of that history. -/
theorem ledger_observed_fiber {α β : Type} [Fintype α] [Fintype β] (P : Process α) (obs : α → β)
    (harmY : List β → β → Bool) (GY : List β → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ hy, 0 < fiberSum obs (pathWeight P) hy → GY hy = true →
      fiberSum obs (fun hx => pathWeight P hx * harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy ≤
        a hy * fiberSum obs (pathWeight P) hy)
    (hspend : ∀ hy, 0 < fiberSum obs (pathWeight P) hy → GY hy = true → a hy ≤ remaining L₀ a hy) :
    ∀ (n : ℕ) (hy : List β), GY hy = true →
      fiberSum obs (fun hx => pathWeight P hx * harmWithin P (fun h x => harmY (h.map obs) (obs x)) n hx) hy ≤
        fiberSum obs (fun hx => pathWeight P hx * failWithin P (fun h => GY (h.map obs)) n hx) hy +
          remaining L₀ a hy * fiberSum obs (pathWeight P) hy := by
  intro n
  induction n with
  | zero =>
    intro hy hGy
    have hW0 := fiberSum_nonneg obs hy (pathWeight P) (fun hx _ => pathWeight_nonneg P hx)
    have hL : fiberSum obs
        (fun hx => pathWeight P hx * harmWithin P (fun h x => harmY (h.map obs) (obs x)) 0 hx) hy = 0 :=
      (fiberSum_congr obs hy _ (fun _ => 0) fun hx _ => by simp [harmWithin]).trans (fiberSum_zero obs hy)
    have hF : 0 ≤ fiberSum obs (fun hx => pathWeight P hx * failWithin P (fun h => GY (h.map obs)) 0 hx) hy :=
      fiberSum_nonneg obs hy _ fun hx _ => mul_nonneg (pathWeight_nonneg P hx) (failWithin_nonneg P _ 0 hx)
    rw [hL]
    rcases hW0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, add_zero]
      exact hF
    · have hc := hcover hy hpos hGy
      have hs := hspend hy hpos hGy
      have hN : 0 ≤ fiberSum obs
          (fun hx => pathWeight P hx * harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy :=
        fiberSum_nonneg obs hy _ fun hx _ => mul_nonneg (pathWeight_nonneg P hx) (harmNext_nonneg P _ hx)
      have ha : 0 ≤ a hy := nonneg_of_mul_nonneg_left (le_trans hN hc) hpos
      have hm := mul_nonneg (le_trans ha hs) hW0
      linarith
  | succ n ih =>
    intro hy hGy
    have hW0 := fiberSum_nonneg obs hy (pathWeight P) (fun hx _ => pathWeight_nonneg P hx)
    have hF : 0 ≤ fiberSum obs
        (fun hx => pathWeight P hx * failWithin P (fun h => GY (h.map obs)) (n + 1) hx) hy :=
      fiberSum_nonneg obs hy _ fun hx _ => mul_nonneg (pathWeight_nonneg P hx) (failWithin_nonneg P _ (n + 1) hx)
    rcases hW0.eq_or_lt with h0 | hpos
    · have hle : fiberSum obs
          (fun hx => pathWeight P hx * harmWithin P (fun h x => harmY (h.map obs) (obs x)) (n + 1) hx) hy ≤
          fiberSum obs (pathWeight P) hy :=
        fiberSum_mono obs hy _ _ fun hx _ =>
          mul_le_of_le_one_right (pathWeight_nonneg P hx) (harmWithin_le_one P _ (n + 1) hx)
      rw [← h0] at hle ⊢
      linarith
    · have hc := hcover hy hpos hGy
      have hs := hspend hy hpos hGy
      have hrem : 0 ≤ remaining L₀ a hy - a hy := by linarith
      have eH : fiberSum obs
          (fun hx => pathWeight P hx * harmWithin P (fun h x => harmY (h.map obs) (obs x)) (n + 1) hx) hy =
          ∑ y, (if harmY hy y = true then fiberSum obs (pathWeight P) (y :: hy) else
            fiberSum obs (fun hx => pathWeight P hx * harmWithin P (fun h x => harmY (h.map obs) (obs x)) n hx)
              (y :: hy)) := by
        refine (fiberSum_step P obs (fun hx x => if harmY (hx.map obs) (obs x) = true then 1 else
          harmWithin P (fun h x => harmY (h.map obs) (obs x)) n (x :: hx)) hy).trans ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hh : harmY hy y = true
        · rw [if_pos hh]
          refine fiberSum_cons_congr obs y hy _ _ fun hx x hhx hxy => ?_
          beta_reduce
          rw [hhx, hxy, if_pos hh, mul_one]
        · rw [if_neg hh]
          refine fiberSum_cons_congr obs y hy _ _ fun hx x hhx hxy => ?_
          beta_reduce
          rw [hhx, hxy, if_neg hh]
      have eF : fiberSum obs
          (fun hx => pathWeight P hx * failWithin P (fun h => GY (h.map obs)) (n + 1) hx) hy =
          ∑ y, (if GY (y :: hy) = true then
            fiberSum obs (fun hx => pathWeight P hx * failWithin P (fun h => GY (h.map obs)) n hx) (y :: hy) else
            fiberSum obs (pathWeight P) (y :: hy)) := by
        refine (fiberSum_step P obs (fun hx x => if GY ((x :: hx).map obs) = true then
          failWithin P (fun h => GY (h.map obs)) n (x :: hx) else 1) hy).trans ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hg : GY (y :: hy) = true
        · rw [if_pos hg]
          refine fiberSum_cons_congr obs y hy _ _ fun hx x hhx hxy => ?_
          beta_reduce
          rw [List.map_cons, hhx, hxy, if_pos hg]
        · rw [if_neg hg]
          refine fiberSum_cons_congr obs y hy _ _ fun hx x hhx hxy => ?_
          beta_reduce
          rw [List.map_cons, hhx, hxy, if_neg hg, mul_one]
      have eN : fiberSum obs
          (fun hx => pathWeight P hx * harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy =
          ∑ y, (if harmY hy y = true then fiberSum obs (pathWeight P) (y :: hy) else 0) := by
        refine (fiberSum_step P obs (fun hx x => if harmY (hx.map obs) (obs x) = true then 1 else 0) hy).trans ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hh : harmY hy y = true
        · rw [if_pos hh]
          refine fiberSum_cons_congr obs y hy _ _ fun hx x hhx hxy => ?_
          beta_reduce
          rw [hhx, hxy, if_pos hh, mul_one]
        · rw [if_neg hh]
          refine (fiberSum_cons_congr obs y hy _ (fun _ => 0) fun hx x hhx hxy => ?_).trans
            (fiberSum_zero obs (y :: hy))
          beta_reduce
          rw [hhx, hxy, if_neg hh, mul_zero]
      have eW := fiberWeight_split P obs hy
      have key : ∀ y : β,
          (if harmY hy y = true then fiberSum obs (pathWeight P) (y :: hy) else
            fiberSum obs (fun hx => pathWeight P hx * harmWithin P (fun h x => harmY (h.map obs) (obs x)) n hx)
              (y :: hy)) ≤
          (if harmY hy y = true then fiberSum obs (pathWeight P) (y :: hy) else 0) +
          (if GY (y :: hy) = true then
            fiberSum obs (fun hx => pathWeight P hx * failWithin P (fun h => GY (h.map obs)) n hx) (y :: hy) else
            fiberSum obs (pathWeight P) (y :: hy)) +
          (remaining L₀ a hy - a hy) * fiberSum obs (pathWeight P) (y :: hy) := by
        intro y
        refine ledger_step_num _ _ _ _ _ _
          (fiberSum_nonneg obs (y :: hy) (pathWeight P) (fun hx _ => pathWeight_nonneg P hx))
          (fiberSum_nonneg obs (y :: hy) _ fun hx _ =>
            mul_nonneg (pathWeight_nonneg P hx) (failWithin_nonneg P _ n hx))
          (fiberSum_mono obs (y :: hy) _ _ fun hx _ =>
            mul_le_of_le_one_right (pathWeight_nonneg P hx) (harmWithin_le_one P _ n hx))
          hrem (fun hg => ih (y :: hy) hg)
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset β)) fun y _ => key y
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← eH, ← eN, ← eF, ← eW] at hsum
      linarith

/-- **Corollary 5.1 (the ledger on the bottleneck's information).** The world runs the process `P` on finitely many
outcomes, and the bottleneck sees `obs x` of each outcome `x`, finitely many values that include whether the round
brought a severe harm and whether the certificates still hold; so harm (`harmY`) and the certificate event (`GY`)
are functions of what it sees. Let the allotments `a` be functions of the observed history. Suppose that at every
observed history of positive chance at which the certificates hold, the chance of a harm in the next round given that
history is at most its allotment (written without division: the chance of the history and a harm next is at most `a`
times the chance of the history), and spend holds there. Then the conclusion of Theorem 1 holds for the world: the
chance of a harm within `T` rounds is at most the chance that the certificates fail within them plus `L₀`. -/
theorem ledger_observed {α β : Type} [Fintype α] [Fintype β] (P : Process α) (obs : α → β)
    (harmY : List β → β → Bool) (GY : List β → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ hy, 0 < fiberSum obs (pathWeight P) hy → GY hy = true →
      fiberSum obs (fun hx => pathWeight P hx * harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy ≤
        a hy * fiberSum obs (pathWeight P) hy)
    (hspend : ∀ hy, 0 < fiberSum obs (pathWeight P) hy → GY hy = true → a hy ≤ remaining L₀ a hy)
    (hG : GY [] = true) (T : ℕ) :
    harmWithin P (fun h x => harmY (h.map obs) (obs x)) T [] ≤
      failWithin P (fun h => GY (h.map obs)) T [] + L₀ := by
  have h := ledger_observed_fiber P obs harmY GY L₀ a hcover hspend T [] hG
  have e1 : ∀ f : List α → ℝ, fiberSum obs f [] = f [] := fun _ => rfl
  have e2 : pathWeight P [] = 1 := rfl
  have e3 : remaining L₀ a [] = L₀ := rfl
  rw [e1, e1, e1, e2, e3, one_mul, one_mul, mul_one] at h
  exact h

/-- **Cover read through the bottleneck's eyes (Section 5, after Corollary 5.1).** Let the states that the bottleneck
cannot tell apart, given what it has seen, have chances `w k ≥ 0`, and in state `k` let premise (H) hold: the chance
of a harm through the bottleneck is at most `γ·Top_m(e)·ι k + Σ_p u k p·e p`, with the exposures `e`, the bottleneck's
own choice, the same in every state. Then the chance of a harm given what it has seen is at most `γ·Top_m(e)` times
the escape chance averaged over those states, plus `Σ_p ū_p·e_p` with each hazard averaged the same way. -/
theorem cover_averaged {κ ρ : Type} [Fintype κ] [Fintype ρ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (γ : ℝ) (m : ℕ)
    (e : ρ → ℝ) (esc : κ → ℝ) (u : κ → ρ → ℝ) (harm : κ → ℝ)
    (hH : ∀ k, harm k ≤ γ * topSum m e * esc k + ∑ p, u k p * e p) :
    ∑ k, w k * harm k ≤ γ * topSum m e * (∑ k, w k * esc k) + ∑ p, (∑ k, w k * u k p) * e p := by
  calc ∑ k, w k * harm k ≤ ∑ k, w k * (γ * topSum m e * esc k + ∑ p, u k p * e p) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hH k) (hw k)
    _ = γ * topSum m e * (∑ k, w k * esc k) + ∑ p, (∑ k, w k * u k p) * e p := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
          ring

/-- The largest of `b 0, …, b t`. -/
def runMax (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | t + 1 => max (runMax b t) (b (t + 1))

/-- What removal's deliberate term has been debited by round `t` (Section 5, "The allotments are adaptive"), with
`ℓ t` the lives the adversary can still lose in round `t` and `b t` the bound `η/(η + κ)` in force then. Round `0`
debits every life at `b 0`; each later round debits the remaining lives again for the rise of the bound above the
largest value already charged, and nothing when the bound falls or returns to a value already charged. -/
def lifeCharge (ℓ b : ℕ → ℝ) : ℕ → ℝ
  | 0 => ℓ 0 * b 0
  | t + 1 => lifeCharge ℓ b t + ℓ (t + 1) * (runMax b (t + 1) - runMax b t)

/-- **Each life is charged the largest bound it lived under (Section 5).** The charge for removal by round `t` is
the remaining lives at the largest bound so far, plus, for every round `s < t`, the lives lost after it
(`ℓ s − ℓ (s + 1)`) at the largest bound up to `s`. -/
theorem lifeCharge_eq (ℓ b : ℕ → ℝ) (t : ℕ) :
    lifeCharge ℓ b t = ℓ t * runMax b t + ∑ s ∈ Finset.range t, (ℓ s - ℓ (s + 1)) * runMax b s := by
  induction t with
  | zero => simp [lifeCharge, runMax]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    show lifeCharge ℓ b t + ℓ (t + 1) * (runMax b (t + 1) - runMax b t) = _
    rw [ih]
    ring

/-- **A fall is never credited back (Section 5).** With the lives counted nonnegative, the charge for removal never
falls, whatever the bound does. -/
theorem lifeCharge_mono (ℓ b : ℕ → ℝ) (hℓ : ∀ t, 0 ≤ ℓ t) : Monotone (lifeCharge ℓ b) := by
  refine monotone_nat_of_le_succ fun t => ?_
  show lifeCharge ℓ b t ≤ lifeCharge ℓ b t + ℓ (t + 1) * (runMax b (t + 1) - runMax b t)
  have h1 : runMax b t ≤ runMax b (t + 1) := by
    show runMax b t ≤ max (runMax b t) (b (t + 1))
    exact le_max_left _ _
  have h2 := mul_nonneg (hℓ (t + 1)) (sub_nonneg.mpr h1)
  linarith

/-- (helper) The spectrum of a two-by-two complex matrix: the roots of its characteristic polynomial. -/
theorem spectrum_two (A : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ A ↔ (μ - A 0 0) * (μ - A 1 1) - A 0 1 * A 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero, not_not]
  simp [Matrix.algebraMap_matrix_apply]

/-- **The ledger needs no stability (Section 5).** The matrices with rows `(0, 2), (0, 0)` and `(0, 0), (2, 0)` each
have spectral radius `0` (their spectrum is `{0}`), and their product has the eigenvalue `4`. -/
theorem switching_unstable :
    spectrum ℂ !![(0 : ℂ), 2; 0, 0] = {0} ∧ spectrum ℂ !![(0 : ℂ), 0; 2, 0] = {0} ∧
      (4 : ℂ) ∈ spectrum ℂ (!![(0 : ℂ), 2; 0, 0] * !![(0 : ℂ), 0; 2, 0]) := by
  refine ⟨?_, ?_, ?_⟩
  · ext μ
    rw [spectrum_two, Set.mem_singleton_iff]
    simp
  · ext μ
    rw [spectrum_two, Set.mem_singleton_iff]
    simp
  · rw [spectrum_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- The game in which the plan in force chooses: at each state only the plan's action `af w` is eligible. -/
def planGame {W A : Type} (G : LedgerGame W A) (af : W → A) : LedgerGame W A where
  acts w := {af w}
  next := G.next
  hazard := G.hazard

/-- `p` is a path that following the plan admits from `w`. -/
def PlanPath {W A : Type} (G : LedgerGame W A) (af : W → A) (w : W) (p : ℕ → W) : Prop :=
  p 0 = w ∧ ∀ t, p (t + 1) ∈ G.next (p t) (af (p t))

/-- `V_f(w)` (Section 5, "A change judged by what it leaves"): the largest total of the round's hazards over all
rounds from `w` on, along the paths that following the plan admits. -/
def planAllowance {W A : Type} (G : LedgerGame W A) (af : W → A) (w : W) : ℝ≥0∞ :=
  ⨆ (p : ℕ → W) (_ : PlanPath G af w p), ∑' t, (G.hazard (p t) (af (p t)) : ℝ≥0∞)

/-- (helper) Where the plan's action always admits a next state, a path that follows the plan starts at every
state. -/
theorem exists_planPath {W A : Type} (G : LedgerGame W A) (af : W → A) (hne : ∀ w, (G.next w (af w)).Nonempty)
    (w : W) : ∃ p, PlanPath G af w p := by
  refine ⟨fun t => (fun v => (hne v).choose)^[t] w, rfl, fun t => ?_⟩
  show (fun v => (hne v).choose)^[t + 1] w ∈ _
  rw [Function.iterate_succ_apply']
  exact (hne _).choose_spec

/-- (helper) `need` one round further in the game in which the plan chooses. -/
theorem plan_need_succ {W A : Type} (G : LedgerGame W A) (af : W → A) (hne : ∀ w, (G.next w (af w)).Nonempty)
    (n : ℕ) (w : W) :
    need (planGame G af) (n + 1) w =
      (G.hazard w (af w) : ℝ≥0∞) + (G.next w (af w)).sup (need (planGame G af) n) := by
  rw [need_succ]
  show ({af w} : Finset A).inf (fun a => if (G.next w a).Nonempty then
    (G.hazard w a : ℝ≥0∞) + (G.next w a).sup (need (planGame G af) n) else ⊤) = _
  rw [Finset.inf_singleton, if_pos (hne w)]

/-- (helper) Going one round further: the round's hazard plus the plan's allowance at an admitted next state is
within the plan's allowance. -/
theorem plan_cons_le {W A : Type} (G : LedgerGame W A) (af : W → A) (hne : ∀ w, (G.next w (af w)).Nonempty)
    (w w' : W) (hw' : w' ∈ G.next w (af w)) :
    (G.hazard w (af w) : ℝ≥0∞) + planAllowance G af w' ≤ planAllowance G af w := by
  have hcons : ∀ p', PlanPath G af w' p' →
      (G.hazard w (af w) : ℝ≥0∞) + ∑' t, (G.hazard (p' t) (af (p' t)) : ℝ≥0∞) ≤ planAllowance G af w := by
    intro p' hp'
    obtain ⟨q, hq0, hqs⟩ : ∃ q : ℕ → W, q 0 = w ∧ ∀ s, q (s + 1) = p' s :=
      ⟨fun t => Nat.rec (motive := fun _ => W) w (fun s _ => p' s) t, rfl, fun _ => rfl⟩
    have hq : PlanPath G af w q := by
      refine ⟨hq0, fun t => ?_⟩
      cases t with
      | zero =>
        rw [hqs 0, hq0, hp'.1]
        exact hw'
      | succ s =>
        rw [hqs (s + 1), hqs s]
        exact hp'.2 s
    have hsum : ∑' t, (G.hazard (q t) (af (q t)) : ℝ≥0∞) =
        (G.hazard w (af w) : ℝ≥0∞) + ∑' t, (G.hazard (p' t) (af (p' t)) : ℝ≥0∞) := by
      rw [tsum_eq_zero_add' CompleteLattice.summable, hq0]
      simp only [hqs]
    rw [← hsum]
    exact le_iSup₂ (f := fun (p : ℕ → W) (_ : PlanPath G af w p) => ∑' t, (G.hazard (p t) (af (p t)) : ℝ≥0∞))
      q hq
  obtain ⟨p₀, hp₀⟩ := exists_planPath G af hne w'
  have hzle : (G.hazard w (af w) : ℝ≥0∞) ≤ planAllowance G af w := le_trans le_self_add (hcons p₀ hp₀)
  have h1 : planAllowance G af w' ≤ planAllowance G af w - (G.hazard w (af w) : ℝ≥0∞) :=
    iSup₂_le fun p' hp' => ENNReal.le_sub_of_add_le_left ENNReal.coe_ne_top (hcons p' hp')
  calc (G.hazard w (af w) : ℝ≥0∞) + planAllowance G af w'
      ≤ (G.hazard w (af w) : ℝ≥0∞) + (planAllowance G af w - (G.hazard w (af w) : ℝ≥0∞)) :=
        add_le_add le_rfl h1
    _ = planAllowance G af w := add_tsub_cancel_of_le hzle

/-- (helper) Along a path that follows the plan, the hazards of the first `n` rounds total at most `need n`. -/
theorem plan_partial_le {W A : Type} (G : LedgerGame W A) (af : W → A) (hne : ∀ w, (G.next w (af w)).Nonempty) :
    ∀ (n : ℕ) (w : W) (p : ℕ → W), PlanPath G af w p →
      ∑ t ∈ Finset.range n, (G.hazard (p t) (af (p t)) : ℝ≥0∞) ≤ need (planGame G af) n w := by
  intro n
  induction n with
  | zero =>
    intro w p _
    simp
  | succ n ih =>
    intro w p hp
    rw [Finset.sum_range_succ', plan_need_succ G af hne, hp.1]
    have h1 : p 1 ∈ G.next w (af w) := by
      have h := hp.2 0
      rwa [hp.1] at h
    have hp' : PlanPath G af (p 1) (fun t => p (t + 1)) := ⟨rfl, fun t => hp.2 (t + 1)⟩
    refine le_trans (le_of_eq (add_comm _ _)) (add_le_add le_rfl ?_)
    exact le_trans (ih (p 1) (fun t => p (t + 1)) hp') (Finset.le_sup (f := need (planGame G af) n) h1)

/-- (helper) `need n` of the game in which the plan chooses is within the plan's allowance. -/
theorem plan_need_le {W A : Type} (G : LedgerGame W A) (af : W → A) (hne : ∀ w, (G.next w (af w)).Nonempty) :
    ∀ (n : ℕ) (w : W), need (planGame G af) n w ≤ planAllowance G af w := by
  intro n
  induction n with
  | zero =>
    intro w
    rw [need_zero]
    simp
  | succ n ih =>
    intro w
    rw [plan_need_succ G af hne]
    obtain ⟨w₁, hw₁, hsup⟩ := Finset.exists_mem_eq_sup (G.next w (af w)) (hne w) (need (planGame G af) n)
    rw [hsup]
    exact le_trans (add_le_add le_rfl (ih w₁)) (plan_cons_le G af hne w w₁ hw₁)

/-- (helper) The plan's allowance is `sup_n need n` of the game in which the plan chooses. -/
theorem plan_allowance_eq {W A : Type} (G : LedgerGame W A) (af : W → A) (hne : ∀ w, (G.next w (af w)).Nonempty)
    (w : W) : planAllowance G af w = ⨆ n, need (planGame G af) n w := by
  refine le_antisymm ?_ (iSup_le fun n => plan_need_le G af hne n w)
  show (⨆ (p : ℕ → W) (_ : PlanPath G af w p), ∑' t, (G.hazard (p t) (af (p t)) : ℝ≥0∞)) ≤ _
  refine iSup₂_le fun p hp => ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_mono fun n => plan_partial_le G af hne n w p hp

/-- **The plan's worst case is a worst-case allowance (Section 5, before Proposition 5.3).** If the plan's action is
eligible at every state and admits at least one next state, `V_f` is a worst-case allowance in the sense of
Proposition 5.2 (`Veil.Viability.IsWorstAllowance`), and it equals `sup_n V_n` of the game in which the plan
chooses, the least such allowance for the choices the plan makes. -/
theorem plan_allowance_worst {W A : Type} (G : LedgerGame W A) (af : W → A) (haf : ∀ w, af w ∈ G.acts w)
    (hne : ∀ w, (G.next w (af w)).Nonempty) :
    IsWorstAllowance G (planAllowance G af) ∧ ∀ w, planAllowance G af w = ⨆ n, need (planGame G af) n w := by
  exact ⟨fun w _ => ⟨af w, haf w, hne w, fun w' hw' => plan_cons_le G af hne w w' hw'⟩,
    fun w => plan_allowance_eq G af hne w⟩

/-- **Finite where the plan keeps the ledger viable (Section 5, before Proposition 5.3).** If the plan's action
admits at least one next state everywhere, following the plan keeps `(w, ℓ)` viable exactly when `V_f(w) ≤ ℓ`. -/
theorem plan_viable_iff {W A : Type} (G : LedgerGame W A) (af : W → A) (hne : ∀ w, (G.next w (af w)).Nonempty)
    (w : W) (ℓ : ℝ≥0) : Viable (planGame G af) w ℓ ↔ planAllowance G af w ≤ (ℓ : ℝ≥0∞) := by
  rw [viable_iff_need, plan_allowance_eq G af hne w]

/-- **Reservations and margins, worked (Section 5).** A decision of ten rounds reserved at `9·10⁻⁶` a round carries
half as much again as was reserved if the bound doubles after five rounds; and a fixed margin of `10⁻⁶` a step
against the allowance `9/1000` passes at most `9,000` steps (`fixed_margin_count`). -/
theorem worked_reservation :
    (5 * (9 / 10 ^ 6) + 5 * (2 * (9 / 10 ^ 6)) : ℝ) = 3 / 2 * (10 * (9 / 10 ^ 6)) ∧
      (9 / 1000 : ℝ) / (1 / 10 ^ 6) = 9000 := by
  constructor <;> norm_num

/-! ## Section 13 -/

/-- **What the record omits (Section 13, "The registry").** A successor that misses an outstanding reservation reads
the outstanding total as `o' < o`; if `o' ≤ L`, some reach `y ≥ 0` fits its record, `o' + y ≤ L`, and not the
ledger, `L < o + y` (by `Veil.Viability.commit_viable_iff`, the ledger is then not viable). -/
theorem omitted_reservation (L o o' : ℝ) (ho : o' < o) (hL : o' ≤ L) :
    ∃ y : ℝ, 0 ≤ y ∧ o' + y ≤ L ∧ L < o + y := by
  exact ⟨L - o', by linarith, by linarith, by linarith⟩

/-- (helper) Every `P` consecutive rounds from `a` hold the round congruent to `r` modulo `P`. -/
theorem block_hit (P a r : ℕ) (hP : 0 < P) (hr : r < P) : (a + (r + P - a % P) % P) % P = r := by
  have hm : a % P < P := Nat.mod_lt a hP
  have ha : a + (r + P - a % P) % P = P * (a / P) + (a % P + (r + P - a % P) % P) := by
    have h := Nat.div_add_mod a P
    omega
  rw [ha, Nat.mul_add_mod]
  generalize a % P = m at hm ⊢
  by_cases hmr : m ≤ r
  · have e : r + P - m = (r - m) + P := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r - m < P)]
    have e2 : m + (r - m) = r := by omega
    rw [e2, Nat.mod_eq_of_lt hr]
  · rw [Nat.mod_eq_of_lt (by omega : r + P - m < P)]
    have e2 : m + (r + P - m) = r + P := by omega
    rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- **Qualifications on a calendar (Section 13, "The registry").** With a qualification at every round congruent to
`φ` modulo `P`, any `W` consecutive rounds from `o` hold at least `⌊W/P⌋` of them (for `P = 0`, `⌊W/0⌋ = 0` in Lean,
so the statement asks nothing there). -/
theorem qualifications_in_window (P W o φ : ℕ) :
    W / P ≤ ((Finset.Ico o (o + W)).filter (fun t => t % P = φ % P)).card := by
  rcases Nat.eq_zero_or_pos P with hP0 | hP
  · subst hP0
    simp
  · have hr : φ % P < P := Nat.mod_lt φ hP
    have hδ : ∀ j : ℕ, (φ % P + P - (o + j * P) % P) % P < P := fun j => Nat.mod_lt _ hP
    have hlt : ∀ j j' : ℕ, j < j' →
        o + j * P + (φ % P + P - (o + j * P) % P) % P < o + j' * P + (φ % P + P - (o + j' * P) % P) % P := by
      intro j j' hjj'
      have h1 : (j + 1) * P ≤ j' * P := Nat.mul_le_mul_right P hjj'
      have h2 : (j + 1) * P = j * P + P := Nat.succ_mul j P
      have h3 := hδ j
      omega
    calc W / P = (Finset.range (W / P)).card := (Finset.card_range _).symm
      _ ≤ ((Finset.Ico o (o + W)).filter (fun t => t % P = φ % P)).card := by
        refine Finset.card_le_card_of_injOn (fun j => o + j * P + (φ % P + P - (o + j * P) % P) % P) ?_ ?_
        · intro j hj
          have hj' : j < W / P := by simpa using hj
          have h1 : (j + 1) * P ≤ W / P * P := Nat.mul_le_mul_right P hj'
          have h2 : (j + 1) * P = j * P + P := Nat.succ_mul j P
          have h3 := hδ j
          have h4 : W / P * P ≤ W := Nat.div_mul_le_self W P
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
          · show o ≤ o + j * P + (φ % P + P - (o + j * P) % P) % P
            omega
          · show o + j * P + (φ % P + P - (o + j * P) % P) % P < o + W
            omega
          · exact block_hit P (o + j * P) (φ % P) hP hr
        · intro j _ j' _ hjj'
          rcases lt_trichotomy j j' with h | h | h
          · exact absurd hjj' (ne_of_lt (hlt j j' h))
          · exact h
          · exact absurd hjj'.symm (ne_of_lt (hlt j' j h))

/-- **Requalification, worked (Section 13).** A qualification every `50` rounds that finds a rise with chance
`d_q = 1/2` leaves it unseen `200` rounds after it began with chance at most `(1 − 1/2)^4 = 1/16`. -/
theorem worked_requalify : (200 / 50 : ℕ) = 4 ∧ (1 - (1 / 2 : ℝ)) ^ (200 / 50 : ℕ) = 1 / 16 := by
  constructor <;> norm_num

/-- **No least reservation, no bound (Section 13, after Proposition 13.2).** With actions in parallel and no least
reservation, a budget `B > 0` bounds nothing: for every total `X` and cost `c > 0`, some number of actions, each
reserving a positive amount and together at most `B`, cost at least `X`. -/
theorem no_least_reservation (B c X : ℝ) (hB : 0 < B) (hc : 0 < c) :
    ∃ (n : ℕ) (r : Fin n → ℝ), (∀ i, 0 < r i) ∧ ∑ i, r i ≤ B ∧ X ≤ n * c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (X / c)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨n + 1, fun _ => B / ((n : ℝ) + 1), fun _ => div_pos hB hpos, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : ((n + 1 : ℕ) : ℝ) * (B / ((n : ℝ) + 1)) = B := by
      push_cast
      field_simp
    exact le_of_eq e
  · have h1 : X < n * c := by rwa [div_lt_iff₀ hc] at hn
    push_cast
    nlinarith

/-- A holder of rights under a decision: its rights, its budget, its term. -/
structure Holder (R : Type) where
  rights : Finset R
  budget : ℝ
  term : ℕ

/-- A decision's holders, numbered `0, …, count − 1`, and what has been spent under it. -/
structure Desk (R : Type) where
  count : ℕ
  holder : ℕ → Holder R
  spent : ℝ

/-- What a holder can do: pass on the rights `rs` with the budget `b` and the term `t` to a new holder, or spend `x`. -/
inductive DeskStep (R : Type) where
  | delegate (i : ℕ) (rs : Finset R) (b : ℝ) (t : ℕ)
  | spend (i : ℕ) (x : ℝ)

/-- Rights pass only downward: what holder `i` passes on is a subset of its rights, with a budget moved out of its
own and a term no longer than its own; it spends only from its budget. -/
def DeskStep.Valid {R : Type} (d : Desk R) : DeskStep R → Prop
  | .delegate i rs b t => i < d.count ∧ rs ⊆ (d.holder i).rights ∧ 0 ≤ b ∧ b ≤ (d.holder i).budget ∧
      t ≤ (d.holder i).term
  | .spend i x => i < d.count ∧ 0 ≤ x ∧ x ≤ (d.holder i).budget

/-- The desk after a step. -/
def DeskStep.apply {R : Type} (d : Desk R) : DeskStep R → Desk R
  | .delegate i rs b t =>
      { count := d.count + 1
        holder := fun j => if j = d.count then ⟨rs, b, t⟩
          else if j = i then ⟨(d.holder i).rights, (d.holder i).budget - b, (d.holder i).term⟩ else d.holder j
        spent := d.spent }
  | .spend i x =>
      { count := d.count
        holder := fun j => if j = i then ⟨(d.holder i).rights, (d.holder i).budget - x, (d.holder i).term⟩
          else d.holder j
        spent := d.spent + x }

/-- The desk after a list of steps. -/
def runDesk {R : Type} : Desk R → List (DeskStep R) → Desk R
  | d, [] => d
  | d, s :: ss => runDesk (DeskStep.apply d s) ss

/-- Every step of the list is valid when it is taken. -/
def ValidDesk {R : Type} : Desk R → List (DeskStep R) → Prop
  | _, [] => True
  | d, s :: ss => DeskStep.Valid d s ∧ ValidDesk (DeskStep.apply d s) ss

/-- (helper) A sum over `range c` with the entry at `i < c` lowered by `b`. -/
theorem sum_range_lower (c i : ℕ) (hi : i < c) (B : ℕ → ℝ) (b : ℝ) :
    ∑ j ∈ Finset.range c, (if j = i then B i - b else B j) = ∑ j ∈ Finset.range c, B j - b := by
  have e : ∀ j ∈ Finset.range c, (if j = i then B i - b else B j) = B j - (if j = i then b else 0) := by
    intro j _
    by_cases h : j = i
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h, sub_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hi)]

/-- (helper) One valid step: what is spent plus the budgets is unchanged; every holder's rights and term lie within
those of a holder before the step; nonnegative budgets stay nonnegative. -/
theorem desk_step {R : Type} (d : Desk R) (s : DeskStep R) (hv : DeskStep.Valid d s) :
    ((DeskStep.apply d s).spent +
        ∑ j ∈ Finset.range (DeskStep.apply d s).count, ((DeskStep.apply d s).holder j).budget =
      d.spent + ∑ j ∈ Finset.range d.count, (d.holder j).budget) ∧
      (∀ j < (DeskStep.apply d s).count, ∃ i < d.count,
        ((DeskStep.apply d s).holder j).rights ⊆ (d.holder i).rights ∧
          ((DeskStep.apply d s).holder j).term ≤ (d.holder i).term) ∧
      ((∀ i < d.count, 0 ≤ (d.holder i).budget) →
        ∀ j < (DeskStep.apply d s).count, 0 ≤ ((DeskStep.apply d s).holder j).budget) := by
  cases s with
  | delegate i rs b t =>
    obtain ⟨hi, hrs, hb0, hb, ht⟩ := hv
    have hhold : ∀ j, (DeskStep.apply d (DeskStep.delegate i rs b t)).holder j =
        if j = d.count then ⟨rs, b, t⟩
        else if j = i then ⟨(d.holder i).rights, (d.holder i).budget - b, (d.holder i).term⟩ else d.holder j :=
      fun j => rfl
    refine ⟨?_, ?_, ?_⟩
    · show d.spent + ∑ j ∈ Finset.range (d.count + 1),
        ((DeskStep.apply d (DeskStep.delegate i rs b t)).holder j).budget = _
      rw [Finset.sum_range_succ]
      have e0 : ((DeskStep.apply d (DeskStep.delegate i rs b t)).holder d.count).budget = b := by
        rw [hhold, if_pos rfl]
      have e : ∀ j ∈ Finset.range d.count, ((DeskStep.apply d (DeskStep.delegate i rs b t)).holder j).budget =
          if j = i then (d.holder i).budget - b else (d.holder j).budget := by
        intro j hj
        rw [hhold j, if_neg (ne_of_lt (Finset.mem_range.mp hj))]
        by_cases h2 : j = i
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2]
      rw [e0, Finset.sum_congr rfl e, sum_range_lower d.count i hi (fun j => (d.holder j).budget) b]
      ring
    · intro j hj
      rw [hhold j]
      by_cases h1 : j = d.count
      · rw [if_pos h1]
        exact ⟨i, hi, hrs, ht⟩
      · rw [if_neg h1]
        by_cases h2 : j = i
        · rw [if_pos h2]
          exact ⟨i, hi, Finset.Subset.refl _, le_refl _⟩
        · rw [if_neg h2]
          have hj' : j < d.count := by
            have hj1 : j < d.count + 1 := hj
            omega
          exact ⟨j, hj', Finset.Subset.refl _, le_refl _⟩
    · intro h0 j hj
      rw [hhold j]
      by_cases h1 : j = d.count
      · rw [if_pos h1]
        exact hb0
      · rw [if_neg h1]
        by_cases h2 : j = i
        · rw [if_pos h2]
          show 0 ≤ (d.holder i).budget - b
          linarith
        · rw [if_neg h2]
          have hj' : j < d.count := by
            have hj1 : j < d.count + 1 := hj
            omega
          exact h0 j hj'
  | spend i x =>
    obtain ⟨hi, hx0, hx⟩ := hv
    have hhold : ∀ j, (DeskStep.apply d (DeskStep.spend i x)).holder j =
        if j = i then ⟨(d.holder i).rights, (d.holder i).budget - x, (d.holder i).term⟩ else d.holder j :=
      fun j => rfl
    refine ⟨?_, ?_, ?_⟩
    · show d.spent + x + ∑ j ∈ Finset.range d.count,
        ((DeskStep.apply d (DeskStep.spend i x)).holder j).budget = _
      have e : ∀ j ∈ Finset.range d.count, ((DeskStep.apply d (DeskStep.spend i x)).holder j).budget =
          if j = i then (d.holder i).budget - x else (d.holder j).budget := by
        intro j _
        rw [hhold j]
        by_cases h2 : j = i
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2]
      rw [Finset.sum_congr rfl e, sum_range_lower d.count i hi (fun j => (d.holder j).budget) x]
      ring
    · intro j hj
      rw [hhold j]
      by_cases h2 : j = i
      · rw [if_pos h2]
        exact ⟨i, hi, Finset.Subset.refl _, le_refl _⟩
      · rw [if_neg h2]
        exact ⟨j, hj, Finset.Subset.refl _, le_refl _⟩
    · intro h0 j hj
      rw [hhold j]
      by_cases h2 : j = i
      · rw [if_pos h2]
        show 0 ≤ (d.holder i).budget - x
        linarith
      · rw [if_neg h2]
        exact h0 j hj

/-- **Rights pass only downward (Section 13, "What a decision can grant").** Along any valid run: what has been spent
plus every holder's budget is what it was at the start (budgets divide and never copy); every holder's rights lie
within one starting holder's rights and its term within that holder's term, so no holder receives the union of what
two held; and if the starting budgets are nonnegative, every budget stays nonnegative and what is spent stays within
what there was to spend. -/
theorem delegation_bounded {R : Type} (d₀ : Desk R) (ss : List (DeskStep R)) (hv : ValidDesk d₀ ss) :
    (runDesk d₀ ss).spent + ∑ j ∈ Finset.range (runDesk d₀ ss).count, ((runDesk d₀ ss).holder j).budget =
        d₀.spent + ∑ j ∈ Finset.range d₀.count, (d₀.holder j).budget ∧
      (∀ j < (runDesk d₀ ss).count, ∃ i < d₀.count,
        ((runDesk d₀ ss).holder j).rights ⊆ (d₀.holder i).rights ∧
          ((runDesk d₀ ss).holder j).term ≤ (d₀.holder i).term) ∧
      ((∀ i < d₀.count, 0 ≤ (d₀.holder i).budget) →
        (∀ j < (runDesk d₀ ss).count, 0 ≤ ((runDesk d₀ ss).holder j).budget) ∧
          (runDesk d₀ ss).spent ≤ d₀.spent + ∑ j ∈ Finset.range d₀.count, (d₀.holder j).budget) := by
  induction ss generalizing d₀ with
  | nil =>
    refine ⟨rfl, fun j hj => ⟨j, hj, Finset.Subset.refl _, le_refl _⟩, fun h0 => ⟨h0, ?_⟩⟩
    show d₀.spent ≤ d₀.spent + ∑ j ∈ Finset.range d₀.count, (d₀.holder j).budget
    have hs := Finset.sum_nonneg fun j hj => h0 j (Finset.mem_range.mp hj)
    linarith
  | cons s ss ih =>
    obtain ⟨hs, hrest⟩ := hv
    obtain ⟨s1, s2, s3⟩ := desk_step d₀ s hs
    obtain ⟨r1, r2, r3⟩ := ih (DeskStep.apply d₀ s) hrest
    refine ⟨r1.trans s1, ?_, ?_⟩
    · intro j hj
      obtain ⟨i₁, hi₁, hr, ht⟩ := r2 j hj
      obtain ⟨i₀, hi₀, hr', ht'⟩ := s2 i₁ hi₁
      exact ⟨i₀, hi₀, hr.trans hr', ht.trans ht'⟩
    · intro h0
      obtain ⟨n1, n2⟩ := r3 (s3 h0)
      exact ⟨n1, le_trans n2 (le_of_eq s1)⟩

/-- **Marks follow routes (Section 13, "What a decision can grant").** Let data flow along `flow`; let a mark pass
along every flow that is not endorsed (whatever the data say), and let no protected store or sealed successor be
marked. Then every route from a marked source (outside input) to a protected node passes an endorsement, a
veto-capable visit. -/
theorem routes_pass_endorsement {V : Type} (marked prot : V → Prop) (flow endorsed : V → V → Prop)
    (hfollow : ∀ u v, flow u v → marked u → ¬ endorsed u v → marked v) (hprot : ∀ v, prot v → ¬ marked v)
    (p : ℕ → V) (k : ℕ) (h0 : marked (p 0)) (hstep : ∀ i < k, flow (p i) (p (i + 1))) (hk : prot (p k)) :
    ∃ i < k, endorsed (p i) (p (i + 1)) := by
  by_contra hno
  have hm : ∀ i, i ≤ k → marked (p i) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact h0
    | succ i ih =>
      intro hi
      exact hfollow (p i) (p (i + 1)) (hstep i hi) (ih (by omega)) (fun he => hno ⟨i, hi, he⟩)
  exact hprot (p k) hk (hm k (le_refl k))

/-- **A captured layer (Section 13, "A desk in layers").** A request is admitted when every layer passes it. If layer
`j` is fooled or captured and passes whatever it likes (`pj`), whatever is admitted is still passed by every other
layer. -/
theorem captured_layer {ι ρ : Type} (pass : ι → ρ → Bool) (j : ι) (pj : ρ → Bool) (r : ρ)
    (hadm : ∀ i, Function.update pass j pj i r = true) : ∀ i, i ≠ j → pass i r = true := by
  intro i hi
  have h := hadm i
  rwa [Function.update_of_ne hi] at h

/-- The registry's record for Proposition 13.5. Obligations are identifiers `i : I`, each with a fixed amount `amt i`
(a debit or reservation of the ledger, an open hold or referral, a trial, the lock window of a deposit, a forfeit)
and an owner `owner i`; `live` are the parties that exist; a deposit `d : D` backs at most one party, `backs d`. -/
structure Registry (P I D : Type) where
  owner : I → P
  amt : I → ℝ
  live : Finset P
  backs : D → Option P

/-- The events of Proposition 13.5, each the exit of the parties it ends and the entry of the party it makes.
`merge E n`: the parties `E` end and `n` is made (a transfer of control or a change of name is a merge of one party).
`fork s n d`: `n` is made from `s`, which goes on, and enters through the room with a deposit `d` of its own.
`enter n d`: a fresh entry with the deposit `d`. -/
inductive Change (P D : Type) where
  | merge (E : Finset P) (n : P)
  | fork (s n : P) (d : D)
  | enter (n : P) (d : D)

/-- The record after an event: (i) the party a merge makes carries every obligation of the parties it ends, each
identifier once, and the deposits that backed them; (ii) a party a fork makes is backed only by its own deposit,
and the obligations stay with the party it came from. -/
def Change.apply {P I D : Type} : Change P D → Registry P I D → Registry P I D
  | .merge E n, R =>
      { owner := fun i => if R.owner i ∈ E then n else R.owner i
        amt := R.amt
        live := insert n (R.live \ E)
        backs := fun d => (R.backs d).map fun p => if p ∈ E then n else p }
  | .fork _ n d, R =>
      { owner := R.owner
        amt := R.amt
        live := insert n R.live
        backs := fun d' => if d' = d then some n else R.backs d' }
  | .enter n d, R =>
      { owner := R.owner
        amt := R.amt
        live := insert n R.live
        backs := fun d' => if d' = d then some n else R.backs d' }

/-- When an event may take place: a merge ends live parties and makes a new one; a fork comes from a live party and
makes a new one with a deposit not yet backing anyone; an entry makes a new party with such a deposit. -/
def Change.Valid {P I D : Type} : Change P D → Registry P I D → Prop
  | .merge E n, R => E ⊆ R.live ∧ n ∉ R.live
  | .fork s n d, R => s ∈ R.live ∧ n ∉ R.live ∧ R.backs d = none
  | .enter n d, R => n ∉ R.live ∧ R.backs d = none

/-- The record after a list of events. -/
def applyAll {P I D : Type} : Registry P I D → List (Change P D) → Registry P I D
  | R, [] => R
  | R, c :: cs => applyAll (Change.apply c R) cs

/-- The adversary's parties after an event: a party made by a merge that ends one of them is its own, a fork of one
of them is its own, and so is any fresh entry under a name in `A`. -/
def Change.follow {P D : Type} (A : Finset P) : Change P D → Finset P → Finset P
  | .merge E n, S => if (E ∩ S).Nonempty then insert n (S \ E) else S
  | .fork s n _, S => if s ∈ S then insert n S else S
  | .enter n _, S => if n ∈ A then insert n S else S

/-- The adversary's parties after a list of events. -/
def followAll {P D : Type} (A : Finset P) : Finset P → List (Change P D) → Finset P
  | S, [] => S
  | S, c :: cs => followAll A (Change.follow A c S) cs

/-- The deposits an event brings through the room: one for a fork or an entry, none for a merge. -/
def Change.fresh {P D : Type} : Change P D → ℕ
  | .merge _ _ => 0
  | .fork _ _ _ => 1
  | .enter _ _ => 1

/-- The parties a deposit backs: the units of Proposition 13.6 counted by controlling party. -/
def backed {P I D : Type} [Fintype P] (R : Registry P I D) : Finset P :=
  Finset.univ.filter fun p => ∃ d, R.backs d = some p

/-- (helper) One event changes no amount and leaves every obligation with a live owner. -/
theorem change_step {P I D : Type} (c : Change P D) (R : Registry P I D) (hown : ∀ i, R.owner i ∈ R.live) :
    (c.apply R).amt = R.amt ∧ ∀ i, (c.apply R).owner i ∈ (c.apply R).live := by
  cases c with
  | merge E n =>
    refine ⟨rfl, fun i => ?_⟩
    show (if R.owner i ∈ E then n else R.owner i) ∈ insert n (R.live \ E)
    by_cases h : R.owner i ∈ E
    · rw [if_pos h]
      exact Finset.mem_insert_self _ _
    · rw [if_neg h]
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hown i, h⟩)
  | fork s n d => exact ⟨rfl, fun i => Finset.mem_insert_of_mem (hown i)⟩
  | enter n d => exact ⟨rfl, fun i => Finset.mem_insert_of_mem (hown i)⟩

/-- **Proposition 13.5 (what a change of control carries), the records.** No sequence of transfers, mergers, forks
and changes of name deletes an obligation or changes its amount: the ledger is not credited, no reservation is
shortened, no hold, referral, trial count, lock window or forfeit ends; and if every obligation is owned by a live
party at the start, it is owned by a live party after any sequence. -/
theorem changes_keep_records {P I D : Type} (R₀ : Registry P I D) (cs : List (Change P D))
    (hown : ∀ i, R₀.owner i ∈ R₀.live) :
    (applyAll R₀ cs).amt = R₀.amt ∧ ∀ i, (applyAll R₀ cs).owner i ∈ (applyAll R₀ cs).live := by
  induction cs generalizing R₀ with
  | nil => exact ⟨rfl, hown⟩
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := change_step c R₀ hown
    obtain ⟨h3, h4⟩ := ih (c.apply R₀) h2
    exact ⟨h3.trans h1, h4⟩

/-- **Proposition 13.5, part (i).** The party a valid merge makes carries every obligation of the parties it ends,
each counted once: any quantity summed over identifiers is, over the made party's, what it was over the ended
parties'. -/
theorem merge_carries {P I D : Type} [Fintype I] (R : Registry P I D) (E : Finset P) (n : P)
    (hv : (Change.merge E n : Change P D).Valid R) (hown : ∀ i, R.owner i ∈ R.live) (f : I → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => ((Change.merge E n : Change P D).apply R).owner i = n), f i =
      ∑ i ∈ Finset.univ.filter (fun i => R.owner i ∈ E), f i := by
  obtain ⟨-, hn⟩ := hv
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  show (if R.owner i ∈ E then n else R.owner i) = n ↔ R.owner i ∈ E
  by_cases h : R.owner i ∈ E
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun he => absurd (he ▸ hown i) hn, fun h' => absurd h' h⟩

/-- (helper) One event: an obligation owned by one of the adversary's parties is owned by one of them after it. -/
theorem follow_step {P I D : Type} (A : Finset P) (c : Change P D) (R : Registry P I D) (S : Finset P) (i : I)
    (hi : R.owner i ∈ S) : (c.apply R).owner i ∈ c.follow A S := by
  cases c with
  | merge E n =>
    show (if R.owner i ∈ E then n else R.owner i) ∈ (if (E ∩ S).Nonempty then insert n (S \ E) else S)
    by_cases hne : (E ∩ S).Nonempty
    · rw [if_pos hne]
      by_cases h : R.owner i ∈ E
      · rw [if_pos h]
        exact Finset.mem_insert_self _ _
      · rw [if_neg h]
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hi, h⟩)
    · rw [if_neg hne]
      have h : R.owner i ∉ E := fun h => hne ⟨R.owner i, Finset.mem_inter.mpr ⟨h, hi⟩⟩
      rw [if_neg h]
      exact hi
  | fork s n d =>
    show R.owner i ∈ (if s ∈ S then insert n S else S)
    by_cases h : s ∈ S
    · rw [if_pos h]
      exact Finset.mem_insert_of_mem hi
    · rw [if_neg h]
      exact hi
  | enter n d =>
    show R.owner i ∈ (if n ∈ A then insert n S else S)
    by_cases h : n ∈ A
    · rw [if_pos h]
      exact Finset.mem_insert_of_mem hi
    · rw [if_neg h]
      exact hi

/-- **Proposition 13.5, the coalition.** Follow the adversary's parties through any sequence of events (`followAll`).
Any nonnegative quantity counted against them (the forfeits against the deposits that back them, their debits,
holds and lock windows) is at least what it was at the start. -/
theorem coalition_keeps_obligations {P I D : Type} [Fintype I] (R₀ : Registry P I D) (cs : List (Change P D))
    (A S₀ : Finset P) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ Finset.univ.filter (fun i => R₀.owner i ∈ S₀), f i ≤
      ∑ i ∈ Finset.univ.filter (fun i => (applyAll R₀ cs).owner i ∈ followAll A S₀ cs), f i := by
  induction cs generalizing R₀ S₀ with
  | nil => exact le_refl _
  | cons c cs ih =>
    refine le_trans ?_ (ih (c.apply R₀) (c.follow A S₀))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => hf i)
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, follow_step A c R₀ S₀ i hi.2⟩

/-- (helper) One event raises the number of parties backed by a deposit by at most the deposits it brings through
the room. -/
theorem backed_step {P I D : Type} [Fintype P] (c : Change P D) (R : Registry P I D) :
    (backed (c.apply R)).card ≤ (backed R).card + c.fresh := by
  cases c with
  | merge E n =>
    have hsub : backed ((Change.merge E n : Change P D).apply R) ⊆
        (backed R).image (fun p => if p ∈ E then n else p) := by
      intro p hp
      obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hp).2
      have hd' : (R.backs d).map (fun p => if p ∈ E then n else p) = some p := hd
      cases hb : R.backs d with
      | none =>
        rw [hb] at hd'
        simp at hd'
      | some q =>
        rw [hb] at hd'
        have hqp : (if q ∈ E then n else q) = p := Option.some.inj hd'
        exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, d, hb⟩, hqp⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (Nat.le_add_right _ _))
  | fork s n d =>
    have hsub : backed ((Change.fork s n d : Change P D).apply R) ⊆ insert n (backed R) := by
      intro p hp
      obtain ⟨d', hd'⟩ := (Finset.mem_filter.mp hp).2
      have hd'' : (if d' = d then some n else R.backs d') = some p := hd'
      by_cases h : d' = d
      · rw [if_pos h] at hd''
        exact Finset.mem_insert.mpr (Or.inl (Option.some.inj hd'').symm)
      · rw [if_neg h] at hd''
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, d', hd''⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  | enter n d =>
    have hsub : backed ((Change.enter n d : Change P D).apply R) ⊆ insert n (backed R) := by
      intro p hp
      obtain ⟨d', hd'⟩ := (Finset.mem_filter.mp hp).2
      have hd'' : (if d' = d then some n else R.backs d') = some p := hd'
      by_cases h : d' = d
      · rw [if_pos h] at hd''
        exact Finset.mem_insert.mpr (Or.inl (Option.some.inj hd'').symm)
      · rw [if_neg h] at hd''
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, d', hd''⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- **Proposition 13.5, part (ii): units only through the room.** The parties backed by a deposit rise in number only
through events that bring a deposit of their own through the room: after any sequence of events there are at most
as many as at the start plus the number of forks and entries. -/
theorem units_only_by_entry {P I D : Type} [Fintype P] (R₀ : Registry P I D) (cs : List (Change P D)) :
    (backed (applyAll R₀ cs)).card ≤ (backed R₀).card + (cs.map Change.fresh).sum := by
  induction cs generalizing R₀ with
  | nil => exact Nat.le_add_right _ _
  | cons c cs ih =>
    have h1 := backed_step c R₀
    have h2 : (backed (applyAll R₀ (c :: cs))).card ≤ (backed (c.apply R₀)).card + (cs.map Change.fresh).sum :=
      ih (c.apply R₀)
    rw [List.map_cons, List.sum_cons]
    omega

/-- **Seats rebuilt before they fail (Section 13).** If a seat is compromised in each round, given the past, with
chance at most `p`, `0 ≤ p ≤ 1`, and it is rebuilt from a clean source at least every `W` rounds, then `w ≤ W` rounds
after its last rebuild it is compromised with chance at most `1 − (1 − p)^W`. -/
theorem rebuilt_seat_le (p : ℝ) (q : ℕ → ℝ) (W w : ℕ) (hqp : ∀ i, q i ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hw : w ≤ W) : 1 - ∏ i ∈ Finset.range w, (1 - q i) ≤ 1 - (1 - p) ^ W := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p ≤ 1 := by linarith
  have hprod : ∀ v : ℕ, (1 - p) ^ v ≤ ∏ i ∈ Finset.range v, (1 - q i) := by
    intro v
    induction v with
    | zero => simp
    | succ v ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (by linarith [hqp v]) h0 (le_trans (pow_nonneg h0 v) ih)
  have hpow : (1 - p) ^ W ≤ (1 - p) ^ w := pow_le_pow_of_le_one h0 h1 hw
  linarith [hprod w]

/-- (helper) `1 − x^(1/n) ≤ t` exactly when `(1 − t)^n ≤ x`, for `x ≥ 0`, `t ≤ 1` and `n ≥ 1`. -/
theorem root_threshold (x t : ℝ) (hx : 0 ≤ x) (ht : t ≤ 1) (n : ℕ) (hn : 0 < n) :
    1 - x ^ ((1 : ℝ) / n) ≤ t ↔ (1 - t) ^ n ≤ x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : 0 ≤ 1 - t := by linarith
  have hroot : (x ^ ((1 : ℝ) / n)) ^ n = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div, inv_mul_cancel₀ hn', Real.rpow_one]
  have hr0 : 0 ≤ x ^ ((1 : ℝ) / n) := Real.rpow_nonneg hx _
  constructor
  · intro h
    have h2 : 1 - t ≤ x ^ ((1 : ℝ) / n) := by linarith
    calc (1 - t) ^ n ≤ (x ^ ((1 : ℝ) / n)) ^ n := pow_le_pow_left₀ h1 h2 n
      _ = x := hroot
  · intro h
    by_contra hc
    have h2 : x ^ ((1 : ℝ) / n) < 1 - t := by linarith
    have h3 : (x ^ ((1 : ℝ) / n)) ^ n < (1 - t) ^ n := pow_lt_pow_left₀ h2 hr0 hn.ne'
    rw [hroot] at h3
    linarith

/-- (helper) For `0 ≤ b ≤ 1` with `b^(N + 1) ≤ x < b^N`, `b^n ≤ x` exactly when `n ≥ N + 1`. -/
theorem pow_threshold (b x : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (N : ℕ) (h1 : b ^ (N + 1) ≤ x) (h2 : x < b ^ N)
    (n : ℕ) : b ^ n ≤ x ↔ N + 1 ≤ n := by
  constructor
  · intro h
    by_contra hc
    have hle : n ≤ N := by omega
    have h3 := pow_le_pow_of_le_one hb0 hb1 hle
    linarith
  · intro h
    have h3 := pow_le_pow_of_le_one hb0 hb1 h
    linarith

/-- (helper) `0.98^431 ≤ 1/6000 < 0.98^430`, through `0.4194 ≤ 0.98^43 ≤ 0.4195` (Lean does not evaluate a power
with an exponent above 256 in one step). -/
theorem pow_98_bounds :
    ∃ N : ℕ, N = 430 ∧ ((1 : ℝ) - 2 / 100) ^ (N + 1) ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (1 - 2 / 100) ^ N := by
  refine ⟨430, rfl, ?_⟩
  have hL : (4194 / 10000 : ℝ) ≤ (1 - 2 / 100) ^ 43 := by norm_num
  have hU : ((1 : ℝ) - 2 / 100) ^ 43 ≤ 4195 / 10000 := by norm_num
  have h0 : (0 : ℝ) ≤ (1 - 2 / 100) ^ 43 := pow_nonneg (by norm_num) 43
  have e430 : ((1 : ℝ) - 2 / 100) ^ 430 = ((1 - 2 / 100) ^ 43) ^ 10 := pow_mul _ 43 10
  have e431 : ((1 : ℝ) - 2 / 100) ^ (430 + 1) = ((1 - 2 / 100) ^ 43) ^ 10 * (1 - 2 / 100) := by
    rw [pow_succ, e430]
  constructor
  · rw [e431]
    calc ((1 - 2 / 100 : ℝ) ^ 43) ^ 10 * (1 - 2 / 100) ≤ (4195 / 10000) ^ 10 * (1 - 2 / 100) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hU 10) (by norm_num)
      _ ≤ 1 / 6000 := by norm_num
  · rw [e430]
    calc (1 / 6000 : ℝ) < (4194 / 10000) ^ 10 := by norm_num
      _ ≤ ((1 - 2 / 100) ^ 43) ^ 10 := pow_le_pow_left₀ (by norm_num) hL 10

/-- (helper) `0.98^n ≤ 1/6000` exactly when `n ≥ 431`. -/
theorem plants_98 (n : ℕ) : ((1 : ℝ) - 2 / 100) ^ n ≤ 1 / 6000 ↔ 431 ≤ n := by
  obtain ⟨N, hN, h1, h2⟩ := pow_98_bounds
  have hb0 : (0 : ℝ) ≤ 1 - 2 / 100 := by norm_num
  have hb1 : (1 : ℝ) - 2 / 100 ≤ 1 := by norm_num
  constructor
  · intro h
    by_contra hc
    have hle : n ≤ N := by omega
    exact absurd (lt_of_lt_of_le h2 (le_trans (pow_le_pow_of_le_one hb0 hb1 hle) h)) (lt_irrefl _)
  · intro h
    exact le_trans (pow_le_pow_of_le_one hb0 hb1 (show N + 1 ≤ n by omega)) h1

/-- **Offers, worked (Section 13, after Propositions 13.6 and 13.7).** In the round of `Veil.Worked.worked_round_cap`
(`k = 2`, `q̄ = 6/100`, detection `9/10`, the floor `s = 1/100`, `c = γ·ῑ(2)`, `a = 9·10⁻⁵`, `m = 6`, `U` for 90 records
of `10⁻⁷` and 10 of `10⁻⁵`):
* with a planted share of `1/51` and a planted mistake costing `100` (Proposition 14.6 at `e = r = 0`), a payment `g`
  leaves a holder correct exactly when `g < 2`;
* if `2%` of honest seats take an offer, `q̄' = 0.0788`, the escape chance at two authorizers is `0.0389`, not the
  certified `0.0335`, and the common cap falls to `0.2628` (work `26.28`);
* at `10%` the least `k` for the target `0.015` rises from three to four;
* with none taken, `431` offers certify `b ≤ 2%` at `δ_s = 1/6000`;
* a co-signer of the requester's choosing leaves the escape chance at two authorizers `0.162`, against `0.033` for a
  drawn one. -/
theorem worked_offers (c c' U a ρ₂ ρ₁₀ : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hρ₂ : ρ₂ = (6 / 100 + (1 - 6 / 100) * (2 / 100)) + (1 - (6 / 100 + (1 - 6 / 100) * (2 / 100))) * (1 - 9 / 10))
    (hc' : c' = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * ρ₂ ^ 2))
    (hρ₁₀ : ρ₁₀ = (6 / 100 + (1 - 6 / 100) * (10 / 100)) +
      (1 - (6 / 100 + (1 - 6 / 100) * (10 / 100))) * (1 - 9 / 10))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    (∀ g : ℝ, 0 ≤ g → (g / (g + (1 - 0) * (100 - 0)) < 1 / 51 ↔ g < 2)) ∧
      (6 / 100 + (1 - 6 / 100) * (2 / 100) : ℝ) = 197 / 2500 ∧
      |(1 / 100 + (1 - 1 / 100) * ρ₂ ^ 2) - 389 / 10000| ≤ 5 / 100000 ∧
      |(1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ 2) - 335 / 10000| ≤ 5 / 100000 ∧
      |a / (c' * 6 + U) - 2628 / 10000| ≤ 5 / 100000 ∧
      |100 * (a / (c' * 6 + U)) - 2628 / 100| ≤ 5 / 1000 ∧
      (15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2 ∧
      (1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ 3) ≤ 15 / 1000 ∧
      (15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * ρ₁₀ ^ 3 ∧ 1 / 100 + (1 - 1 / 100) * ρ₁₀ ^ 4 ≤ 15 / 1000 ∧
      (∀ n : ℕ, 0 < n → (1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 2 / 100 ↔ 431 ≤ n)) ∧
      |(1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ)) - 162 / 1000| ≤ 5 / 10000 ∧
      |(1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ 2) - 33 / 1000| ≤ 5 / 10000 := by
  subst hc hρ₂ hc' hρ₁₀ hU ha
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro g hg
    have hpos : (0 : ℝ) < g + (1 - 0) * (100 - 0) := by
      norm_num
      linarith
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    constructor <;> intro h <;> linarith
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
  · intro n hn
    rw [root_threshold (1 / 6000) (2 / 100) (by norm_num) (by norm_num) n hn]
    exact plants_98 n
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

/-- **Succession, worked (Section 13, after Proposition 13.5).** In the same round, a fork that kept half a deposit
for each of two parties would turn five priced fronts into ten, so that the adversary holds `11` units where the
regime counts `6`; at the round's cap the certified hazard is then `(11c + U)/(6c + U) = 1.54` times the allotment.
Each good-record party (`u_p = 10⁻⁷`) that renews its configuration every round adds `u₀ − u_p` (`u₀ = 10⁻⁵`) to `U`:
the common cap `a/(6c + U')` falls to `0.2814` with one such party and `0.2201` with ten. -/
theorem worked_succession (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    2 * 5 + 1 = 11 ∧ 5 + 1 = 6 ∧
      |(11 * c + U) / (6 * c + U) - 154 / 100| ≤ 5 / 1000 ∧
      |a / (c * 6 + (U + 1 * (1 / 10 ^ 5 - 1 / 10 ^ 7))) - 2814 / 10000| ≤ 5 / 100000 ∧
      |a / (c * 6 + (U + 10 * (1 / 10 ^ 5 - 1 / 10 ^ 7))) - 2201 / 10000| ≤ 5 / 100000 := by
  subst hc hU ha
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

/-- **The bottleneck's counts, worked (Section 13).**
* Grants made apart (after Proposition 13.3): two grants of `3/50` each fit a free allowance of `1/10` alone and take
  `3/25` together; two services needing `6` each fit a fallback of `10` alone and need `12` together; with `100`
  seats, a quorum of `67` and a coalition of `32`, the margin for lost seats is one, so two withdrawals leave the
  quorum dead.
* A duty on the clock: detection in `2`, a switch of `1` and a run of `3` meet a deadline of `8`; detection in `4` and
  a switch of `2` do not.
* A decision of `10` rounds at `9·10⁻⁶` a round reaches `9·10⁻⁵`, and `9.9·10⁻⁵` if stopping takes a round more.
* Seats (after Proposition 13.6): with `z = 34`, one unit the counts miss at the cap of `5` brings six units and the
  room of `2` to `37`, and seven units at the cap can reach it (at most `7·5 + 2 = 37` seats, each unit at the cap and
  the room the coalition's: a possibility, not an equality); at a cap of `3` the six hold `20` and four hidden units fit,
  five do not; at least `⌈98/3⌉ = 33` units hold seats instead of `⌈98/5⌉ = 20`.
* Quorums that lose seats (after Proposition 13.9): no quorum among `100` tolerates `32` captured and `2` lost
  (`N ≥ 3f + 2x + 1` fails); tolerating `15` lost beside `32` captured takes `127` seats; with `31` seats cut off the
  quorum of `67` stays live, and with a coalition of `32` withholding as well it does not. -/
theorem worked_bottleneck_counts :
    (3 / 50 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) < 3 / 50 + 3 / 50 ∧ (3 / 50 + 3 / 50 : ℝ) = 3 / 25 ∧
      6 ≤ 10 ∧ 10 < 6 + 6 ∧ 67 + 32 + 1 ≤ 100 ∧ 100 < 67 + 32 + 2 ∧
      2 + 1 + 3 ≤ 8 ∧ 8 < 4 + 2 + 3 ∧
      (10 * (9 / 10 ^ 6) : ℝ) = 9 / 10 ^ 5 ∧ (11 * (9 / 10 ^ 6) : ℝ) = 99 / 10 ^ 6 ∧
      harmfulLevel 100 67 = 34 ∧ 34 ≤ 6 * 5 + 2 + 5 ∧ 34 ≤ 7 * 5 + 2 ∧
      6 * 3 + 2 = 20 ∧ 6 * 3 + 2 + 4 * 3 < 34 ∧ 34 ≤ 6 * 3 + 2 + 5 * 3 ∧
      (98 + 3 - 1) / 3 = 33 ∧ (98 + 5 - 1) / 5 = 20 ∧
      100 < 3 * 32 + 2 * 2 + 1 ∧ 3 * 32 + 2 * 15 + 1 = 127 ∧ 67 + 31 ≤ 100 ∧ 100 < 67 + 31 + 32 := by
  norm_num [harmfulLevel]

/-! ## Section 14 -/

/-- The weight of the outcome `ω` when event `i` occurs with chance `p i`, independently. -/
def bernWeight {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i, if ω i then p i else 1 - p i

/-- (helper) The weights of independent events factor: the total of `bernWeight p ω · ∏ i, g i (ω i)` over the
outcomes is `∏ i, (p i · g i true + (1 − p i) · g i false)`. -/
theorem sum_bern_prod {n : ℕ} (p : Fin n → ℝ) (g : Fin n → Bool → ℝ) :
    ∑ ω : Fin n → Bool, bernWeight p ω * ∏ i, g i (ω i) = ∏ i, (p i * g i true + (1 - p i) * g i false) := by
  unfold bernWeight
  have e : ∀ ω : Fin n → Bool, (∏ i, if ω i then p i else 1 - p i) * ∏ i, g i (ω i) =
      ∏ i, (if ω i then p i else 1 - p i) * g i (ω i) := by
    intro ω
    rw [← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun ω _ => e ω)]
  refine (Fintype.prod_sum (fun (j : Fin n) (b : Bool) => (if b then p j else 1 - p j) * g j b)).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- (helper) The weights of the outcomes total `1`. -/
theorem sum_bern_one {n : ℕ} (p : Fin n → ℝ) : ∑ ω : Fin n → Bool, bernWeight p ω = 1 := by
  have h := sum_bern_prod p (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  refine Finset.prod_eq_one fun i _ => ?_
  ring

/-- (helper) The chance that none of the `n` events occurs is `∏ (1 − p i)`. -/
theorem sum_bern_none {n : ℕ} (p : Fin n → ℝ) :
    ∑ ω : Fin n → Bool, bernWeight p ω * (if ∀ i, ω i = false then 1 else 0) = ∏ i, (1 - p i) := by
  have h := sum_bern_prod p (fun _ b => if b = false then (1 : ℝ) else 0)
  have e : ∀ ω : Fin n → Bool,
      (if ∀ i, ω i = false then (1 : ℝ) else 0) = ∏ i, (if ω i = false then (1 : ℝ) else 0) := by
    intro ω
    by_cases hall : ∀ i, ω i = false
    · rw [if_pos hall]
      symm
      exact Finset.prod_eq_one fun i _ => by rw [if_pos (hall i)]
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨i, hi⟩ := hall
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])
  rw [Finset.sum_congr rfl (fun ω _ => by rw [e ω]), h]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- **A reporting channel's rate (Section 14, "Review under a flood").** If the regime's own checks surface hidden
evidence in a round with chance `λ`, and a channel finds, independently of them, a share `r` of what they have not
found, the evidence surfaces in the round with chance `1 − (1 − λ)(1 − r)`. -/
theorem combined_rate (lam r : ℝ) :
    ∑ ω : Fin 2 → Bool, bernWeight ![lam, r] ω * (if ω 0 || ω 1 then 1 else 0) = 1 - (1 - lam) * (1 - r) := by
  have e : ∀ ω : Fin 2 → Bool, bernWeight ![lam, r] ω * (if ω 0 || ω 1 then 1 else 0) =
      bernWeight ![lam, r] ω - bernWeight ![lam, r] ω * (if ∀ i, ω i = false then 1 else 0) := by
    intro ω
    have hiff : (∀ i, ω i = false) ↔ ω 0 = false ∧ ω 1 = false := by
      constructor
      · intro h
        exact ⟨h 0, h 1⟩
      · rintro ⟨h0, h1⟩ i
        fin_cases i
        · exact h0
        · exact h1
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> simp [hiff, h0, h1]
  rw [Finset.sum_congr rfl (fun ω _ => e ω), Finset.sum_sub_distrib, sum_bern_one, sum_bern_none,
    Fin.prod_univ_two]
  simp

/-- **The reporting channel, worked (Section 14).** At `λ = 1/50` and `r = 1/100` the rate is `149/5000`; the least
window for `z = 1/20` falls from `149` rounds (`Veil.lock_example`) to `100`; and an attempt found at once with chance
`1/10` or later at the rate is found within `50` rounds with chance `0.802`, against `0.672` without the channel. -/
theorem worked_report_channel :
    1 - (1 - 1 / 50 : ℝ) * (1 - 1 / 100) = 149 / 5000 ∧
      (1 - 149 / 5000 : ℝ) ^ 100 ≤ 1 / 20 ∧ (1 / 20 : ℝ) < (1 - 149 / 5000) ^ 99 ∧
      |1 / 10 + (1 - 1 / 10) * (1 - (1 - 149 / 5000 : ℝ) ^ 50) - 802 / 1000| ≤ 5 / 10000 ∧
      |1 / 10 + (1 - 1 / 10) * (1 - (1 - 1 / 50 : ℝ) ^ 50) - 672 / 1000| ≤ 5 / 10000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

/-- The escape bound `ῑ(k) = s + (1 − s)·ρ^k` at `k` authorizers. -/
def escBound (s ρ : ℝ) (k : ℕ) : ℝ := s + (1 - s) * ρ ^ k

/-- **Each step is `ρ_A` times the last (Section 14, after Proposition 14.4).** What the `(k + 2)`-th authorizer
saves is `ρ_A` times what the `(k + 1)`-th saves; so the ratio of two successive savings is `1/ρ_A`. -/
theorem escape_step_ratio (s ρ : ℝ) (k : ℕ) :
    escBound s ρ (k + 1) - escBound s ρ (k + 2) = ρ * (escBound s ρ k - escBound s ρ (k + 1)) := by
  unfold escBound
  ring

/-- **The steps, worked (Section 14, after Proposition 14.4).** ON HOLD (the conjunct for the move, `9.5·10⁻⁵`, reads
the hazard as adding over classes, Proposition 14.4(1)): paper statement under review. In the worked round (`s = 1/100`, `ρ_A = 77/500`), the
third authorizer saves `0.0199` per unit of exposure and the second `0.129`, a ratio of exactly `1/ρ_A = 500/77`,
`6.49`. With half of every party's exposure, at the common cap `θ = a/(6c + U)`, in each of two classes, moving the
second authorizer of one class to be the third of the other raises the hazard `γ·6·(θ/2)·(0.129 − 0.0199)` by
`9.5·10⁻⁵`; and the worst class's escape bound rises from `ῑ(2) = 0.0335` to `ῑ(1) = 0.162`. -/
theorem worked_escape_steps (c U a : ℝ) (hc : c = 1 / 1000 * escBound (1 / 100) (77 / 500) 2)
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |escBound (1 / 100) (77 / 500) 1 - escBound (1 / 100) (77 / 500) 2 - 129 / 1000| ≤ 5 / 10000 ∧
      |escBound (1 / 100) (77 / 500) 2 - escBound (1 / 100) (77 / 500) 3 - 199 / 10000| ≤ 5 / 100000 ∧
      (escBound (1 / 100) (77 / 500) 1 - escBound (1 / 100) (77 / 500) 2) /
          (escBound (1 / 100) (77 / 500) 2 - escBound (1 / 100) (77 / 500) 3) = 500 / 77 ∧
      |(500 / 77 : ℝ) - 649 / 100| ≤ 5 / 1000 ∧
      |1 / 1000 * 6 * (a / (6 * c + U) / 2) *
          ((escBound (1 / 100) (77 / 500) 1 - escBound (1 / 100) (77 / 500) 2) -
            (escBound (1 / 100) (77 / 500) 2 - escBound (1 / 100) (77 / 500) 3)) - 95 / 1000000| ≤ 5 / 10000000 ∧
      |escBound (1 / 100) (77 / 500) 2 - 335 / 10000| ≤ 5 / 100000 ∧
      |escBound (1 / 100) (77 / 500) 1 - 162 / 1000| ≤ 5 / 10000 := by
  subst hc hU ha
  unfold escBound
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

/-- **The move on a box, worked (Section 14, after Proposition 14.4).** ON HOLD (Proposition 14.4(4)): paper
statement under review. On the box `ρ_A ∈ [0.12, 0.154]`,
`s ∈ [0, 1/100]`: the ratio of the second authorizer's saving to the third's, `1/ρ_A`, is largest at `ρ_A = 0.12`,
where it is `8.33`; and the largest saving of the second, `(1 − s)ρ(1 − ρ)`, over the least saving of the third,
`(1 − s)ρ²(1 − ρ)`, each over the whole box, is `10.39`. -/
theorem worked_escape_box :
    (∀ ρ ∈ Set.Icc (12 / 100 : ℝ) (154 / 1000), 1 / ρ ≤ 1 / (12 / 100)) ∧ |1 / (12 / 100 : ℝ) - 833 / 100| ≤ 5 / 1000 ∧
      (∀ ρ ∈ Set.Icc (12 / 100 : ℝ) (154 / 1000), ∀ s ∈ Set.Icc (0 : ℝ) (1 / 100),
        (1 - s) * ρ * (1 - ρ) ≤ (1 - 0) * (154 / 1000) * (1 - 154 / 1000) ∧
          (1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100) ≤ (1 - s) * ρ ^ 2 * (1 - ρ)) ∧
      |(1 - 0) * (154 / 1000 : ℝ) * (1 - 154 / 1000) / ((1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100)) -
          1039 / 100| ≤ 5 / 1000 := by
  refine ⟨fun ρ hρ => one_div_le_one_div_of_le (by norm_num) hρ.1, by rw [abs_le]; constructor <;> norm_num,
    fun ρ hρ s hs => ?_, by rw [abs_le]; constructor <;> norm_num⟩
  obtain ⟨hρ1, hρ2⟩ := hρ
  obtain ⟨hs1, hs2⟩ := hs
  have hA1 : 0 ≤ (154 / 1000 - ρ) * (846 / 1000 - ρ) := mul_nonneg (by linarith) (by linarith)
  have hA : ρ * (1 - ρ) ≤ 154 / 1000 * (1 - 154 / 1000) := by nlinarith
  have hA0 : 0 ≤ ρ * (1 - ρ) := mul_nonneg (by linarith) (by linarith)
  have hB1 : 0 ≤ (ρ - 12 / 100) * (ρ * (1 - ρ - 12 / 100) + 12 / 100 * (1 - 12 / 100)) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
  have hB : (12 / 100 : ℝ) ^ 2 * (1 - 12 / 100) ≤ ρ ^ 2 * (1 - ρ) := by nlinarith
  have hB0 : 0 ≤ ρ ^ 2 * (1 - ρ) := mul_nonneg (by positivity) (by linarith)
  have hsA := mul_nonneg hs1 hA0
  have hsB := mul_nonneg (show (0 : ℝ) ≤ 1 / 100 - s by linarith) hB0
  constructor
  · nlinarith
  · nlinarith

/-- An effect's route: the visits it makes (`Veil.Visit`: an observation, and whether the visit can veto) and the
state of its destination when the effect takes place, on which its harm depends. -/
structure EffectRoute (S : Type) where
  visits : List (Visit S)
  acts : S

/-- **Proposition 14.5 (check and effect in one step), first part.** A route on which the destination's state is
changed after the check shows at the check (its only veto-capable visit, `hC`) the observation `s` that a required
route also shows at a veto-capable visit. Then no public gate passes the required route and stops the changed one.
-/
theorem check_then_change {S : Type} (s : S) (R C : List (Visit S))
    (hR : ∃ v ∈ R, v.veto = true ∧ v.obs = s) (hC : ∀ v ∈ C, v.veto = true → v.obs = s) :
    ¬ ∃ g : S → Bool, passes g R = true ∧ passes g C = false := by
  rintro ⟨g, hgR, hgC⟩
  obtain ⟨v, hv, hveto, hobs⟩ := hR
  have h1 : g s = true := by
    have h := (passes_iff g R).mp hgR v hv hveto
    rwa [hobs] at h
  obtain ⟨u, hu, huveto, hug⟩ := (passes_eq_false_iff g C).mp hgC
  rw [hC u hu huveto, h1] at hug
  exact Bool.noConfusion hug

/-- **Proposition 14.5, second part.** If the check and the effect are one step, every veto-capable visit of the
route observes the state the effect acts on; then, when there is such a visit, the public gate that permits exactly
the harmless states passes the route exactly when its effect is harmless. -/
theorem one_step_enforces {S : Type} (harm : S → Bool) (r : EffectRoute S)
    (hone : ∀ v ∈ r.visits, v.veto = true → v.obs = r.acts) (hv : ∃ v ∈ r.visits, v.veto = true) :
    passes (fun o => !harm o) r.visits = !harm r.acts := by
  cases hh : harm r.acts
  · show passes (fun o => !harm o) r.visits = true
    rw [passes_iff]
    intro v hv' hveto
    show (!harm v.obs) = true
    rw [hone v hv' hveto, hh]
    rfl
  · show passes (fun o => !harm o) r.visits = false
    rw [passes_eq_false_iff]
    obtain ⟨v, hv', hveto⟩ := hv
    refine ⟨v, hv', hveto, ?_⟩
    show (!harm v.obs) = false
    rw [hone v hv' hveto, hh]
    rfl

/-- **Order of service, worked (Section 14, Proposition 14.3 and before it).** ON HOLD (the numbers are Proposition
14.3(1)'s and (2)'s bounds; only their arithmetic is stated): paper statement under review. Review completes `Ω = 20` a round after
`T = 1`; an urgent class of burst `10` and rate `2` is served first, the rest (burst `40`, rate `14`) after it.
* Urgent work waits at most `T + (Ω·τ_R + 10)/Ω`: `1.5`, `2`, `2.5` and `3.5` rounds when reviews hold a seat `0`,
  `1/2`, `1` and `2` rounds; the rest wait at most `T_2 + 40/R_2 = 35/9`, within `3.9`, with `R_2 = 20 − 2` and
  `T_2 = (Ω·T + 10)/R_2`.
* A reserve of `5` gives the urgent class `1 + 10/5 = 3` rounds and the rest `1 + 40/15`, `3.7`; it beats order of
  service exactly when reviews hold a seat more than `1.5` rounds, and a reserve of `10` more than half a round.
* Seats of `5` a round that start nothing they cannot leave give `T + min(10/5, (15·τ_R + 10)/20)`: `1.5`, `1.875`,
  `2.25` and `3` at the same holds, never worse than either. -/
theorem worked_order_of_service :
    (1 + (20 * 0 + 10) / 20 : ℝ) = 3 / 2 ∧ (1 + (20 * (1 / 2) + 10) / 20 : ℝ) = 2 ∧
      (1 + (20 * 1 + 10) / 20 : ℝ) = 5 / 2 ∧ (1 + (20 * 2 + 10) / 20 : ℝ) = 7 / 2 ∧
      ((20 * 1 + 0 + 10) / (20 - 2) + 40 / (20 - 2) : ℝ) = 35 / 9 ∧ |(35 / 9 : ℝ) - 39 / 10| ≤ 5 / 100 ∧
      (1 + 10 / 5 : ℝ) = 3 ∧ |(1 + 40 / 15 : ℝ) - 37 / 10| ≤ 5 / 100 ∧
      (∀ τ : ℝ, 0 ≤ τ → ((1 + 10 / 5 : ℝ) < 1 + (20 * τ + 10) / 20 ↔ 3 / 2 < τ)) ∧
      (∀ τ : ℝ, 0 ≤ τ → ((1 + 10 / 10 : ℝ) < 1 + (20 * τ + 10) / 20 ↔ 1 / 2 < τ)) ∧
      (1 + min (10 / 5) ((15 * 0 + 10) / 20) : ℝ) = 3 / 2 ∧
      (1 + min (10 / 5) ((15 * (1 / 2) + 10) / 20) : ℝ) = 15 / 8 ∧
      (1 + min (10 / 5) ((15 * 1 + 10) / 20) : ℝ) = 9 / 4 ∧
      (1 + min (10 / 5) ((15 * 2 + 10) / 20) : ℝ) = 3 ∧
      (∀ τ : ℝ, 0 ≤ τ → 1 + min (10 / 5) ((15 * τ + 10) / 20) ≤ min (1 + 10 / 5) (1 + (20 * τ + 10) / 20)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [abs_le]; constructor <;> norm_num,
    by norm_num, by rw [abs_le]; constructor <;> norm_num, ?_, ?_, by norm_num [min_def], by norm_num [min_def],
    by norm_num [min_def], by norm_num [min_def], ?_⟩
  · intro τ _
    constructor <;> intro h <;> linarith
  · intro τ _
    constructor <;> intro h <;> linarith
  · intro τ hτ
    have h1 : min (10 / 5 : ℝ) ((15 * τ + 10) / 20) ≤ 10 / 5 := min_le_left _ _
    have h2 : min (10 / 5 : ℝ) ((15 * τ + 10) / 20) ≤ (15 * τ + 10) / 20 := min_le_right _ _
    exact le_min (by linarith) (by linarith)

/-- **The defenses, worked (Section 14).**
* A party that pays its own judge adds its leverage to the gain: a leverage of `10` raises the share of plants
  needed from `1/101` to `11/111` (Proposition 14.6 at `g = 1 + 10`, `e = r = 0`, `L = 100`).
* With `5` bad records expected in a checker's data, an answer certified at `100` changes with chance at most
  `5/101`, `0.0495`, and at `500` at most `5/501`, `0.0100`.
* With none passed, `83` planted copies certify a pass chance below `1/10` at `δ_s = 1/6000`, while `8` certify only
  `0.66`.
* Inputs (Proposition 14.7): with `ε₂ = 1/100`, `n_ε + 1 = 100`, screening that stops `99%` and `10⁸` units, the
  coalition and newcomers may supply a share `10⁻⁶`, `100` units; at `B_k = 1/10`, `1,000`.
* Input the adversary can reach (Section 14, "Influence through shared state"): if a tenth of all exposure reads it,
  charged at `c` beside the deliberate term, the common cap `a/(c·(6 + 100/10) + U)` falls to `0.140`; if all of it
  does, `a/(c·(6 + 100) + U)`, to `0.025`. -/
theorem worked_defense_numbers (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    ((1 + 10 : ℝ) + 0) / (((1 + 10) + 0) + (1 - 0) * (100 - 0)) = 11 / 111 ∧
      |(5 : ℝ) / (100 + 1) - 495 / 10000| ≤ 5 / 100000 ∧ |(5 : ℝ) / (500 + 1) - 100 / 10000| ≤ 5 / 100000 ∧
      (∀ n : ℕ, 0 < n → (1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 10 ↔ 83 ≤ n)) ∧
      |1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 8) - 66 / 100| ≤ 5 / 1000 ∧
      (1 / 100 : ℝ) * 100 / ((1 - 99 / 100) * 10 ^ 8) = 1 / 10 ^ 6 ∧ (1 / 10 ^ 6 : ℝ) * 10 ^ 8 = 100 ∧
      (100 : ℝ) / (1 / 10) = 1000 ∧
      |a / (c * (6 + 100 / 10) + U) - 140 / 1000| ≤ 5 / 10000 ∧
      |a / (c * (6 + 100) + U) - 25 / 1000| ≤ 5 / 10000 := by
  subst hc hU ha
  refine ⟨by norm_num, by rw [abs_le]; constructor <;> norm_num, by rw [abs_le]; constructor <;> norm_num, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by rw [abs_le]; constructor <;> norm_num,
    by rw [abs_le]; constructor <;> norm_num⟩
  · intro n hn
    rw [root_threshold (1 / 6000) (1 / 10) (by norm_num) (by norm_num) n hn]
    exact pow_threshold (1 - 1 / 10) (1 / 6000) (by norm_num) (by norm_num) 82 (by norm_num) (by norm_num) n
  · have hA := (root_threshold (1 / 6000) (665 / 1000) (by norm_num) (by norm_num) 8 (by norm_num)).mpr
      (by norm_num)
    have hB : ¬ (1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / (8 : ℕ)) ≤ 655 / 1000) := fun h =>
      absurd ((root_threshold (1 / 6000) (655 / 1000) (by norm_num) (by norm_num) 8 (by norm_num)).mp h)
        (by norm_num)
    push_cast at hA hB
    rw [abs_le]
    constructor <;> linarith

end Veil.Effects
