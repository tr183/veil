/-
Answering for Successors II: statements of milestone 6 (§9, a parent that is a swarm: Proposition 10, Corollaries
10.1 and 10.2, the balanced split, the three examples and the two further consequences), 2 December 2026, version 2
(Statements_M6_v2.lean, built by build_m6_final.py from Statements_M6_final.lean, 58327089ae8ad7f5…).
Paper: Answering for Successors II, the fourteenth draft of 2 December 2026 (sha256 9ce29f9607f96a64…), §9 from "A
parent that is a swarm" to "What is known", and the paragraph "Proposition 10 and the examples of a swarm" of the
computational record.
REVIEWED AND BLIND-READ. The statements were drafted against an earlier draft (4b574b7a0f64c7ac…). An AI reviewer
compared them with the thirteenth draft (2f7b6f612f54991e…), and they carry the changes it proposed (REVIEW_OF_M6.md):
`dilution_any_split` (must), `shared_gains_stronger`, `attribution_two_members`, `tcLaw` and `two_checkers`,
`corollary10_1_not_sufficient` (should), and the docstrings that quote the sentences changed since. A second AI
reader then read them, first from the statements alone and then against the fourteenth draft named above. It found
none of the 36 false, vacuous or contradictory on its hypotheses (BLIND_READ_M6_2026-12-02.md). At its request,
version 2 changes the docstrings of `tcLaw`, `unshared_not_linear`, `dilution_any_split`,
`corollary10_1_not_sufficient` and `two_checkers`, and this header. No statement and no definition is changed, and
no hypothesis is dropped or added. `CoalitionProof` is (10) of the paper: no coalition gains, even with transfers
among its members, by a joint deviation from g. It is not coalition-proofness in the sense of game theory
(Bernheim, Peleg and Whinston), where only deviations that are themselves stable count.
EVERY PROOF IS OPEN HERE (`sorry`).
Numbers: tools/paper_ii/swarm/ (dilution.py d18d947e1b3ab4f5…, collusion.py aecaf4e6e3db509d…, attribution_case.py
c673c28b39c99b7b…, check_prop10.py 0eac300517aed7e3…, lp_exact.py 0330ef28365bf524…). Design notes: DESIGN_M6.md.

Copied word for word, and not changed, from milestone 5 (Statements_M5_final.lean, 0af5278bd6d8dddb…): the
`variable` line of its `section Stake`, and the definitions `IsLaw`, `expect`, `tv`, `mixture`, `CareBest` and
`RangeAtMost` with their docstrings. In milestone 5 they lie inside a `noncomputable section`, and here too.
No statement of milestone 5 is restated here. The statements were drafted on the expectation that a proof of
`proposition10` would use `proposition9_interval` of Proofs_M5b.lean. The proof in Proofs_M6a_v2.lean does not: it
goes directly, by Farkas' lemma (copied from Proofs_M5b.lean). The file has 36 theorems.

How the swarm is represented.
* Members are a finite type `M`. Member i chooses an action from a finite type `Act i`. A joint action gives every
  member an action (`Joint Act`). `g` is the intended joint action.
* Records are a finite type `Z`. `P a` is the law of the record when the members choose `a`, as a real vector.
  That each `P a` is a law is a hypothesis, stated where it is used.
* `c i a` is member i's cost at the joint action `a`, counting any private gain it forgoes. Going from `g` to `a`
  saves member i the amount `c i g - c i a`. A cost may depend on what the others do.
* A rule is `w : M → Z → ℝ`: member i is paid `w i z`, in units it values, and values a payment at its expected
  value. "At least as good" is weak (≤). One simultaneous choice; the laws are known; no process and no time.
* A coalition is a nonempty finite set of members. A joint deviation of S is any `a ≠ g` that agrees with `g`
  outside S. (10) is asked of every coalition and every joint deviation of it (`CoalitionProof`), or of a class of
  coalitions (`CoalitionProofOn`): single members, or the whole swarm.
* Proposition 10 is stated twice: for any finite set `D` of pairs, each with a coalition, a law and a saving
  (`proposition10`, which is what the proof uses), and for the paper's pairs, read off the game (`pairs`,
  `proposition10_game`). `deters_iff_coalitionProof` says that the second is the first with `D = pairs g`.
-/
/- Proofs_M6a_v2.lean, 2 December 2026: part A of the proofs of milestone 6, §9 of Paper II, the 16 general
theorems from `proposition10` to `unshared_not_linear`. The header above, the imports, every definition and
structure, and the statements of these 16 theorems are copied word for word from Statements_M6_v2.lean (sha256
d582bd7b5e2ea44c…); "every proof is open here" describes that file, not this one. Version 2 changes comments and
docstrings only; the proofs are those of Proofs_M6a.lean (7b536c4fac5f60d8…). The theorems of the examples
(`dilution_model` to `instances_M6`) are proved in Proofs_M6b_v2.lean and are left out here; their definitions are
kept. Helper lemmas are added; their names begin with `m6a_`. Those taken from
Proofs_M5b.lean (milestone 5) are copied with the prefix `m5b_` changed to `m6a_`, and milestone 5's
`proposition9_interval` is `m6a_proposition9_interval` here. Proposition 10 is proved by the direct route: Farkas'
lemma (milestone 5's Farkas–Bartl lemma) on the system in the values w_i(z), with the best rule against a fixed α
for the necessary direction. No open proof, no `native_decide`, no new axiom. -/
import Mathlib

open scoped BigOperators

namespace AfS

noncomputable section

/-! ### Copied word for word from Statements_M5_final.lean (milestone 5), `section Stake` -/

section Stake

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- A law on a finite set: nonnegative, adding to 1. -/
def IsLaw (P : Z → ℝ) : Prop := (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1

/-- The expected payment of the rule `w` when the record has the law `P`. -/
def expect (P w : Z → ℝ) : ℝ := ∑ z, P z * w z

/-- Total variation distance: half the sum of the absolute differences. -/
def tv (P Q : Z → ℝ) : ℝ := (∑ z, |P z - Q z|) / 2

/-- The mixture of the alternatives' laws `P a` with weights `α a`. -/
def mixture (α : A → ℝ) (P : A → Z → ℝ) : Z → ℝ := fun z => ∑ a, α a * P a z

/-- **The rule `w` makes care at least as good as every alternative.** Care gives the record the law `Pg`, and
alternative `a` the law `Pa a`. "Care costs the parent Δ_a more than alternative a, counting any private gain it
forgoes." The parent is paid `w` of the record "in units it values", and values a payment at its expected value. -/
def CareBest (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (w : Z → ℝ) : Prop :=
  ∀ a, Δ a ≤ expect Pg w - expect (Pa a) w

/-- "The payments lie in an interval of length V": a rule with range at most `V`. -/
def RangeAtMost (V : ℝ) (w : Z → ℝ) : Prop := ∃ c, ∀ z, c ≤ w z ∧ w z ≤ c + V

end Stake

/-! #### Helper lemmas (added in Proofs_M6a.lean; not part of the reviewed statements). The first twelve are copied
from Proofs_M5b.lean, with `m5b_` renamed `m6a_`. -/

section M6aHelpers

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- Farkas–Bartl over the reals: a linear functional that is nonnegative wherever finitely many linear functionals
are nonnegative is a nonnegative combination of them. Induction on the finite set of functionals. -/
theorem m6a_farkas_bartl {W ι : Type*} [AddCommGroup W] [Module ℝ W] (s : Finset ι) :
    ∀ (ℓ : ι → W →ₗ[ℝ] ℝ) (b : W →ₗ[ℝ] ℝ), (∀ x, (∀ i ∈ s, 0 ≤ ℓ i x) → 0 ≤ b x) →
      ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ x, b x = ∑ i ∈ s, y i * ℓ i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ℓ b hb
    refine ⟨fun _ => 0, fun _ => le_refl _, fun x => ?_⟩
    have h1 := hb x (by simp)
    have h2 := hb (-x) (by simp)
    rw [map_neg] at h2
    simp only [Finset.sum_empty]
    linarith
  | insert j s hj ih =>
    intro ℓ b hb
    by_cases hcase : ∀ x, (∀ i ∈ s, 0 ≤ ℓ i x) → 0 ≤ b x
    · obtain ⟨y, hy0, hy⟩ := ih ℓ b hcase
      refine ⟨fun i => if i = j then 0 else y i, fun i => ?_, fun x => ?_⟩
      · by_cases hij : i = j
        · simp [hij]
        · simp [hij, hy0 i]
      · rw [Finset.sum_insert hj, hy x]
        dsimp only
        rw [ite_eq_left rfl, zero_mul, zero_add]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [ite_eq_right hij]
    · push Not at hcase
      obtain ⟨x0, hx0, hbx0⟩ := hcase
      have hax0 : ℓ j x0 < 0 := by
        by_contra hcon
        push Not at hcon
        have := hb x0 (by
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hcon
          · exact hx0 i hi)
        linarith
      have hane : ℓ j x0 ≠ 0 := ne_of_lt hax0
      have hx' : ∀ (f : W →ₗ[ℝ] ℝ) (x : W),
          f (x - (ℓ j x / ℓ j x0) • x0) = f x - f x0 / ℓ j x0 * ℓ j x := by
        intro f x
        rw [map_sub, map_smul, smul_eq_mul]
        ring
      have key : ∀ x, (∀ i ∈ s, 0 ≤ (ℓ i - (ℓ i x0 / ℓ j x0) • ℓ j) x) →
          0 ≤ (b - (b x0 / ℓ j x0) • ℓ j) x := by
        intro x hx
        have h := hb (x - (ℓ j x / ℓ j x0) • x0) (by
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [hx', div_self hane, one_mul, sub_self]
          · have := hx i hi
            rw [hx']
            simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using this)
        rw [hx'] at h
        simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using h
      obtain ⟨y, hy0, hy⟩ :=
        ih (fun i => ℓ i - (ℓ i x0 / ℓ j x0) • ℓ j) (b - (b x0 / ℓ j x0) • ℓ j) key
      refine ⟨fun i => if i = j then (b x0 - ∑ k ∈ s, y k * ℓ k x0) / ℓ j x0 else y i,
        fun i => ?_, fun x => ?_⟩
      · by_cases hij : i = j
        · simp only [hij]
          apply div_nonneg_of_nonpos
          · have : 0 ≤ ∑ k ∈ s, y k * ℓ k x0 :=
              Finset.sum_nonneg (fun k hk => mul_nonneg (hy0 k) (hx0 k hk))
            linarith
          · exact le_of_lt hax0
        · simp only [hij, ite_false]
          exact hy0 i
      · have e1 := hy x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at e1
        rw [Finset.sum_insert hj]
        dsimp only
        rw [ite_eq_left rfl]
        have e3 : ∑ i ∈ s, (if i = j then (b x0 - ∑ k ∈ s, y k * ℓ k x0) / ℓ j x0 else y i) * ℓ i x
            = ∑ i ∈ s, y i * ℓ i x := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          rw [ite_eq_right hij]
        rw [e3]
        have e2 : ∑ i ∈ s, y i * (ℓ i x - ℓ i x0 / ℓ j x0 * ℓ j x)
            = ∑ i ∈ s, y i * ℓ i x - (∑ i ∈ s, y i * ℓ i x0) / ℓ j x0 * ℓ j x := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
        rw [e2] at e1
        rw [sub_div, sub_mul]
        linarith

/-- Farkas' lemma for a system of linear inequalities `d i ≤ ∑ z, c i z * w z`: if it has no solution, a nonnegative
combination of the rows is zero and has a positive right side. -/
theorem m6a_farkas_ineq {ι Y : Type*} [Fintype ι] [Fintype Y] (c : ι → Y → ℝ) (d : ι → ℝ)
    (h : ¬ ∃ w : Y → ℝ, ∀ i, d i ≤ ∑ z, c i z * w z) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ z, ∑ i, y i * c i z = 0) ∧ 0 < ∑ i, y i * d i := by
  classical
  let F : ι → ((Y → ℝ) × ℝ) →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun x => ∑ z, c i z * x.1 z - x.2 * d i
      map_add' := fun x x' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun z _ => by ring)
        · ring }
  let G : Option ι → ((Y → ℝ) × ℝ) →ₗ[ℝ] ℝ := fun o => Option.elim o (LinearMap.snd ℝ (Y → ℝ) ℝ) F
  have hGn : ∀ x, G none x = x.2 := fun x => rfl
  have hGs : ∀ i x, G (some i) x = ∑ z, c i z * x.1 z - x.2 * d i := fun i x => rfl
  obtain ⟨y, hy0, hy⟩ := m6a_farkas_bartl (Finset.univ : Finset (Option ι)) G
    (-(LinearMap.snd ℝ (Y → ℝ) ℝ)) (by
      intro x hx
      have ht : 0 ≤ x.2 := by
        have := hx none (Finset.mem_univ _)
        rwa [hGn] at this
      simp only [LinearMap.neg_apply, LinearMap.snd_apply, neg_nonneg]
      by_contra hpos
      push Not at hpos
      apply h
      refine ⟨fun z => x.1 z / x.2, fun i => ?_⟩
      have := hx (some i) (Finset.mem_univ _)
      rw [hGs] at this
      have e : ∑ z, c i z * (x.1 z / x.2) = (∑ z, c i z * x.1 z) / x.2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun z _ => by ring)
      rw [e, le_div_iff₀ hpos]
      linarith)
  refine ⟨fun i => y (some i), fun i => hy0 _, fun z0 => ?_, ?_⟩
  · have := hy (fun z => if z = z0 then 1 else 0, 0)
    rw [Fintype.sum_option] at this
    simp only [hGn, hGs, LinearMap.neg_apply, LinearMap.snd_apply, neg_zero, mul_zero, zero_mul,
      sub_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    linarith
  · have := hy (0, 1)
    rw [Fintype.sum_option] at this
    simp only [hGn, hGs, LinearMap.neg_apply, LinearMap.snd_apply, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, one_mul, zero_sub, mul_neg, mul_one, Finset.sum_neg_distrib] at this
    have := hy0 none
    linarith

theorem m6a_expect_sub (P Q w : Z → ℝ) : expect P w - expect Q w = ∑ z, (P z - Q z) * w z := by
  simp only [expect, ← Finset.sum_sub_distrib, sub_mul]

theorem m6a_sum_mixture (α : A → ℝ) (P : A → Z → ℝ) :
    ∑ z, mixture α P z = ∑ a, α a * ∑ z, P a z := by
  simp only [mixture, Finset.mul_sum]
  exact Finset.sum_comm

theorem m6a_expect_mixture (α : A → ℝ) (P : A → Z → ℝ) (w : Z → ℝ) :
    expect (mixture α P) w = ∑ a, α a * expect (P a) w := by
  simp only [expect, mixture, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem m6a_weighted (α : A → ℝ) (hα : ∑ a, α a = 1) (Pg : Z → ℝ) (Pa : A → Z → ℝ) (w : Z → ℝ) :
    ∑ a, α a * (expect Pg w - expect (Pa a) w) = expect Pg w - expect (mixture α Pa) w := by
  rw [m6a_expect_mixture]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα, one_mul]

theorem m6a_adv_shift (P Q w : Z → ℝ) (m : ℝ) (hPQ : ∑ z, P z = ∑ z, Q z) :
    expect P w - expect Q w = ∑ z, (P z - Q z) * (w z - m) := by
  rw [m6a_expect_sub]
  have : ∑ z, (P z - Q z) * (w z - m)
      = ∑ z, (P z - Q z) * w z - (m * ∑ z, P z - m * ∑ z, Q z) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  rw [this, hPQ, sub_self, sub_zero]

theorem m6a_tv_mul (P Q : Z → ℝ) (B L : ℝ) :
    (B + L) * tv P Q = ∑ z, |P z - Q z| * ((B + L) / 2) := by
  rw [tv, ← Finset.sum_mul]
  ring

/-- The advantage of a rule with payments in [−L, B] is at most (B + L)·TV, when the two laws have the same total. -/
theorem m6a_adv_le (P Q w : Z → ℝ) (B L : ℝ) (hPQ : ∑ z, P z = ∑ z, Q z)
    (hw : ∀ z, -L ≤ w z ∧ w z ≤ B) : expect P w - expect Q w ≤ (B + L) * tv P Q := by
  rw [m6a_adv_shift P Q w ((B - L) / 2) hPQ, m6a_tv_mul]
  apply Finset.sum_le_sum
  intro z _
  have h1 : |w z - (B - L) / 2| ≤ (B + L) / 2 :=
    abs_le.2 ⟨by linarith [(hw z).1], by linarith [(hw z).2]⟩
  calc (P z - Q z) * (w z - (B - L) / 2) ≤ |(P z - Q z) * (w z - (B - L) / 2)| := le_abs_self _
    _ = |P z - Q z| * |w z - (B - L) / 2| := abs_mul _ _
    _ ≤ |P z - Q z| * ((B + L) / 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem m6a_p9_forward (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B L : ℝ) (hg : ∑ z, Pg z = 1)
    (ha : ∀ a, ∑ z, Pa a z = 1) (w : Z → ℝ) (hw : ∀ z, -L ≤ w z ∧ w z ≤ B) (hc : CareBest Pg Pa Δ w)
    (α : A → ℝ) (hα : IsLaw α) : ∑ a, α a * Δ a ≤ (B + L) * tv Pg (mixture α Pa) := by
  have hmix : ∑ z, mixture α Pa z = 1 := by
    rw [m6a_sum_mixture]
    simp only [ha, mul_one, hα.2]
  calc ∑ a, α a * Δ a ≤ ∑ a, α a * (expect Pg w - expect (Pa a) w) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hc a) (hα.1 a))
    _ = expect Pg w - expect (mixture α Pa) w := m6a_weighted α hα.2 Pg Pa w
    _ ≤ (B + L) * tv Pg (mixture α Pa) := m6a_adv_le Pg _ w B L (hg.trans hmix.symm) hw

/-- The converse direction of Proposition 9 for payments in [−L, B], by Farkas' lemma. -/
theorem m6a_p9_backward (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B L : ℝ) (hBL : -L ≤ B)
    (hg : ∑ z, Pg z = 1) (ha : ∀ a, ∑ z, Pa a z = 1)
    (H : ∀ α : A → ℝ, IsLaw α → ∑ a, α a * Δ a ≤ (B + L) * tv Pg (mixture α Pa)) :
    ∃ w : Z → ℝ, (∀ z, -L ≤ w z ∧ w z ≤ B) ∧ CareBest Pg Pa Δ w := by
  classical
  by_contra hno
  obtain ⟨y, hy0, hcol, hobj⟩ := m6a_farkas_ineq
    (Sum.elim (fun a z => Pg z - Pa a z)
      (Sum.elim (fun z0 z => if z = z0 then (1 : ℝ) else 0) (fun z0 z => -(if z = z0 then (1 : ℝ) else 0))))
    (Sum.elim Δ (Sum.elim (fun _ => -L) (fun _ => -B))) (by
      rintro ⟨w, hw⟩
      apply hno
      refine ⟨w, fun z => ⟨?_, ?_⟩, fun a => ?_⟩
      · have := hw (Sum.inr (Sum.inl z))
        simpa using this
      · have := hw (Sum.inr (Sum.inr z))
        simp at this
        linarith
      · have := hw (Sum.inl a)
        simpa [m6a_expect_sub] using this)
  obtain ⟨e, he⟩ : ∃ e : Z → ℝ, ∀ z, e z = ∑ a, y (Sum.inl a) * (Pg z - Pa a z) := ⟨_, fun z => rfl⟩
  have hcol' : ∀ z, y (Sum.inr (Sum.inr z)) - y (Sum.inr (Sum.inl z)) = e z := by
    intro z
    have := hcol z
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, mul_ite, mul_one, mul_zero,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    rw [he]
    linarith
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hobj
  simp only [Sum.elim_inl, Sum.elim_inr] at hobj
  have hesum : ∑ z, e z = 0 := by
    simp only [he]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hg, ha, sub_self, mul_zero, Finset.sum_const_zero]
  have hBL' : 0 ≤ B + L := by linarith
  have hsum : ∑ z, y (Sum.inr (Sum.inl z)) * -L + ∑ z, y (Sum.inr (Sum.inr z)) * -B
      ≤ ∑ z, (-((B + L) / 2 * |e z|) - (B - L) / 2 * e z) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    have hm := hy0 (Sum.inr (Sum.inl z))
    have hn := hy0 (Sum.inr (Sum.inr z))
    have hc := hcol' z
    rcases le_or_gt 0 (e z) with hez | hez
    · rw [abs_of_nonneg hez, ← hc]
      nlinarith [mul_nonneg hBL' hm]
    · rw [abs_of_neg hez, ← hc]
      nlinarith [mul_nonneg hBL' hn]
  have hsum2 : ∑ z, (-((B + L) / 2 * |e z|) - (B - L) / 2 * e z) = -((B + L) / 2 * ∑ z, |e z|) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hesum]
    ring
  have habs : 0 ≤ ∑ z, |e z| := Finset.sum_nonneg (fun z _ => abs_nonneg _)
  have hmain : (B + L) / 2 * ∑ z, |e z| < ∑ a, y (Sum.inl a) * Δ a := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ a, y (Sum.inl a) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; exact Finset.sum_nonneg (fun a _ => hy0 _)
  rcases hY0.lt_or_eq with hYp | hYz
  · let α : A → ℝ := fun a => y (Sum.inl a) / Y
    have hα : IsLaw α := by
      refine ⟨fun a => div_nonneg (hy0 _) hYp.le, ?_⟩
      simp only [α]
      rw [← Finset.sum_div, ← hY, div_self (ne_of_gt hYp)]
    have h1 : ∑ a, α a * Δ a = (∑ a, y (Sum.inl a) * Δ a) / Y := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun a _ => by simp only [α]; ring)
    have hYtv : Y * tv Pg (mixture α Pa) = (∑ z, |e z|) / 2 := by
      unfold tv
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun z _ => ?_)
      have : Y * (Pg z - mixture α Pa z) = e z := by
        rw [he]
        simp only [mixture, α]
        rw [mul_sub, Finset.mul_sum, hY, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← hY]
        field_simp
      rw [← this, abs_mul, abs_of_pos hYp]
    have h2 := H α hα
    rw [h1, div_le_iff₀ hYp] at h2
    have h3 : (B + L) * tv Pg (mixture α Pa) * Y = (B + L) * ((∑ z, |e z|) / 2) := by
      rw [← hYtv]
      ring
    nlinarith
  · have hz : ∀ a, y (Sum.inl a) = 0 := by
      intro a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hy0 (Sum.inl a))).1 (by rw [← hY, hYz])
      exact this a (Finset.mem_univ _)
    simp only [hz, zero_mul, Finset.sum_const_zero] at hmain
    nlinarith [mul_nonneg hBL' habs]

/-- **Proposition 9 for payments in [−L, B]** (an interval of length V = B + L): one rule must meet all the
incentive constraints together, and it exists exactly when (9) holds with V = B + L for every mixture. -/
theorem m6a_proposition9_interval (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B L : ℝ) (hBL : -L ≤ B)
    (hg : IsLaw Pg) (ha : ∀ a, IsLaw (Pa a)) :
    (∃ w : Z → ℝ, (∀ z, -L ≤ w z ∧ w z ≤ B) ∧ CareBest Pg Pa Δ w) ↔
      ∀ α : A → ℝ, IsLaw α → ∑ a, α a * Δ a ≤ (B + L) * tv Pg (mixture α Pa) := by
  constructor
  · rintro ⟨w, hw, hcare⟩ α hα
    exact m6a_p9_forward Pg Pa Δ B L hg.2 (fun a => (ha a).2) w hw hcare α hα
  · intro H
    exact m6a_p9_backward Pg Pa Δ B L hBL hg.2 (fun a => (ha a).2) H

/-- A sum over a finite set is the sum over the whole type of the indicator. -/
theorem m6a_sum_mem {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- A signed vector adding to 0 can be paired with a shifted rule. -/
theorem m6a_shift (μ w : Z → ℝ) (m : ℝ) (hμ : ∑ z, μ z = 0) :
    ∑ z, μ z * w z = ∑ z, μ z * (w z - m) := by
  have h : ∑ z, μ z * (w z - m) = ∑ z, μ z * w z - m * ∑ z, μ z := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  rw [h, hμ, mul_zero, sub_zero]

theorem m6a_half_sum (μ : Z → ℝ) (B L : ℝ) :
    (B + L) * ((∑ z, |μ z|) / 2) = ∑ z, |μ z| * ((B + L) / 2) := by
  rw [← Finset.sum_mul]
  ring

/-- Against a signed vector adding to 0, a rule with values in [−L, B] earns at most (B + L)·½Σ|μ|. -/
theorem m6a_signed_le (μ w : Z → ℝ) (B L : ℝ) (hμ : ∑ z, μ z = 0) (hw : ∀ z, -L ≤ w z ∧ w z ≤ B) :
    ∑ z, μ z * w z ≤ (B + L) * ((∑ z, |μ z|) / 2) := by
  rw [m6a_shift μ w ((B - L) / 2) hμ, m6a_half_sum]
  apply Finset.sum_le_sum
  intro z _
  have h1 : |w z - (B - L) / 2| ≤ (B + L) / 2 :=
    abs_le.2 ⟨by linarith [(hw z).1], by linarith [(hw z).2]⟩
  calc μ z * (w z - (B - L) / 2) ≤ |μ z * (w z - (B - L) / 2)| := le_abs_self _
    _ = |μ z| * |w z - (B - L) / 2| := abs_mul _ _
    _ ≤ |μ z| * ((B + L) / 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- The rule paying B where μ is positive and −L elsewhere attains the bound. -/
theorem m6a_signed_attain (μ : Z → ℝ) (B L : ℝ) (hμ : ∑ z, μ z = 0) :
    ∑ z, μ z * (if 0 < μ z then B else -L) = (B + L) * ((∑ z, |μ z|) / 2) := by
  rw [m6a_shift μ _ ((B - L) / 2) hμ, m6a_half_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  split_ifs with h
  · rw [abs_of_pos h]
    ring
  · rw [abs_of_nonpos (not_lt.1 h)]
    ring

end M6aHelpers

/-! ### §9. A parent that is a swarm: the general statements -/

/-- A joint action: one action for each member. -/
abbrev Joint {M : Type} (Act : M → Type) : Type := (i : M) → Act i

section Swarm

variable {M Z : Type} [Fintype M] [DecidableEq M] [Fintype Z]

/-- "Member i is paid w_i(z) in [−L_i, B_i]": every member's payment lies in its interval on every record. Its
range is V_i = B_i + L_i. -/
def InBox (B L : M → ℝ) (w : M → Z → ℝ) : Prop := ∀ i z, -L i ≤ w i z ∧ w i z ≤ B i

/-- The law of a coarser record `π z`, when the record `z` has the law `P`. -/
def pushLaw {Y : Type} [DecidableEq Y] (π : Z → Y) (P : Z → ℝ) : Y → ℝ :=
  fun y => ∑ z ∈ Finset.univ.filter (fun z => π z = y), P z

section Pairs

variable {D : Type} [Fintype D]

/-- **(10) for a finite set `D` of pairs.** Pair `d` has a set of members `S d`, the law `Pd d` of the record under
its joint deviation, and the saving `Δ d` of its coalition. The rule deters every pair when, for each, the
coalition's expected payments fall by at least its saving: Σ_{i∈S_d} (E_{P_g} w_i − E_{P_d} w_i) ≥ Δ_d. The sets
`S d` may be empty here; the paper's pairs have nonempty ones. -/
def Deters (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (Δ : D → ℝ) (w : M → Z → ℝ) : Prop :=
  ∀ d, Δ d ≤ ∑ i ∈ S d, (expect Pg (w i) - expect (Pd d) (w i))

/-- Member i's term in the left side of (11), without its range:
½ Σ_z |Σ_{d : i ∈ S_d} α_d (P_g(z) − P_{a_d}(z))|. -/
def memberSpread (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (α : D → ℝ) (i : M) : ℝ :=
  (∑ z, |∑ d ∈ Finset.univ.filter (fun d => i ∈ S d), α d * (Pg z - Pd d z)|) / 2

/-- The rule of the direct argument: "against a fixed α, the best rule pays member i its B_i where
Σ_{d: i∈S_d} α_d(P_g − P_{a_d}) is positive and −L_i elsewhere." -/
def bestRule (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (α : D → ℝ) (B L : M → ℝ) : M → Z → ℝ :=
  fun i z => if 0 < ∑ d ∈ Finset.univ.filter (fun d => i ∈ S d), α d * (Pg z - Pd d z) then B i else -L i

omit [Fintype M] in
/-- (helper) The α-weighted signed measure of member i adds to 0 over the records. -/
theorem m6a_mu_sum (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (α : D → ℝ) (i : M)
    (hg : ∑ z, Pg z = 1) (hd : ∀ d, ∑ z, Pd d z = 1) :
    ∑ z, ∑ d ∈ Finset.univ.filter (fun d => i ∈ S d), α d * (Pg z - Pd d z) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hg, hd d, sub_self, mul_zero]

/-- (helper) The left side of one inequality of (10), as a sum over all members and records. -/
theorem m6a_deters_sum (Pg Pd' : Z → ℝ) (s : Finset M) (w : M → Z → ℝ) :
    ∑ i, ∑ z, (if i ∈ s then Pg z - Pd' z else 0) * w i z =
      ∑ i ∈ s, (expect Pg (w i) - expect Pd' (w i)) := by
  rw [m6a_sum_mem s]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ s
  · simp only [hi, ite_true]
    exact (m6a_expect_sub _ _ _).symm
  · simp only [hi, ite_false, zero_mul, Finset.sum_const_zero]

/-- (helper) The α-weighted sum of the left sides of (10), member by member. -/
theorem m6a_swap (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (α : D → ℝ) (w : M → Z → ℝ) :
    ∑ d, α d * ∑ i ∈ S d, (expect Pg (w i) - expect (Pd d) (w i)) =
      ∑ i, ∑ z, (∑ d ∈ Finset.univ.filter (fun d => i ∈ S d), α d * (Pg z - Pd d z)) * w i z := by
  have h1 : ∀ d, α d * ∑ i ∈ S d, (expect Pg (w i) - expect (Pd d) (w i)) =
      ∑ i, ∑ z, (if i ∈ S d then α d * (Pg z - Pd d z) else 0) * w i z := by
    intro d
    rw [← m6a_deters_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun d _ => h1 d), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_filter, Finset.sum_mul]

/-- (helper) The necessary half: the α-weighted advantage of any rule in the intervals is at most the left side of
(11). Any real weights. -/
theorem m6a_best_le (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (B L : M → ℝ)
    (hg : ∑ z, Pg z = 1) (hd : ∀ d, ∑ z, Pd d z = 1) (α : D → ℝ) (w : M → Z → ℝ) (hw : InBox B L w) :
    ∑ d, α d * ∑ i ∈ S d, (expect Pg (w i) - expect (Pd d) (w i)) ≤
      ∑ i, (B i + L i) * memberSpread Pg Pd S α i := by
  rw [m6a_swap]
  apply Finset.sum_le_sum
  intro i _
  exact m6a_signed_le _ (w i) (B i) (L i) (m6a_mu_sum Pg Pd S α i hg hd) (fun z => hw i z)

/-- (helper) The sufficient half of Proposition 10, by Farkas' lemma on the system in the values w_i(z). -/
theorem m6a_p10_backward (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (Δ : D → ℝ) (B L : M → ℝ)
    (hBL : ∀ i, -L i ≤ B i) (hg : ∑ z, Pg z = 1) (hd : ∀ d, ∑ z, Pd d z = 1)
    (H : ∀ α : D → ℝ, IsLaw α → ∑ d, α d * Δ d ≤ ∑ i, (B i + L i) * memberSpread Pg Pd S α i) :
    ∃ w : M → Z → ℝ, InBox B L w ∧ Deters Pg Pd S Δ w := by
  classical
  by_contra hno
  obtain ⟨y, hy0, hcol, hobj⟩ := m6a_farkas_ineq
    (Sum.elim (fun (d : D) (p : M × Z) => if p.1 ∈ S d then Pg p.2 - Pd d p.2 else 0)
      (Sum.elim (fun (q p : M × Z) => if p = q then (1 : ℝ) else 0)
        (fun (q p : M × Z) => -(if p = q then (1 : ℝ) else 0))))
    (Sum.elim Δ (Sum.elim (fun q : M × Z => -L q.1) (fun q : M × Z => -B q.1))) (by
      rintro ⟨w, hw⟩
      apply hno
      refine ⟨fun i z => w (i, z), ?_, ?_⟩
      · intro i z
        constructor
        · have := hw (Sum.inr (Sum.inl (i, z)))
          simpa using this
        · have := hw (Sum.inr (Sum.inr (i, z)))
          simp at this
          linarith
      · intro d
        have := hw (Sum.inl d)
        simp only [Sum.elim_inl, Fintype.sum_prod_type] at this
        exact this.trans_eq (m6a_deters_sum Pg (Pd d) (S d) (fun i z => w (i, z))))
  obtain ⟨e, he⟩ : ∃ e : M → Z → ℝ, ∀ i z,
      e i z = ∑ d ∈ Finset.univ.filter (fun d => i ∈ S d), y (Sum.inl d) * (Pg z - Pd d z) :=
    ⟨_, fun _ _ => rfl⟩
  have hcol' : ∀ i z, y (Sum.inr (Sum.inr (i, z))) - y (Sum.inr (Sum.inl (i, z))) = e i z := by
    intro i z
    have := hcol (i, z)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, mul_ite, mul_one, mul_zero,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    rw [he, Finset.sum_filter]
    linarith
  have he_sum : ∀ i, ∑ z, e i z = 0 := by
    intro i
    simp only [he]
    exact m6a_mu_sum Pg Pd S (fun d => y (Sum.inl d)) i hg hd
  have hsum : ∑ q : M × Z, (y (Sum.inr (Sum.inl q)) * -L q.1 + y (Sum.inr (Sum.inr q)) * -B q.1)
      ≤ ∑ q : M × Z, (-((B q.1 + L q.1) / 2 * |e q.1 q.2|) - (B q.1 - L q.1) / 2 * e q.1 q.2) := by
    apply Finset.sum_le_sum
    rintro ⟨i, z⟩ _
    have hm := hy0 (Sum.inr (Sum.inl (i, z)))
    have hn := hy0 (Sum.inr (Sum.inr (i, z)))
    have hc := hcol' i z
    have hV : 0 ≤ B i + L i := by linarith [hBL i]
    dsimp only
    rcases le_or_gt 0 (e i z) with hez | hez
    · rw [abs_of_nonneg hez, ← hc]
      nlinarith [mul_nonneg hV hm]
    · rw [abs_of_neg hez, ← hc]
      nlinarith [mul_nonneg hV hn]
  have hsum2 : ∑ q : M × Z, (-((B q.1 + L q.1) / 2 * |e q.1 q.2|) - (B q.1 - L q.1) / 2 * e q.1 q.2)
      = -∑ i, (B i + L i) / 2 * ∑ z, |e i z| := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he_sum i]
    ring
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hobj
  simp only [Sum.elim_inl, Sum.elim_inr] at hobj
  rw [Finset.sum_add_distrib] at hsum
  have hmain : ∑ i, (B i + L i) / 2 * ∑ z, |e i z| < ∑ d, y (Sum.inl d) * Δ d := by
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ d, y (Sum.inl d) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact Finset.sum_nonneg (fun d _ => hy0 _)
  have hrhs0 : 0 ≤ ∑ i, (B i + L i) / 2 * ∑ z, |e i z| :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (by linarith [hBL i])
      (Finset.sum_nonneg (fun z _ => abs_nonneg _)))
  rcases hY0.lt_or_eq with hYp | hYz
  · obtain ⟨α, hα_def⟩ : ∃ α : D → ℝ, ∀ d, α d = y (Sum.inl d) / Y := ⟨_, fun _ => rfl⟩
    have hYne : Y ≠ 0 := ne_of_gt hYp
    have hα : IsLaw α := by
      refine ⟨fun d => by rw [hα_def]; exact div_nonneg (hy0 _) hYp.le, ?_⟩
      simp only [hα_def]
      rw [← Finset.sum_div, ← hY, div_self hYne]
    have hms : ∀ i, Y * memberSpread Pg Pd S α i = (∑ z, |e i z|) / 2 := by
      intro i
      unfold memberSpread
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun z _ => ?_)
      have hz : Y * ∑ d ∈ Finset.univ.filter (fun d => i ∈ S d), α d * (Pg z - Pd d z) = e i z := by
        rw [he, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [hα_def]
        field_simp
      rw [← hz, abs_mul, abs_of_pos hYp]
    have h2 := mul_le_mul_of_nonneg_left (H α hα) hYp.le
    have h3 : Y * ∑ d, α d * Δ d = ∑ d, y (Sum.inl d) * Δ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [hα_def]
      field_simp
    have h4 : Y * ∑ i, (B i + L i) * memberSpread Pg Pd S α i =
        ∑ i, (B i + L i) / 2 * ∑ z, |e i z| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_left_comm, hms i]
      ring
    rw [h3, h4] at h2
    linarith
  · have hz : ∀ d, y (Sum.inl d) = 0 := by
      intro d
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hy0 (Sum.inl d))).1 (by rw [← hY, hYz])
      exact this d (Finset.mem_univ _)
    simp only [hz, zero_mul, Finset.sum_const_zero] at hmain
    linarith

/-- **Proposition 10 (coalitions; from Proposition 9), for any finite set of pairs.** "It has a solution if and only
if, for every law α on the pairs d = (S_d, a_d) of a coalition and one of its joint deviations,
Σ_{i=1}^{k} (B_i + L_i)·½ Σ_z |Σ_{d: i∈S_d} α_d (P_g(z) − P_{a_d}(z))| ≥ Σ_d α_d Δ_{S_d}(a_d)." (11)
Both directions: `→` says that (11) is necessary, `←` that it is sufficient. Rules exist with payments in
[−L_i, B_i] that deter every pair exactly when (11) holds for every law α on the pairs. The proof uses no property of
the pairs beyond their number being finite, so `S d` may be empty, the pairs may be single members only, the whole
swarm only, or any other set; the paper's pairs are `proposition10_game`. Ranges of 0 are allowed (the paper's case
V = 0). The savings may have either sign. With no pair there is no law α, and a rule exists. -/
theorem proposition10 (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (Δ : D → ℝ) (B L : M → ℝ)
    (hBL : ∀ i, -L i ≤ B i) (hg : IsLaw Pg) (hd : ∀ d, IsLaw (Pd d)) :
    (∃ w : M → Z → ℝ, InBox B L w ∧ Deters Pg Pd S Δ w) ↔
      ∀ α : D → ℝ, IsLaw α → ∑ d, α d * Δ d ≤ ∑ i, (B i + L i) * memberSpread Pg Pd S α i := by
  constructor
  · rintro ⟨w, hw, hdet⟩ α hα
    calc ∑ d, α d * Δ d ≤ ∑ d, α d * ∑ i ∈ S d, (expect Pg (w i) - expect (Pd d) (w i)) :=
          Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (hdet d) (hα.1 d))
      _ ≤ ∑ i, (B i + L i) * memberSpread Pg Pd S α i :=
          m6a_best_le Pg Pd S B L hg.2 (fun d => (hd d).2) α w hw
  · exact m6a_p10_backward Pg Pd S Δ B L hBL hg.2 (fun d => (hd d).2)

/-- **Proposition 10, first sentence.** "The rules w_1, …, w_k with w_i in [−L_i, B_i] that meet (10) are the
solutions of a finite linear system in the values w_i(z)": 2k|Z| bounds and one inequality for each pair. A
one-line consequence of the definitions, stated because the paper states it. -/
theorem proposition10_linear (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (Δ : D → ℝ) (B L : M → ℝ) :
    ∃ (coef : Fin (2 * Fintype.card M * Fintype.card Z + Fintype.card D) → M → Z → ℝ)
      (rhs : Fin (2 * Fintype.card M * Fintype.card Z + Fintype.card D) → ℝ),
      ∀ w : M → Z → ℝ, (InBox B L w ∧ Deters Pg Pd S Δ w) ↔ ∀ j, rhs j ≤ ∑ i, ∑ z, coef j i z * w i z := by
  classical
  have hcard : Fintype.card (((M × Z) ⊕ (M × Z)) ⊕ D) =
      2 * Fintype.card M * Fintype.card Z + Fintype.card D := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
    ring
  obtain ⟨e⟩ : Nonempty (Fin (2 * Fintype.card M * Fintype.card Z + Fintype.card D) ≃
      (((M × Z) ⊕ (M × Z)) ⊕ D)) := ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  let coef' : (((M × Z) ⊕ (M × Z)) ⊕ D) → M → Z → ℝ := Sum.elim
    (Sum.elim (fun q i z => if i = q.1 ∧ z = q.2 then 1 else 0)
      (fun q i z => if i = q.1 ∧ z = q.2 then -1 else 0))
    (fun d i z => if i ∈ S d then Pg z - Pd d z else 0)
  let rhs' : (((M × Z) ⊕ (M × Z)) ⊕ D) → ℝ := Sum.elim (Sum.elim (fun q => -L q.1) (fun q => -B q.1)) Δ
  refine ⟨fun j => coef' (e j), fun j => rhs' (e j), fun w => ?_⟩
  have hs1 : ∀ q : M × Z, ∑ i, ∑ z, coef' (Sum.inl (Sum.inl q)) i z * w i z = w q.1 q.2 := by
    intro q
    rw [Fintype.sum_eq_single q.1, Fintype.sum_eq_single q.2]
    · simp [coef']
    · intro z hz
      simp [coef', hz]
    · intro i hi
      simp [coef', hi]
  have hs2 : ∀ q : M × Z, ∑ i, ∑ z, coef' (Sum.inl (Sum.inr q)) i z * w i z = -w q.1 q.2 := by
    intro q
    rw [Fintype.sum_eq_single q.1, Fintype.sum_eq_single q.2]
    · simp [coef']
    · intro z hz
      simp [coef', hz]
    · intro i hi
      simp [coef', hi]
  have hs3 : ∀ d, ∑ i, ∑ z, coef' (Sum.inr d) i z * w i z =
      ∑ i ∈ S d, (expect Pg (w i) - expect (Pd d) (w i)) :=
    fun d => m6a_deters_sum Pg (Pd d) (S d) w
  have key : (InBox B L w ∧ Deters Pg Pd S Δ w) ↔ ∀ x, rhs' x ≤ ∑ i, ∑ z, coef' x i z * w i z := by
    constructor
    · rintro ⟨hw, hdet⟩ x
      rcases x with (q | q) | d
      · rw [hs1]
        exact (hw q.1 q.2).1
      · rw [hs2]
        have h := (hw q.1 q.2).2
        show -B q.1 ≤ -w q.1 q.2
        linarith
      · rw [hs3]
        exact hdet d
    · intro h
      refine ⟨?_, ?_⟩
      · intro i z
        constructor
        · have := h (Sum.inl (Sum.inl (i, z)))
          rw [hs1] at this
          exact this
        · have h2 : -B i ≤ -w i z := by
            have := h (Sum.inl (Sum.inr (i, z)))
            rw [hs2] at this
            exact this
          linarith
      · intro d
        have := h (Sum.inr d)
        rw [hs3] at this
        exact this
  rw [key]
  constructor
  · intro h j
    exact h (e j)
  · intro h x
    have := h (e.symm x)
    simp only [Equiv.apply_symm_apply] at this
    exact this

/-- **The direct argument.** "The argument of Proposition 9 also gives it directly: against a fixed α, the best rule
pays member i its B_i where Σ_{d: i∈S_d} α_d(P_g − P_{a_d}) is positive and −L_i elsewhere." For every rule in the
intervals, the α-weighted sum of the left sides of (10) is at most the left side of (11), and `bestRule` is in the
intervals and attains it. Any real weights α are allowed; the laws are used only through their sums being 1. -/
theorem proposition10_best_rule (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (B L : M → ℝ)
    (hBL : ∀ i, -L i ≤ B i) (hg : IsLaw Pg) (hd : ∀ d, IsLaw (Pd d)) (α : D → ℝ) :
    (∀ w : M → Z → ℝ, InBox B L w →
      ∑ d, α d * ∑ i ∈ S d, (expect Pg (w i) - expect (Pd d) (w i)) ≤
        ∑ i, (B i + L i) * memberSpread Pg Pd S α i) ∧
    InBox B L (bestRule Pg Pd S α B L) ∧
    ∑ d, α d * ∑ i ∈ S d, (expect Pg (bestRule Pg Pd S α B L i) - expect (Pd d) (bestRule Pg Pd S α B L i)) =
      ∑ i, (B i + L i) * memberSpread Pg Pd S α i := by
  refine ⟨fun w hw => m6a_best_le Pg Pd S B L hg.2 (fun d => (hd d).2) α w hw, ?_, ?_⟩
  · intro i z
    simp only [bestRule]
    split_ifs
    · exact ⟨hBL i, le_refl _⟩
    · exact ⟨le_refl _, hBL i⟩
  · rw [m6a_swap]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact m6a_signed_attain _ (B i) (L i) (m6a_mu_sum Pg Pd S α i hg.2 (fun d => (hd d).2))

/-- **"With one member, (11) is (9)."** If there is one member and every pair's coalition is nonempty (so it is that
member), the left side of (11) is (B + L)·TV(P_g, Σ_d α_d P_{a_d}), the left side of (9) with V = B + L, for every
law α. With this, `proposition10` for one member is `proposition9_interval` of milestone 5. -/
theorem proposition10_one_member [Unique M] (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M)
    (hS : ∀ d, (S d).Nonempty) (B L : M → ℝ) (α : D → ℝ) (hα : IsLaw α) :
    ∑ i, (B i + L i) * memberSpread Pg Pd S α i = (B default + L default) * tv Pg (mixture α Pd) := by
  have hmem : ∀ d, (default : M) ∈ S d := by
    intro d
    obtain ⟨j, hj⟩ := hS d
    rwa [Unique.eq_default j] at hj
  rw [Fintype.sum_unique]
  congr 1
  unfold memberSpread tv
  congr 1
  refine Finset.sum_congr rfl (fun z _ => ?_)
  congr 1
  rw [Finset.filter_true_of_mem (fun d _ => hmem d)]
  simp only [mixture, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα.2, one_mul]

end Pairs

section Game

variable {Act : M → Type} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]

/-- "A joint deviation of S is any a ≠ g that agrees with g outside S." -/
def IsJointDeviation (g : Joint Act) (S : Finset M) (a : Joint Act) : Prop :=
  a ≠ g ∧ ∀ i, i ∉ S → a i = g i

/-- "Going from g to a saves member i the amount c_i(g) − c_i(a), counting any private gain it forgoes under g. …
it saves S the amount Δ_S(a), the sum of its members' savings." -/
def coalitionSaving (c : M → Joint Act → ℝ) (g a : Joint Act) (S : Finset M) : ℝ := ∑ i ∈ S, (c i g - c i a)

/-- **(10), for the coalitions in a class `𝒞`.** For every nonempty coalition S in `𝒞` and every joint deviation a
of S: Σ_{i∈S} (E_{P_g} w_i − E_{P_a} w_i) ≥ Δ_S(a). With `𝒞 S := S.card = 1` it is asked of single members only
("Single members are the coalitions of one"); with `𝒞 S := S = Finset.univ` of the whole swarm only ("the whole swarm
is the coalition of all"). -/
def CoalitionProofOn (𝒞 : Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act)
    (w : M → Z → ℝ) : Prop :=
  ∀ (S : Finset M) (a : Joint Act), 𝒞 S → S.Nonempty → IsJointDeviation g S a →
    coalitionSaving c g a S ≤ ∑ i ∈ S, (expect (P g) (w i) - expect (P a) (w i))

/-- **(10).** "We ask that no coalition gain by a joint deviation, even if its members share what they gain":
Σ_{i∈S} (E_{P_g} w_i − E_{P_a} w_i) ≥ Δ_S(a) for every coalition S and every joint deviation a of S. -/
def CoalitionProof (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (w : M → Z → ℝ) : Prop :=
  CoalitionProofOn (fun _ => True) P c g w

/-- "the pairs d = (S_d, a_d) of a coalition and one of its joint deviations": every nonempty set of members with
every joint deviation of it. A joint action appears once for every coalition that contains the members who changed. -/
def pairs (g : Joint Act) : Finset (Finset M × Joint Act) :=
  Finset.univ.filter (fun p => p.1.Nonempty ∧ p.2 ≠ g ∧ ∀ i, i ∉ p.1 → p.2 i = g i)

/-- The coalition S_d of a pair. -/
def pairS (g : Joint Act) (d : pairs g) : Finset M := d.1.1

/-- The law P_{a_d} of the record under the pair's joint deviation. -/
def pairLaw (P : Joint Act → Z → ℝ) (g : Joint Act) (d : pairs g) : Z → ℝ := P d.1.2

/-- The pair's saving Δ_{S_d}(a_d). -/
def pairSaving (c : M → Joint Act → ℝ) (g : Joint Act) (d : pairs g) : ℝ := coalitionSaving c g d.1.2 d.1.1

/-- Member i's expected payoff at the joint action a: its expected payment less its cost. -/
def payoff (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (w : M → Z → ℝ) (i : M) (a : Joint Act) : ℝ :=
  expect (P a) (w i) - c i a

/-- No member gains by changing its own action alone. -/
def IsNash (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (w : M → Z → ℝ) (a : Joint Act) : Prop :=
  ∀ (i : M) (x : Act i), payoff P c w i (Function.update a i x) ≤ payoff P c w i a

/-- What member i gains when the members go from g to a: its saving less the fall in its expected payment. -/
def memberGain (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (w : M → Z → ℝ) (i : M)
    (a : Joint Act) : ℝ :=
  (c i g - c i a) - (expect (P g) (w i) - expect (P a) (w i))

/-- The weaker requirement, without shared gains: "no coalition can deviate so that one member gains and none
loses". -/
def NoGainWithoutLoss (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (w : M → Z → ℝ) : Prop :=
  ∀ (S : Finset M) (a : Joint Act), S.Nonempty → IsJointDeviation g S a →
    ¬ ((∃ i ∈ S, 0 < memberGain P c g w i a) ∧ ∀ i ∈ S, 0 ≤ memberGain P c g w i a)

/-- **The paper's pairs are a finite set of pairs.** (10) for every coalition and joint deviation is `Deters` with
`D = pairs g`, coalition `S_d`, law `P_{a_d}` and saving `Δ_{S_d}(a_d)`. -/
theorem deters_iff_coalitionProof (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act)
    (w : M → Z → ℝ) :
    CoalitionProof P c g w ↔ Deters (P g) (pairLaw P g) (pairS g) (pairSaving c g) w := by
  constructor
  · intro h d
    obtain ⟨⟨S, a⟩, hd⟩ := d
    have hd' := hd
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hd'
    exact h S a trivial hd'.1 ⟨hd'.2.1, hd'.2.2⟩
  · intro h S a _ hne hdev
    have hmem : (S, a) ∈ pairs g := by
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hne, hdev.1, hdev.2⟩
    exact h ⟨(S, a), hmem⟩

/-- **Proposition 10, in the paper's form.** "For finitely many members, actions and records, the rules w_1, …, w_k
with w_i in [−L_i, B_i] that meet (10) … [have] a solution if and only if, for every law α on the pairs
d = (S_d, a_d) of a coalition and one of its joint deviations, (11)." The pairs are those of the game, and the
saving of a pair is the sum of its members' savings. Both directions. -/
theorem proposition10_game (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B L : M → ℝ)
    (hBL : ∀ i, -L i ≤ B i) (hP : ∀ a, IsLaw (P a)) :
    (∃ w : M → Z → ℝ, InBox B L w ∧ CoalitionProof P c g w) ↔
      ∀ α : pairs g → ℝ, IsLaw α →
        ∑ d, α d * pairSaving c g d ≤ ∑ i, (B i + L i) * memberSpread (P g) (pairLaw P g) (pairS g) α i := by
  refine Iff.trans ?_ (proposition10 (P g) (pairLaw P g) (pairS g) (pairSaving c g) B L hBL (hP g)
    (fun d => hP _))
  exact exists_congr (fun w => and_congr_right (fun _ => deters_iff_coalitionProof P c g w))

/-- **Randomized deviations.** "A deviation in which members randomize is a mixture of joint deviations, and (10)
covers it." If a rule meets (10), then for every coalition S and every law β on the joint actions that agree with
g outside S (independent or correlated randomization by the members of S; g itself may have weight), the fall in
the coalition's expected payments under the mixture is at least its expected saving. -/
theorem randomized_deviation (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (w : M → Z → ℝ)
    (h : CoalitionProof P c g w) (S : Finset M) (hS : S.Nonempty) (β : Joint Act → ℝ) (hβ : IsLaw β)
    (hsupp : ∀ a, β a ≠ 0 → ∀ i, i ∉ S → a i = g i) :
    ∑ a, β a * coalitionSaving c g a S ≤ ∑ i ∈ S, (expect (P g) (w i) - expect (mixture β P) (w i)) := by
  have hsplit : ∑ i ∈ S, (expect (P g) (w i) - expect (mixture β P) (w i)) =
      ∑ a, β a * ∑ i ∈ S, (expect (P g) (w i) - expect (P a) (w i)) := by
    rw [Finset.sum_congr rfl (fun i _ => (m6a_weighted β hβ.2 (P g) P (w i)).symm), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  rw [hsplit]
  apply Finset.sum_le_sum
  intro a _
  by_cases hb : β a = 0
  · simp [hb]
  · apply mul_le_mul_of_nonneg_left _ (hβ.1 a)
    by_cases hag : a = g
    · rw [hag]
      simp [coalitionSaving]
    · exact h S a trivial hS ⟨hag, hsupp a hb⟩

/-- **Shared gains: (10) is the stronger requirement.** "Under (10) no coalition can deviate so that one member gains
and none loses, whether or not they share gains." Without sharing: `NoGainWithoutLoss`. With sharing: for any
transfers `t` among the members of the coalition (adding to 0 over it), no member gains and none loses after the
transfers either. The converse of the first part fails, and the weaker requirement is not one linear system:
`unshared_not_linear`. -/
theorem shared_gains_stronger (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (w : M → Z → ℝ)
    (h : CoalitionProof P c g w) :
    NoGainWithoutLoss P c g w ∧
    ∀ (S : Finset M) (a : Joint Act) (t : M → ℝ), S.Nonempty → IsJointDeviation g S a → ∑ i ∈ S, t i = 0 →
      ¬ ((∃ i ∈ S, 0 < memberGain P c g w i a + t i) ∧ ∀ i ∈ S, 0 ≤ memberGain P c g w i a + t i) := by
  have key : ∀ (S : Finset M) (a : Joint Act), S.Nonempty → IsJointDeviation g S a →
      ∑ i ∈ S, memberGain P c g w i a ≤ 0 := by
    intro S a hne hdev
    have := h S a trivial hne hdev
    unfold coalitionSaving at this
    simp only [memberGain, Finset.sum_sub_distrib] at this ⊢
    linarith
  have nope : ∀ (S : Finset M) (f : M → ℝ), ∑ i ∈ S, f i ≤ 0 →
      ¬ ((∃ i ∈ S, 0 < f i) ∧ ∀ i ∈ S, 0 ≤ f i) := by
    rintro S f hf ⟨hex, hall⟩
    have := Finset.sum_pos' hall hex
    linarith
  refine ⟨fun S a hne hdev => nope S _ (key S a hne hdev), fun S a t hne hdev ht => nope S _ ?_⟩
  show ∑ i ∈ S, (memberGain P c g w i a + t i) ≤ 0
  rw [Finset.sum_add_distrib, ht, add_zero]
  exact key S a hne hdev

/-- **Corollary 10.1(a) (what each coalition needs).** "Put all of α on one pair. (a) For each coalition S and joint
deviation a, (Σ_{i∈S}(B_i + L_i))·TV(P_g, P_a) ≥ Δ_S(a)." Stated as necessary for a rule in the intervals that meets
(10) for the coalitions of a class `𝒞`, for each coalition in it; with `𝒞` always true this is the paper's (a). -/
theorem corollary10_1a (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B L : M → ℝ)
    (hP : ∀ a, IsLaw (P a)) (𝒞 : Finset M → Prop) (w : M → Z → ℝ) (hw : InBox B L w)
    (h : CoalitionProofOn 𝒞 P c g w) (S : Finset M) (a : Joint Act) (hS : 𝒞 S) (hne : S.Nonempty)
    (ha : IsJointDeviation g S a) :
    coalitionSaving c g a S ≤ (∑ i ∈ S, (B i + L i)) * tv (P g) (P a) := by
  refine (h S a hS hne ha).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact m6a_adv_le (P g) (P a) (w i) (B i) (L i) ((hP g).2.trans (hP a).2.symm) (fun z => hw i z)

/-- **Corollary 10.1(b), (12).** "For a member i that deviates alone, moving the record's law by TV_i and saving
Δ_i, (B_i + L_i)·TV_i ≥ Δ_i." Necessary for any rule in the intervals that meets (10) for the coalition {i}. -/
theorem corollary10_1b (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B L : M → ℝ)
    (hP : ∀ a, IsLaw (P a)) (𝒞 : Finset M → Prop) (w : M → Z → ℝ) (hw : InBox B L w)
    (h : CoalitionProofOn 𝒞 P c g w) (i : M) (hi : 𝒞 {i}) (a : Joint Act) (ha : IsJointDeviation g {i} a) :
    c i g - c i a ≤ (B i + L i) * tv (P g) (P a) := by
  have := corollary10_1a P c g B L hP 𝒞 w hw h {i} a hi (Finset.singleton_nonempty i) ha
  simp only [coalitionSaving, Finset.sum_singleton] at this
  exact this

/-- **Corollary 10.1(c).** "Put α on joint deviations of the whole swarm: then (9) must hold for the swarm as one
agent, with range V_1 + … + V_k." If a rule in the intervals meets (10) for the whole swarm, then the swarm's total
payment Σ_i w_i is a rule of range at most Σ_i (B_i + L_i) that makes g at least as good, for the swarm as one agent,
as every joint action a ≠ g with the saving Δ_M(a); and (9) holds with V = Σ_i (B_i + L_i) for every law on those
joint actions. -/
theorem corollary10_1c (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B L : M → ℝ)
    (hP : ∀ a, IsLaw (P a)) (w : M → Z → ℝ) (hw : InBox B L w)
    (h : CoalitionProofOn (fun S => S = Finset.univ) P c g w) :
    (RangeAtMost (∑ i, (B i + L i)) (fun z => ∑ i, w i z) ∧
      CareBest (P g) (fun a : {a : Joint Act // a ≠ g} => P a.1)
        (fun a => coalitionSaving c g a.1 Finset.univ) (fun z => ∑ i, w i z)) ∧
    ∀ β : {a : Joint Act // a ≠ g} → ℝ, IsLaw β →
      ∑ a, β a * coalitionSaving c g a.1 Finset.univ ≤
        (∑ i, (B i + L i)) * tv (P g) (mixture β (fun a => P a.1)) := by
  have hsumexp : ∀ a, expect (P a) (fun z => ∑ i, w i z) = ∑ i, expect (P a) (w i) := by
    intro a
    simp only [expect, Finset.mul_sum]
    exact Finset.sum_comm
  have hbox : ∀ z, -(∑ i, L i) ≤ ∑ i, w i z ∧ ∑ i, w i z ≤ ∑ i, B i := by
    intro z
    constructor
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun i _ => (hw i z).1)
    · exact Finset.sum_le_sum (fun i _ => (hw i z).2)
  have hcare : CareBest (P g) (fun a : {a : Joint Act // a ≠ g} => P a.1)
      (fun a => coalitionSaving c g a.1 Finset.univ) (fun z => ∑ i, w i z) := by
    intro a
    obtain ⟨j, _⟩ := Function.ne_iff.1 a.2
    have := h Finset.univ a.1 rfl ⟨j, Finset.mem_univ j⟩
      ⟨a.2, fun i hi => absurd (Finset.mem_univ i) hi⟩
    simp only [hsumexp]
    rw [← Finset.sum_sub_distrib]
    exact this
  have hrange : RangeAtMost (∑ i, (B i + L i)) (fun z => ∑ i, w i z) := by
    refine ⟨-(∑ i, L i), fun z => ⟨(hbox z).1, ?_⟩⟩
    have e : -(∑ i, L i) + ∑ i, (B i + L i) = ∑ i, B i := by
      rw [Finset.sum_add_distrib]
      ring
    rw [e]
    exact (hbox z).2
  refine ⟨⟨hrange, hcare⟩, fun β hβ => ?_⟩
  have := m6a_p9_forward (P g) (fun a : {a : Joint Act // a ≠ g} => P a.1)
    (fun a => coalitionSaving c g a.1 Finset.univ) (∑ i, B i) (∑ i, L i) (hP g).2 (fun a => (hP a.1).2)
    (fun z => ∑ i, w i z) hbox hcare β hβ
  rw [Finset.sum_add_distrib]
  exact this

/-- **Corollary 10.2 (one rule for every member).** "If every member is paid the same w in [−L, B], a rule that
meets (10) exists if and only if (9) holds with V = B + L, the alternatives being the pairs d, and the saving of each
divided by the size of its coalition." The paper's pairs have nonempty coalitions, so the division is by at least 1. -/
theorem corollary10_2 (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B L : ℝ)
    (hBL : -L ≤ B) (hP : ∀ a, IsLaw (P a)) :
    (∃ v : Z → ℝ, (∀ z, -L ≤ v z ∧ v z ≤ B) ∧ CoalitionProof P c g (fun _ => v)) ↔
      ∀ α : pairs g → ℝ, IsLaw α →
        ∑ d, α d * (pairSaving c g d / ((pairS g d).card : ℝ)) ≤ (B + L) * tv (P g) (mixture α (pairLaw P g)) := by
  have hcard : ∀ d : pairs g, (0 : ℝ) < ((pairS g d).card : ℝ) := by
    intro d
    have hd := d.2
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact_mod_cast hd.1.card_pos
  refine Iff.trans ?_ (m6a_proposition9_interval (P g) (pairLaw P g)
    (fun d => pairSaving c g d / ((pairS g d).card : ℝ)) B L hBL (hP g) (fun d => hP _))
  refine exists_congr (fun v => and_congr_right (fun _ => ?_))
  rw [deters_iff_coalitionProof]
  constructor
  · intro h d
    have := h d
    simp only [Finset.sum_const, nsmul_eq_mul] at this
    show pairSaving c g d / ((pairS g d).card : ℝ) ≤ expect (P g) v - expect (pairLaw P g d) v
    rw [div_le_iff₀ (hcard d)]
    linarith
  · intro h d
    have := h d
    show pairSaving c g d ≤ ∑ i ∈ pairS g d, (expect (P g) v - expect (pairLaw P g d) v)
    simp only [Finset.sum_const, nsmul_eq_mul]
    have h2 : pairSaving c g d / ((pairS g d).card : ℝ) ≤ expect (P g) v - expect (pairLaw P g d) v := this
    rw [div_le_iff₀ (hcard d)] at h2
    linarith

/-- **A balanced split does not work.** "If the payments add to the same total on every record, the whole swarm's
payment does not depend on what it does, and (10) fails for every joint deviation that saves the swarm anything."
Stated for every rule whose payments add to `C` on every record, with no bound on the payments: the swarm's expected
total is `C` under every joint action; (10) for the whole swarm fails at every joint action a ≠ g with
Δ_M(a) > 0; and so no such rule meets (10) for the whole swarm. The laws are used only through their sums being 1. -/
theorem balanced_split_fails (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act)
    (hP : ∀ a, IsLaw (P a)) (w : M → Z → ℝ) (C : ℝ) (hbal : ∀ z, ∑ i, w i z = C) :
    (∀ a, ∑ i, expect (P a) (w i) = C) ∧
    (∀ a, a ≠ g → 0 < coalitionSaving c g a Finset.univ →
      ¬ (coalitionSaving c g a Finset.univ ≤ ∑ i, (expect (P g) (w i) - expect (P a) (w i)))) ∧
    (∀ a, a ≠ g → 0 < coalitionSaving c g a Finset.univ →
      ¬ CoalitionProofOn (fun S => S = Finset.univ) P c g w) := by
  have htot : ∀ a, ∑ i, expect (P a) (w i) = C := by
    intro a
    simp only [expect]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hbal, ← Finset.sum_mul, (hP a).2, one_mul]
  have hfall : ∀ a, ∑ i, (expect (P g) (w i) - expect (P a) (w i)) = 0 := by
    intro a
    rw [Finset.sum_sub_distrib, htot, htot, sub_self]
  refine ⟨htot, fun a _ hpos hle => ?_, fun a ha hpos hcp => ?_⟩
  · rw [hfall] at hle
    linarith
  · obtain ⟨j, _⟩ := Function.ne_iff.1 ha
    have := hcp Finset.univ a rfl ⟨j, Finset.mem_univ j⟩ ⟨ha, fun i hi => absurd (Finset.mem_univ i) hi⟩
    rw [hfall] at this
    linarith

/-- **A finer record never raises what is needed.** Attribution "never raises it, since a rule on the pass-or-fail
record is also a rule on the attributed one". If a rule `w'` on a coarser record `π z` is in the intervals and meets
(10) for a class of coalitions, with the coarser laws pushed forward from the finer ones, then the same rule read
through `π` is in the same intervals and meets (10) for the same class on the finer record. -/
theorem finer_record_never_worse {Y : Type} [Fintype Y] [DecidableEq Y] (π : Z → Y) (P : Joint Act → Z → ℝ)
    (c : M → Joint Act → ℝ) (g : Joint Act) (B L : M → ℝ) (𝒞 : Finset M → Prop) (w' : M → Y → ℝ)
    (hw : InBox B L w') (h : CoalitionProofOn 𝒞 (fun a => pushLaw π (P a)) c g w') :
    InBox B L (fun i z => w' i (π z)) ∧ CoalitionProofOn 𝒞 P c g (fun i z => w' i (π z)) := by
  have hpush : ∀ (Q : Z → ℝ) (v : Y → ℝ), expect (pushLaw π Q) v = expect Q (fun z => v (π z)) := by
    intro Q v
    simp only [expect, pushLaw, Finset.sum_mul]
    have h1 : ∀ y, ∑ z ∈ Finset.univ.filter (fun z => π z = y), Q z * v y =
        ∑ z ∈ Finset.univ.filter (fun z => π z = y), Q z * v (π z) := by
      intro y
      refine Finset.sum_congr rfl (fun z hz => ?_)
      rw [(Finset.mem_filter.1 hz).2]
    rw [Finset.sum_congr rfl (fun y _ => h1 y)]
    exact Finset.sum_fiberwise Finset.univ π (fun z => Q z * v (π z))
  refine ⟨?_, ?_⟩
  · intro i z
    exact hw i (π z)
  · intro S a hS hne hdev
    have := h S a hS hne hdev
    simp only [hpush] at this
    exact this

/-- **Redundancy.** "If one member's deviation saves it something and leaves the record's law unchanged, given what
the others do, no rule on that record keeps that member to g, by (12)." If member i alone deviates to a, the law is
that of g, and the deviation saves it something, then TV is 0 and no rule (of any range, or none) meets (10) for any
class of coalitions that contains {i}. -/
theorem redundant_member_no_stake (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (i : M)
    (a : Joint Act) (ha : IsJointDeviation g {i} a) (same : P a = P g) (cheaper : 0 < c i g - c i a)
    (𝒞 : Finset M → Prop) (hi : 𝒞 {i}) :
    tv (P g) (P a) = 0 ∧ ∀ w : M → Z → ℝ, ¬ CoalitionProofOn 𝒞 P c g w := by
  refine ⟨by simp [tv, same], fun w hcp => ?_⟩
  have := hcp {i} a hi (Finset.singleton_nonempty i) ha
  simp only [coalitionSaving, Finset.sum_singleton, same, sub_self] at this
  linarith

end Game

end Swarm

/-! ### Without shared gains: an instance -/

/-- Two members; `true` = deviate. -/
def ugCare : Fin 2 → Bool := fun _ => false

/-- Records 0, 1, 2. Under g the record is 0; when member 0 deviates alone it is 1; when member 1 deviates alone it
is 2; when both deviate it is 1 or 2 with chance ½ each. -/
def ugLaw (a : Fin 2 → Bool) : Fin 3 → ℝ :=
  if a 0 = true ∧ a 1 = true then ![0, 1 / 2, 1 / 2]
  else if a 0 = true then ![0, 1, 0] else if a 1 = true then ![0, 0, 1] else ![1, 0, 0]

/-- Deviating saves a member 1. -/
def ugCost (i : Fin 2) (a : Fin 2 → Bool) : ℝ := if a i = true then 0 else 1

/-- Member 0 is paid 0, −2, −2 on the three records, member 1 is paid 0, 4, −2. -/
def ugRule₁ : Fin 2 → Fin 3 → ℝ := ![![0, -2, -2], ![0, 4, -2]]

/-- Member 0 is paid 0, −2, 4 on the three records, member 1 is paid 0, −2, −2. -/
def ugRule₂ : Fin 2 → Fin 3 → ℝ := ![![0, -2, 4], ![0, -2, -2]]

/-- **"Without sharing, that weaker requirement is not one linear system."** Two rules each meet the weaker
requirement (at the joint deviation of both members one of them loses), their midpoint does not (both gain ½), and
neither meets (10). So in this game the rules that meet the weaker requirement are not the solutions of any finite
system of non-strict linear inequalities in the values w_i(z). It is one game: it shows that the weaker requirement
need not be one linear system, not that it never is. -/
theorem unshared_not_linear :
    NoGainWithoutLoss ugLaw ugCost ugCare ugRule₁ ∧ NoGainWithoutLoss ugLaw ugCost ugCare ugRule₂ ∧
    ¬ NoGainWithoutLoss ugLaw ugCost ugCare ((1 / 2 : ℝ) • (ugRule₁ + ugRule₂)) ∧
    ¬ CoalitionProof ugLaw ugCost ugCare ugRule₁ ∧ ¬ CoalitionProof ugLaw ugCost ugCare ugRule₂ ∧
    ¬ ∃ (n : ℕ) (coef : Fin n → Fin 2 → Fin 3 → ℝ) (rhs : Fin n → ℝ),
      ∀ w : Fin 2 → Fin 3 → ℝ,
        NoGainWithoutLoss ugLaw ugCost ugCare w ↔ ∀ j, rhs j ≤ ∑ i, ∑ z, coef j i z * w i z := by
  have m0 : ∀ (S : Finset (Fin 2)) (a : Fin 2 → Bool), (∀ i, i ∉ S → a i = ugCare i) → a 0 = true →
      (0 : Fin 2) ∈ S := by
    intro S a hout h
    by_contra hn
    have := hout 0 hn
    simp [ugCare, h] at this
  have m1 : ∀ (S : Finset (Fin 2)) (a : Fin 2 → Bool), (∀ i, i ∉ S → a i = ugCare i) → a 1 = true →
      (1 : Fin 2) ∈ S := by
    intro S a hout h
    by_contra hn
    have := hout 1 hn
    simp [ugCare, h] at this
  have hg : ∀ a : Fin 2 → Bool, a 0 = false → a 1 = false → a = ugCare := by
    intro a h0 h1
    funext j
    fin_cases j <;> simp [ugCare, h0, h1]
  have hTT : IsJointDeviation ugCare Finset.univ ![true, true] := by
    refine ⟨fun he => ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
    have := congrFun he 0
    simp [ugCare] at this
  have hNG1 : NoGainWithoutLoss ugLaw ugCost ugCare ugRule₁ := by
    rintro S a - ⟨hneq, hout⟩ ⟨-, hall⟩
    cases h0 : a 0 <;> cases h1 : a 1
    · exact hneq (hg a h0 h1)
    · have := hall 1 (m1 S a hout h1)
      norm_num [memberGain, expect, ugLaw, ugCost, ugCare, ugRule₁, Fin.sum_univ_three, h0, h1] at this
    · have := hall 0 (m0 S a hout h0)
      norm_num [memberGain, expect, ugLaw, ugCost, ugCare, ugRule₁, Fin.sum_univ_three, h0, h1] at this
    · have := hall 0 (m0 S a hout h0)
      norm_num [memberGain, expect, ugLaw, ugCost, ugCare, ugRule₁, Fin.sum_univ_three, h0, h1] at this
  have hNG2 : NoGainWithoutLoss ugLaw ugCost ugCare ugRule₂ := by
    rintro S a - ⟨hneq, hout⟩ ⟨-, hall⟩
    cases h0 : a 0 <;> cases h1 : a 1
    · exact hneq (hg a h0 h1)
    · have := hall 1 (m1 S a hout h1)
      norm_num [memberGain, expect, ugLaw, ugCost, ugCare, ugRule₂, Fin.sum_univ_three, h0, h1] at this
    · have := hall 0 (m0 S a hout h0)
      norm_num [memberGain, expect, ugLaw, ugCost, ugCare, ugRule₂, Fin.sum_univ_three, h0, h1] at this
    · have := hall 1 (m1 S a hout h1)
      norm_num [memberGain, expect, ugLaw, ugCost, ugCare, ugRule₂, Fin.sum_univ_three, h0, h1] at this
  have hNG3 : ¬ NoGainWithoutLoss ugLaw ugCost ugCare ((1 / 2 : ℝ) • (ugRule₁ + ugRule₂)) := by
    intro h
    have g0 : memberGain ugLaw ugCost ugCare ((1 / 2 : ℝ) • (ugRule₁ + ugRule₂)) 0 ![true, true] = 1 / 2 := by
      norm_num [memberGain, expect, ugLaw, ugCost, ugCare, ugRule₁, ugRule₂, Fin.sum_univ_three]
    have g1 : memberGain ugLaw ugCost ugCare ((1 / 2 : ℝ) • (ugRule₁ + ugRule₂)) 1 ![true, true] = 1 / 2 := by
      norm_num [memberGain, expect, ugLaw, ugCost, ugCare, ugRule₁, ugRule₂, Fin.sum_univ_three]
    refine h Finset.univ ![true, true] Finset.univ_nonempty hTT
      ⟨⟨0, Finset.mem_univ _, by rw [g0]; norm_num⟩, fun i _ => ?_⟩
    have hi : i = 0 ∨ i = 1 := by
      fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [g0]
      norm_num
    · rw [g1]
      norm_num
  have hCP1 : ¬ CoalitionProof ugLaw ugCost ugCare ugRule₁ := by
    intro h
    have := h Finset.univ ![true, true] trivial Finset.univ_nonempty hTT
    norm_num [coalitionSaving, expect, ugLaw, ugCost, ugCare, ugRule₁, Fin.sum_univ_two,
      Fin.sum_univ_three] at this
  have hCP2 : ¬ CoalitionProof ugLaw ugCost ugCare ugRule₂ := by
    intro h
    have := h Finset.univ ![true, true] trivial Finset.univ_nonempty hTT
    norm_num [coalitionSaving, expect, ugLaw, ugCost, ugCare, ugRule₂, Fin.sum_univ_two,
      Fin.sum_univ_three] at this
  refine ⟨hNG1, hNG2, hNG3, hCP1, hCP2, ?_⟩
  rintro ⟨n, coef, rhs, hiff⟩
  apply hNG3
  apply (hiff _).2
  intro j
  have h1 := (hiff ugRule₁).1 hNG1 j
  have h2 := (hiff ugRule₂).1 hNG2 j
  have e : ∑ i, ∑ z, coef j i z * ((1 / 2 : ℝ) • (ugRule₁ + ugRule₂)) i z =
      (1 / 2) * ∑ i, ∑ z, coef j i z * ugRule₁ i z + (1 / 2) * ∑ i, ∑ z, coef j i z * ugRule₂ i z := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e]
  linarith

/-! ### First example: dilution -/

/-- "Ten members make one candidate. Each takes care or skips it." A joint action says who skips (`true`); under g
all take care. -/
def dilCare : Fin 10 → Bool := fun _ => false

/-- All ten skip. -/
def allSkip : Fin 10 → Bool := fun _ => true

/-- The number of members who skip. -/
def skipCount {k : ℕ} (a : Fin k → Bool) : ℕ := (Finset.univ.filter (fun i => a i = true)).card

/-- "The candidate fails the assessment with probability 0.02 + 0.008j when j members skip, and the record is pass or
fail." The record is `true` when the candidate fails. -/
def dilLaw (a : Fin 10 → Bool) : Bool → ℝ :=
  fun z => if z then 1 / 50 + (skipCount a : ℝ) / 125 else 1 - (1 / 50 + (skipCount a : ℝ) / 125)

/-- "skipping saves it 0.1": care costs a member 0.1, whatever the others do. -/
def dilCost (i : Fin 10) (a : Fin 10 → Bool) : ℝ := if a i = true then 0 else 1 / 10

/-- The stake held by the swarm as one agent: it loses 12.5 when the candidate fails. -/
def swarmRule : Bool → ℝ := fun z => if z then -(25 / 2) else 0

/-- "Split equally, each member's range is 1.25": each member loses 1.25 when the candidate fails. -/
def equalSplit : Fin 10 → Bool → ℝ := fun _ z => if z then -(5 / 4) else 0

/-- "A group penalty, in which every member loses 12.5 when the swarm fails." -/
def groupPenalty : Fin 10 → Bool → ℝ := fun _ z => if z then -(25 / 2) else 0

/-! ### Second example: attribution -/

/-- "Member i's part fails with probability 0.002 if it takes care and 0.010 if it skips." -/
def partFail (a : Fin 10 → Bool) (i : Fin 10) : ℝ := if a i = true then 1 / 100 else 1 / 500

/-- "Let the record also show whose part failed. … at most one part fails." `none` is a pass and `some i` a failure
of member i's part. -/
def attrLaw (a : Fin 10 → Bool) : Option (Fin 10) → ℝ
  | none => 1 - ∑ i, partFail a i
  | some i => partFail a i

/-- "A rule that takes member i's 12.5 only when its own part fails." -/
def attrRule : Fin 10 → Option (Fin 10) → ℝ := fun i z => if z = some i then -(25 / 2) else 0

/-- Two members, of which only the first has a choice: member 0 has the actions 0 (care) and 1 (the shortcut),
member 1 has one action. -/
abbrev twoActs (i : Fin 2) : Type := Fin (![1, 0] i + 1)

/-- Care. -/
def twoCare : (i : Fin 2) → twoActs i := fun _ => 0

/-- The first member's shortcut. -/
def twoShort : (i : Fin 2) → twoActs i := Function.update twoCare 0 1

/-- "a shortcut that saves it 0.1"; the second member has no cost. -/
def twoCost (i : Fin 2) (a : (j : Fin 2) → twoActs j) : ℝ := if i = 0 ∧ a 0 = 0 then 1 / 10 else 0

/-- The attributed record: `none` a pass, `some j` a failure of member j's part, at most one part failing. Under
care the parts fail with chances `p₁` and `p₂` (the paper does not give them); the shortcut "makes its own part fail
0.01 more often and the second's 0.01 less often". -/
def twoLaw (p₁ p₂ : ℝ) (a : (i : Fin 2) → twoActs i) : Option (Fin 2) → ℝ
  | none => 1 - p₁ - p₂
  | some j => if a 0 = 0 then ![p₁, p₂] j else ![p₁ + 1 / 100, p₂ - 1 / 100] j

/-- "a loss of 10 to the first member when its own part fails, and none to the second". -/
def twoRule : Fin 2 → Option (Fin 2) → ℝ := fun i z => if i = 0 ∧ z = some 0 then -10 else 0

/-! ### Third example: a check inside the swarm -/

/-- Member 0 is the builder (`true` = the shortcut), member 1 the checker (`true` = cover). Under g both do their
part. -/
def bcCare : Fin 2 → Bool := fun _ => false

/-- The builder's shortcut, with an honest checker. -/
def bcShort : Fin 2 → Bool := ![true, false]

/-- The checker's cover, with a careful builder. -/
def bcCover : Fin 2 → Bool := ![false, true]

/-- "The shortcut with a cover." -/
def bcBoth : Fin 2 → Bool := ![true, true]

/-- "A builder takes care, with defects at 2%, or a shortcut, with defects at 10%." -/
def defectRate (a : Fin 2 → Bool) : ℝ := if a 0 = true then 1 / 10 else 1 / 50

/-- "The record is the report and the assessment": the record is (report, fail). The law is derived: a defect occurs
with `defectRate`; "A checker sees every defect and reports it, or covers and reports none"; "The independent
assessment finds a defect with probability ½ and never fails a sound candidate". -/
def bcLaw (a : Fin 2 → Bool) : Bool × Bool → ℝ := fun z =>
  ∑ defect : Bool, ∑ found : Bool,
    (if defect then defectRate a else 1 - defectRate a) * (1 / 2) *
      (if z = (defect && !(a 1), defect && found) then 1 else 0)

/-- The shortcut "saves it 1"; the checker's choice "costs it nothing" either way. -/
def bcCost (i : Fin 2) (a : Fin 2 → Bool) : ℝ := if i = 0 ∧ a 0 = false then 1 else 0

/-- The law of the assessment alone. -/
def assessOnly (P : Bool × Bool → ℝ) : Bool → ℝ := pushLaw Prod.snd P

/-- "if it loses V on a report": the builder loses V on a report, and the checker has nothing at stake. -/
def ruleR (V : ℝ) : Fin 2 → Bool × Bool → ℝ := fun i z => if i = 0 ∧ z.1 = true then -V else 0

/-- "the builder loses 12.5 on a report or on a failure that was not reported, and the checker 12.5 on a failure
that was not reported." -/
def reportRule : Fin 2 → Bool × Bool → ℝ := fun i z =>
  if i = 0 then (if z.1 = true ∨ z.2 = true then -(25 / 2) else 0)
  else (if z.1 = false ∧ z.2 = true then -(25 / 2) else 0)

/-- The certificate: α = 1/5 on the pair (the builder, the shortcut) and 4/5 on (both, the shortcut with a cover). -/
def bcAlpha (d : pairs bcCare) : ℝ :=
  if d.1 = ({0}, bcShort) then 1 / 5 else if d.1 = (Finset.univ, bcBoth) then 4 / 5 else 0

/-! ### Redundant checks -/

/-- Two checkers (`true` = check); under g both check. -/
def tcCare : Fin 2 → Bool := fun _ => true

/-- The record is the independent assessment of what the swarm delivers (`true` = fail). A
defect occurs with chance `p`; "Two members who check the same thing at a cost, where either check suffices": either
check finds and removes it. A defect that no check removes fails the assessment. -/
def tcLaw (p : ℝ) (a : Fin 2 → Bool) : Bool → ℝ := fun z =>
  if a 0 = true ∨ a 1 = true then (if z then 0 else 1) else (if z then p else 1 - p)

/-- Checking costs a checker `s`. -/
def tcCost (s : ℝ) (i : Fin 2) (a : Fin 2 → Bool) : ℝ := if a i = true then s else 0

/-! ### Instances: the hypotheses of the general statements hold together -/

/-- A member is paid 1.25 on a pass; on a failure member 0 is paid 12.5 and the others nothing. The payments add to
12.5 on every record. -/
def balancedRule : Fin 10 → Bool → ℝ := fun i z => if z then (if i = 0 then 25 / 2 else 0) else 5 / 4

/-- Member 0 skips with chance ½; the others take care. -/
def skip0Mix : (Fin 10 → Bool) → ℝ :=
  fun a => if a = dilCare ∨ a = Function.update dilCare 0 true then 1 / 2 else 0

end

end AfS

#print axioms AfS.proposition10
#print axioms AfS.proposition10_linear
#print axioms AfS.proposition10_best_rule
#print axioms AfS.proposition10_one_member
#print axioms AfS.deters_iff_coalitionProof
#print axioms AfS.proposition10_game
#print axioms AfS.randomized_deviation
#print axioms AfS.shared_gains_stronger
#print axioms AfS.corollary10_1a
#print axioms AfS.corollary10_1b
#print axioms AfS.corollary10_1c
#print axioms AfS.corollary10_2
#print axioms AfS.balanced_split_fails
#print axioms AfS.finer_record_never_worse
#print axioms AfS.redundant_member_no_stake
#print axioms AfS.unshared_not_linear
