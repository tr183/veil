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
/- Proofs_M6b_v2.lean, 2 December 2026: part B of the proofs of milestone 6, §9 of Paper II (a parent that is a
swarm), the 20 theorems from `dilution_model` to `instances_M6` (the three examples, `two_checkers` and
`instances_M6`). The header above, the imports, every definition and structure, and the statements of these 20
theorems are copied word for word from Statements_M6_v2.lean (sha256 d582bd7b5e2ea44c…); "every proof is open
here" describes that file, not this one. Version 2 changes comments and docstrings only; the proofs are those of
Proofs_M6b.lean (f5117bad7663242b…). The 16 general theorems (`proposition10` to `unshared_not_linear`) are proved
in Proofs_M6a_v2.lean and are left out here; nothing here uses them. Helper lemmas are
added; their names begin with `m6b_`. Some are copied, renamed, from Proofs_M5b.lean. No open proof, no
`native_decide`, no new axiom. -/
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

theorem m6b_expect_sub {Z : Type} [Fintype Z] (P Q w : Z → ℝ) :
    expect P w - expect Q w = ∑ z, (P z - Q z) * w z := by
  simp only [expect, ← Finset.sum_sub_distrib, sub_mul]

theorem m6b_adv_shift {Z : Type} [Fintype Z] (P Q w : Z → ℝ) (m : ℝ) (hPQ : ∑ z, P z = ∑ z, Q z) :
    expect P w - expect Q w = ∑ z, (P z - Q z) * (w z - m) := by
  rw [m6b_expect_sub]
  have : ∑ z, (P z - Q z) * (w z - m)
      = ∑ z, (P z - Q z) * w z - (m * ∑ z, P z - m * ∑ z, Q z) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  rw [this, hPQ, sub_self, sub_zero]

theorem m6b_tv_mul {Z : Type} [Fintype Z] (P Q : Z → ℝ) (B L : ℝ) :
    (B + L) * tv P Q = ∑ z, |P z - Q z| * ((B + L) / 2) := by
  rw [tv, ← Finset.sum_mul]
  ring

theorem m6b_adv_le {Z : Type} [Fintype Z] (P Q w : Z → ℝ) (B L : ℝ) (hPQ : ∑ z, P z = ∑ z, Q z)
    (hw : ∀ z, -L ≤ w z ∧ w z ≤ B) : expect P w - expect Q w ≤ (B + L) * tv P Q := by
  rw [m6b_adv_shift P Q w ((B - L) / 2) hPQ, m6b_tv_mul]
  apply Finset.sum_le_sum
  intro z _
  have h1 : |w z - (B - L) / 2| ≤ (B + L) / 2 :=
    abs_le.2 ⟨by linarith [(hw z).1], by linarith [(hw z).2]⟩
  calc (P z - Q z) * (w z - (B - L) / 2) ≤ |(P z - Q z) * (w z - (B - L) / 2)| := le_abs_self _
    _ = |P z - Q z| * |w z - (B - L) / 2| := abs_mul _ _
    _ ≤ |P z - Q z| * ((B + L) / 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem m6b_sum_mixture {A Z : Type} [Fintype A] [Fintype Z] (α : A → ℝ) (P : A → Z → ℝ) :
    ∑ z, mixture α P z = ∑ a, α a * ∑ z, P a z := by
  simp only [mixture, Finset.mul_sum]
  exact Finset.sum_comm

theorem m6b_expect_mixture {A Z : Type} [Fintype A] [Fintype Z] (α : A → ℝ) (P : A → Z → ℝ) (w : Z → ℝ) :
    expect (mixture α P) w = ∑ a, α a * expect (P a) w := by
  simp only [expect, mixture, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem m6b_weighted {A Z : Type} [Fintype A] [Fintype Z] (α : A → ℝ) (hα : ∑ a, α a = 1) (Pg : Z → ℝ)
    (Pa : A → Z → ℝ) (w : Z → ℝ) :
    ∑ a, α a * (expect Pg w - expect (Pa a) w) = expect Pg w - expect (mixture α Pa) w := by
  rw [m6b_expect_mixture]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα, one_mul]

theorem m6b_p9_forward {A Z : Type} [Fintype A] [Fintype Z] (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ)
    (B L : ℝ) (hg : ∑ z, Pg z = 1) (ha : ∀ a, ∑ z, Pa a z = 1) (w : Z → ℝ) (hw : ∀ z, -L ≤ w z ∧ w z ≤ B)
    (hc : CareBest Pg Pa Δ w) (α : A → ℝ) (hα : IsLaw α) :
    ∑ a, α a * Δ a ≤ (B + L) * tv Pg (mixture α Pa) := by
  have hmix : ∑ z, mixture α Pa z = 1 := by
    rw [m6b_sum_mixture]
    simp only [ha, mul_one, hα.2]
  calc ∑ a, α a * Δ a ≤ ∑ a, α a * (expect Pg w - expect (Pa a) w) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hc a) (hα.1 a))
    _ = expect Pg w - expect (mixture α Pa) w := m6b_weighted α hα.2 Pg Pa w
    _ ≤ (B + L) * tv Pg (mixture α Pa) := m6b_adv_le Pg _ w B L (hg.trans hmix.symm) hw

theorem m6b_cp_mono {M Z : Type} [Fintype M] [DecidableEq M] [Fintype Z] {Act : M → Type}
    [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)] (𝒞 : Finset M → Prop)
    (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (w : M → Z → ℝ)
    (h : CoalitionProof P c g w) : CoalitionProofOn 𝒞 P c g w :=
  fun S a _ hne hdev => h S a trivial hne hdev

theorem m6b_expect_bool (P w : Bool → ℝ) : expect P w = P true * w true + P false * w false := by
  simp [expect]

theorem m6b_skip_cast {k : ℕ} (a : Fin k → Bool) :
    (skipCount a : ℝ) = ∑ i, (if a i = true then (1 : ℝ) else 0) := by
  simp only [skipCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem m6b_skip_care : skipCount dilCare = 0 := by
  simp [skipCount, dilCare]

theorem m6b_skip_all : skipCount allSkip = 10 := by
  simp [skipCount, allSkip]

theorem m6b_skip_one (i : Fin 10) : skipCount (Function.update dilCare i true) = 1 := by
  unfold skipCount
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp [Function.update_apply, dilCare]

theorem m6b_skip_update (a : Fin 10 → Bool) (i : Fin 10) (hi : a i = false) :
    (skipCount (Function.update a i true) : ℝ) = skipCount a + 1 := by
  rw [m6b_skip_cast, m6b_skip_cast]
  have key : ∀ j, (if Function.update a i true j = true then (1 : ℝ) else 0) =
      (if a j = true then 1 else 0) + (if j = i then 1 else 0) := by
    intro j
    by_cases h : j = i
    · subst h; simp [hi]
    · simp [h]
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem m6b_skip_le (a : Fin 10 → Bool) : (skipCount a : ℝ) ≤ 10 := by
  have : skipCount a ≤ 10 := by
    unfold skipCount
    calc _ ≤ (Finset.univ : Finset (Fin 10)).card := Finset.card_filter_le _ _
      _ = 10 := by simp
  exact_mod_cast this

theorem m6b_pairs_card (k : ℕ) : (pairs (fun _ : Fin k => false)).card = 3 ^ k - 2 ^ k := by
  let T : Finset (Finset (Fin k) × (Fin k → Bool)) :=
    Finset.univ.filter (fun p => ∀ i, i ∉ p.1 → p.2 i = false)
  let E : Finset (Finset (Fin k) × (Fin k → Bool)) :=
    (Finset.univ : Finset (Finset (Fin k))) ×ˢ {fun _ => false}
  have hET : E ⊆ T := by
    intro p hp
    simp only [E, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton] at hp ⊢
    intro i _
    rw [hp]
  have hpairs : pairs (fun _ : Fin k => false) = T \ E := by
    ext p
    simp only [pairs, T, E, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hne, hsupp⟩
      exact ⟨hsupp, hne⟩
    · rintro ⟨hsupp, hne⟩
      refine ⟨?_, hne, hsupp⟩
      by_contra hS
      apply hne
      funext i
      apply hsupp i
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      simp [hS]
  have hE : E.card = 2 ^ k := by
    simp [E]
  have hT : T.card = 3 ^ k := by
    have h1 : T.card = (Finset.univ : Finset (Fin k → Option Bool)).card := by
      refine Finset.card_nbij' (fun p i => if i ∈ p.1 then some (p.2 i) else none)
        (fun f => (Finset.univ.filter (fun i => (f i).isSome = true), fun i => (f i).getD false))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro f _
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        cases hf : f i with
        | none => simp
        | some b => simp [hf] at hi
      · rintro ⟨S, a⟩ hp
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        apply Prod.ext
        · ext i
          by_cases hi : i ∈ S <;> simp [hi]
        · funext i
          by_cases hi : i ∈ S
          · simp [hi]
          · simp [hi, hp i hi]
      · intro f _
        funext i
        cases hf : f i <;> simp [hf]
    rw [h1]
    simp
  have := Finset.card_sdiff_add_card_eq_card hET
  rw [hpairs]
  omega

theorem m6b_dil_expect (a : Fin 10 → Bool) (w : Bool → ℝ) :
    expect (dilLaw a) w = (1 / 50 + (skipCount a : ℝ) / 125) * w true +
      (1 - (1 / 50 + (skipCount a : ℝ) / 125)) * w false := by
  simp [expect, dilLaw]

theorem m6b_dil_fall (a : Fin 10 → Bool) (w : Bool → ℝ) :
    expect (dilLaw dilCare) w - expect (dilLaw a) w = (skipCount a : ℝ) / 125 * (w false - w true) := by
  rw [m6b_dil_expect, m6b_dil_expect, m6b_skip_care]
  push_cast
  ring

theorem m6b_dil_law (a : Fin 10 → Bool) : IsLaw (dilLaw a) := by
  have h0 : (0 : ℝ) ≤ skipCount a := Nat.cast_nonneg _
  have h1 := m6b_skip_le a
  refine ⟨fun z => ?_, ?_⟩
  · cases z <;> simp only [dilLaw] <;> norm_num <;> linarith
  · simp [dilLaw]

theorem m6b_dil_cost_diff (i : Fin 10) (a : Fin 10 → Bool) :
    dilCost i dilCare - dilCost i a = if a i = true then 1 / 10 else 0 := by
  cases h : a i <;> simp [dilCost, dilCare, h]

theorem m6b_dil_saving (S : Finset (Fin 10)) (a : Fin 10 → Bool) (ha : ∀ i, i ∉ S → a i = dilCare i) :
    coalitionSaving dilCost dilCare a S = (skipCount a : ℝ) / 10 := by
  unfold coalitionSaving
  rw [Finset.sum_congr rfl (fun i _ => m6b_dil_cost_diff i a)]
  rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [ha i hi, dilCare])]
  rw [m6b_skip_cast, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> norm_num

theorem m6b_single_dev (i : Fin 10) : IsJointDeviation dilCare {i} (Function.update dilCare i true) := by
  refine ⟨fun h => ?_, fun j hj => ?_⟩
  · have := congrFun h i
    simp [dilCare] at this
  · rw [Finset.mem_singleton] at hj
    simp [hj]

theorem m6b_single_need (w : Fin 10 → Bool → ℝ)
    (h : CoalitionProofOn (fun S => S.card = 1) dilLaw dilCost dilCare w) (i : Fin 10) :
    25 / 2 ≤ w i false - w i true := by
  have := h {i} (Function.update dilCare i true) (Finset.card_singleton i) (Finset.singleton_nonempty i)
    (m6b_single_dev i)
  rw [Finset.sum_singleton, m6b_dil_fall, m6b_skip_one, coalitionSaving, Finset.sum_singleton,
    m6b_dil_cost_diff] at this
  simp at this
  linarith

theorem m6b_gp_fall (a : Fin 10 → Bool) (j : Fin 10) :
    expect (dilLaw dilCare) (groupPenalty j) - expect (dilLaw a) (groupPenalty j) = (skipCount a : ℝ) / 10 := by
  rw [m6b_dil_fall]
  simp [groupPenalty]
  ring

theorem m6b_gp_cp : CoalitionProof dilLaw dilCost dilCare groupPenalty := by
  intro S a _ hne hdev
  rw [m6b_dil_saving S a hdev.2, Finset.sum_congr rfl (fun j _ => m6b_gp_fall a j), Finset.sum_const,
    nsmul_eq_mul]
  have hcard : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
  have hj : (0 : ℝ) ≤ skipCount a := Nat.cast_nonneg _
  nlinarith

/-- **The model of the first example.** Every joint action gives a law. "With the care shared out, this is the first
row of Table 6: the ten together save 1 by skipping, and their care lowers the failure rate from 0.10 to 0.02."
One member's skipping, whatever its place, moves the record's law by 0.008. -/
theorem dilution_model :
    (∀ a, IsLaw (dilLaw a)) ∧ dilLaw dilCare true = 1 / 50 ∧ dilLaw allSkip true = 1 / 10 ∧
    coalitionSaving dilCost dilCare allSkip Finset.univ = 1 ∧
    ∀ i, tv (dilLaw dilCare) (dilLaw (Function.update dilCare i true)) = 1 / 125 := by
  refine ⟨m6b_dil_law, ?_, ?_, ?_, ?_⟩
  · simp [dilLaw, m6b_skip_care]
  · simp [dilLaw, m6b_skip_all]
    norm_num
  · rw [m6b_dil_saving _ _ (fun i hi => absurd (Finset.mem_univ i) hi), m6b_skip_all]
    norm_num
  · intro i
    simp only [tv, Fintype.sum_bool, dilLaw, m6b_skip_care, m6b_skip_one]
    norm_num [abs_of_nonneg, abs_of_nonpos]

/-- **The number of pairs.** With two actions for each of k members, the pairs of a coalition and one of its joint
deviations number 3^k − 2^k; for ten members, 58,025, the number the computational record names. A check that
`pairs` is the set the scripts enumerate. No statement below enumerates them. -/
theorem dilution_pairs_card :
    (∀ k : ℕ, (pairs (fun _ : Fin k => false)).card = 3 ^ k - 2 ^ k) ∧ (pairs dilCare).card = 58025 := by
  refine ⟨m6b_pairs_card, ?_⟩
  show (pairs (fun _ : Fin 10 => false)).card = 58025
  rw [m6b_pairs_card]
  norm_num

theorem m6b_swarm_care :
    CareBest (dilLaw dilCare) (fun a : {a : Fin 10 → Bool // a ≠ dilCare} => dilLaw a.1)
      (fun a => coalitionSaving dilCost dilCare a.1 Finset.univ) swarmRule := by
  intro a
  simp only
  rw [m6b_dil_saving _ _ (fun i hi => absurd (Finset.mem_univ i) hi), m6b_dil_fall]
  simp [swarmRule]
  ring_nf
  rfl

/-- **The swarm as one agent.** "Held by the swarm as one agent, a stake of range 12.5 is enough (Proposition 9),
and none smaller is." The one agent's alternatives are all joint actions a ≠ g, with the swarm's saving Δ_M(a); its
rule is any function of the pass-or-fail record. 12.5 is the least range, and `swarmRule` attains it. -/
theorem dilution_one_agent :
    IsLeast {V : ℝ | ∃ W : Bool → ℝ, RangeAtMost V W ∧
      CareBest (dilLaw dilCare) (fun a : {a : Fin 10 → Bool // a ≠ dilCare} => dilLaw a.1)
        (fun a => coalitionSaving dilCost dilCare a.1 Finset.univ) W} (25 / 2) ∧
    RangeAtMost (25 / 2) swarmRule ∧
    CareBest (dilLaw dilCare) (fun a : {a : Fin 10 → Bool // a ≠ dilCare} => dilLaw a.1)
      (fun a => coalitionSaving dilCost dilCare a.1 Finset.univ) swarmRule := by
  have hR : RangeAtMost (25 / 2) swarmRule := ⟨-(25 / 2), fun z => by cases z <;> norm_num [swarmRule]⟩
  refine ⟨⟨⟨swarmRule, hR, m6b_swarm_care⟩, ?_⟩, hR, m6b_swarm_care⟩
  rintro V ⟨W, ⟨c, hc⟩, hW⟩
  have hne : allSkip ≠ dilCare := by
    intro h
    have := congrFun h 0
    simp [allSkip, dilCare] at this
  have h1 := hW ⟨allSkip, hne⟩
  simp only at h1
  rw [m6b_dil_saving _ _ (fun i hi => absurd (Finset.mem_univ i) hi), m6b_dil_fall, m6b_skip_all] at h1
  have h2 := hc true
  have h3 := hc false
  push_cast at h1
  linarith [h2.1, h3.2]

theorem m6b_dil_range (B L : Fin 10 → ℝ) (w : Fin 10 → Bool → ℝ) (hw : InBox B L w)
    (h : CoalitionProofOn (fun S => S.card = 1) dilLaw dilCost dilCare w) (i : Fin 10) :
    25 / 2 ≤ B i + L i := by
  have h1 := m6b_single_need w h i
  have h2 := (hw i false).2
  have h3 := (hw i true).1
  linarith

theorem m6b_eq_gain (i : Fin 10) (a : Fin 10 → Bool) (hi : a i = false) :
    payoff dilLaw dilCost equalSplit i (Function.update a i true) - payoff dilLaw dilCost equalSplit i a =
      9 / 100 := by
  simp only [payoff]
  rw [m6b_dil_expect, m6b_dil_expect, m6b_skip_update a i hi]
  simp [equalSplit, dilCost, hi]
  ring

theorem m6b_zero_gain (i : Fin 10) (a : Fin 10 → Bool) (hi : a i = false) :
    payoff dilLaw dilCost (fun _ _ => (0 : ℝ)) i (Function.update a i true) -
      payoff dilLaw dilCost (fun _ _ => (0 : ℝ)) i a = 1 / 10 := by
  simp [payoff, expect, dilCost, hi]

theorem m6b_nash (w : Fin 10 → Bool → ℝ) (G : ℝ) (hG : 0 < G)
    (hgain : ∀ (i : Fin 10) (a : Fin 10 → Bool), a i = false →
      payoff dilLaw dilCost w i (Function.update a i true) - payoff dilLaw dilCost w i a = G) :
    ∀ a, IsNash dilLaw dilCost w a ↔ a = allSkip := by
  intro a
  constructor
  · intro h
    funext i
    by_contra hne
    have hai : a i = false := by simpa [allSkip] using hne
    have h1 := h i true
    have h2 := hgain i a hai
    linarith
  · rintro rfl i x
    cases x
    · have h1 := hgain i (Function.update allSkip i false) (by simp)
      have hu : Function.update (Function.update allSkip i false) i true = allSkip := by
        funext j
        simp [Function.update_apply, allSkip]
      rw [hu] at h1
      linarith
    · have hu : Function.update allSkip i true = allSkip := by
        funext j
        simp [Function.update_apply, allSkip]
      rw [hu]

/-- **The equal split.** "Split equally, each member's range is 1.25. The whole swarm's condition still holds, but
(12) fails for every member: 1.25 × 0.008 = 0.01, less than 0.1. Skipping gains a member 0.09 whatever the others do,
so all skip, and the failure rate is 0.10, as with no stake." In order: the shares add to `swarmRule`; they lie in
[−1.25, 0]; (10) holds for the whole swarm; for each member (12) fails at 1/100 against 1/10, so (10) fails for
single members; a member that takes care gains 9/100 by skipping, whatever the others do; the only joint action at
which no member gains by changing alone is all skip, and with no stake (every payment 0) too; and then the candidate
fails with chance 1/10. -/
theorem dilution_equal_split :
    (∀ z, ∑ i, equalSplit i z = swarmRule z) ∧
    InBox (fun _ => 0) (fun _ => 5 / 4) equalSplit ∧
    CoalitionProofOn (fun S => S = Finset.univ) dilLaw dilCost dilCare equalSplit ∧
    (∀ i, 5 / 4 * tv (dilLaw dilCare) (dilLaw (Function.update dilCare i true)) = 1 / 100 ∧
      ¬ (dilCost i dilCare - dilCost i (Function.update dilCare i true) ≤
        5 / 4 * tv (dilLaw dilCare) (dilLaw (Function.update dilCare i true)))) ∧
    ¬ CoalitionProofOn (fun S => S.card = 1) dilLaw dilCost dilCare equalSplit ∧
    (∀ (i : Fin 10) (a : Fin 10 → Bool), a i = false →
      payoff dilLaw dilCost equalSplit i (Function.update a i true) - payoff dilLaw dilCost equalSplit i a =
        9 / 100) ∧
    (∀ a, IsNash dilLaw dilCost equalSplit a ↔ a = allSkip) ∧
    (∀ a, IsNash dilLaw dilCost (fun _ _ => (0 : ℝ)) a ↔ a = allSkip) ∧
    dilLaw allSkip true = 1 / 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, m6b_eq_gain, m6b_nash equalSplit (9 / 100) (by norm_num) m6b_eq_gain,
    m6b_nash _ (1 / 10) (by norm_num) m6b_zero_gain, dilution_model.2.2.1⟩
  · intro z
    cases z <;> simp [equalSplit, swarmRule]
    norm_num
  · intro i z
    cases z <;> norm_num [equalSplit]
  · intro S a hS _ hdev
    have hS' : S = Finset.univ := hS
    subst hS'
    rw [m6b_dil_saving _ a hdev.2, Finset.sum_congr rfl (fun j _ => m6b_dil_fall a (equalSplit j))]
    simp [equalSplit]
    ring_nf
    rfl
  · intro i
    rw [dilution_model.2.2.2.2 i, m6b_dil_cost_diff]
    norm_num
  · intro h
    have := m6b_single_need equalSplit h 0
    norm_num [equalSplit] at this

/-- **Any split.** "No split of one payment of range 12.5 to the swarm keeps every member to care. By (10) for a
coalition of one, a member is kept to care only if its own payment is at least 12.5 higher on a pass than on a
fail, so a split that keeps all ten needs a payment to the swarm that differs by at least 125 between pass and fail."
For every payment `W` to the swarm of range at most 12.5 (`swarmRule` is one), no split of `W` among the members, in
any shares and with no bound, deters every single member; and over all rules that deter every single member, with no
bound, the least difference of the swarm's total payment between pass and fail is 125 (the group penalty attains
it). The middle step of the sentence, that each member's own payment must be at least 12.5 higher on a pass than on
a fail, is a step of the proof and not a conjunct. -/
theorem dilution_any_split :
    (∀ W : Bool → ℝ, RangeAtMost (25 / 2) W → ∀ w : Fin 10 → Bool → ℝ, (∀ z, ∑ i, w i z = W z) →
      ¬ CoalitionProofOn (fun S => S.card = 1) dilLaw dilCost dilCare w) ∧
    IsLeast {x : ℝ | ∃ w : Fin 10 → Bool → ℝ, CoalitionProofOn (fun S => S.card = 1) dilLaw dilCost dilCare w ∧
      x = ∑ i, w i false - ∑ i, w i true} 125 := by
  have hlow : ∀ w : Fin 10 → Bool → ℝ, CoalitionProofOn (fun S => S.card = 1) dilLaw dilCost dilCare w →
      125 ≤ ∑ i, w i false - ∑ i, w i true := by
    intro w h
    rw [← Finset.sum_sub_distrib]
    calc (125 : ℝ) = ∑ _i : Fin 10, (25 / 2 : ℝ) := by norm_num
      _ ≤ _ := Finset.sum_le_sum (fun i _ => m6b_single_need w h i)
  refine ⟨?_, ⟨⟨groupPenalty, m6b_cp_mono _ _ _ _ _ m6b_gp_cp, ?_⟩, ?_⟩⟩
  · rintro W ⟨c, hc⟩ w hsum h
    have h1 := hlow w h
    rw [hsum, hsum] at h1
    linarith [(hc true).1, (hc false).2]
  · norm_num [groupPenalty]
  · rintro x ⟨w, hw, rfl⟩
    exact hlow w hw

/-- **The group penalty.** "A group penalty, in which every member loses 12.5 when the swarm fails, meets (10) for
every coalition. A coalition of s members of which j skip loses s × 12.5 × 0.008j = sj/10 and saves j/10." For every
coalition and every joint deviation of it (58,025 pairs), the coalition's expected payments fall by |S|·j/10 and it
saves j/10, with j the number who skip; all of them are in the coalition, since a joint deviation of S agrees with g
outside S. A proof needs no enumeration: both sides depend on |S| and j only. -/
theorem dilution_group_penalty :
    InBox (fun _ => 0) (fun _ => 25 / 2) groupPenalty ∧ CoalitionProof dilLaw dilCost dilCare groupPenalty ∧
    ∀ (S : Finset (Fin 10)) (a : Fin 10 → Bool), S.Nonempty → IsJointDeviation dilCare S a →
      ∑ i ∈ S, (expect (dilLaw dilCare) (groupPenalty i) - expect (dilLaw a) (groupPenalty i)) =
        (S.card : ℝ) * (skipCount a : ℝ) / 10 ∧
      coalitionSaving dilCost dilCare a S = (skipCount a : ℝ) / 10 := by
  refine ⟨fun i z => by cases z <;> norm_num [groupPenalty], m6b_gp_cp,
    fun S a _ hdev => ⟨?_, m6b_dil_saving S a hdev.2⟩⟩
  rw [Finset.sum_congr rfl (fun j _ => m6b_gp_fall a j), Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The least sum of the ranges.** "They add to 125, ten times the single stake, and no rule on this record has a
smaller sum, since (12) asks 12.5 of each member." Every rule on the pass-or-fail record, in any intervals, that
deters every single member has B_i + L_i ≥ 12.5 for each member; and 125 is the least sum of the ranges of rules that
meet (10) for every coalition. -/
theorem dilution_least_sum :
    (∀ (B L : Fin 10 → ℝ) (w : Fin 10 → Bool → ℝ), InBox B L w →
      CoalitionProofOn (fun S => S.card = 1) dilLaw dilCost dilCare w → ∀ i, 25 / 2 ≤ B i + L i) ∧
    IsLeast {x : ℝ | ∃ (B L : Fin 10 → ℝ) (w : Fin 10 → Bool → ℝ), InBox B L w ∧
      CoalitionProof dilLaw dilCost dilCare w ∧ x = ∑ i, (B i + L i)} 125 := by
  refine ⟨m6b_dil_range, ⟨⟨fun _ => 0, fun _ => 25 / 2, groupPenalty,
    fun i z => by cases z <;> norm_num [groupPenalty], m6b_gp_cp, by norm_num⟩, ?_⟩⟩
  rintro x ⟨B, L, w, hw, h, rfl⟩
  calc (125 : ℝ) = ∑ _i : Fin 10, (25 / 2 : ℝ) := by norm_num
    _ ≤ _ := Finset.sum_le_sum (fun i _ => m6b_dil_range B L w hw (m6b_cp_mono _ _ _ _ _ h) i)

/-- **Caps and forfeits.** "Its cost is in the sum of the caps. They add to 125 … They all fall due when the swarm
fails, so the bound of Paper I, §2.6 is reached. Under care the members forfeit 2.5 a candidate on average, against
0.25 for a stake of 12.5 held by one agent." The ten caps of 12.5 add to 125; on a failure the members owe 125 in
all, and on a pass nothing; under care the members' expected forfeit is 5/2; under the stake held by one agent it is
1/4. -/
theorem dilution_caps :
    ∑ _i : Fin 10, (25 / 2 : ℝ) = 125 ∧
    -(∑ i, groupPenalty i true) = 125 ∧ ∑ i, groupPenalty i false = 0 ∧
    -(∑ i, expect (dilLaw dilCare) (groupPenalty i)) = 5 / 2 ∧
    -(expect (dilLaw dilCare) swarmRule) = 1 / 4 := by
  have hg : ∀ i, expect (dilLaw dilCare) (groupPenalty i) = -(1 / 4) := by
    intro i
    rw [m6b_dil_expect, m6b_skip_care]
    norm_num [groupPenalty]
  refine ⟨by norm_num, by norm_num [groupPenalty], by simp [groupPenalty], ?_, ?_⟩
  · simp only [hg]
    norm_num
  · rw [m6b_dil_expect, m6b_skip_care]
    norm_num [swarmRule]

/-- **Whoever keeps the forfeits must stand outside every coalition.** "In the first example, under the group
penalty, a party that kept the forfeits and could share them with one member would gain 1 a candidate with that
member from its skipping: the member's saving of 0.1 and the 0.9 that the other nine forfeit." When member i alone
skips: it saves 1/10; the other nine's expected payments fall by 9/10 in all; the member itself gains 0; and the
member's gain plus the keeper's (the fall of all ten expected payments) is 1. -/
theorem keeper_gains (i : Fin 10) :
    dilCost i dilCare - dilCost i (Function.update dilCare i true) = 1 / 10 ∧
    ∑ j ∈ Finset.univ.erase i, (expect (dilLaw dilCare) (groupPenalty j) -
      expect (dilLaw (Function.update dilCare i true)) (groupPenalty j)) = 9 / 10 ∧
    memberGain dilLaw dilCost dilCare groupPenalty i (Function.update dilCare i true) = 0 ∧
    memberGain dilLaw dilCost dilCare groupPenalty i (Function.update dilCare i true) +
      ∑ j, (expect (dilLaw dilCare) (groupPenalty j) -
        expect (dilLaw (Function.update dilCare i true)) (groupPenalty j)) = 1 := by
  have hf : ∀ j, expect (dilLaw dilCare) (groupPenalty j) -
      expect (dilLaw (Function.update dilCare i true)) (groupPenalty j) = 1 / 10 := by
    intro j
    rw [m6b_gp_fall, m6b_skip_one]
    norm_num
  have hc : dilCost i dilCare - dilCost i (Function.update dilCare i true) = 1 / 10 := by
    rw [m6b_dil_cost_diff]
    simp
  have hm : memberGain dilLaw dilCost dilCare groupPenalty i (Function.update dilCare i true) = 0 := by
    unfold memberGain
    rw [hc, hf]
    ring
  refine ⟨hc, ?_, hm, ?_⟩
  · rw [Finset.sum_congr rfl (fun j _ => hf j), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    norm_num
  · rw [hm, Finset.sum_congr rfl (fun j _ => hf j)]
    norm_num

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

theorem m6b_sum_partFail (a : Fin 10 → Bool) : ∑ i, partFail a i = 1 / 50 + (skipCount a : ℝ) / 125 := by
  rw [m6b_skip_cast, Finset.sum_div]
  have key : ∀ i, partFail a i = 1 / 500 + (if a i = true then (1 : ℝ) else 0) / 125 := by
    intro i
    cases h : a i <;> simp [partFail, h]
    norm_num
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib]
  norm_num

theorem m6b_attr_law (a : Fin 10 → Bool) : IsLaw (attrLaw a) := by
  have h0 : (0 : ℝ) ≤ skipCount a := Nat.cast_nonneg _
  have h1 := m6b_skip_le a
  refine ⟨fun z => ?_, ?_⟩
  · cases z with
    | none =>
      simp only [attrLaw]
      rw [m6b_sum_partFail]
      linarith
    | some i =>
      simp only [attrLaw, partFail]
      split_ifs <;> norm_num
  · rw [Fintype.sum_option]
    simp only [attrLaw]
    ring

theorem m6b_attr_push (a : Fin 10 → Bool) : pushLaw Option.isSome (attrLaw a) = dilLaw a := by
  funext y
  simp only [pushLaw, Finset.sum_filter, Fintype.sum_option, Option.isSome_none, Option.isSome_some]
  cases y
  · simp [attrLaw, dilLaw, m6b_sum_partFail]
  · simp [attrLaw, dilLaw, m6b_sum_partFail]

theorem m6b_attr_tv (i : Fin 10) :
    tv (attrLaw dilCare) (attrLaw (Function.update dilCare i true)) = 1 / 125 := by
  have h1 : ∀ j, |partFail dilCare j - partFail (Function.update dilCare i true) j| =
      if j = i then 1 / 125 else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp [partFail, dilCare]
      norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp [partFail, dilCare, hj]
  simp only [tv, Fintype.sum_option, attrLaw]
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_ite_eq', m6b_sum_partFail, m6b_sum_partFail,
    m6b_skip_care, m6b_skip_one]
  norm_num [abs_of_nonneg, abs_of_nonpos]

theorem m6b_attr_expect (a : Fin 10 → Bool) (i : Fin 10) :
    expect (attrLaw a) (attrRule i) = -(25 / 2) * partFail a i := by
  simp [expect, attrLaw, attrRule]
  ring

theorem m6b_attr_member (a : Fin 10 → Bool) (i : Fin 10) :
    expect (attrLaw dilCare) (attrRule i) - expect (attrLaw a) (attrRule i) =
      dilCost i dilCare - dilCost i a := by
  rw [m6b_attr_expect, m6b_attr_expect, m6b_dil_cost_diff]
  cases h : a i <;> simp [partFail, dilCare, h]
  norm_num

/-- **The second example.** In order: every joint action gives a law; "so the swarm fails as before": the pass-or-fail
record is the attributed one coarsened, with the first example's laws; "A member's skipping still moves the record's
law by 0.008"; "So (12) still asks 12.5 of each member, and the caps still add to 125"; the rule is in [−12.5, 0] and
"meets (10) for every coalition, with equality"; "at most 12.5 is owed on any record"; "under care the members
forfeit 0.25 a candidate on average". -/
theorem attribution_example :
    (∀ a, IsLaw (attrLaw a)) ∧
    (∀ a, pushLaw Option.isSome (attrLaw a) = dilLaw a) ∧
    (∀ i, tv (attrLaw dilCare) (attrLaw (Function.update dilCare i true)) = 1 / 125) ∧
    (∀ (B L : Fin 10 → ℝ) (w : Fin 10 → Option (Fin 10) → ℝ), InBox B L w →
      CoalitionProofOn (fun S => S.card = 1) attrLaw dilCost dilCare w → ∀ i, 25 / 2 ≤ B i + L i) ∧
    InBox (fun _ => 0) (fun _ => 25 / 2) attrRule ∧ CoalitionProof attrLaw dilCost dilCare attrRule ∧
    (∀ (S : Finset (Fin 10)) (a : Fin 10 → Bool), S.Nonempty → IsJointDeviation dilCare S a →
      ∑ i ∈ S, (expect (attrLaw dilCare) (attrRule i) - expect (attrLaw a) (attrRule i)) =
        coalitionSaving dilCost dilCare a S) ∧
    (∀ z, -(∑ i, attrRule i z) ≤ 25 / 2) ∧
    -(∑ i, expect (attrLaw dilCare) (attrRule i)) = 1 / 4 := by
  have hrule : ∀ (S : Finset (Fin 10)) (a : Fin 10 → Bool),
      ∑ i ∈ S, (expect (attrLaw dilCare) (attrRule i) - expect (attrLaw a) (attrRule i)) =
        coalitionSaving dilCost dilCare a S :=
    fun S a => Finset.sum_congr rfl (fun i _ => m6b_attr_member a i)
  refine ⟨m6b_attr_law, m6b_attr_push, m6b_attr_tv, ?_, ?_, ?_, fun S a _ _ => hrule S a, ?_, ?_⟩
  · intro B L w hw h i
    have h1 := h {i} (Function.update dilCare i true) (Finset.card_singleton i) (Finset.singleton_nonempty i)
      (m6b_single_dev i)
    rw [Finset.sum_singleton, coalitionSaving, Finset.sum_singleton, m6b_dil_cost_diff] at h1
    have h2 := m6b_adv_le (attrLaw dilCare) (attrLaw (Function.update dilCare i true)) (w i) (B i) (L i)
      ((m6b_attr_law _).2.trans (m6b_attr_law _).2.symm) (fun z => hw i z)
    rw [m6b_attr_tv] at h2
    simp at h1
    linarith
  · intro i z
    simp only [attrRule]
    split_ifs <;> norm_num
  · intro S a _ _ _
    exact (hrule S a).ge
  · intro z
    cases z with
    | none => norm_num [attrRule]
    | some j => simp [attrRule]
  · simp only [m6b_attr_expect, partFail, dilCare]
    norm_num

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

theorem m6b_two_dev : ∀ (S : Finset (Fin 2)) (a : (i : Fin 2) → twoActs i),
    (a ≠ twoCare ∧ ∀ i, i ∉ S → a i = twoCare i) → a = twoShort ∧ 0 ∈ S := by
  decide

/-- **Attribution can lower what a member must have at stake.** "Take two members, of which only the first has a
choice … No stake on the pass-or-fail record deters it, by (12), while a loss of 10 to the first member when its own
part fails, and none to the second, deters it, against the first alone and against the pair." For every base rate of
the two parts that leaves room for the shift (p₁ ≥ 0, p₂ ≥ 0.01, p₁ + p₂ ≤ 1): every joint action gives a law; the
only joint deviation is the shortcut, by the first member alone or by the pair; on the pass-or-fail record the
shortcut leaves the law unchanged, and no rule there, of any range or none, deters it against the first alone
("by (12)"), nor against the pair; and the rule is in [−10, 0] × [0, 0] and meets (10) for every coalition. -/
theorem attribution_two_members (p₁ p₂ : ℝ) (h₁ : 0 ≤ p₁) (h₂ : 1 / 100 ≤ p₂) (h₁₂ : p₁ + p₂ ≤ 1) :
    (∀ a, IsLaw (twoLaw p₁ p₂ a)) ∧
    (∀ (S : Finset (Fin 2)) (a : (i : Fin 2) → twoActs i), S.Nonempty → IsJointDeviation twoCare S a →
      a = twoShort ∧ 0 ∈ S) ∧
    pushLaw Option.isSome (twoLaw p₁ p₂ twoShort) = pushLaw Option.isSome (twoLaw p₁ p₂ twoCare) ∧
    (∀ w : Fin 2 → Bool → ℝ,
      ¬ CoalitionProofOn (fun S => S.card = 1)
        (fun a : (i : Fin 2) → twoActs i => pushLaw Option.isSome (twoLaw p₁ p₂ a)) twoCost twoCare w ∧
      ¬ CoalitionProofOn (fun S => S = Finset.univ)
        (fun a : (i : Fin 2) → twoActs i => pushLaw Option.isSome (twoLaw p₁ p₂ a)) twoCost twoCare w) ∧
    InBox (fun _ => 0) (![10, 0] : Fin 2 → ℝ) twoRule ∧ CoalitionProof (twoLaw p₁ p₂) twoCost twoCare twoRule := by
  have hs0' : ¬ (twoShort 0 = 0) := by decide
  have hc0 : twoCare 0 = 0 := rfl
  have hpush : pushLaw Option.isSome (twoLaw p₁ p₂ twoShort) = pushLaw Option.isSome (twoLaw p₁ p₂ twoCare) := by
    funext y
    simp only [pushLaw, Finset.sum_filter, Fintype.sum_option, Fin.sum_univ_two, Option.isSome_none,
      Option.isSome_some]
    cases y <;> simp [twoLaw, hs0', hc0]
  have hz : ∀ v : Bool → ℝ, expect (pushLaw Option.isSome (twoLaw p₁ p₂ twoCare)) v -
      expect (pushLaw Option.isSome (twoLaw p₁ p₂ twoShort)) v = 0 := by
    intro v
    rw [hpush, sub_self]
  have hdev1 : IsJointDeviation twoCare {0} twoShort := by
    unfold IsJointDeviation
    decide
  have hdevU : IsJointDeviation twoCare Finset.univ twoShort := by
    unfold IsJointDeviation
    decide
  refine ⟨?_, fun S a _ h => m6b_two_dev S a h, hpush, ?_, ?_, ?_⟩
  · intro a
    refine ⟨fun z => ?_, ?_⟩
    · cases z with
      | none =>
        simp only [twoLaw]
        linarith
      | some j =>
        simp only [twoLaw]
        split_ifs <;> fin_cases j <;> simp <;> linarith
    · rw [Fintype.sum_option, Fin.sum_univ_two]
      simp only [twoLaw]
      split_ifs <;> simp
  · intro w
    constructor
    · intro h
      have h1 := h {0} twoShort (Finset.card_singleton 0) (Finset.singleton_nonempty 0) hdev1
      simp only [Finset.sum_singleton, hz] at h1
      norm_num [coalitionSaving, twoCost, hc0, hs0'] at h1
    · intro h
      have h1 := h Finset.univ twoShort rfl Finset.univ_nonempty hdevU
      simp only [Fin.sum_univ_two, hz] at h1
      norm_num [coalitionSaving, twoCost, hc0, hs0', Fin.sum_univ_two] at h1
  · intro i z
    fin_cases i
    · by_cases hz : z = some 0 <;> norm_num [twoRule, hz]
    · norm_num [twoRule]
  · intro S a _ _ h
    obtain ⟨rfl, _⟩ := m6b_two_dev S a h
    unfold coalitionSaving
    apply Finset.sum_le_sum
    intro i _
    fin_cases i
    · norm_num [twoCost, twoRule, expect, Fintype.sum_option, Fin.sum_univ_two, twoLaw, hs0', hc0]
      linarith
    · norm_num [twoCost, twoRule, expect]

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

theorem m6b_sum_bb (f : Bool × Bool → ℝ) :
    ∑ z, f z = f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

theorem m6b_bc_tt (a : Fin 2 → Bool) :
    bcLaw a (true, true) = if a 1 = true then 0 else defectRate a / 2 := by
  cases h : a 1 <;> simp [bcLaw, h]
  ring

theorem m6b_bc_tf (a : Fin 2 → Bool) :
    bcLaw a (true, false) = if a 1 = true then 0 else defectRate a / 2 := by
  cases h : a 1 <;> simp [bcLaw, h]
  ring

theorem m6b_bc_ft (a : Fin 2 → Bool) :
    bcLaw a (false, true) = if a 1 = true then defectRate a / 2 else 0 := by
  cases h : a 1 <;> simp [bcLaw, h]
  ring

theorem m6b_bc_ff (a : Fin 2 → Bool) :
    bcLaw a (false, false) = if a 1 = true then 1 - defectRate a / 2 else 1 - defectRate a := by
  cases h : a 1 <;> simp [bcLaw, h] <;> ring

theorem m6b_bc_four : ∀ a : Fin 2 → Bool, a = bcCare ∨ a = bcShort ∨ a = bcCover ∨ a = bcBoth := by
  decide

theorem m6b_fin2_S4 : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  decide

theorem m6b_bc_dev (S : Finset (Fin 2)) (a : Fin 2 → Bool) (h : IsJointDeviation bcCare S a) :
    (S = {0} ∧ a = bcShort) ∨ (S = {1} ∧ a = bcCover) ∨
      (S = Finset.univ ∧ (a = bcShort ∨ a = bcCover ∨ a = bcBoth)) := by
  have h' : a ≠ bcCare ∧ ∀ i, i ∉ S → a i = bcCare i := h
  rcases m6b_fin2_S4 S with rfl | rfl | rfl | rfl <;>
  rcases m6b_bc_four a with rfl | rfl | rfl | rfl <;> revert h' <;> decide

theorem m6b_dr_care : defectRate bcCare = 1 / 50 := by simp [defectRate, bcCare]

theorem m6b_dr_short : defectRate bcShort = 1 / 10 := by simp [defectRate, bcShort]

theorem m6b_dr_cover : defectRate bcCover = 1 / 50 := by simp [defectRate, bcCover]

theorem m6b_dr_both : defectRate bcBoth = 1 / 10 := by simp [defectRate, bcBoth]

theorem m6b_care_v : bcLaw bcCare (true, true) = 1 / 100 ∧ bcLaw bcCare (true, false) = 1 / 100 ∧
    bcLaw bcCare (false, true) = 0 ∧ bcLaw bcCare (false, false) = 49 / 50 := by
  simp only [m6b_bc_tt, m6b_bc_tf, m6b_bc_ft, m6b_bc_ff, m6b_dr_care]
  norm_num [bcCare]

theorem m6b_short_v : bcLaw bcShort (true, true) = 1 / 20 ∧ bcLaw bcShort (true, false) = 1 / 20 ∧
    bcLaw bcShort (false, true) = 0 ∧ bcLaw bcShort (false, false) = 9 / 10 := by
  simp only [m6b_bc_tt, m6b_bc_tf, m6b_bc_ft, m6b_bc_ff, m6b_dr_short]
  norm_num [bcShort]

theorem m6b_cover_v : bcLaw bcCover (true, true) = 0 ∧ bcLaw bcCover (true, false) = 0 ∧
    bcLaw bcCover (false, true) = 1 / 100 ∧ bcLaw bcCover (false, false) = 99 / 100 := by
  simp only [m6b_bc_tt, m6b_bc_tf, m6b_bc_ft, m6b_bc_ff, m6b_dr_cover]
  norm_num [bcCover]

theorem m6b_both_v : bcLaw bcBoth (true, true) = 0 ∧ bcLaw bcBoth (true, false) = 0 ∧
    bcLaw bcBoth (false, true) = 1 / 20 ∧ bcLaw bcBoth (false, false) = 19 / 20 := by
  simp only [m6b_bc_tt, m6b_bc_tf, m6b_bc_ft, m6b_bc_ff, m6b_dr_both]
  norm_num [bcBoth]

theorem m6b_bc_law (a : Fin 2 → Bool) : IsLaw (bcLaw a) := by
  have hr : 0 ≤ defectRate a ∧ defectRate a ≤ 1 := by
    unfold defectRate
    split_ifs <;> norm_num
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨x, y⟩ := z
    cases x <;> cases y <;> simp only [m6b_bc_tt, m6b_bc_tf, m6b_bc_ft, m6b_bc_ff] <;> split_ifs <;>
      linarith [hr.1, hr.2]
  · rw [m6b_sum_bb, m6b_bc_tt, m6b_bc_tf, m6b_bc_ft, m6b_bc_ff]
    split_ifs <;> ring

theorem m6b_bc_expect (a : Fin 2 → Bool) (w : Bool × Bool → ℝ) : expect (bcLaw a) w =
    bcLaw a (true, true) * w (true, true) + bcLaw a (true, false) * w (true, false) +
      bcLaw a (false, true) * w (false, true) + bcLaw a (false, false) * w (false, false) := by
  rw [expect, m6b_sum_bb]

theorem m6b_E_care (w : Bool × Bool → ℝ) : expect (bcLaw bcCare) w =
    1 / 100 * w (true, true) + 1 / 100 * w (true, false) + 0 * w (false, true) + 49 / 50 * w (false, false) := by
  obtain ⟨h1, h2, h3, h4⟩ := m6b_care_v
  rw [m6b_bc_expect, h1, h2, h3, h4]

theorem m6b_E_short (w : Bool × Bool → ℝ) : expect (bcLaw bcShort) w =
    1 / 20 * w (true, true) + 1 / 20 * w (true, false) + 0 * w (false, true) + 9 / 10 * w (false, false) := by
  obtain ⟨h1, h2, h3, h4⟩ := m6b_short_v
  rw [m6b_bc_expect, h1, h2, h3, h4]

theorem m6b_E_cover (w : Bool × Bool → ℝ) : expect (bcLaw bcCover) w =
    0 * w (true, true) + 0 * w (true, false) + 1 / 100 * w (false, true) + 99 / 100 * w (false, false) := by
  obtain ⟨h1, h2, h3, h4⟩ := m6b_cover_v
  rw [m6b_bc_expect, h1, h2, h3, h4]

theorem m6b_E_both (w : Bool × Bool → ℝ) : expect (bcLaw bcBoth) w =
    0 * w (true, true) + 0 * w (true, false) + 1 / 20 * w (false, true) + 19 / 20 * w (false, false) := by
  obtain ⟨h1, h2, h3, h4⟩ := m6b_both_v
  rw [m6b_bc_expect, h1, h2, h3, h4]

theorem m6b_assess (P : Bool × Bool → ℝ) (y : Bool) : assessOnly P y = P (true, y) + P (false, y) := by
  simp only [assessOnly, pushLaw, Finset.sum_filter, m6b_sum_bb]
  cases y <;> simp

theorem m6b_EA (a : Fin 2 → Bool) (w : Bool → ℝ) :
    expect (assessOnly (bcLaw a)) w = defectRate a / 2 * w true + (1 - defectRate a / 2) * w false := by
  rw [m6b_expect_bool, m6b_assess, m6b_assess, m6b_bc_tt, m6b_bc_tf, m6b_bc_ft, m6b_bc_ff]
  split_ifs <;> ring

theorem m6b_tv_short : tv (bcLaw bcCare) (bcLaw bcShort) = 2 / 25 := by
  obtain ⟨c1, c2, c3, c4⟩ := m6b_care_v
  obtain ⟨s1, s2, s3, s4⟩ := m6b_short_v
  simp only [tv, m6b_sum_bb, c1, c2, c3, c4, s1, s2, s3, s4]
  norm_num [abs_of_nonneg, abs_of_nonpos]

theorem m6b_tv_cover : tv (bcLaw bcCare) (bcLaw bcCover) = 1 / 50 := by
  obtain ⟨c1, c2, c3, c4⟩ := m6b_care_v
  obtain ⟨s1, s2, s3, s4⟩ := m6b_cover_v
  simp only [tv, m6b_sum_bb, c1, c2, c3, c4, s1, s2, s3, s4]
  norm_num [abs_of_nonneg, abs_of_nonpos]

theorem m6b_tv_both : tv (bcLaw bcCare) (bcLaw bcBoth) = 1 / 20 := by
  obtain ⟨c1, c2, c3, c4⟩ := m6b_care_v
  obtain ⟨s1, s2, s3, s4⟩ := m6b_both_v
  simp only [tv, m6b_sum_bb, c1, c2, c3, c4, s1, s2, s3, s4]
  norm_num [abs_of_nonneg, abs_of_nonpos]

theorem m6b_tv_assess : tv (assessOnly (bcLaw bcCare)) (assessOnly (bcLaw bcShort)) = 1 / 25 := by
  obtain ⟨c1, c2, c3, c4⟩ := m6b_care_v
  obtain ⟨s1, s2, s3, s4⟩ := m6b_short_v
  simp only [tv, Fintype.sum_bool, m6b_assess, c1, c2, c3, c4, s1, s2, s3, s4]
  norm_num [abs_of_nonneg, abs_of_nonpos]

theorem m6b_save_s0 : coalitionSaving bcCost bcCare bcShort {0} = 1 := by
  simp [coalitionSaving, bcCost, bcCare, bcShort]

theorem m6b_save_c1 : coalitionSaving bcCost bcCare bcCover {1} = 0 := by
  rw [coalitionSaving, Finset.sum_singleton]
  simp [bcCost]

theorem m6b_save_sU : coalitionSaving bcCost bcCare bcShort Finset.univ = 1 := by
  simp [coalitionSaving, bcCost, bcCare, bcShort]

theorem m6b_save_cU : coalitionSaving bcCost bcCare bcCover Finset.univ = 0 := by
  simp [coalitionSaving, bcCost, bcCare, bcCover]

theorem m6b_save_bU : coalitionSaving bcCost bcCare bcBoth Finset.univ = 1 := by
  simp [coalitionSaving, bcCost, bcCare, bcBoth]

theorem m6b_dev_s0 : IsJointDeviation bcCare {0} bcShort := by
  unfold IsJointDeviation
  decide

theorem m6b_dev_bU : IsJointDeviation bcCare Finset.univ bcBoth := by
  unfold IsJointDeviation
  decide

theorem m6b_bc_cp {Y : Type} [Fintype Y] (P : (Fin 2 → Bool) → Y → ℝ) (w : Fin 2 → Y → ℝ)
    (h1 : 1 ≤ expect (P bcCare) (w 0) - expect (P bcShort) (w 0))
    (h2 : 0 ≤ expect (P bcCare) (w 1) - expect (P bcCover) (w 1))
    (h3 : 1 ≤ (expect (P bcCare) (w 0) - expect (P bcShort) (w 0)) +
      (expect (P bcCare) (w 1) - expect (P bcShort) (w 1)))
    (h4 : 0 ≤ (expect (P bcCare) (w 0) - expect (P bcCover) (w 0)) +
      (expect (P bcCare) (w 1) - expect (P bcCover) (w 1)))
    (h5 : 1 ≤ (expect (P bcCare) (w 0) - expect (P bcBoth) (w 0)) +
      (expect (P bcCare) (w 1) - expect (P bcBoth) (w 1))) :
    CoalitionProof P bcCost bcCare w := by
  intro S a _ _ hdev
  rcases m6b_bc_dev S a hdev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · rw [m6b_save_s0, Finset.sum_singleton]; exact h1
  · rw [m6b_save_c1, Finset.sum_singleton]; exact h2
  · rw [m6b_save_sU, Fin.sum_univ_two]; exact h3
  · rw [m6b_save_cU, Fin.sum_univ_two]; exact h4
  · rw [m6b_save_bU, Fin.sum_univ_two]; exact h5

theorem m6b_bc_cp1 {Y : Type} [Fintype Y] (P : (Fin 2 → Bool) → Y → ℝ) (w : Fin 2 → Y → ℝ)
    (h1 : 1 ≤ expect (P bcCare) (w 0) - expect (P bcShort) (w 0))
    (h2 : 0 ≤ expect (P bcCare) (w 1) - expect (P bcCover) (w 1)) :
    CoalitionProofOn (fun S => S.card = 1) P bcCost bcCare w := by
  intro S a hS _ hdev
  rcases m6b_bc_dev S a hdev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · rw [m6b_save_s0, Finset.sum_singleton]; exact h1
  · rw [m6b_save_c1, Finset.sum_singleton]; exact h2
  · simp at hS

/-- **The model of the third example.** Every joint action gives a law. Under care the record is (report, fail),
(report, pass), (none, pass), (none, fail) with chances 1/100, 1/100, 49/50, 0. The shortcut with a cover "removes
every report", and fails with 1/20. "the shortcut moves the record's law by 0.08. On the assessment alone it moves
it by 0.04." TV is 1/50 against the cover and 1/20 against both. The assessment fails with half the defect rate. The
shortcut saves the builder 1, the cover saves the checker 0, and the two together save 1. -/
theorem checker_laws :
    (∀ a, IsLaw (bcLaw a)) ∧
    bcLaw bcCare (true, true) = 1 / 100 ∧ bcLaw bcCare (true, false) = 1 / 100 ∧
    bcLaw bcCare (false, false) = 49 / 50 ∧ bcLaw bcCare (false, true) = 0 ∧
    (∀ f, bcLaw bcBoth (true, f) = 0) ∧ bcLaw bcBoth (false, true) = 1 / 20 ∧
    tv (bcLaw bcCare) (bcLaw bcShort) = 2 / 25 ∧
    tv (assessOnly (bcLaw bcCare)) (assessOnly (bcLaw bcShort)) = 1 / 25 ∧
    tv (bcLaw bcCare) (bcLaw bcCover) = 1 / 50 ∧ tv (bcLaw bcCare) (bcLaw bcBoth) = 1 / 20 ∧
    (∀ a, assessOnly (bcLaw a) true = defectRate a / 2) ∧
    coalitionSaving bcCost bcCare bcShort {0} = 1 ∧ coalitionSaving bcCost bcCare bcCover {1} = 0 ∧
    coalitionSaving bcCost bcCare bcBoth Finset.univ = 1 := by
  obtain ⟨c1, c2, c3, c4⟩ := m6b_care_v
  obtain ⟨b1, b2, b3, b4⟩ := m6b_both_v
  refine ⟨m6b_bc_law, c1, c2, c4, c3, fun f => ?_, b3, m6b_tv_short, m6b_tv_assess, m6b_tv_cover, m6b_tv_both,
    fun a => ?_, m6b_save_s0, m6b_save_c1, m6b_save_bU⟩
  · cases f
    · exact b2
    · exact b1
  · rw [m6b_assess, m6b_bc_tt, m6b_bc_ft]
    split_ifs <;> ring

theorem m6b_ER0 (a : Fin 2 → Bool) (V : ℝ) :
    expect (bcLaw a) (ruleR V 0) = -V * (bcLaw a (true, true) + bcLaw a (true, false)) := by
  rw [m6b_bc_expect]
  simp [ruleR]
  ring

theorem m6b_ER1 (a : Fin 2 → Bool) (V : ℝ) : expect (bcLaw a) (ruleR V 1) = 0 := by
  simp [expect, ruleR]

theorem m6b_R_box : InBox (fun _ => 0) (![25 / 2, 0] : Fin 2 → ℝ) (ruleR (25 / 2)) := by
  intro i z
  obtain ⟨x, y⟩ := z
  fin_cases i <;> cases x <;> norm_num [ruleR]

theorem m6b_R_single (V : ℝ) (hV : 25 / 2 ≤ V) :
    CoalitionProofOn (fun S => S.card = 1) bcLaw bcCost bcCare (ruleR V) := by
  obtain ⟨c1, c2, c3, c4⟩ := m6b_care_v
  obtain ⟨s1, s2, s3, s4⟩ := m6b_short_v
  apply m6b_bc_cp1
  · rw [m6b_ER0, m6b_ER0, c1, c2, s1, s2]
    linarith
  · rw [m6b_ER1, m6b_ER1]
    norm_num

/-- **Single members.** "Against single members the report halves the stake needed. Taking 12.5 from the builder on
a reported defect is enough … On the assessment alone … 25 is needed." The least sum of the two ranges of rules that
deter every single member is 12.5 on the record with the report and 25 on the assessment alone; rule R with V = 12.5
is in the intervals [−12.5, 0] and [0, 0] and deters every single member. -/
theorem checker_single_members :
    IsLeast {x : ℝ | ∃ (B L : Fin 2 → ℝ) (w : Fin 2 → Bool × Bool → ℝ), InBox B L w ∧
      CoalitionProofOn (fun S => S.card = 1) bcLaw bcCost bcCare w ∧ x = ∑ i, (B i + L i)} (25 / 2) ∧
    IsLeast {x : ℝ | ∃ (B L : Fin 2 → ℝ) (w : Fin 2 → Bool → ℝ), InBox B L w ∧
      CoalitionProofOn (fun S => S.card = 1) (fun a : Fin 2 → Bool => assessOnly (bcLaw a)) bcCost bcCare w ∧
      x = ∑ i, (B i + L i)} 25 ∧
    InBox (fun _ => 0) (![25 / 2, 0] : Fin 2 → ℝ) (ruleR (25 / 2)) ∧
    CoalitionProofOn (fun S => S.card = 1) bcLaw bcCost bcCare (ruleR (25 / 2)) := by
  refine ⟨⟨⟨fun _ => 0, ![25 / 2, 0], ruleR (25 / 2), m6b_R_box, m6b_R_single _ le_rfl,
      by norm_num [Fin.sum_univ_two]⟩, ?_⟩,
    ⟨⟨fun _ => 0, ![25, 0], fun i z => if i = 0 ∧ z = true then (-25 : ℝ) else 0, ?_, ?_,
      by norm_num [Fin.sum_univ_two]⟩, ?_⟩, m6b_R_box, m6b_R_single _ le_rfl⟩
  · rintro x ⟨B, L, w, hw, h, rfl⟩
    have h1 := h {0} bcShort (Finset.card_singleton 0) (Finset.singleton_nonempty 0) m6b_dev_s0
    simp only [m6b_save_s0, Finset.sum_singleton, m6b_E_care, m6b_E_short] at h1
    obtain ⟨a1, a2⟩ := hw 0 (true, true)
    obtain ⟨a3, a4⟩ := hw 0 (true, false)
    obtain ⟨a5, a6⟩ := hw 0 (false, true)
    obtain ⟨a7, a8⟩ := hw 0 (false, false)
    obtain ⟨a9, a10⟩ := hw 1 (true, true)
    rw [Fin.sum_univ_two]
    linarith
  · intro i z
    fin_cases i <;> cases z <;> norm_num
  · apply m6b_bc_cp1
    · simp only [m6b_EA, m6b_dr_care, m6b_dr_short]
      norm_num
    · simp only [m6b_EA, m6b_dr_care, m6b_dr_cover]
      norm_num
  · rintro x ⟨B, L, w, hw, h, rfl⟩
    have h1 := h {0} bcShort (Finset.card_singleton 0) (Finset.singleton_nonempty 0) m6b_dev_s0
    simp only [m6b_save_s0, Finset.sum_singleton, m6b_EA, m6b_dr_care, m6b_dr_short] at h1
    obtain ⟨a1, a2⟩ := hw 0 true
    obtain ⟨a3, a4⟩ := hw 0 false
    obtain ⟨a5, a6⟩ := hw 1 true
    rw [Fin.sum_univ_two]
    linarith

/-- **Rule R fails against the two together.** "That rule fails against the two together. The shortcut with a cover
saves 1, removes every report, and raises the builder's expected payment by V/50 if it loses V on a report. It fails
at every V. The checker loses nothing, so it fails even if the two do not share gains." For every loss V ≥ 0 on a
report: the builder's expected payment rises by V/50 under the shortcut with a cover; rule R deters every single
member exactly when V ≥ 12.5; it does not meet (10); the builder gains 1 + V/50 and the checker 0; so the weaker
requirement, without shared gains, fails too. -/
theorem checker_rule_R_fails (V : ℝ) (hV : 0 ≤ V) :
    expect (bcLaw bcBoth) (ruleR V 0) - expect (bcLaw bcCare) (ruleR V 0) = V / 50 ∧
    (CoalitionProofOn (fun S => S.card = 1) bcLaw bcCost bcCare (ruleR V) ↔ 25 / 2 ≤ V) ∧
    ¬ CoalitionProof bcLaw bcCost bcCare (ruleR V) ∧
    memberGain bcLaw bcCost bcCare (ruleR V) 0 bcBoth = 1 + V / 50 ∧
    memberGain bcLaw bcCost bcCare (ruleR V) 1 bcBoth = 0 ∧
    ¬ NoGainWithoutLoss bcLaw bcCost bcCare (ruleR V) := by
  obtain ⟨c1, c2, c3, c4⟩ := m6b_care_v
  obtain ⟨s1, s2, s3, s4⟩ := m6b_short_v
  obtain ⟨b1, b2, b3, b4⟩ := m6b_both_v
  have e0c : expect (bcLaw bcCare) (ruleR V 0) = -V / 50 := by
    rw [m6b_ER0, c1, c2]; ring
  have e0s : expect (bcLaw bcShort) (ruleR V 0) = -V / 10 := by
    rw [m6b_ER0, s1, s2]; ring
  have e0b : expect (bcLaw bcBoth) (ruleR V 0) = 0 := by
    rw [m6b_ER0, b1, b2]; ring
  have hg0 : memberGain bcLaw bcCost bcCare (ruleR V) 0 bcBoth = 1 + V / 50 := by
    unfold memberGain
    rw [e0c, e0b]
    simp [bcCost, bcCare, bcBoth]
    ring
  have hg1 : memberGain bcLaw bcCost bcCare (ruleR V) 1 bcBoth = 0 := by
    unfold memberGain
    rw [m6b_ER1, m6b_ER1]
    simp [bcCost]
  refine ⟨by rw [e0b, e0c]; ring, ⟨fun h => ?_, fun hV' => m6b_R_single V hV'⟩, fun h => ?_, hg0, hg1,
    fun h => ?_⟩
  · have h1 := h {0} bcShort (Finset.card_singleton 0) (Finset.singleton_nonempty 0) m6b_dev_s0
    rw [m6b_save_s0, Finset.sum_singleton, e0c, e0s] at h1
    linarith
  · have h1 := h Finset.univ bcBoth trivial Finset.univ_nonempty m6b_dev_bU
    rw [m6b_save_bU, Fin.sum_univ_two, e0c, e0b, m6b_ER1, m6b_ER1] at h1
    linarith
  · apply h Finset.univ bcBoth Finset.univ_nonempty m6b_dev_bU
    refine ⟨⟨0, Finset.mem_univ _, by rw [hg0]; positivity⟩, ?_⟩
    rw [Fin.forall_fin_two]
    exact ⟨fun _ => by rw [hg0]; positivity, fun _ => by rw [hg1]⟩

theorem m6b_bc_every_low (B L : Fin 2 → ℝ) (w : Fin 2 → Bool × Bool → ℝ) (hw : InBox B L w)
    (h : CoalitionProof bcLaw bcCost bcCare w) : 25 ≤ ∑ i, (B i + L i) := by
  have h1 := h {0} bcShort trivial (Finset.singleton_nonempty 0) m6b_dev_s0
  have h2 := h Finset.univ bcBoth trivial Finset.univ_nonempty m6b_dev_bU
  simp only [m6b_save_s0, m6b_save_bU, Finset.sum_singleton, Fin.sum_univ_two, m6b_E_care, m6b_E_short,
    m6b_E_both] at h1 h2
  obtain ⟨a1, a2⟩ := hw 0 (true, true)
  obtain ⟨a3, a4⟩ := hw 0 (true, false)
  obtain ⟨a5, a6⟩ := hw 0 (false, true)
  obtain ⟨a7, a8⟩ := hw 0 (false, false)
  obtain ⟨b1, b2⟩ := hw 1 (true, true)
  obtain ⟨b3, b4⟩ := hw 1 (true, false)
  obtain ⟨b5, b6⟩ := hw 1 (false, true)
  obtain ⟨b7, b8⟩ := hw 1 (false, false)
  rw [Fin.sum_univ_two]
  linarith

theorem m6b_report_box : InBox (fun _ => 0) (fun _ => 25 / 2) reportRule := by
  intro i z
  obtain ⟨x, y⟩ := z
  fin_cases i <;> cases x <;> cases y <;> norm_num [reportRule]

theorem m6b_report_cp : CoalitionProof bcLaw bcCost bcCare reportRule := by
  apply m6b_bc_cp <;> simp only [m6b_E_care, m6b_E_short, m6b_E_cover, m6b_E_both] <;> norm_num [reportRule]

/-- **Every coalition.** "Against every coalition the least sum of the two ranges is 25, with the report or without
it." … "A rule may still use the report: the builder loses 12.5 on a report or on a failure that was not reported,
and the checker 12.5 on a failure that was not reported. Against the coalition the report saves nothing." The least
sum of the ranges of rules that meet (10) is 25 on the record with the report and 25 on the assessment alone; the
rule that uses the report is in [−12.5, 0] for each member and meets (10). -/
theorem checker_every_coalition :
    IsLeast {x : ℝ | ∃ (B L : Fin 2 → ℝ) (w : Fin 2 → Bool × Bool → ℝ), InBox B L w ∧
      CoalitionProof bcLaw bcCost bcCare w ∧ x = ∑ i, (B i + L i)} 25 ∧
    IsLeast {x : ℝ | ∃ (B L : Fin 2 → ℝ) (w : Fin 2 → Bool → ℝ), InBox B L w ∧
      CoalitionProof (fun a : Fin 2 → Bool => assessOnly (bcLaw a)) bcCost bcCare w ∧ x = ∑ i, (B i + L i)} 25 ∧
    InBox (fun _ => 0) (fun _ => 25 / 2) reportRule ∧ CoalitionProof bcLaw bcCost bcCare reportRule := by
  refine ⟨⟨⟨fun _ => 0, fun _ => 25 / 2, reportRule, m6b_report_box, m6b_report_cp,
      by norm_num [Fin.sum_univ_two]⟩, ?_⟩,
    ⟨⟨fun _ => 0, ![25, 0], fun i z => if i = 0 ∧ z = true then (-25 : ℝ) else 0, ?_, ?_,
      by norm_num [Fin.sum_univ_two]⟩, ?_⟩, m6b_report_box, m6b_report_cp⟩
  · rintro x ⟨B, L, w, hw, h, rfl⟩
    exact m6b_bc_every_low B L w hw h
  · intro i z
    fin_cases i <;> cases z <;> norm_num
  · apply m6b_bc_cp <;> simp only [m6b_EA, m6b_dr_care, m6b_dr_short, m6b_dr_cover, m6b_dr_both] <;> norm_num
  · rintro x ⟨B, L, w, hw, h, rfl⟩
    have h1 := h Finset.univ bcBoth trivial Finset.univ_nonempty m6b_dev_bU
    simp only [m6b_save_bU, Fin.sum_univ_two, m6b_EA, m6b_dr_care, m6b_dr_both] at h1
    obtain ⟨a1, a2⟩ := hw 0 true
    obtain ⟨a3, a4⟩ := hw 0 false
    obtain ⟨a5, a6⟩ := hw 1 true
    obtain ⟨a7, a8⟩ := hw 1 false
    rw [Fin.sum_univ_two]
    linarith

/-- The certificate: α = 1/5 on the pair (the builder, the shortcut) and 4/5 on (both, the shortcut with a cover). -/
def bcAlpha (d : pairs bcCare) : ℝ :=
  if d.1 = ({0}, bcShort) then 1 / 5 else if d.1 = (Finset.univ, bcBoth) then 4 / 5 else 0

theorem m6b_mem1 : (({0} : Finset (Fin 2)), bcShort) ∈ pairs bcCare := by
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
  decide

theorem m6b_mem2 : ((Finset.univ : Finset (Fin 2)), bcBoth) ∈ pairs bcCare := by
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
  decide

theorem m6b_alpha_sum (h : Finset (Fin 2) × (Fin 2 → Bool) → ℝ) :
    ∑ d : pairs bcCare, bcAlpha d * h d.1 = 1 / 5 * h ({0}, bcShort) + 4 / 5 * h (Finset.univ, bcBoth) := by
  have hne : ((Finset.univ : Finset (Fin 2)), bcBoth) ≠ ({0}, bcShort) := by decide
  rw [Fintype.sum_eq_add (⟨({0}, bcShort), m6b_mem1⟩ : pairs bcCare) ⟨(Finset.univ, bcBoth), m6b_mem2⟩
    (fun e => hne (congrArg Subtype.val e).symm)]
  · simp only [bcAlpha, hne, ite_true, ite_false]
  · rintro ⟨x, hx⟩ ⟨h1, h2⟩
    have h1' : x ≠ ({0}, bcShort) := fun e => h1 (Subtype.ext e)
    have h2' : x ≠ (Finset.univ, bcBoth) := fun e => h2 (Subtype.ext e)
    simp only [bcAlpha, h1', h2', ite_false, zero_mul]

theorem m6b_inner (i : Fin 2) (z : Bool × Bool) :
    ∑ d ∈ Finset.univ.filter (fun d => i ∈ pairS bcCare d),
        bcAlpha d * (bcLaw bcCare z - pairLaw bcLaw bcCare d z) =
      1 / 5 * (if i ∈ ({0} : Finset (Fin 2)) then bcLaw bcCare z - bcLaw bcShort z else 0) +
        4 / 5 * (bcLaw bcCare z - bcLaw bcBoth z) := by
  rw [Finset.sum_filter]
  have := m6b_alpha_sum (fun x => if i ∈ x.1 then bcLaw bcCare z - bcLaw x.2 z else 0)
  simp only [Finset.mem_univ, ite_true] at this
  refine (Finset.sum_congr rfl (fun d _ => ?_)).trans this
  by_cases hi : i ∈ d.1.1 <;> simp [pairS, pairLaw, hi]

theorem m6b_spread (i : Fin 2) :
    memberSpread (bcLaw bcCare) (pairLaw bcLaw bcCare) (pairS bcCare) bcAlpha i = 1 / 25 := by
  obtain ⟨c1, c2, c3, c4⟩ := m6b_care_v
  obtain ⟨s1, s2, s3, s4⟩ := m6b_short_v
  obtain ⟨b1, b2, b3, b4⟩ := m6b_both_v
  simp only [memberSpread, m6b_inner, m6b_sum_bb, c1, c2, c3, c4, s1, s2, s3, s4, b1, b2, b3, b4]
  fin_cases i <;> norm_num [abs_of_nonneg, abs_of_nonpos]

/-- **The certificate of Proposition 10.** "Proposition 10 with α = 1/5 on the shortcut alone and 4/5 on the
shortcut with a cover shows that no less will do." α is a law on the pairs; the right side of (11) is 1; and for
every intervals the left side is (V_1 + V_2)/25. "The shortcut alone" is read as the builder's own deviation, the
pair ({builder}, shortcut). -/
theorem checker_certificate :
    IsLaw bcAlpha ∧ ∑ d, bcAlpha d * pairSaving bcCost bcCare d = 1 ∧
    ∀ B L : Fin 2 → ℝ,
      ∑ i, (B i + L i) * memberSpread (bcLaw bcCare) (pairLaw bcLaw bcCare) (pairS bcCare) bcAlpha i =
        (∑ i, (B i + L i)) / 25 := by
  refine ⟨⟨fun d => ?_, ?_⟩, ?_, fun B L => ?_⟩
  · unfold bcAlpha
    split_ifs <;> norm_num
  · have := m6b_alpha_sum (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    norm_num
  · have := m6b_alpha_sum (fun x => coalitionSaving bcCost bcCare x.2 x.1)
    simp only [m6b_save_s0, m6b_save_bU] at this
    exact this.trans (by norm_num)
  · simp only [m6b_spread, Fin.sum_univ_two]
    ring

theorem m6b_pair20 : ∀ (S : Finset (Fin 2)) (a : Fin 2 → Bool), S.Nonempty → IsJointDeviation bcCare S a →
    coalitionSaving bcCost bcCare a S ≤ (∑ i ∈ S, (![20, 0] : Fin 2 → ℝ) i) * tv (bcLaw bcCare) (bcLaw a) := by
  intro S a _ hdev
  rcases m6b_bc_dev S a hdev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · rw [m6b_save_s0, m6b_tv_short]; norm_num
  · rw [m6b_save_c1, m6b_tv_cover]; norm_num
  · rw [m6b_save_sU, m6b_tv_short]; norm_num [Fin.sum_univ_two]
  · rw [m6b_save_cU, m6b_tv_cover]; norm_num [Fin.sum_univ_two]
  · rw [m6b_save_bU, m6b_tv_both]; norm_num [Fin.sum_univ_two]

/-- **One pair at a time.** "The conditions of Corollary 10.1(a), one at a time, ask only 20." Over ranges
V_1, V_2 ≥ 0 that meet (Σ_{i∈S} V_i)·TV(P_g, P_a) ≥ Δ_S(a) for every coalition S and joint deviation a, each by
itself, the least V_1 + V_2 is 20. -/
theorem checker_pairwise_20 :
    IsLeast {x : ℝ | ∃ V : Fin 2 → ℝ, (∀ i, 0 ≤ V i) ∧
      (∀ (S : Finset (Fin 2)) (a : Fin 2 → Bool), S.Nonempty → IsJointDeviation bcCare S a →
        coalitionSaving bcCost bcCare a S ≤ (∑ i ∈ S, V i) * tv (bcLaw bcCare) (bcLaw a)) ∧
      x = ∑ i, V i} 20 := by
  refine ⟨⟨![20, 0], fun i => by fin_cases i <;> norm_num, m6b_pair20, by norm_num [Fin.sum_univ_two]⟩, ?_⟩
  rintro x ⟨V, _, h, rfl⟩
  have h1 := h Finset.univ bcBoth Finset.univ_nonempty m6b_dev_bU
  rw [m6b_save_bU, m6b_tv_both, Fin.sum_univ_two] at h1
  rw [Fin.sum_univ_two]
  linarith

/-- **Corollary 10.1: "Each is necessary, and none is sufficient by itself: (a) and (b), taken pair by pair, by the
third example below and by item 2 above for one member, and (c) by the first example below."** Each "not
sufficient" is shown by an instance. In the third example: (a), and with it
(b), holds for every pair at the ranges 20 for the builder and 0 for the checker, and no rule with those intervals
meets (10); (c) holds at the ranges 0 and 25, and no rule with those intervals meets (10). In the first example (ten
members): (c) holds at the ranges 1.25 for each member (the equal split), and no rule with those intervals meets
(10). (Together, (a), (b) and (c) do give exactly the ranges that work in the third example, so it does not show
that the three together are not sufficient. For one member, item 2 is `pairs_not_enough` of milestone 5.) -/
theorem corollary10_1_not_sufficient :
    (∀ (S : Finset (Fin 2)) (a : Fin 2 → Bool), S.Nonempty → IsJointDeviation bcCare S a →
      coalitionSaving bcCost bcCare a S ≤ (∑ i ∈ S, (![20, 0] : Fin 2 → ℝ) i) * tv (bcLaw bcCare) (bcLaw a)) ∧
    ¬ (∃ w : Fin 2 → Bool × Bool → ℝ, InBox (fun _ => 0) (![20, 0] : Fin 2 → ℝ) w ∧
      CoalitionProof bcLaw bcCost bcCare w) ∧
    (∀ β : {a : Fin 2 → Bool // a ≠ bcCare} → ℝ, IsLaw β →
      ∑ a, β a * coalitionSaving bcCost bcCare a.1 Finset.univ ≤
        (∑ i, (![0, 25] : Fin 2 → ℝ) i) * tv (bcLaw bcCare) (mixture β (fun a => bcLaw a.1))) ∧
    ¬ (∃ w : Fin 2 → Bool × Bool → ℝ, InBox (fun _ => 0) (![0, 25] : Fin 2 → ℝ) w ∧
      CoalitionProof bcLaw bcCost bcCare w) ∧
    (∀ β : {a : Fin 10 → Bool // a ≠ dilCare} → ℝ, IsLaw β →
      ∑ a, β a * coalitionSaving dilCost dilCare a.1 Finset.univ ≤
        (∑ _i : Fin 10, (5 / 4 : ℝ)) * tv (dilLaw dilCare) (mixture β (fun a => dilLaw a.1))) ∧
    ¬ (∃ w : Fin 10 → Bool → ℝ, InBox (fun _ => 0) (fun _ => 5 / 4) w ∧
      CoalitionProof dilLaw dilCost dilCare w) := by
  refine ⟨m6b_pair20, ?_, fun β hβ => ?_, ?_, fun β hβ => ?_, ?_⟩
  · rintro ⟨w, hw, h⟩
    have := m6b_bc_every_low _ _ w hw h
    norm_num [Fin.sum_univ_two] at this
  · have hW : ∀ z : Bool × Bool, -25 ≤ (fun z : Bool × Bool => if z.2 = true then (-25 : ℝ) else 0) z ∧
        (fun z : Bool × Bool => if z.2 = true then (-25 : ℝ) else 0) z ≤ 0 := by
      intro z
      dsimp only
      split_ifs <;> norm_num
    have hcare : CareBest (bcLaw bcCare) (fun a : {a : Fin 2 → Bool // a ≠ bcCare} => bcLaw a.1)
        (fun a => coalitionSaving bcCost bcCare a.1 Finset.univ)
        (fun z : Bool × Bool => if z.2 = true then (-25 : ℝ) else 0) := by
      rintro ⟨a, ha⟩
      rcases m6b_bc_four a with rfl | rfl | rfl | rfl
      · exact absurd rfl ha
      · simp only [m6b_save_sU, m6b_E_care, m6b_E_short]
        norm_num
      · simp only [m6b_save_cU, m6b_E_care, m6b_E_cover]
        norm_num
      · simp only [m6b_save_bU, m6b_E_care, m6b_E_both]
        norm_num
    have := m6b_p9_forward (bcLaw bcCare) (fun a : {a : Fin 2 → Bool // a ≠ bcCare} => bcLaw a.1)
      (fun a => coalitionSaving bcCost bcCare a.1 Finset.univ) 0 25 (m6b_bc_law _).2
      (fun a => (m6b_bc_law _).2) _ hW hcare β hβ
    calc _ ≤ _ := this
      _ = _ := by norm_num [Fin.sum_univ_two]
  · rintro ⟨w, hw, h⟩
    have h1 := h {0} bcShort trivial (Finset.singleton_nonempty 0) m6b_dev_s0
    rw [m6b_save_s0, Finset.sum_singleton, m6b_E_care, m6b_E_short] at h1
    have hb : ∀ z, w 0 z = 0 := by
      intro z
      have e1 : 0 ≤ w 0 z := by simpa using (hw 0 z).1
      have e2 : w 0 z ≤ 0 := (hw 0 z).2
      linarith
    rw [hb, hb, hb, hb] at h1
    norm_num at h1
  · have := m6b_p9_forward (dilLaw dilCare) (fun a : {a : Fin 10 → Bool // a ≠ dilCare} => dilLaw a.1)
      (fun a => coalitionSaving dilCost dilCare a.1 Finset.univ) 0 (25 / 2) (m6b_dil_law _).2
      (fun a => (m6b_dil_law _).2) swarmRule (fun z => by cases z <;> norm_num [swarmRule]) m6b_swarm_care β hβ
    calc _ ≤ _ := this
      _ = _ := by norm_num
  · rintro ⟨w, hw, h⟩
    have := m6b_dil_range _ _ w hw (m6b_cp_mono _ _ _ _ _ h) 0
    norm_num at this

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

theorem m6b_tc_dev : IsJointDeviation tcCare {0} (Function.update tcCare 0 false) := by
  unfold IsJointDeviation
  decide

/-- **Two checkers are such a case.** "Two members who check the same thing at a cost, where either check suffices,
are such a case." For any chance p of a defect and any cost s > 0 of checking: when either checker stops alone the
record's law is unchanged; when both stop it moves by p, so the record sees the checks when p > 0 (at p = 0, which
the statement allows, it does not); and no rule on that record, of any range or none, deters every single member.
-/
theorem two_checkers (p s : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < s) :
    (∀ a, IsLaw (tcLaw p a)) ∧
    (∀ i, tcLaw p (Function.update tcCare i false) = tcLaw p tcCare) ∧
    tv (tcLaw p tcCare) (tcLaw p (fun _ => false)) = p ∧
    ∀ w : Fin 2 → Bool → ℝ, ¬ CoalitionProofOn (fun S => S.card = 1) (tcLaw p) (tcCost s) tcCare w := by
  have hsame : ∀ i, tcLaw p (Function.update tcCare i false) = tcLaw p tcCare := by
    intro i
    funext z
    fin_cases i <;> simp [tcLaw, tcCare]
  refine ⟨fun a => ⟨fun z => ?_, ?_⟩, hsame, ?_, fun w h => ?_⟩
  · unfold tcLaw
    split_ifs <;> linarith
  · rw [Fintype.sum_bool]
    simp [tcLaw]
    split_ifs <;> ring
  · have e1 : |tcLaw p tcCare true - tcLaw p (fun _ => false) true| = p := by
      simp [tcLaw, tcCare, abs_of_nonneg hp]
    have e2 : |tcLaw p tcCare false - tcLaw p (fun _ => false) false| = p := by
      simp [tcLaw, tcCare, abs_of_nonneg hp]
    rw [tv, Fintype.sum_bool, e1, e2]
    ring
  · have h1 := h {0} (Function.update tcCare 0 false) (Finset.card_singleton 0) (Finset.singleton_nonempty 0)
      m6b_tc_dev
    rw [Finset.sum_singleton, hsame, sub_self, coalitionSaving, Finset.sum_singleton] at h1
    simp [tcCost, tcCare] at h1
    linarith

/-! ### Instances: the hypotheses of the general statements hold together -/

/-- A member is paid 1.25 on a pass; on a failure member 0 is paid 12.5 and the others nothing. The payments add to
12.5 on every record. -/
def balancedRule : Fin 10 → Bool → ℝ := fun i z => if z then (if i = 0 then 25 / 2 else 0) else 5 / 4

/-- Member 0 skips with chance ½; the others take care. -/
def skip0Mix : (Fin 10 → Bool) → ℝ :=
  fun a => if a = dilCare ∨ a = Function.update dilCare 0 true then 1 / 2 else 0

/-- **The hypotheses can hold together.** In the first example: every hypothesis of `proposition10_game`,
`corollary10_1a` to `corollary10_1c`, `randomized_deviation` and `shared_gains_stronger` holds with the group penalty
(`dilution_model`, `dilution_group_penalty`); the left side of `corollary10_2` holds, with one rule paid to every
member; `balanced_split_fails` has a rule whose payments add to 12.5 on every record and a joint action a ≠ g that
saves the swarm 1; and `randomized_deviation` has a law that is not a point mass and agrees with g outside {0}.
`proposition10_game` with a false left side: `corollary10_1_not_sufficient`. `redundant_member_no_stake`:
`two_checkers`. `finer_record_never_worse`: `attribution_example`. -/
theorem instances_M6 :
    (∃ v : Bool → ℝ, (∀ z, -(25 / 2) ≤ v z ∧ v z ≤ 0) ∧ CoalitionProof dilLaw dilCost dilCare (fun _ => v)) ∧
    (∀ z, ∑ i, balancedRule i z = 25 / 2) ∧ allSkip ≠ dilCare ∧
    0 < coalitionSaving dilCost dilCare allSkip Finset.univ ∧
    IsLaw skip0Mix ∧ (∀ a, skip0Mix a ≠ 0 → ∀ i, i ∉ ({0} : Finset (Fin 10)) → a i = dilCare i) ∧
    (∀ a, skip0Mix a ≠ 1) := by
  have hne : dilCare ≠ Function.update dilCare 0 true := by
    intro h
    have := congrFun h 0
    simp [dilCare] at this
  refine ⟨⟨swarmRule, fun z => by cases z <;> norm_num [swarmRule], m6b_gp_cp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    cases z <;> simp [balancedRule]
    norm_num
  · intro h
    have := congrFun h 0
    simp [allSkip, dilCare] at this
  · rw [dilution_model.2.2.2.1]
    norm_num
  · refine ⟨fun a => by unfold skip0Mix; split_ifs <;> norm_num, ?_⟩
    have key : ∀ a : Fin 10 → Bool, skip0Mix a = (if a = dilCare then (1 / 2 : ℝ) else 0) +
        (if a = Function.update dilCare 0 true then (1 / 2 : ℝ) else 0) := by
      intro a
      unfold skip0Mix
      by_cases h1 : a = dilCare
      · subst h1
        simp only [hne, true_or, ite_true, ite_false, add_zero]
      · by_cases h2 : a = Function.update dilCare 0 true
        · subst h2
          simp only [Ne.symm hne, or_true, ite_true, ite_false, zero_add]
        · simp only [h1, h2, or_self, ite_false, add_zero]
    rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    norm_num
  · intro a ha i hi
    unfold skip0Mix at ha
    split_ifs at ha with h
    · rw [Finset.mem_singleton] at hi
      rcases h with rfl | rfl
      · rfl
      · simp [hi]
    · exact absurd rfl ha
  · intro a
    unfold skip0Mix
    split_ifs <;> norm_num

end

#print axioms dilution_model
#print axioms dilution_pairs_card
#print axioms dilution_one_agent
#print axioms dilution_equal_split
#print axioms dilution_any_split
#print axioms dilution_group_penalty
#print axioms dilution_least_sum
#print axioms dilution_caps
#print axioms keeper_gains
#print axioms attribution_example
#print axioms attribution_two_members
#print axioms checker_laws
#print axioms checker_single_members
#print axioms checker_rule_R_fails
#print axioms checker_every_coalition
#print axioms checker_certificate
#print axioms checker_pairwise_20
#print axioms corollary10_1_not_sufficient
#print axioms two_checkers
#print axioms instances_M6

end AfS
