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
  sorry

/-- **Proposition 10, first sentence.** "The rules w_1, …, w_k with w_i in [−L_i, B_i] that meet (10) are the
solutions of a finite linear system in the values w_i(z)": 2k|Z| bounds and one inequality for each pair. A
one-line consequence of the definitions, stated because the paper states it. -/
theorem proposition10_linear (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M) (Δ : D → ℝ) (B L : M → ℝ) :
    ∃ (coef : Fin (2 * Fintype.card M * Fintype.card Z + Fintype.card D) → M → Z → ℝ)
      (rhs : Fin (2 * Fintype.card M * Fintype.card Z + Fintype.card D) → ℝ),
      ∀ w : M → Z → ℝ, (InBox B L w ∧ Deters Pg Pd S Δ w) ↔ ∀ j, rhs j ≤ ∑ i, ∑ z, coef j i z * w i z := by
  sorry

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
  sorry

/-- **"With one member, (11) is (9)."** If there is one member and every pair's coalition is nonempty (so it is that
member), the left side of (11) is (B + L)·TV(P_g, Σ_d α_d P_{a_d}), the left side of (9) with V = B + L, for every
law α. With this, `proposition10` for one member is `proposition9_interval` of milestone 5. -/
theorem proposition10_one_member [Unique M] (Pg : Z → ℝ) (Pd : D → Z → ℝ) (S : D → Finset M)
    (hS : ∀ d, (S d).Nonempty) (B L : M → ℝ) (α : D → ℝ) (hα : IsLaw α) :
    ∑ i, (B i + L i) * memberSpread Pg Pd S α i = (B default + L default) * tv Pg (mixture α Pd) := by
  sorry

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
  sorry

/-- **Proposition 10, in the paper's form.** "For finitely many members, actions and records, the rules w_1, …, w_k
with w_i in [−L_i, B_i] that meet (10) … [have] a solution if and only if, for every law α on the pairs
d = (S_d, a_d) of a coalition and one of its joint deviations, (11)." The pairs are those of the game, and the
saving of a pair is the sum of its members' savings. Both directions. -/
theorem proposition10_game (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B L : M → ℝ)
    (hBL : ∀ i, -L i ≤ B i) (hP : ∀ a, IsLaw (P a)) :
    (∃ w : M → Z → ℝ, InBox B L w ∧ CoalitionProof P c g w) ↔
      ∀ α : pairs g → ℝ, IsLaw α →
        ∑ d, α d * pairSaving c g d ≤ ∑ i, (B i + L i) * memberSpread (P g) (pairLaw P g) (pairS g) α i := by
  sorry

/-- **Randomized deviations.** "A deviation in which members randomize is a mixture of joint deviations, and (10)
covers it." If a rule meets (10), then for every coalition S and every law β on the joint actions that agree with
g outside S (independent or correlated randomization by the members of S; g itself may have weight), the fall in
the coalition's expected payments under the mixture is at least its expected saving. -/
theorem randomized_deviation (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (w : M → Z → ℝ)
    (h : CoalitionProof P c g w) (S : Finset M) (hS : S.Nonempty) (β : Joint Act → ℝ) (hβ : IsLaw β)
    (hsupp : ∀ a, β a ≠ 0 → ∀ i, i ∉ S → a i = g i) :
    ∑ a, β a * coalitionSaving c g a S ≤ ∑ i ∈ S, (expect (P g) (w i) - expect (mixture β P) (w i)) := by
  sorry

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
  sorry

/-- **Corollary 10.1(a) (what each coalition needs).** "Put all of α on one pair. (a) For each coalition S and joint
deviation a, (Σ_{i∈S}(B_i + L_i))·TV(P_g, P_a) ≥ Δ_S(a)." Stated as necessary for a rule in the intervals that meets
(10) for the coalitions of a class `𝒞`, for each coalition in it; with `𝒞` always true this is the paper's (a). -/
theorem corollary10_1a (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B L : M → ℝ)
    (hP : ∀ a, IsLaw (P a)) (𝒞 : Finset M → Prop) (w : M → Z → ℝ) (hw : InBox B L w)
    (h : CoalitionProofOn 𝒞 P c g w) (S : Finset M) (a : Joint Act) (hS : 𝒞 S) (hne : S.Nonempty)
    (ha : IsJointDeviation g S a) :
    coalitionSaving c g a S ≤ (∑ i ∈ S, (B i + L i)) * tv (P g) (P a) := by
  sorry

/-- **Corollary 10.1(b), (12).** "For a member i that deviates alone, moving the record's law by TV_i and saving
Δ_i, (B_i + L_i)·TV_i ≥ Δ_i." Necessary for any rule in the intervals that meets (10) for the coalition {i}. -/
theorem corollary10_1b (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B L : M → ℝ)
    (hP : ∀ a, IsLaw (P a)) (𝒞 : Finset M → Prop) (w : M → Z → ℝ) (hw : InBox B L w)
    (h : CoalitionProofOn 𝒞 P c g w) (i : M) (hi : 𝒞 {i}) (a : Joint Act) (ha : IsJointDeviation g {i} a) :
    c i g - c i a ≤ (B i + L i) * tv (P g) (P a) := by
  sorry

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
  sorry

/-- **Corollary 10.2 (one rule for every member).** "If every member is paid the same w in [−L, B], a rule that
meets (10) exists if and only if (9) holds with V = B + L, the alternatives being the pairs d, and the saving of each
divided by the size of its coalition." The paper's pairs have nonempty coalitions, so the division is by at least 1. -/
theorem corollary10_2 (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B L : ℝ)
    (hBL : -L ≤ B) (hP : ∀ a, IsLaw (P a)) :
    (∃ v : Z → ℝ, (∀ z, -L ≤ v z ∧ v z ≤ B) ∧ CoalitionProof P c g (fun _ => v)) ↔
      ∀ α : pairs g → ℝ, IsLaw α →
        ∑ d, α d * (pairSaving c g d / ((pairS g d).card : ℝ)) ≤ (B + L) * tv (P g) (mixture α (pairLaw P g)) := by
  sorry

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
  sorry

/-- **A finer record never raises what is needed.** Attribution "never raises it, since a rule on the pass-or-fail
record is also a rule on the attributed one". If a rule `w'` on a coarser record `π z` is in the intervals and meets
(10) for a class of coalitions, with the coarser laws pushed forward from the finer ones, then the same rule read
through `π` is in the same intervals and meets (10) for the same class on the finer record. -/
theorem finer_record_never_worse {Y : Type} [Fintype Y] [DecidableEq Y] (π : Z → Y) (P : Joint Act → Z → ℝ)
    (c : M → Joint Act → ℝ) (g : Joint Act) (B L : M → ℝ) (𝒞 : Finset M → Prop) (w' : M → Y → ℝ)
    (hw : InBox B L w') (h : CoalitionProofOn 𝒞 (fun a => pushLaw π (P a)) c g w') :
    InBox B L (fun i z => w' i (π z)) ∧ CoalitionProofOn 𝒞 P c g (fun i z => w' i (π z)) := by
  sorry

/-- **Redundancy.** "If one member's deviation saves it something and leaves the record's law unchanged, given what
the others do, no rule on that record keeps that member to g, by (12)." If member i alone deviates to a, the law is
that of g, and the deviation saves it something, then TV is 0 and no rule (of any range, or none) meets (10) for any
class of coalitions that contains {i}. -/
theorem redundant_member_no_stake (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (i : M)
    (a : Joint Act) (ha : IsJointDeviation g {i} a) (same : P a = P g) (cheaper : 0 < c i g - c i a)
    (𝒞 : Finset M → Prop) (hi : 𝒞 {i}) :
    tv (P g) (P a) = 0 ∧ ∀ w : M → Z → ℝ, ¬ CoalitionProofOn 𝒞 P c g w := by
  sorry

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
  sorry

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

/-- **The model of the first example.** Every joint action gives a law. "With the care shared out, this is the first
row of Table 6: the ten together save 1 by skipping, and their care lowers the failure rate from 0.10 to 0.02."
One member's skipping, whatever its place, moves the record's law by 0.008. -/
theorem dilution_model :
    (∀ a, IsLaw (dilLaw a)) ∧ dilLaw dilCare true = 1 / 50 ∧ dilLaw allSkip true = 1 / 10 ∧
    coalitionSaving dilCost dilCare allSkip Finset.univ = 1 ∧
    ∀ i, tv (dilLaw dilCare) (dilLaw (Function.update dilCare i true)) = 1 / 125 := by
  sorry

/-- **The number of pairs.** With two actions for each of k members, the pairs of a coalition and one of its joint
deviations number 3^k − 2^k; for ten members, 58,025, the number the computational record names. A check that
`pairs` is the set the scripts enumerate. No statement below enumerates them. -/
theorem dilution_pairs_card :
    (∀ k : ℕ, (pairs (fun _ : Fin k => false)).card = 3 ^ k - 2 ^ k) ∧ (pairs dilCare).card = 58025 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **The least sum of the ranges.** "They add to 125, ten times the single stake, and no rule on this record has a
smaller sum, since (12) asks 12.5 of each member." Every rule on the pass-or-fail record, in any intervals, that
deters every single member has B_i + L_i ≥ 12.5 for each member; and 125 is the least sum of the ranges of rules that
meet (10) for every coalition. -/
theorem dilution_least_sum :
    (∀ (B L : Fin 10 → ℝ) (w : Fin 10 → Bool → ℝ), InBox B L w →
      CoalitionProofOn (fun S => S.card = 1) dilLaw dilCost dilCare w → ∀ i, 25 / 2 ≤ B i + L i) ∧
    IsLeast {x : ℝ | ∃ (B L : Fin 10 → ℝ) (w : Fin 10 → Bool → ℝ), InBox B L w ∧
      CoalitionProof dilLaw dilCost dilCare w ∧ x = ∑ i, (B i + L i)} 125 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- The certificate: α = 1/5 on the pair (the builder, the shortcut) and 4/5 on (both, the shortcut with a cover). -/
def bcAlpha (d : pairs bcCare) : ℝ :=
  if d.1 = ({0}, bcShort) then 1 / 5 else if d.1 = (Finset.univ, bcBoth) then 4 / 5 else 0

/-- **The certificate of Proposition 10.** "Proposition 10 with α = 1/5 on the shortcut alone and 4/5 on the
shortcut with a cover shows that no less will do." α is a law on the pairs; the right side of (11) is 1; and for
every intervals the left side is (V_1 + V_2)/25. "The shortcut alone" is read as the builder's own deviation, the
pair ({builder}, shortcut). -/
theorem checker_certificate :
    IsLaw bcAlpha ∧ ∑ d, bcAlpha d * pairSaving bcCost bcCare d = 1 ∧
    ∀ B L : Fin 2 → ℝ,
      ∑ i, (B i + L i) * memberSpread (bcLaw bcCare) (pairLaw bcLaw bcCare) (pairS bcCare) bcAlpha i =
        (∑ i, (B i + L i)) / 25 := by
  sorry

/-- **One pair at a time.** "The conditions of Corollary 10.1(a), one at a time, ask only 20." Over ranges
V_1, V_2 ≥ 0 that meet (Σ_{i∈S} V_i)·TV(P_g, P_a) ≥ Δ_S(a) for every coalition S and joint deviation a, each by
itself, the least V_1 + V_2 is 20. -/
theorem checker_pairwise_20 :
    IsLeast {x : ℝ | ∃ V : Fin 2 → ℝ, (∀ i, 0 ≤ V i) ∧
      (∀ (S : Finset (Fin 2)) (a : Fin 2 → Bool), S.Nonempty → IsJointDeviation bcCare S a →
        coalitionSaving bcCost bcCare a S ≤ (∑ i ∈ S, V i) * tv (bcLaw bcCare) (bcLaw a)) ∧
      x = ∑ i, V i} 20 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end

end AfS
