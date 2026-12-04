/-
Staked Responsibility II: Proposition 36 (the keeper of forfeits), 3 December 2026.
Paper: Staked Responsibility II (Answering_for_Successors_II_Mathematics.md, sha256 f1ad8c342e641d0d…), §9,
"Two further consequences", Proposition 36. Derivations are kept with the papers' review records.

This module imports milestone 6's proof module `StakedResponsibility.M6a` and uses its model of a swarm unchanged:
`Joint`, `IsLaw`, `expect`, `tv`, `InBox`, `IsJointDeviation`, `coalitionSaving`, `payoff`, `pairs`, `pairS`,
`pairLaw`, `pairSaving`, `memberSpread` and `CoalitionProof` ((10)), with its header's reading of the paper
(members a finite type, finitely many actions and records, the laws known, payments valued at their expected
value, weak preference, one simultaneous choice). Nothing of M6a is restated or changed. It must not be imported
together with M5a, M5b or M6b, which declare the same names.

What this module adds.
* Outside parties are a finite type `R`. Party `r` receives s_r·F(z) plus an amount `k r` that does not depend on
  the record, F(z) = Σ_i (B_i − w_i(z)) being what the members forfeit (`forfeit`). Parties take no action.
* Which parties reach which coalitions is an input, a predicate `reach r S`. The paper's relation, side transfers
  with a member of S directly or through outside parties that make them with one another, is `ReachVia`; every
  statement but the last part of (c) holds for any predicate. s_S is the sum of the shares of the parties that
  reach S (`shareReaching`).
* A coalition is a nonempty set S of members with any set T of parties that reach S. It is deterred when, for every
  joint deviation of S, its total gain, members' payoffs and parties' payoffs summed, is at most 0
  (`DetersWithParties`). With T empty this is (10).
-/
import StakedResponsibility.M6a

open scoped BigOperators

namespace AfS

noncomputable section

section Keeper

variable {M Z R : Type} [Fintype M] [DecidableEq M] [Fintype Z] [Fintype R]
variable {Act : M → Type} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]

/-- What the members forfeit on record `z`: F(z) = Σ_i (B_i − w_i(z)). -/
def forfeit (B : M → ℝ) (w : M → Z → ℝ) (z : Z) : ℝ := ∑ i, (B i - w i z)

/-- D_i(a) = E_{P_g} w_i − E_{P_a} w_i. -/
def payDrop (P : Joint Act → Z → ℝ) (g : Joint Act) (w : M → Z → ℝ) (i : M) (a : Joint Act) : ℝ :=
  expect (P g) (w i) - expect (P a) (w i)

/-- "A party reaches a coalition S of members if it can make side transfers with a member of S, directly or through
outside parties that can make them with one another." `direct r i`: party `r` can make side transfers with member
`i`; `among r r'`: parties `r` and `r'` can make them with one another. `among` is not assumed symmetric;
no statement depends on it. -/
def ReachVia (direct : R → M → Prop) (among : R → R → Prop) (r : R) (S : Finset M) : Prop :=
  ∃ r', Relation.ReflTransGen among r r' ∧ ∃ i ∈ S, direct r' i

/-- "Let s_S be the sum of the shares of the parties that reach S." -/
def shareReaching (reach : R → Finset M → Prop) (s : R → ℝ) (S : Finset M) : ℝ := by
  classical exact ∑ r ∈ Finset.univ.filter (fun r => reach r S), s r

/-- The gain of the coalition S with the parties `T` when the members go from g to a: the members' payoffs and the
parties' payoffs s_r·E F + k_r, at a less at g. -/
def keeperGain (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B : M → ℝ) (w : M → Z → ℝ)
    (s k : R → ℝ) (S : Finset M) (T : Finset R) (a : Joint Act) : ℝ :=
  ∑ i ∈ S, (payoff P c w i a - payoff P c w i g) +
    ∑ r ∈ T, ((s r * expect (P a) (forfeit B w) + k r) - (s r * expect (P g) (forfeit B w) + k r))

/-- **The rules deter every such coalition.** "A coalition is now S together with any parties that reach it": for
every nonempty S, every joint deviation a of S and every set T of parties each of which reaches S, the gain is at
most 0. -/
def DetersWithParties (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B : M → ℝ) (w : M → Z → ℝ) (s k : R → ℝ) : Prop :=
  ∀ (S : Finset M) (a : Joint Act) (T : Finset R), S.Nonempty → IsJointDeviation g S a →
    (∀ r ∈ T, reach r S) → keeperGain P c g B w s k S T a ≤ 0

/-- The coefficient of member `i` in the triple `d = (S_d, a_d, t_d)` of (b): 1[i ∈ S_d] − t_d, with t_d = s_{S_d}
when `d.2` is `true` and 0 otherwise. -/
def keeperCoef (reach : R → Finset M → Prop) (s : R → ℝ) (g : Joint Act) (d : pairs g × Bool) (i : M) : ℝ :=
  (if i ∈ pairS g d.1 then 1 else 0) - (if d.2 = true then shareReaching reach s (pairS g d.1) else 0)

/-- The condition of (b), for every law α on the triples. -/
def KeeperCondition (reach : R → Finset M → Prop) (s : R → ℝ) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B L : M → ℝ) : Prop :=
  ∀ α : pairs g × Bool → ℝ, IsLaw α →
    ∑ d, α d * pairSaving c g d.1 ≤
      ∑ i, (B i + L i) * ((∑ z, |∑ d, α d * keeperCoef reach s g d i * (P g z - pairLaw P g d.1 z)|) / 2)

/-- **Proposition 36(a).** "The rules deter every such coalition if and only if, for every coalition S of members
and every joint deviation a of S, Σ_{i∈S} D_i(a) − s_S·max(0, Σ_{i=1}^{k} D_i(a)) ≥ Δ_S(a)." The shares are
nonnegative; their sum is not used here. -/
theorem proposition36a (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B : M → ℝ) (w : M → Z → ℝ) (s k : R → ℝ) (hP : ∀ a, IsLaw (P a)) (hs : ∀ r, 0 ≤ s r) :
    DetersWithParties reach P c g B w s k ↔
      ∀ (S : Finset M) (a : Joint Act), S.Nonempty → IsJointDeviation g S a →
        coalitionSaving c g a S ≤
          ∑ i ∈ S, payDrop P g w i a - shareReaching reach s S * max 0 (∑ i, payDrop P g w i a) := by
  sorry

/-- **Proposition 36(b).** "Rules with w_i in [−L_i, B_i] that do so exist if and only if, for every law α on the
triples d = (S_d, a_d, t_d) of a coalition, one of its joint deviations and t_d equal to 0 or to s_{S_d},
Σ_{i=1}^{k} (B_i + L_i)·½Σ_z|Σ_d α_d(1[i∈S_d] − t_d)(P_g(z) − P_{a_d}(z))| ≥ Σ_d α_d Δ_{S_d}(a_d)." A triple is a pair
of the game with a flag saying whether t_d is s_{S_d}. -/
theorem proposition36b (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B L : M → ℝ) (s k : R → ℝ) (hBL : ∀ i, -L i ≤ B i) (hP : ∀ a, IsLaw (P a))
    (hs : ∀ r, 0 ≤ s r) :
    (∃ w : M → Z → ℝ, InBox B L w ∧ DetersWithParties reach P c g B w s k) ↔
      KeeperCondition reach s P c g B L := by
  sorry

/-- **Proposition 36(c).** "So each coalition S and joint deviation a need
((1 − s_S)Σ_{i∈S}(B_i + L_i) + s_S Σ_{i∉S}(B_i + L_i))·TV(P_g, P_a) ≥ Δ_S(a). For S the whole swarm this is
(1 − s_S)(V_1 + … + V_k)·TV(P_g, P_a) ≥ Δ_S(a), s_S being the share that reaches any member." Both as necessary
conditions for a rule in the intervals that deters every coalition with parties. Here Σ_r s_r ≤ 1 is used. -/
theorem proposition36c (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B L : M → ℝ) (s k : R → ℝ) (hP : ∀ a, IsLaw (P a)) (hs : ∀ r, 0 ≤ s r)
    (hs1 : ∑ r, s r ≤ 1) (w : M → Z → ℝ) (hw : InBox B L w) (hdet : DetersWithParties reach P c g B w s k) :
    (∀ (S : Finset M) (a : Joint Act), S.Nonempty → IsJointDeviation g S a →
      coalitionSaving c g a S ≤
        ((1 - shareReaching reach s S) * ∑ i ∈ S, (B i + L i) +
          shareReaching reach s S * ∑ i ∈ Finset.univ \ S, (B i + L i)) * tv (P g) (P a)) ∧
    ∀ a : Joint Act, a ≠ g →
      coalitionSaving c g a Finset.univ ≤
        (1 - shareReaching reach s Finset.univ) * (∑ i, (B i + L i)) * tv (P g) (P a) := by
  sorry

/-- **Proposition 36(c), last sentence.** "If one party keeps everything forfeited and can make side transfers with
a member, that share is 1, and no rule meets (a) when any joint action saves the members together anything, whatever
the ranges." Reach is the paper's (`ReachVia`); the shares are nonnegative and add to at most 1. No rule at all,
in any intervals, deters every coalition with parties. -/
theorem proposition36c_keeper (direct : R → M → Prop) (among : R → R → Prop) (P : Joint Act → Z → ℝ)
    (c : M → Joint Act → ℝ) (g : Joint Act) (B : M → ℝ) (s k : R → ℝ) (hP : ∀ a, IsLaw (P a))
    (hs : ∀ r, 0 ≤ s r) (hs1 : ∑ r, s r ≤ 1) (r₀ : R) (hr₀ : s r₀ = 1) (i₀ : M) (hi₀ : direct r₀ i₀)
    (a : Joint Act) (ha : a ≠ g) (hsave : 0 < coalitionSaving c g a Finset.univ) (w : M → Z → ℝ) :
    ¬ DetersWithParties (ReachVia direct among) P c g B w s k := by
  sorry

/-- **Proposition 36(d).** "If every s_S is 0, (a) is (10) and (b) is (11)." For every nonempty S, s_S = 0. Then a
rule deters every coalition with parties exactly when it meets (10) (`CoalitionProof`), and the condition of (b) is
the condition (11) of Proposition 10 for the pairs of the game. -/
theorem proposition36d (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B L : M → ℝ) (s k : R → ℝ) (hP : ∀ a, IsLaw (P a)) (hs : ∀ r, 0 ≤ s r)
    (hzero : ∀ S : Finset M, S.Nonempty → shareReaching reach s S = 0) :
    (∀ w : M → Z → ℝ, DetersWithParties reach P c g B w s k ↔ CoalitionProof P c g w) ∧
    (KeeperCondition reach s P c g B L ↔
      ∀ α : pairs g → ℝ, IsLaw α →
        ∑ d, α d * pairSaving c g d ≤ ∑ i, (B i + L i) * memberSpread (P g) (pairLaw P g) (pairS g) α i) := by
  sorry

end Keeper

end

end AfS
