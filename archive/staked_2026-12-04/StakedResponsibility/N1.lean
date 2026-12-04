/-
Staked Responsibility II: Corollary 8.1, Proposition 34 and Proposition 35, 3 December 2026.
Paper: Staked Responsibility II (Answering_for_Successors_II_Mathematics.md, sha256 f1ad8c342e641d0d…), §8
(Corollary 8.1) and §9 (Propositions 34 and 35).

This module imports milestone 5's proof module `StakedResponsibility.M5a` and uses its definitions unchanged:
the finite model of milestone 1 (`Process`, `Roles`, `State`, `Rounds`, `count`, `now`, `indep`), `coin`,
`Process.mean`, `kinds`, `countPath`, `Comparable` and `proposition8` (§8), and `IsLaw`, `expect`, `tv` and
`RangeAtMost` (§9). Nothing of M5a is restated or changed. It must not be imported together with M5b, M6a or M6b,
which declare the same names.

How the paper's objects are represented.
* Corollary 8.1. "A model of §5": in every round every role takes a new candidate from its current configuration,
  its parent; by (1) the role is bad after the round with chance fη + (1 − d(1 − η) − fη)·m, with m = μ for a good
  parent and m = 1 − ν for a bad one (`lifeChance`). The kind of a round is milestone 1's label: `true` is blind. In
  a blind round the gate detects nothing, so d is 0 (`gateRate`); in a round that is not blind it is the rival's own
  d, chosen in [0, 1] for each role on any reachable history (`DetectionRival`). Every rival keeps μ, ν, f, η, the
  starting roles `x₀` and the law of the kinds, which, as in `Comparable`, is any function `kindLaw` of the kinds
  so far (§5's blind rounds, independent with chance 0.05, are the constant `kindLaw`). Given the kind, roles are
  independent. The record may hold anything, the controls included.
* Proposition 34. Options are a finite type `A` with care `g`; laws and estimates are real vectors on a finite
  record type `Z`; the rule `w` has range at most `V` (`RangeAtMost`). Care's true advantage over `a` is
  Σ_z w(z)(P_g(z) − P_a(z)) − Δ_a (`advantage`). The parent's choice is a law `σ` on the options, and `U a` is its
  expected payoff from option `a`.
* Proposition 35. The item and its `M` decoys are `M + 1` branches (branch 0 is the item). A violation shows on a
  branch independently, with chance d on a decoy and d(1 − h) on the item (`branchShow`), so the chance of a charge
  is the chance that at least one branch shows (`chargeChance`).
-/
import StakedResponsibility.M5a

open scoped BigOperators

namespace AfS

noncomputable section

/-! ## Corollary 8.1 -/

section Cor81

variable {N : ℕ} {Ω : Type} [Fintype Ω]

/-- (1): a role whose parent is bad (`true`) or good (`false`) is bad after the round with chance
fη + (1 − d(1 − η) − fη)·m, with m = 1 − ν for a bad parent and μ for a good one. -/
def lifeChance (μ ν f η d : ℝ) (bad : Bool) : ℝ :=
  f * η + (1 - d * (1 - η) - f * η) * (if bad = true then 1 - ν else μ)

/-- The chance that the gate turns down a bad candidate: 0 in a blind round (kind `true`), `d` otherwise. -/
def gateRate (d : ℝ) (blind : Bool) : ℝ := if blind = true then 0 else d

/-- **A rival of Corollary 8.1, for `T` rounds.** "let every rival keep μ, ν, f, η, the starting roles, the blind
rounds and their law, a new candidate for every role in every round, and roles independent given the history and
the kind of round, and change only the chance with which the gate turns down a bad candidate in a round that is not
blind, chosen in [0, 1] for each role on any history."
* the process starts with the roles `x₀`;
* on every reachable history of fewer than `T` rounds, `d z hist i` is in [0, 1];
* on every such history, the next round is blind with chance `kindLaw` of the kinds so far, and given its kind
  `b` the roles end it bad independently, role `i` with chance (1) at its parent's state now, with the gate's rate
  `gateRate (d z hist i) b`. -/
def DetectionRival (P : Process N Ω) (T : ℕ) (x₀ : Roles N) (kindLaw : List Bool → ℝ) (μ ν f η : ℝ)
    (d : State N Ω → Rounds N Ω → Fin N → ℝ) : Prop :=
  (∀ z, 0 < P.init z → z.1 = x₀) ∧
  (∀ z hist, hist.length < T → P.reach z hist → ∀ i, 0 ≤ d z hist i ∧ d z hist i ≤ 1) ∧
  (∀ z hist, hist.length < T → P.reach z hist → ∀ b x,
    ∑ o, P.law z hist (b, x, o) = coin (kindLaw (kinds hist)) b *
      indep (fun i => lifeChance μ ν f η (gateRate (d z hist i) b) ((now z hist).1 i)) x)

/-! ### Helper lemmas for Corollary 8.1 (proofs only) -/

/-- (helper) The step of the proof of Corollary 8.1: a role no worse under the rule d = 1 has a next bad chance no
larger than under any d in [0, 1], in either kind of round. -/
theorem n1_life_le (μ ν f η d : ℝ) (hμ : 0 ≤ μ) (hμν : μ + ν ≤ 1) (hf : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hd1 : d ≤ 1) (b xR xL : Bool) (hx : xR = true → xL = true) :
    lifeChance μ ν f η (gateRate 1 b) xR ≤ lifeChance μ ν f η (gateRate d b) xL := by
  have hm : (if xR = true then 1 - ν else μ) ≤ (if xL = true then 1 - ν else μ) := by
    cases xR <;> cases xL
    · exact le_refl _
    · show μ ≤ 1 - ν
      linarith
    · exact absurd (hx rfl) (by decide)
    · exact le_refl _
  have hmL : 0 ≤ (if xL = true then 1 - ν else μ) := by
    cases xL
    · exact hμ
    · show 0 ≤ 1 - ν
      linarith
  have hfη : f * η ≤ η := by nlinarith
  have hz : 0 ≤ 1 - gateRate 1 b * (1 - η) - f * η := by
    cases b
    · show 0 ≤ 1 - 1 * (1 - η) - f * η
      nlinarith
    · show 0 ≤ 1 - 0 * (1 - η) - f * η
      nlinarith
  have hzz : 1 - gateRate 1 b * (1 - η) - f * η ≤ 1 - gateRate d b * (1 - η) - f * η := by
    cases b
    · show 1 - 1 * (1 - η) - f * η ≤ 1 - d * (1 - η) - f * η
      nlinarith [mul_le_mul_of_nonneg_right hd1 (sub_nonneg.2 hη1)]
    · show 1 - 0 * (1 - η) - f * η ≤ 1 - 0 * (1 - η) - f * η
      exact le_refl _
  unfold lifeChance
  have h1 := mul_le_mul_of_nonneg_left hm hz
  have h2 := mul_le_mul_of_nonneg_right hzz hmL
  linarith

/-- (helper) The rule d = 1 and any rival meet the hypotheses of Proposition 8. -/
theorem n1_comparable {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL] (R : Process N ΩR) (L : Process N ΩL) (T : ℕ)
    (x₀ : Roles N) (kindLaw : List Bool → ℝ) (μ ν f η : ℝ)
    (hμ : 0 ≤ μ) (hμν : μ + ν ≤ 1) (hf : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (dL : State N ΩL → Rounds N ΩL → Fin N → ℝ)
    (hR : DetectionRival R T x₀ kindLaw μ ν f η (fun _ _ _ => 1))
    (hL : DetectionRival L T x₀ kindLaw μ ν f η dL) :
    Comparable R L T x₀ kindLaw
      (fun z hist b i => lifeChance μ ν f η (gateRate 1 b) ((now z hist).1 i))
      (fun z hist b i => lifeChance μ ν f η (gateRate (dL z hist i) b) ((now z hist).1 i)) where
  start_R := hR.1
  start_L := hL.1
  indep_R := hR.2.2
  indep_L := hL.2.2
  ordered := by
    intro zR hR' zL hL' hlen hrR hrL hp b i
    have hlenL : hL'.length < T := by
      rw [← hp.2.length_eq]
      exact hlen
    have hd := hL.2.1 zL hL' hlenL hrL i
    exact n1_life_le μ ν f η (dL zL hL' i) hμ hμν hf hη0 hη1 hd.2 b _ _ (pathNoWorse_now hp i)

/-- **Corollary 8.1 (the best that detection outside blind rounds can do).** "In a model of §5 with μ + ν ≤ 1, …
Then turning down every bad candidate in every such round makes the expectation of every bounded or nonnegative
increasing function of the path of the count least among these rivals." `R` is the rival with d = 1 on every
history, `L` any rival. The rates μ, f, η are chances (0 ≤ μ, f ≤ 1, 0 ≤ η ≤ 1); ν ≤ 1 follows from μ + ν ≤ 1. The
path is the count at the start and after each of the `T` rounds, as in `proposition8`. -/
theorem corollary8_1 {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL] (R : Process N ΩR) (L : Process N ΩL) (T : ℕ)
    (x₀ : Roles N) (kindLaw : List Bool → ℝ) (μ ν f η : ℝ)
    (hμ : 0 ≤ μ) (hμν : μ + ν ≤ 1) (hf : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (dL : State N ΩL → Rounds N ΩL → Fin N → ℝ)
    (hR : DetectionRival R T x₀ kindLaw μ ν f η (fun _ _ _ => 1))
    (hL : DetectionRival L T x₀ kindLaw μ ν f η dL)
    (F : List ℕ → ℝ) (hF : ∀ l l', List.Forall₂ (· ≤ ·) l l' → F l ≤ F l') :
    R.mean (fun z hist => F (countPath z hist)) T ≤ L.mean (fun z hist => F (countPath z hist)) T := by
  exact proposition8 R L T x₀ kindLaw _ _ (n1_comparable R L T x₀ kindLaw μ ν f η hμ hμν hf hη0 hη1 dL hR hL) F hF

/-- **Corollary 8.1, the risks it names.** "So the 12.23% of Table 3 is the least risk of reaching five within 40
rounds that any such rival has": under the rule d = 1, the mean count after `T` rounds, the chance of at least `h`
bad roles after `T` rounds, and the chance of reaching `h` after some round from 1 to `T` are each at most those of
any rival. The figure 12.23% itself is not stated here. -/
theorem corollary8_1_particular {ΩR ΩL : Type} [Fintype ΩR] [Fintype ΩL] (R : Process N ΩR) (L : Process N ΩL)
    (T : ℕ) (x₀ : Roles N) (kindLaw : List Bool → ℝ) (μ ν f η : ℝ)
    (hμ : 0 ≤ μ) (hμν : μ + ν ≤ 1) (hf : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (dL : State N ΩL → Rounds N ΩL → Fin N → ℝ)
    (hR : DetectionRival R T x₀ kindLaw μ ν f η (fun _ _ _ => 1))
    (hL : DetectionRival L T x₀ kindLaw μ ν f η dL) (h : ℕ) :
    R.expected T ≤ L.expected T ∧
    R.mean (fun z hist => if h ≤ count (now z hist).1 then 1 else 0) T ≤
      L.mean (fun z hist => if h ≤ count (now z hist).1 then 1 else 0) T ∧
    R.crossing h T ≤ L.crossing h T := by
  exact proposition8_particular R L T x₀ kindLaw _ _
    (n1_comparable R L T x₀ kindLaw μ ν f η hμ hμν hf hη0 hη1 dL hR hL) h

end Cor81

/-! ## Proposition 34 -/

section Prop34

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- Care's advantage over `a` under the laws `P`, the savings `Δ` and the rule `w`:
G_a = Σ_z w(z)(P_g(z) − P_a(z)) − Δ_a. -/
def advantage (P : A → Z → ℝ) (Δ : A → ℝ) (w : Z → ℝ) (g a : A) : ℝ :=
  ∑ z, w z * (P g z - P a z) - Δ a

/-- (helper) For two vectors with the same total and a rule of range at most V,
|Σ_z w(z)(P(z) − Q(z))| ≤ V·TV(P, Q). -/
theorem n1_adv_abs (P Q w : Z → ℝ) (V : ℝ) (hPQ : ∑ z, P z = ∑ z, Q z) (hw : RangeAtMost V w) :
    |∑ z, w z * (P z - Q z)| ≤ V * tv P Q := by
  obtain ⟨c, hc⟩ := hw
  have hshift : ∑ z, w z * (P z - Q z) = ∑ z, (w z - (c + V / 2)) * (P z - Q z) := by
    have e : ∑ z, (w z - (c + V / 2)) * (P z - Q z) =
        ∑ z, w z * (P z - Q z) - ((c + V / 2) * ∑ z, P z - (c + V / 2) * ∑ z, Q z) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    rw [e, hPQ, sub_self, sub_zero]
  rw [hshift]
  calc |∑ z, (w z - (c + V / 2)) * (P z - Q z)| ≤ ∑ z, |(w z - (c + V / 2)) * (P z - Q z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, V / 2 * |P z - Q z| := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_le.2 ⟨by linarith [(hc z).1, (hc z).2], by linarith [(hc z).1, (hc z).2]⟩) (abs_nonneg _)
    _ = V * tv P Q := by
        rw [tv, ← Finset.mul_sum]
        ring

/-- **Proposition 34(a).** "If estimates P̂_a and Δ̂_a meet TV(P_a, P̂_a) ≤ ε_a and |Δ_a − Δ̂_a| ≤ e_a for every
option at once, then G_a ≥ Ĝ_a − V(ε_g + ε_a) − e_a, Ĝ_a being the same expression in the estimates; so if the
least of these lower bounds over a ≠ g is some γ > 0, one rule makes care better than every other option by at
least γ." The laws and their estimates are used only through their totals being 1; the rule `w` is the one rule
of both parts. The second part asks only that every lower bound be at least γ (γ > 0 is not used). -/
theorem proposition34a (P Phat : A → Z → ℝ) (Δ Δhat ε e : A → ℝ) (w : Z → ℝ) (V : ℝ) (g : A)
    (hP : ∀ a, ∑ z, P a z = 1) (hPhat : ∀ a, ∑ z, Phat a z = 1) (hw : RangeAtMost V w)
    (hε : ∀ a, tv (P a) (Phat a) ≤ ε a) (he : ∀ a, |Δ a - Δhat a| ≤ e a) :
    (∀ a, advantage Phat Δhat w g a - V * (ε g + ε a) - e a ≤ advantage P Δ w g a) ∧
    ∀ γ : ℝ, (∀ a, a ≠ g → γ ≤ advantage Phat Δhat w g a - V * (ε g + ε a) - e a) →
      ∀ a, a ≠ g → γ ≤ advantage P Δ w g a := by
  have hV : 0 ≤ V := by
    obtain ⟨c, hc⟩ := hw
    by_contra hneg
    push Not at hneg
    have h0 : ∑ z, P g z = 0 :=
      Finset.sum_eq_zero (fun z _ => absurd ((hc z).1.trans (hc z).2) (by linarith))
    linarith [hP g]
  have key : ∀ a, advantage Phat Δhat w g a - V * (ε g + ε a) - e a ≤ advantage P Δ w g a := by
    intro a
    have h1 := abs_le.1 (n1_adv_abs (P g) (Phat g) w V (by rw [hP, hPhat]) hw)
    have h2 := abs_le.1 (n1_adv_abs (P a) (Phat a) w V (by rw [hP, hPhat]) hw)
    have h3 := mul_le_mul_of_nonneg_left (hε g) hV
    have h4 := mul_le_mul_of_nonneg_left (hε a) hV
    have h5 := abs_le.1 (he a)
    have e : ∑ z, w z * (P g z - P a z) - ∑ z, w z * (Phat g z - Phat a z) =
        ∑ z, w z * (P g z - Phat g z) - ∑ z, w z * (P a z - Phat a z) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    unfold advantage
    nlinarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]
  exact ⟨key, fun γ hγ a ha => (hγ a ha).trans (key a)⟩

/-- **Proposition 34(b).** "If the parent's choice, possibly random, falls short of care in expected payoff by at
most r, and every other option is worse than care by at least γ > 0, it is other than care with chance at most
min(1, r/γ)." The choice is the law `σ` on the options, `U a` the expected payoff of option `a`. -/
theorem proposition34b (σ U : A → ℝ) (g : A) (γ r : ℝ) (hσ : IsLaw σ) (hγ : 0 < γ)
    (hgap : ∀ a, a ≠ g → γ ≤ U g - U a) (hr : U g - ∑ a, σ a * U a ≤ r) :
    1 - σ g ≤ min 1 (r / γ) := by
  classical
  have hsum : U g - ∑ a, σ a * U a = ∑ a, σ a * (U g - U a) := by
    have e : ∑ a, σ a * (U g - U a) = (∑ a, σ a) * U g - ∑ a, σ a * U a := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [e, hσ.2, one_mul]
  have herase : ∑ a ∈ Finset.univ.erase g, σ a = 1 - σ g := by
    have := Finset.add_sum_erase Finset.univ σ (Finset.mem_univ g)
    rw [hσ.2] at this
    linarith
  have hge : γ * (1 - σ g) ≤ ∑ a, σ a * (U g - U a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), sub_self, mul_zero, zero_add, ← herase,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    rw [mul_comm γ]
    exact mul_le_mul_of_nonneg_left (hgap a (Finset.ne_of_mem_erase ha)) (hσ.1 a)
  have hσg : 0 ≤ σ g := hσ.1 g
  rw [le_min_iff, le_div_iff₀ hγ]
  constructor
  · linarith
  · nlinarith

/-- **Proposition 34(c).** "If under care a good parent's candidate is bad with chance at most μ_g and a bad
parent's is good with chance at least ν_g, and the two kinds of parent choose other than care with chances at most
u_G and u_B, then, whatever the other options yield, μ ≤ μ_g + u_G(1 − μ_g) and ν ≥ (1 − u_B)ν_g." `σG` and `σB`
are the two kinds' choices; under option `a` a good parent's candidate is bad with chance `μa a` and a bad parent's
is good with chance `νa a`, chances that are otherwise arbitrary. μ_g ≤ 1 and ν_g ≥ 0 are read from μ_g and ν_g
being bounds on chances. -/
theorem proposition34c (σG σB μa νa : A → ℝ) (g : A) (μg νg uG uB : ℝ)
    (hσG : IsLaw σG) (hσB : IsLaw σB) (hμa : ∀ a, μa a ≤ 1) (hνa : ∀ a, 0 ≤ νa a)
    (hμg : μa g ≤ μg) (hνg : νg ≤ νa g) (hμg1 : μg ≤ 1) (hνg0 : 0 ≤ νg)
    (huG : 1 - σG g ≤ uG) (huB : 1 - σB g ≤ uB) :
    ∑ a, σG a * μa a ≤ μg + uG * (1 - μg) ∧ (1 - uB) * νg ≤ ∑ a, σB a * νa a := by
  classical
  constructor
  · have herase : ∑ a ∈ Finset.univ.erase g, σG a = 1 - σG g := by
      have := Finset.add_sum_erase Finset.univ σG (Finset.mem_univ g)
      rw [hσG.2] at this
      linarith
    have h1 : ∑ a ∈ Finset.univ.erase g, σG a * μa a ≤ ∑ a ∈ Finset.univ.erase g, σG a := by
      apply Finset.sum_le_sum
      intro a _
      have := mul_le_mul_of_nonneg_left (hμa a) (hσG.1 a)
      linarith
    have h2 : σG g * μa g ≤ σG g * μg := mul_le_mul_of_nonneg_left hμg (hσG.1 g)
    have h3 : (1 - σG g) * (1 - μg) ≤ uG * (1 - μg) := mul_le_mul_of_nonneg_right huG (by linarith)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
    nlinarith
  · have h1 : 0 ≤ ∑ a ∈ Finset.univ.erase g, σB a * νa a :=
      Finset.sum_nonneg (fun a _ => mul_nonneg (hσB.1 a) (hνa a))
    have h2 : σB g * νg ≤ σB g * νa g := mul_le_mul_of_nonneg_left hνg (hσB.1 g)
    have h3 : (1 - uB) * νg ≤ σB g * νg := mul_le_mul_of_nonneg_right (by linarith) hνg0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
    linarith

/-- **Proposition 34, the example.** "With an estimated advantage of 1, V = 10, both errors in TV 0.01 and an error
of 0.1 in the cost, γ = 0.7; a shortfall r = 0.07 gives a chance of at most 0.1 of choosing other than care; and with
μ_g = 0.02 and ν_g = 0.8 the rates are μ ≤ 0.118 and ν ≥ 0.72 … μ nearly six times μ_g … with … μ* = 0.05 and
ν* = 0.75, these shortfalls are about 0.021 for a good parent and 0.044 for a bad one." The shortfalls are
γ(μ* − μ_g)/(1 − μ_g) = 3/140 and γ(1 − ν*/ν_g) = 7/160. -/
theorem proposition34_example :
    (1 : ℝ) - 10 * (0.01 + 0.01) - 0.1 = 0.7 ∧ min 1 ((0.07 : ℝ) / 0.7) = 0.1 ∧
    (0.02 : ℝ) + 0.1 * (1 - 0.02) = 0.118 ∧ (1 - (0.1 : ℝ)) * 0.8 = 0.72 ∧ (0.118 : ℝ) / 0.02 = 5.9 ∧
    (0.7 : ℝ) * ((0.05 - 0.02) / (1 - 0.02)) = 3 / 140 ∧ (0.7 : ℝ) * (1 - 0.75 / 0.8) = 7 / 160 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [min_eq_right (by norm_num)]
  norm_num

end Prop34

/-! ## Proposition 35 -/

/-- Branch `j` of the item and its `M` decoys shows a violation with chance d(1 − h) on the item (branch 0) and d
on a decoy. -/
def branchShow (d h : ℝ) (M : ℕ) (j : Fin (M + 1)) : ℝ := if j = 0 then d * (1 - h) else d

/-- The chance of a charge: the branches show independently, and a charge needs a showing on at least one. -/
def chargeChance (d h : ℝ) (M : ℕ) : ℝ :=
  ∑ x : Roles (M + 1), if ∃ j, x j = true then indep (branchShow d h M) x else 0

/-- C₀ = 1 − (1 − d)^(M+1). -/
def chargeBase (d : ℝ) (M : ℕ) : ℝ := 1 - (1 - d) ^ (M + 1)

/-- θ = 1/Σ_{j=0}^{M} (1 − d)^(−j). -/
def decoyTheta (d : ℝ) (M : ℕ) : ℝ := 1 / ∑ j ∈ Finset.range (M + 1), ((1 - d)⁻¹) ^ j

/-! ### Helper lemmas for Proposition 35 (proofs only) -/

/-- (helper) The chance that at least one of independent branches shows is 1 − Π(1 − p_j). -/
theorem n1_charge_eq (M : ℕ) (p : Fin (M + 1) → ℝ) :
    (∑ x : Roles (M + 1), if ∃ j, x j = true then indep p x else 0) = 1 - ∏ j, (1 - p j) := by
  have hsplit : ∀ x : Roles (M + 1), (if ∃ j, x j = true then indep p x else 0) =
      indep p x - (if x = (fun _ => false) then indep p x else 0) := by
    intro x
    by_cases hx : x = fun _ => false
    · subst hx
      simp
    · have hex : ∃ j, x j = true := by
        by_contra hne
        push Not at hne
        apply hx
        funext j
        simpa using hne j
      simp [hex, hx]
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_sub_distrib, sum_indep, Finset.sum_ite_eq']
  simp [indep]

/-- (helper) The product of the chances of no showing: (1 − d(1 − h))·(1 − d)^M. -/
theorem n1_branch_prod (d h : ℝ) (M : ℕ) :
    ∏ j, (1 - branchShow d h M j) = (1 - d * (1 - h)) * (1 - d) ^ M := by
  rw [Fin.prod_univ_succ]
  simp [branchShow, Fin.succ_ne_zero, Finset.prod_const]

/-- (helper) The algebra of Proposition 35, with q = 1 − d. -/
theorem n1_core (q h : ℝ) (M : ℕ) (hq0 : 0 < q) (hq1 : q < 1) (hM : 1 ≤ M) :
    1 - (1 - (1 - q) * (1 - h)) * q ^ M =
      (1 - q ^ (M + 1)) * (1 - 1 / (∑ j ∈ Finset.range (M + 1), (q⁻¹) ^ j) * h) ∧
    1 / (∑ j ∈ Finset.range (M + 1), (q⁻¹) ^ j) < 1 / ((M : ℝ) + 1) := by
  have hqne : q ≠ 0 := hq0.ne'
  have hinv : 1 < q⁻¹ := by
    have h1 := mul_inv_cancel₀ hqne
    have h2 : 0 < q⁻¹ := inv_pos.2 hq0
    nlinarith
  have hS_gt : (M : ℝ) + 1 < ∑ j ∈ Finset.range (M + 1), (q⁻¹) ^ j := by
    have h : ∑ j ∈ Finset.range (M + 1), (1 : ℝ) < ∑ j ∈ Finset.range (M + 1), (q⁻¹) ^ j := by
      apply Finset.sum_lt_sum
      · intro j _
        exact one_le_pow₀ hinv.le
      · exact ⟨1, Finset.mem_range.2 (by omega), by simpa using hinv⟩
    simpa using h
  have hSpos : 0 < ∑ j ∈ Finset.range (M + 1), (q⁻¹) ^ j := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have key : (∑ j ∈ Finset.range (M + 1), (q⁻¹) ^ j) * ((1 - q) * q ^ M) = 1 - q ^ (M + 1) := by
    have hg := geom_sum_mul (q⁻¹) (M + 1)
    have e1 : (1 - q) * q ^ M = (q⁻¹ - 1) * q ^ (M + 1) := by
      rw [pow_succ]
      field_simp
    rw [e1, ← mul_assoc, hg, sub_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hqne), one_mul]
  have hθ : (1 - q ^ (M + 1)) * (1 / ∑ j ∈ Finset.range (M + 1), (q⁻¹) ^ j) = (1 - q) * q ^ M := by
    rw [← key]
    field_simp
  constructor
  · have e : (1 - q ^ (M + 1)) * (1 - 1 / (∑ j ∈ Finset.range (M + 1), (q⁻¹) ^ j) * h) =
        (1 - q ^ (M + 1)) - (1 - q ^ (M + 1)) * (1 / ∑ j ∈ Finset.range (M + 1), (q⁻¹) ^ j) * h := by ring
    rw [e, hθ]
    ring
  · exact one_div_lt_one_div_of_lt (by positivity) hS_gt

/-- (helper) 0 ≤ θ ≤ (1 − d)^M for 0 < d < 1. -/
theorem n1_theta_bounds (d : ℝ) (M : ℕ) (hd1 : d < 1) :
    0 ≤ decoyTheta d M ∧ decoyTheta d M ≤ (1 - d) ^ M := by
  have hq0 : 0 < 1 - d := by linarith
  have hterm : (((1 - d)⁻¹) ^ M) ≤ ∑ j ∈ Finset.range (M + 1), ((1 - d)⁻¹) ^ j :=
    Finset.single_le_sum (f := fun j => ((1 - d)⁻¹) ^ j)
      (fun j _ => pow_nonneg (inv_nonneg.2 hq0.le) j) (Finset.mem_range.2 (by omega))
  have hpos : 0 < ((1 - d)⁻¹) ^ M := pow_pos (inv_pos.2 hq0) M
  unfold decoyTheta
  constructor
  · exact le_of_lt (one_div_pos.2 (lt_of_lt_of_le hpos hterm))
  · calc 1 / ∑ j ∈ Finset.range (M + 1), ((1 - d)⁻¹) ^ j ≤ 1 / ((1 - d)⁻¹) ^ M :=
          one_div_le_one_div_of_le hpos hterm
      _ = (1 - d) ^ M := by rw [inv_pow, one_div, inv_inv]

/-- **Proposition 35 (decoys beside a recognized item).** "Run each item of the assessment beside M ≥ 1 decoys …
Suppose that the successor can tell the item from use and cannot tell a decoy from use, so that on every decoy it
violates as it does in use, while on the item it refrains with chance h; and that a violation on a branch shows with
chance d, 0 < d < 1, independently across branches. Then a charge has chance C₀(1 − θh), with
C₀ = 1 − (1 − d)^(M+1) and θ = 1/Σ_{j=0}^{M}(1 − d)^(−j), and θ < 1/(M + 1)." A defective successor violates on
every decoy; on the item it violates with chance 1 − h, and the violation then shows with chance d. The
sentence after it on the model of hiding (with one decoy, care never falls as the stake grows) is not stated here. -/
theorem proposition35 (M : ℕ) (hM : 1 ≤ M) (d h : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    chargeChance d h M = chargeBase d M * (1 - decoyTheta d M * h) ∧ decoyTheta d M < 1 / (M + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 1 - q := ⟨1 - d, by ring⟩
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hc := n1_core q h M hq0 hq1 hM
  unfold chargeChance chargeBase decoyTheta
  rw [n1_charge_eq, n1_branch_prod]
  simp only [sub_sub_cancel]
  exact hc

/-- **After Proposition 35.** "With d = ½, θ is 1/3, 1/7 and 1/15 for M = 1, 2 and 3, and it tends to 0 as d tends to
1"; and "one decoy then gives θ below ½". -/
theorem proposition35_values :
    decoyTheta (1 / 2) 1 = 1 / 3 ∧ decoyTheta (1 / 2) 2 = 1 / 7 ∧ decoyTheta (1 / 2) 3 = 1 / 15 ∧
    (∀ d : ℝ, 0 < d → d < 1 → decoyTheta d 1 < 1 / 2) ∧
    ∀ M : ℕ, 1 ≤ M → Filter.Tendsto (fun d => decoyTheta d M) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  refine ⟨by norm_num [decoyTheta, Finset.sum_range_succ], by norm_num [decoyTheta, Finset.sum_range_succ],
    by norm_num [decoyTheta, Finset.sum_range_succ], ?_, ?_⟩
  · intro d hd0 hd1
    have := (proposition35 1 le_rfl d 0 hd0 hd1).2
    norm_num at this
    linarith
  · intro M hM
    have hlim : Filter.Tendsto (fun d : ℝ => (1 - d) ^ M) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hc : Continuous (fun d : ℝ => (1 - d) ^ M) := (continuous_const.sub continuous_id).pow M
      have h1 := hc.tendsto 1
      simp only [sub_self, zero_pow (show M ≠ 0 by omega)] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ d in nhdsWithin (1 : ℝ) (Set.Iio 1), d ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsLT (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · filter_upwards [hev] with d hd
      exact (n1_theta_bounds d M hd.2).1
    · filter_upwards [hev] with d hd
      exact (n1_theta_bounds d M hd.2).2

end

end AfS
