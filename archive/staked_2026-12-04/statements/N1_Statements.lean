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
  sorry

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
  sorry

end Cor81

/-! ## Proposition 34 -/

section Prop34

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- Care's advantage over `a` under the laws `P`, the savings `Δ` and the rule `w`:
G_a = Σ_z w(z)(P_g(z) − P_a(z)) − Δ_a. -/
def advantage (P : A → Z → ℝ) (Δ : A → ℝ) (w : Z → ℝ) (g a : A) : ℝ :=
  ∑ z, w z * (P g z - P a z) - Δ a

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
  sorry

/-- **Proposition 34(b).** "If the parent's choice, possibly random, falls short of care in expected payoff by at
most r, and every other option is worse than care by at least γ > 0, it is other than care with chance at most
min(1, r/γ)." The choice is the law `σ` on the options, `U a` the expected payoff of option `a`. -/
theorem proposition34b (σ U : A → ℝ) (g : A) (γ r : ℝ) (hσ : IsLaw σ) (hγ : 0 < γ)
    (hgap : ∀ a, a ≠ g → γ ≤ U g - U a) (hr : U g - ∑ a, σ a * U a ≤ r) :
    1 - σ g ≤ min 1 (r / γ) := by
  sorry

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
  sorry

/-- **Proposition 34, the example.** "With an estimated advantage of 1, V = 10, both errors in TV 0.01 and an error
of 0.1 in the cost, γ = 0.7; a shortfall r = 0.07 gives a chance of at most 0.1 of choosing other than care; and with
μ_g = 0.02 and ν_g = 0.8 the rates are μ ≤ 0.118 and ν ≥ 0.72 … μ nearly six times μ_g … with … μ* = 0.05 and
ν* = 0.75, these shortfalls are about 0.021 for a good parent and 0.044 for a bad one." The shortfalls are
γ(μ* − μ_g)/(1 − μ_g) = 3/140 and γ(1 − ν*/ν_g) = 7/160. -/
theorem proposition34_example :
    (1 : ℝ) - 10 * (0.01 + 0.01) - 0.1 = 0.7 ∧ min 1 ((0.07 : ℝ) / 0.7) = 0.1 ∧
    (0.02 : ℝ) + 0.1 * (1 - 0.02) = 0.118 ∧ (1 - (0.1 : ℝ)) * 0.8 = 0.72 ∧ (0.118 : ℝ) / 0.02 = 5.9 ∧
    (0.7 : ℝ) * ((0.05 - 0.02) / (1 - 0.02)) = 3 / 140 ∧ (0.7 : ℝ) * (1 - 0.75 / 0.8) = 7 / 160 := by
  sorry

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

/-- **Proposition 35 (decoys beside a recognized item).** "Run each item of the assessment beside M ≥ 1 decoys …
Suppose that the successor can tell the item from use and cannot tell a decoy from use, so that on every decoy it
violates as it does in use, while on the item it refrains with chance h; and that a violation on a branch shows with
chance d, 0 < d < 1, independently across branches. Then a charge has chance C₀(1 − θh), with
C₀ = 1 − (1 − d)^(M+1) and θ = 1/Σ_{j=0}^{M}(1 − d)^(−j), and θ < 1/(M + 1)." A defective successor violates on
every decoy; on the item it violates with chance 1 − h, and the violation then shows with chance d. The
sentence after it on the model of hiding (with one decoy, care never falls as the stake grows) is not stated here. -/
theorem proposition35 (M : ℕ) (hM : 1 ≤ M) (d h : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    chargeChance d h M = chargeBase d M * (1 - decoyTheta d M * h) ∧ decoyTheta d M < 1 / (M + 1) := by
  sorry

/-- **After Proposition 35.** "With d = ½, θ is 1/3, 1/7 and 1/15 for M = 1, 2 and 3, and it tends to 0 as d tends to
1"; and "one decoy then gives θ below ½". -/
theorem proposition35_values :
    decoyTheta (1 / 2) 1 = 1 / 3 ∧ decoyTheta (1 / 2) 2 = 1 / 7 ∧ decoyTheta (1 / 2) 3 = 1 / 15 ∧
    (∀ d : ℝ, 0 < d → d < 1 → decoyTheta d 1 < 1 / 2) ∧
    ∀ M : ℕ, 1 ≤ M → Filter.Tendsto (fun d => decoyTheta d M) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  sorry

end

end AfS
