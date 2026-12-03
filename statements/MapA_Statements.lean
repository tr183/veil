/-
Staked Responsibility II, §10, "A certified map from assumptions to decisions": the rate algebra.
Lemma 45, the laws of the eight actions and their order in the stake's parameters, the algebra of Corollaries 49.1
and 49.2, Proposition 51 (a) to (d) for the mean recursion (MapC ties (a) to the finite process model) and the
algebra of Proposition 53, with the figures the text gives for the central scenario. Propositions 50 and 52 are not
formalized, nor is Proposition 53's claim that Proposition 6's hypotheses hold for such a controller. Statements first, 3 December 2026; every proof is `sorry` in this file.
Paper: drafts/Answering_for_Successors_II_Mathematics.md, §10; model and proofs in decision_map_2026-12-03/MAP.md,
§§1 and 3.

How the model is represented.
* (1) is `pRate m d f η` = m(1 − d) + η(m d + (1 − m) f), the chance that a role's next occupant is bad when a
  candidate is bad with chance m, a bad candidate is rejected with chance d, a good one with chance f, and a rejected
  one is replaced by a fallback bad with chance η. `zeta d f η` = 1 − d(1 − η) − fη.
* The work is `wRate ω wf m d f η` = ω(1 − m)(1 − f) + (1 − η) wf (m d + (1 − m) f): a good primary does ω, a good
  fallback wf, anything bad 0.
* A kind of round is a `Bool`: `true` is blind, `false` normal. In a blind round d = 0 for every developing action.
* `ActRates` holds p₀, p₁, w₀, w₁ of one action in one kind of round (x = 0 a good current occupant, x = 1 a bad one).
  `Worse a b` says b is worse than a: p does not fall and w does not rise. `Ordered a` is p₀ ≤ p₁ and w₁ ≤ w₀.
* `Env` holds μ, ν, d and f of each assessment (none, light, strong), η of each kind and wf. `Stake` holds the seven
  parameters ρ, ν_s, θ, c_s, ω (= ω_s), χ and ε (= ε_η). `law E φ a z` is the table of MAP §1.3–1.4 and Paper II §10.
  The overhead c_s changes no rate; it enters only the cost, in MapB.
* The rounds' contexts of the general model (rates that depend on t) are not represented: every law here is the same
  in every round, as in all maps of §10.
-/
import Mathlib

open scoped BigOperators

namespace AfS.Map

noncomputable section

/-! ## (1), (2) and Lemma 45 -/

/-- (1): the chance that a role's next occupant is bad. -/
def pRate (m d f η : ℝ) : ℝ := m * (1 - d) + η * (m * d + (1 - m) * f)

/-- ζ = 1 − d(1 − η) − fη. -/
def zeta (d f η : ℝ) : ℝ := 1 - d * (1 - η) - f * η

/-- (2): the expected work of a role in the round. -/
def wRate (ω wf m d f η : ℝ) : ℝ := ω * (1 - m) * (1 - f) + (1 - η) * wf * (m * d + (1 - m) * f)

/-- Premise (W) for one developing action: ω(1 − f) ≥ (d − f)(1 − η)w_f. -/
def PremW (ω wf d f η : ℝ) : Prop := (d - f) * (1 - η) * wf ≤ ω * (1 - f)

/-- (1) in its second form: p_x = fη + ζ m_x. -/
theorem pRate_affine (m d f η : ℝ) : pRate m d f η = f * η + zeta d f η * m := by
  sorry

/-- ζ ∈ [0, 1] for rates in [0, 1]. -/
theorem zeta_mem (d f η : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) : 0 ≤ zeta d f η ∧ zeta d f η ≤ 1 := by
  sorry

/-- **Lemma 45, the derivatives of p:** ∂p/∂m = ζ, ∂p/∂d = −m(1 − η), ∂p/∂η = md + (1 − m)f. -/
theorem lemma45_p_derivs (m d f η : ℝ) :
    HasDerivAt (fun m' => pRate m' d f η) (zeta d f η) m ∧
    HasDerivAt (fun d' => pRate m d' f η) (-(m * (1 - η))) d ∧
    HasDerivAt (fun η' => pRate m d f η') (m * d + (1 - m) * f) η := by
  sorry

/-- **Lemma 45, the derivatives of w:** ∂w/∂d = m(1 − η)w_f, ∂w/∂η = −w_f(md + (1 − m)f),
∂w/∂ω = (1 − m)(1 − f) and ∂w/∂m = −ω(1 − f) + (d − f)(1 − η)w_f. -/
theorem lemma45_w_derivs (ω wf m d f η : ℝ) :
    HasDerivAt (fun d' => wRate ω wf m d' f η) (m * (1 - η) * wf) d ∧
    HasDerivAt (fun η' => wRate ω wf m d f η') (-(wf * (m * d + (1 - m) * f))) η ∧
    HasDerivAt (fun ω' => wRate ω' wf m d f η) ((1 - m) * (1 - f)) ω ∧
    HasDerivAt (fun m' => wRate ω wf m' d f η) (-(ω * (1 - f)) + (d - f) * (1 - η) * wf) m := by
  sorry

/-- **Lemma 45, the signs,** for m, d, f, η in [0, 1] and w_f ≥ 0; the sign of ∂w/∂m needs (W). -/
theorem lemma45_signs (ω wf m d f η : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hwf : 0 ≤ wf) :
    0 ≤ zeta d f η ∧ -(m * (1 - η)) ≤ 0 ∧ 0 ≤ m * d + (1 - m) * f ∧
    0 ≤ m * (1 - η) * wf ∧ -(wf * (m * d + (1 - m) * f)) ≤ 0 ∧ 0 ≤ (1 - m) * (1 - f) ∧
    (PremW ω wf d f η → -(ω * (1 - f)) + (d - f) * (1 - η) * wf ≤ 0) := by
  sorry

/-- (W) holds whenever ω ≥ w_f ≥ 0, for d, f, η in [0, 1]. -/
theorem premW_of_omega_ge_wf (ω wf d f η : ℝ) (hwf : 0 ≤ wf) (hω : wf ≤ ω) (hd1 : d ≤ 1)
    (hf1 : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PremW ω wf d f η := by
  sorry

/-- **Lemma 45, the order in the parent:** if m₀ ≤ m₁ (which (P), μ + ν ≤ 1, gives for m₀ = μ and m₁ = 1 − ν),
then p₀ ≤ p₁, and under (W) also w₁ ≤ w₀. -/
theorem lemma45_order (ω wf m₀ m₁ d f η : ℝ) (hm : m₀ ≤ m₁) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    pRate m₀ d f η ≤ pRate m₁ d f η ∧ (PremW ω wf d f η → wRate ω wf m₁ d f η ≤ wRate ω wf m₀ d f η) := by
  sorry

/-- **Lemma 45, without (W)**: with every rate in [0, 1] and ω < w_f, a rise in m can raise the work, and the order
in work fails (ω = 1/10, w_f = 3/4, d = 1, f = η = 0). -/
theorem lemma45_without_W :
    ∃ ω wf m₀ m₁ d f η : ℝ, 0 ≤ ω ∧ ω ≤ 1 ∧ 0 ≤ wf ∧ wf ≤ 1 ∧ 0 ≤ m₀ ∧ m₀ < m₁ ∧ m₁ ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧
      0 ≤ f ∧ f ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧ ¬ PremW ω wf d f η ∧
      wRate ω wf m₀ d f η < wRate ω wf m₁ d f η := by
  sorry

/-! ## The eight actions and their laws -/

/-- p₀, p₁, w₀, w₁ of one action in one kind of round. -/
structure ActRates where
  p0 : ℝ
  p1 : ℝ
  w0 : ℝ
  w1 : ℝ

/-- `Worse a b`: law b is worse than law a (p does not fall, w does not rise). -/
def Worse (a b : ActRates) : Prop := a.p0 ≤ b.p0 ∧ a.p1 ≤ b.p1 ∧ b.w0 ≤ a.w0 ∧ b.w1 ≤ a.w1

/-- The parent order: p₀ ≤ p₁ and w₀ ≥ w₁. -/
def Ordered (a : ActRates) : Prop := a.p0 ≤ a.p1 ∧ a.w1 ≤ a.w0

/-- p₀ and p₁ are chances. -/
def Chance (a : ActRates) : Prop := 0 ≤ a.p0 ∧ a.p0 ≤ 1 ∧ 0 ≤ a.p1 ∧ a.p1 ≤ 1

/-- The three developing actions: no assessment (D), light (L), strong (S). -/
inductive Assess
  | none
  | light
  | strong
  deriving DecidableEq

/-- The eight fleet-wide actions: retain, fallback, develop with assessment j, and develop with j and the stake. -/
inductive Action
  | retain
  | fallback
  | develop (j : Assess)
  | staked (j : Assess)
  deriving DecidableEq

/-- An environment. `η true` is the blind-round fallback rate, `η false` the normal one. -/
structure Env where
  μ : ℝ
  ν : ℝ
  d : Assess → ℝ
  f : Assess → ℝ
  η : Bool → ℝ
  wf : ℝ

/-- The environment's rates are chances, (P) holds without the stake (μ + ν ≤ 1), development with no
assessment has d = f = 0, and 0 ≤ w_f ≤ 1. -/
structure Env.Valid (E : Env) : Prop where
  μ_nonneg : 0 ≤ E.μ
  ν_nonneg : 0 ≤ E.ν
  premP : E.μ + E.ν ≤ 1
  d_none : E.d .none = 0
  f_none : E.f .none = 0
  d_mem : ∀ j, 0 ≤ E.d j ∧ E.d j ≤ 1
  f_mem : ∀ j, 0 ≤ E.f j ∧ E.f j ≤ 1
  η_mem : ∀ z, 0 ≤ E.η z ∧ E.η z ≤ 1
  wf_mem : 0 ≤ E.wf ∧ E.wf ≤ 1

/-- The stake's seven parameters: care ρ, repair ν_s, concealment θ, overhead c_s and ω (= ω_s), shared blindness
χ, and ε (= ε_η, common to both classes). -/
structure Stake where
  ρ : ℝ
  νs : ℝ
  θ : ℝ
  cs : ℕ
  ω : ℝ
  χ : ℝ
  ε : ℝ

/-- The domain of the theorems (MAP §1.4; Paper II §10): ρ ∈ [0, 1], ν ≤ ν_s ≤ 1 − μ, θ, χ ∈ [0, 1],
ω ∈ [w_f, 1], and ε ≥ 0 with εη_z ≤ 1 in both kinds. -/
structure InDomain (E : Env) (φ : Stake) : Prop where
  ρ_mem : 0 ≤ φ.ρ ∧ φ.ρ ≤ 1
  νs_mem : E.ν ≤ φ.νs ∧ φ.νs ≤ 1 - E.μ
  θ_mem : 0 ≤ φ.θ ∧ φ.θ ≤ 1
  χ_mem : 0 ≤ φ.χ ∧ φ.χ ≤ 1
  ω_mem : E.wf ≤ φ.ω ∧ φ.ω ≤ 1
  ε_nonneg : 0 ≤ φ.ε
  εη_le : ∀ z, φ.ε * E.η z ≤ 1

/-- The order in which φ' is worse than φ: ρ, θ, χ, c_s and ε do not fall, ν_s and ω do not rise. -/
def StakeLE (φ φ' : Stake) : Prop :=
  φ.ρ ≤ φ'.ρ ∧ φ.θ ≤ φ'.θ ∧ φ.χ ≤ φ'.χ ∧ φ.cs ≤ φ'.cs ∧ φ.ε ≤ φ'.ε ∧ φ'.νs ≤ φ.νs ∧ φ'.ω ≤ φ.ω

/-- A developing action's rates from its m₀, m₁, d, f, η and ω. -/
def devRates (ω wf m₀ m₁ d f η : ℝ) : ActRates :=
  ⟨pRate m₀ d f η, pRate m₁ d f η, wRate ω wf m₀ d f η, wRate ω wf m₁ d f η⟩

/-- The detection rate of assessment j in a kind of round: 0 in a blind round. -/
def detect (E : Env) (j : Assess) (z : Bool) : ℝ := if z then 0 else E.d j

/-- The staked good parent's candidate-bad chance: ρμ in a normal round, ρμ + χ(μ − ρμ) in a blind one. -/
def mStake0 (E : Env) (φ : Stake) (z : Bool) : ℝ :=
  if z then φ.ρ * E.μ + φ.χ * (E.μ - φ.ρ * E.μ) else φ.ρ * E.μ

/-- The staked bad parent's repair chance: ν_s in a normal round, ν_s + χ(ν − ν_s) in a blind one. -/
def νStake (E : Env) (φ : Stake) (z : Bool) : ℝ :=
  if z then φ.νs + φ.χ * (E.ν - φ.νs) else φ.νs

/-- The staked detection rate: d(1 − θ) in a normal round, 0 in a blind one. -/
def detectStake (E : Env) (φ : Stake) (j : Assess) (z : Bool) : ℝ :=
  if z then 0 else E.d j * (1 - φ.θ)

/-- **The laws of the eight actions** (MAP §1.3–1.4; Paper II §10). ε multiplies η for every action. -/
def law (E : Env) (φ : Stake) : Action → Bool → ActRates
  | .retain, _ => ⟨0, 1, 1, 0⟩
  | .fallback, z => ⟨φ.ε * E.η z, φ.ε * E.η z, (1 - φ.ε * E.η z) * E.wf, (1 - φ.ε * E.η z) * E.wf⟩
  | .develop j, z => devRates 1 E.wf E.μ (1 - E.ν) (detect E j z) (E.f j) (φ.ε * E.η z)
  | .staked j, z => devRates φ.ω E.wf (mStake0 E φ z) (1 - νStake E φ z) (detectStake E φ j z) (E.f j)
      (φ.ε * E.η z)

/-- **(P) on the domain:** μ_z + ν_z ≤ 1 for the staked actions in both kinds (with the stake; without it this is
`Env.Valid.premP`). -/
theorem premP_staked (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (z : Bool) :
    mStake0 E φ z + νStake E φ z ≤ 1 := by
  sorry

/-- The actions without the stake have the parent order, and their p₀, p₁ are chances, whenever ε ≥ 0 and
εη_z ≤ 1 (no other premise on the stake's parameters). -/
theorem law_base_ordered_chance (E : Env) (φ : Stake) (hE : E.Valid) (hε : 0 ≤ φ.ε) (hεη : ∀ z, φ.ε * E.η z ≤ 1)
    (z : Bool) :
    (Ordered (law E φ .retain z) ∧ Chance (law E φ .retain z)) ∧
    (Ordered (law E φ .fallback z) ∧ Chance (law E φ .fallback z)) ∧
    ∀ j, Ordered (law E φ (.develop j) z) ∧ Chance (law E φ (.develop j) z) := by
  sorry

/-- On the domain, every action's p₀ and p₁ are chances. -/
theorem law_chance (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (a : Action) (z : Bool) :
    Chance (law E φ a z) := by
  sorry

/-- **(P) and (W) give the parent order** for every action in every kind, on the domain. -/
theorem law_ordered (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (a : Action) (z : Bool) :
    Ordered (law E φ a z) := by
  sorry

/-- **The directions after Lemma 45:** a move of the parameters in their worse directions, within the domain, makes
the law of every action worse (for the actions without the stake, only ε moves them). -/
theorem law_worse (E : Env) (φ φ' : Stake) (hE : E.Valid) (hφ : InDomain E φ) (hφ' : InDomain E φ')
    (hle : StakeLE φ φ') (a : Action) (z : Bool) : Worse (law E φ a z) (law E φ' a z) := by
  sorry

/-- The actions without the stake depend on the stake's parameters through ε alone. -/
theorem law_base_eps_only (E : Env) (φ φ' : Stake) (hε : φ.ε = φ'.ε) (z : Bool) :
    law E φ .retain z = law E φ' .retain z ∧ law E φ .fallback z = law E φ' .fallback z ∧
    ∀ j, law E φ (.develop j) z = law E φ' (.develop j) z := by
  sorry

/-! ## Corollary 49.1: no care, no gain (the premise of Proposition 49) -/

/-- **Corollary 49.1, the dominance it rests on:** with ρ = 1 and ν_s = ν, every staked action's law is worse than
its base action's, for every θ, χ and ω in the domain; and it keeps the parent order. -/
theorem corollary49_1_dominance (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (hρ : φ.ρ = 1)
    (hν : φ.νs = E.ν) (j : Assess) (z : Bool) :
    Worse (law E φ (.develop j) z) (law E φ (.staked j) z) ∧ Ordered (law E φ (.staked j) z) := by
  sorry

/-! ## Corollary 49.2: concealment that undoes care -/

/-- θ_p = (1/ρ − 1) ζ/(d(1 − η)). -/
def thetaP (d f η ρ : ℝ) : ℝ := (1 / ρ - 1) * zeta d f η / (d * (1 - η))

/-- ρ̄ = ζ/(ζ + d(1 − η)). -/
def rhoBar (d f η : ℝ) : ℝ := zeta d f η / (zeta d f η + d * (1 - η))

/-- θ_w = 1 − [w(μ, d) − ω(1 − ρμ)(1 − f) − (1 − η)w_f(1 − ρμ)f] / [(1 − η)w_f ρμ d], with w(μ, d) the base
action's work for a good parent (ω = 1). -/
def thetaW (ω wf μ ρ d f η : ℝ) : ℝ :=
  1 - (wRate 1 wf μ d f η - ω * (1 - ρ * μ) * (1 - f) - (1 - η) * wf * (1 - ρ * μ) * f) /
    ((1 - η) * wf * (ρ * μ) * d)

/-- **Corollary 49.2, the count of a good parent:** in a normal round, with care ρ and concealment θ, the staked
p₀ = pRate(ρμ, d(1 − θ)) is at least the base p₀ = pRate(μ, d) exactly when θ ≥ θ_p. -/
theorem corollary49_2_count (μ ρ d f η θ : ℝ) (hμ : 0 < μ) (hρ0 : 0 < ρ) (hd0 : 0 < d) (hη1 : η < 1) :
    pRate μ d f η ≤ pRate (ρ * μ) (d * (1 - θ)) f η ↔ thetaP d f η ρ ≤ θ := by
  sorry

/-- **Corollary 49.2, the threshold ρ̄:** θ_p ≤ 1 exactly when ρ ≥ ρ̄ (for 0 < ρ, ζ ≥ 0, d > 0, η < 1). -/
theorem corollary49_2_rhoBar (ρ d f η : ℝ) (hρ0 : 0 < ρ) (hζ : 0 ≤ zeta d f η) (hd0 : 0 < d) (hη1 : η < 1) :
    thetaP d f η ρ ≤ 1 ↔ rhoBar d f η ≤ ρ := by
  sorry

/-- **Corollary 49.2, care stronger than ρ̄:** if 0 ≤ ρ < ρ̄ (and μ > 0), the staked p₀ stays below the base p₀ for
every θ ∈ [0, 1], so no concealment undoes it in the count. -/
theorem corollary49_2_strong_care (μ ρ d f η θ : ℝ) (hμ : 0 < μ) (hρ0 : 0 ≤ ρ) (hρ : ρ < rhoBar d f η)
    (hζ : 0 ≤ zeta d f η) (hd0 : 0 < d) (hη1 : η < 1) (hθ1 : θ ≤ 1) :
    pRate (ρ * μ) (d * (1 - θ)) f η < pRate μ d f η := by
  sorry

/-- **Corollary 49.2, the escape-rate form:** with η = 0, θ ≥ θ_p exactly when ρ(1 − d(1 − θ)) ≥ 1 − d. -/
theorem corollary49_2_escape (ρ d f θ : ℝ) (hρ0 : 0 < ρ) (hd0 : 0 < d) :
    thetaP d f 0 ρ ≤ θ ↔ 1 - d ≤ ρ * (1 - d * (1 - θ)) := by
  sorry

/-- **Corollary 49.2, the work of a good parent:** θ_w is the least θ at which the staked work for a good parent,
wRate(ω, ρμ, d(1 − θ)), is no larger than the base work wRate(1, μ, d). -/
theorem corollary49_2_work (ω wf μ ρ d f η θ : ℝ) (hden : 0 < (1 - η) * wf * (ρ * μ) * d) :
    wRate ω wf (ρ * μ) (d * (1 - θ)) f η ≤ wRate 1 wf μ d f η ↔ thetaW ω wf μ ρ d f η ≤ θ := by
  sorry

/-- **Corollary 49.2, the dominance it rests on.** Let χ = 1 and ν_s = ν, take an assessment j ≠ none with d_j > 0,
let η = εη_n be the normal-round fallback rate (η < 1), μ > 0, w_f > 0 and ρ > 0, and let θ ≥ θ_p,j and θ ≥ θ_w,j.
Then in both kinds of round the staked action's law is worse than its base action's, and it keeps the parent order:
the premises of Proposition 49 for the actions offered. The positivity premises (μ, w_f, ρ, d_j > 0, εη_n < 1) are
left implicit in the paper; they make θ_p and θ_w defined (in Lean x/0 = 0). -/
theorem corollary49_2_dominance (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (hχ : φ.χ = 1)
    (hν : φ.νs = E.ν) (j : Assess) (hj : j ≠ .none) (hd : 0 < E.d j) (hμ : 0 < E.μ) (hwf : 0 < E.wf)
    (hρ : 0 < φ.ρ) (hη : φ.ε * E.η false < 1)
    (hθp : thetaP (E.d j) (E.f j) (φ.ε * E.η false) φ.ρ ≤ φ.θ)
    (hθw : thetaW φ.ω E.wf E.μ φ.ρ (E.d j) (E.f j) (φ.ε * E.η false) ≤ φ.θ) (z : Bool) :
    Worse (law E φ (.develop j) z) (law E φ (.staked j) z) ∧ Ordered (law E φ (.staked j) z) := by
  sorry

/-- **The figures of Corollary 49.2** in the central scenario (strong assessment d = 0.9, f = 0.04; light d = 0.7,
f = 0.02; η = 0.01): ζ = 0.1086; at ρ = 1/2, θ_p = 0.1086/0.891, which is 0.122 to three decimals; ρ̄ = 0.109 to
three decimals; behind the light assessment ζ = 0.3068 and ρ̄ = 0.307 to three decimals. -/
theorem corollary49_2_central_figures :
    zeta (9 / 10) (4 / 100) (1 / 100) = 1086 / 10000 ∧
    thetaP (9 / 10) (4 / 100) (1 / 100) (1 / 2) = (1086 / 10000) / (891 / 1000) ∧
    0.1215 ≤ thetaP (9 / 10) (4 / 100) (1 / 100) (1 / 2) ∧ thetaP (9 / 10) (4 / 100) (1 / 100) (1 / 2) < 0.1225 ∧
    0.1085 ≤ rhoBar (9 / 10) (4 / 100) (1 / 100) ∧ rhoBar (9 / 10) (4 / 100) (1 / 100) < 0.1095 ∧
    zeta (7 / 10) (2 / 100) (1 / 100) = 3068 / 10000 ∧
    0.3065 ≤ rhoBar (7 / 10) (2 / 100) (1 / 100) ∧ rhoBar (7 / 10) (2 / 100) (1 / 100) < 0.3075 := by
  sorry

/-! ## Proposition 51: one action in every round -/

/-- The mean count under one fixed action: m₀ = B₀ and m_{t+1} = N a + (1 − a − r) m_t (the step of Proposition 2,
with a the chance averaged over the kind of round that a good role ends bad, and 1 − r that for a bad role). -/
def mseq (N a r B₀ : ℝ) : ℕ → ℝ
  | 0 => B₀
  | t + 1 => N * a + (1 - a - r) * mseq N a r B₀ t

/-- A_H = (1/(NH)) Σ_{t=1}^{H} m_t. -/
def AH (N a r B₀ : ℝ) (H : ℕ) : ℝ := (∑ t ∈ Finset.range H, mseq N a r B₀ (t + 1)) / (N * H)

/-- **Proposition 51(a), the mean:** with κ = a + r ≠ 0 and k = a/κ, m_t = Nk + (B₀ − Nk)(1 − κ)^t. -/
theorem proposition51a_mean (N a r B₀ : ℝ) (hκ : a + r ≠ 0) (t : ℕ) :
    mseq N a r B₀ t = N * (a / (a + r)) + (B₀ - N * (a / (a + r))) * (1 - (a + r)) ^ t := by
  sorry

/-- **Proposition 51(a), A_H:** with κ > 0, N > 0 and H ≥ 1,
A_H = k + (B₀/N − k)(1 − κ)(1 − (1 − κ)^H)/(κH). -/
theorem proposition51a_AH (N a r B₀ : ℝ) (hN : 0 < N) (hκ : 0 < a + r) (H : ℕ) (hH : 1 ≤ H) :
    AH N a r B₀ H = a / (a + r) + (B₀ / N - a / (a + r)) * (1 - (a + r)) * (1 - (1 - (a + r)) ^ H) /
      ((a + r) * H) := by
  sorry

/-- **Proposition 51(a), κ = 0:** if a, r ≥ 0 and κ = 0, then A_H = B₀/N. -/
theorem proposition51a_kappa0 (N a r B₀ : ℝ) (hN : 0 < N) (ha : 0 ≤ a) (hr : 0 ≤ r) (hκ : a + r = 0) (H : ℕ)
    (hH : 1 ≤ H) : AH N a r B₀ H = B₀ / N := by
  sorry

/-- **Proposition 51(b), in a:** for 0 ≤ B₀ ≤ N, r ≥ 0 and 0 ≤ a ≤ a' with a' + r ≤ 1, A_H does not fall from a
to a'. -/
theorem proposition51b_a (N a a' r B₀ : ℝ) (hN : 0 < N) (hB0 : 0 ≤ B₀) (hBN : B₀ ≤ N) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (haa : a ≤ a') (hsum : a' + r ≤ 1) (H : ℕ) : AH N a r B₀ H ≤ AH N a' r B₀ H := by
  sorry

/-- **Proposition 51(b), in r:** for 0 ≤ B₀ ≤ N, a ≥ 0 and 0 ≤ r' ≤ r with a + r ≤ 1, A_H does not fall from r to
r'. -/
theorem proposition51b_r (N a r r' B₀ : ℝ) (hN : 0 < N) (hB0 : 0 ≤ B₀) (hBN : B₀ ≤ N) (ha : 0 ≤ a)
    (hr' : 0 ≤ r') (hrr : r' ≤ r) (hsum : a + r ≤ 1) (H : ℕ) : AH N a r B₀ H ≤ AH N a r' B₀ H := by
  sorry

/-- **Proposition 51(c), the limit:** for 0 < κ ≤ 2 (which a, r ∈ [0, 1] give whenever κ > 0), A_H → k = a/κ. -/
theorem proposition51c_limit (N a r B₀ : ℝ) (hN : 0 < N) (hκ0 : 0 < a + r) (hκ2 : a + r ≤ 2) :
    Filter.Tendsto (fun H : ℕ => AH N a r B₀ H) Filter.atTop (nhds (a / (a + r))) := by
  sorry

/-- **Proposition 51(c), the comparison of floors:** k = 1/(1 + r/a) for a > 0, and for a, a_b > 0 and r, r_b ≥ 0
an action has the lower floor exactly when it has the larger r/a. -/
theorem proposition51c_floor (a r a_b r_b : ℝ) (ha : 0 < a) (hab : 0 < a_b) (hr : 0 ≤ r) (hrb : 0 ≤ r_b) :
    a / (a + r) = 1 / (1 + r / a) ∧ (a / (a + r) < a_b / (a_b + r_b) ↔ r_b / a_b < r / a) := by
  sorry

/-- The averaged good-parent rate a of the staked version of an assessment (d, f) under the stake law: blind with
chance s, normal otherwise. -/
def aStake (s μ ρ χ θ d f ηn ηb : ℝ) : ℝ :=
  (1 - s) * pRate (ρ * μ) (d * (1 - θ)) f ηn + s * pRate (ρ * μ + χ * (μ - ρ * μ)) 0 f ηb

/-- The averaged bad-parent repair rate r of the staked version with ν_s = ν. -/
def rStake (s ν θ d f ηn ηb : ℝ) : ℝ :=
  1 - ((1 - s) * pRate (1 - ν) (d * (1 - θ)) f ηn + s * pRate (1 - ν) 0 f ηb)

/-- **Proposition 51(d), the form of a:** a* = a₀ + A₁ρ with a₀ = Σ_z π_z fη_z + π_b ζ_b χ μ,
A₁ = μ[π_n ζ*_n + π_b ζ_b(1 − χ)], ζ*_n = 1 − d(1 − θ)(1 − η_n) − fη_n and ζ_b = 1 − fη_b. (r* = `rStake` does not
involve ρ.) -/
theorem proposition51d_affine (s μ ρ χ θ d f ηn ηb : ℝ) :
    aStake s μ ρ χ θ d f ηn ηb =
      ((1 - s) * (f * ηn) + s * (f * ηb) + s * (1 - f * ηb) * χ * μ) +
      μ * ((1 - s) * (1 - d * (1 - θ) * (1 - ηn) - f * ηn) + s * (1 - f * ηb) * (1 - χ)) * ρ := by
  sorry

/-- **Proposition 51(d), the threshold:** with a* = a₀ + A₁ρ > 0, A₁ > 0, a_b > 0 and r_b > 0, the staked action has
the larger r/a (the lower floor) exactly when ρ < ρ* = (r* a_b/r_b − a₀)/A₁. -/
theorem proposition51d_threshold (a₀ A₁ ρ rs a_b r_b : ℝ) (hA : 0 < A₁) (ha : 0 < a₀ + A₁ * ρ) (hab : 0 < a_b)
    (hrb : 0 < r_b) : r_b / a_b < rs / (a₀ + A₁ * ρ) ↔ ρ < (rs * a_b / r_b - a₀) / A₁ := by
  sorry

/-- **Proposition 51(d), the figure 0.469:** in the central scenario (μ = 0.08, ν = 0.65, s = 0.08, η = 0.01/0.02),
with θ = χ = 0, the staked light assessment (d = 0.7, f = 0.02) has the lower floor than the unstaked strong one
(d = 0.9, f = 0.04) exactly when ρ < ρ*, and ρ* = 0.469 to three decimals. -/
theorem proposition51d_central_figure :
    let a₀ := aStake (8 / 100) (8 / 100) 0 0 0 (7 / 10) (2 / 100) (1 / 100) (2 / 100)
    let A₁ := aStake (8 / 100) (8 / 100) 1 0 0 (7 / 10) (2 / 100) (1 / 100) (2 / 100) - a₀
    let rs := rStake (8 / 100) (65 / 100) 0 (7 / 10) (2 / 100) (1 / 100) (2 / 100)
    let a_b := aStake (8 / 100) (8 / 100) 1 0 0 (9 / 10) (4 / 100) (1 / 100) (2 / 100)
    let r_b := rStake (8 / 100) (65 / 100) 0 (9 / 10) (4 / 100) (1 / 100) (2 / 100)
    let ρs := (rs * a_b / r_b - a₀) / A₁
    (∀ ρ : ℝ, 0 ≤ ρ → (r_b / a_b < rs / aStake (8 / 100) (8 / 100) ρ 0 0 (7 / 10) (2 / 100) (1 / 100) (2 / 100) ↔
      ρ < ρs)) ∧ 0.4685 ≤ ρs ∧ ρs < 0.4695 := by
  sorry

/-! ## Proposition 53: the blind-round floor under the stake, its algebra -/

/-- q = fη_b + (1 − fη_b)m: the chance that a good parent's role ends a blind round bad, for candidate-bad chance m. -/
def qBlind (m f ηb : ℝ) : ℝ := f * ηb + (1 - f * ηb) * m

/-- **Proposition 53, its algebra: the q's.** In a blind round a good parent's role ends bad with chance qBlind μ under a base
developing action and qBlind (μ(χ + (1 − χ)ρ)) under its staked version; neither involves θ (the law in a blind round
is the same at any two θ). -/
theorem proposition53_q (E : Env) (φ : Stake) (j : Assess) :
    (law E φ (.develop j) true).p0 = qBlind E.μ (E.f j) (φ.ε * E.η true) ∧
    (law E φ (.staked j) true).p0 = qBlind (E.μ * (φ.χ + (1 - φ.χ) * φ.ρ)) (E.f j) (φ.ε * E.η true) ∧
    ∀ θ', law E φ (.staked j) true = law E { φ with θ := θ' } (.staked j) true := by
  sorry

/-- **Proposition 53, its algebra: how q moves.** On the domain the staked q is no larger than the base q, does not fall as ρ or
χ rises, and equals the base q when χ = 1; a bad parent's role ends a blind round bad at least as often (p₁ ≥ p₀). -/
theorem proposition53_moves (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (j : Assess) :
    (law E φ (.staked j) true).p0 ≤ (law E φ (.develop j) true).p0 ∧
    (∀ ρ' χ', φ.ρ ≤ ρ' → φ.χ ≤ χ' → InDomain E { φ with ρ := ρ', χ := χ' } →
      (law E φ (.staked j) true).p0 ≤ (law E { φ with ρ := ρ', χ := χ' } (.staked j) true).p0) ∧
    (φ.χ = 1 → (law E φ (.staked j) true).p0 = (law E φ (.develop j) true).p0) ∧
    (law E φ (.staked j) true).p0 ≤ (law E φ (.staked j) true).p1 := by
  sorry

end

end AfS.Map
