/-
Staked Responsibility II, §10, "A certified map from assumptions to decisions": the rate algebra.
Lemma 45, the laws of the eight actions and their order in the stake's parameters, the algebra of Corollaries 49.1
and 49.2, Proposition 51 (a) to (d) for the mean recursion (MapC ties (a) to the finite process model) and the
algebra of Proposition 53, with the figures the text gives for the central scenario. Propositions 50 and 52 are not
formalized, nor is Proposition 53's claim that Proposition 6's hypotheses hold for such a controller. Statements first, 3 December 2026; this file holds the proofs, after each statement.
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
  unfold pRate zeta; ring

/-- ζ ∈ [0, 1] for rates in [0, 1]. -/
theorem zeta_mem (d f η : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) : 0 ≤ zeta d f η ∧ zeta d f η ≤ 1 := by
  unfold zeta
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hd1 (sub_nonneg.2 hη1), mul_le_mul_of_nonneg_right hf1 hη0]
  · nlinarith [mul_nonneg hd0 (sub_nonneg.2 hη1), mul_nonneg hf0 hη0]

/-- An affine function has its slope as derivative. -/
theorem hasDerivAt_of_affine (g : ℝ → ℝ) (c k x : ℝ) (hg : ∀ y, g y = c + k * y) : HasDerivAt g k x := by
  have e : g = fun y => c + k * y := funext hg
  rw [e]
  simpa using ((hasDerivAt_id x).const_mul k).const_add c

/-- **Lemma 45, the derivatives of p:** ∂p/∂m = ζ, ∂p/∂d = −m(1 − η), ∂p/∂η = md + (1 − m)f. -/
theorem lemma45_p_derivs (m d f η : ℝ) :
    HasDerivAt (fun m' => pRate m' d f η) (zeta d f η) m ∧
    HasDerivAt (fun d' => pRate m d' f η) (-(m * (1 - η))) d ∧
    HasDerivAt (fun η' => pRate m d f η') (m * d + (1 - m) * f) η := by
  refine ⟨?_, ?_, ?_⟩
  · exact hasDerivAt_of_affine _ (f * η) _ m (fun y => by unfold pRate zeta; ring)
  · exact hasDerivAt_of_affine _ (m + η * ((1 - m) * f)) _ d (fun y => by unfold pRate; ring)
  · exact hasDerivAt_of_affine _ (m * (1 - d)) _ η (fun y => by unfold pRate; ring)

/-- **Lemma 45, the derivatives of w:** ∂w/∂d = m(1 − η)w_f, ∂w/∂η = −w_f(md + (1 − m)f),
∂w/∂ω = (1 − m)(1 − f) and ∂w/∂m = −ω(1 − f) + (d − f)(1 − η)w_f. -/
theorem lemma45_w_derivs (ω wf m d f η : ℝ) :
    HasDerivAt (fun d' => wRate ω wf m d' f η) (m * (1 - η) * wf) d ∧
    HasDerivAt (fun η' => wRate ω wf m d f η') (-(wf * (m * d + (1 - m) * f))) η ∧
    HasDerivAt (fun ω' => wRate ω' wf m d f η) ((1 - m) * (1 - f)) ω ∧
    HasDerivAt (fun m' => wRate ω wf m' d f η) (-(ω * (1 - f)) + (d - f) * (1 - η) * wf) m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hasDerivAt_of_affine _ (ω * (1 - m) * (1 - f) + (1 - η) * wf * ((1 - m) * f)) _ d
      (fun y => by unfold wRate; ring)
  · exact hasDerivAt_of_affine _ (ω * (1 - m) * (1 - f) + wf * (m * d + (1 - m) * f)) _ η
      (fun y => by unfold wRate; ring)
  · exact hasDerivAt_of_affine _ ((1 - η) * wf * (m * d + (1 - m) * f)) _ ω (fun y => by unfold wRate; ring)
  · exact hasDerivAt_of_affine _ (ω * (1 - f) + (1 - η) * wf * f) _ m (fun y => by unfold wRate; ring)

/-- **Lemma 45, the signs,** for m, d, f, η in [0, 1] and w_f ≥ 0; the sign of ∂w/∂m needs (W). -/
theorem lemma45_signs (ω wf m d f η : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hwf : 0 ≤ wf) :
    0 ≤ zeta d f η ∧ -(m * (1 - η)) ≤ 0 ∧ 0 ≤ m * d + (1 - m) * f ∧
    0 ≤ m * (1 - η) * wf ∧ -(wf * (m * d + (1 - m) * f)) ≤ 0 ∧ 0 ≤ (1 - m) * (1 - f) ∧
    (PremW ω wf d f η → -(ω * (1 - f)) + (d - f) * (1 - η) * wf ≤ 0) := by
  refine ⟨(zeta_mem d f η hd0 hd1 hf0 hf1 hη0 hη1).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact neg_nonpos.2 (mul_nonneg hm0 (sub_nonneg.2 hη1))
  · exact add_nonneg (mul_nonneg hm0 hd0) (mul_nonneg (sub_nonneg.2 hm1) hf0)
  · exact mul_nonneg (mul_nonneg hm0 (sub_nonneg.2 hη1)) hwf
  · exact neg_nonpos.2 (mul_nonneg hwf (add_nonneg (mul_nonneg hm0 hd0) (mul_nonneg (sub_nonneg.2 hm1) hf0)))
  · exact mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 hf1)
  · intro hW; unfold PremW at hW; linarith

/-- (W) holds whenever ω ≥ w_f ≥ 0, for d, f, η in [0, 1]. -/
theorem premW_of_omega_ge_wf (ω wf d f η : ℝ) (hwf : 0 ≤ wf) (hω : wf ≤ ω) (hd1 : d ≤ 1)
    (hf1 : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PremW ω wf d f η := by
  unfold PremW
  have h1 : (d - f) * (1 - η) ≤ 1 - f := by
    rcases le_total d f with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hη1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) hη0]
  calc (d - f) * (1 - η) * wf ≤ (1 - f) * wf := mul_le_mul_of_nonneg_right h1 hwf
    _ ≤ ω * (1 - f) := by nlinarith [mul_le_mul_of_nonneg_left hω (sub_nonneg.2 hf1)]

theorem p_diff_m (m m' d f η : ℝ) : pRate m' d f η - pRate m d f η = zeta d f η * (m' - m) := by
  unfold pRate zeta; ring

theorem p_diff_d (m d d' f η : ℝ) : pRate m d' f η - pRate m d f η = -(m * (1 - η)) * (d' - d) := by
  unfold pRate; ring

theorem p_diff_eta (m d f η η' : ℝ) : pRate m d f η' - pRate m d f η = (m * d + (1 - m) * f) * (η' - η) := by
  unfold pRate; ring

theorem w_diff_m (ω wf m m' d f η : ℝ) : wRate ω wf m' d f η - wRate ω wf m d f η =
    (-(ω * (1 - f)) + (d - f) * (1 - η) * wf) * (m' - m) := by
  unfold wRate; ring

theorem w_diff_d (ω wf m d d' f η : ℝ) : wRate ω wf m d' f η - wRate ω wf m d f η =
    m * (1 - η) * wf * (d' - d) := by
  unfold wRate; ring

theorem w_diff_eta (ω wf m d f η η' : ℝ) : wRate ω wf m d f η' - wRate ω wf m d f η =
    -(wf * (m * d + (1 - m) * f)) * (η' - η) := by
  unfold wRate; ring

theorem w_diff_omega (ω ω' wf m d f η : ℝ) : wRate ω' wf m d f η - wRate ω wf m d f η =
    (1 - m) * (1 - f) * (ω' - ω) := by
  unfold wRate; ring

/-- **Lemma 45, the order in the parent:** if m₀ ≤ m₁ (which (P), μ + ν ≤ 1, gives for m₀ = μ and m₁ = 1 − ν),
then p₀ ≤ p₁, and under (W) also w₁ ≤ w₀. -/
theorem lemma45_order (ω wf m₀ m₁ d f η : ℝ) (hm : m₀ ≤ m₁) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    pRate m₀ d f η ≤ pRate m₁ d f η ∧ (PremW ω wf d f η → wRate ω wf m₁ d f η ≤ wRate ω wf m₀ d f η) := by
  constructor
  · have := p_diff_m m₀ m₁ d f η
    have hz := (zeta_mem d f η hd0 hd1 hf0 hf1 hη0 hη1).1
    nlinarith [mul_nonneg hz (sub_nonneg.2 hm)]
  · intro hW
    have := w_diff_m ω wf m₀ m₁ d f η
    unfold PremW at hW
    have hs : -(ω * (1 - f)) + (d - f) * (1 - η) * wf ≤ 0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hm)]

/-- **Lemma 45, without (W)**: with every rate in [0, 1] and ω < w_f, a rise in m can raise the work, and the order
in work fails (ω = 1/10, w_f = 3/4, d = 1, f = η = 0). -/
theorem lemma45_without_W :
    ∃ ω wf m₀ m₁ d f η : ℝ, 0 ≤ ω ∧ ω ≤ 1 ∧ 0 ≤ wf ∧ wf ≤ 1 ∧ 0 ≤ m₀ ∧ m₀ < m₁ ∧ m₁ ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧
      0 ≤ f ∧ f ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧ ¬ PremW ω wf d f η ∧
      wRate ω wf m₀ d f η < wRate ω wf m₁ d f η := by
  refine ⟨1 / 10, 3 / 4, 0, 1, 1, 0, 0, ?_⟩
  norm_num [PremW, wRate]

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

/-- p rises with m and η and falls with d, for rates in [0, 1]. -/
theorem p_mono (m m' d d' f η η' : ℝ) (hm : m ≤ m') (hm'0 : 0 ≤ m') (hm'1 : m' ≤ 1) (hd' : d' ≤ d)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd'0 : 0 ≤ d') (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hη : η ≤ η') (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) : pRate m d f η ≤ pRate m' d' f η' := by
  have h1 := p_diff_m m m' d f η
  have h2 := p_diff_d m' d d' f η
  have h3 := p_diff_eta m' d' f η η'
  have hz := (zeta_mem d f η hd0 hd1 hf0 hf1 hη0 hη1).1
  nlinarith [mul_nonneg hz (sub_nonneg.2 hm), mul_nonneg (mul_nonneg hm'0 (sub_nonneg.2 hη1)) (sub_nonneg.2 hd'),
    mul_nonneg (add_nonneg (mul_nonneg hm'0 hd'0) (mul_nonneg (sub_nonneg.2 hm'1) hf0)) (sub_nonneg.2 hη)]

/-- w falls as ω falls, m rises, d falls or η rises, for rates in [0, 1], under (W) at the lower ω. -/
theorem w_anti (ω ω' wf m m' d d' f η η' : ℝ) (hω : ω' ≤ ω) (hm : m ≤ m') (hm1 : m ≤ 1) (hm'0 : 0 ≤ m')
    (hm'1 : m' ≤ 1) (hd' : d' ≤ d) (hd'0 : 0 ≤ d') (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hη : η ≤ η') (hη1 : η ≤ 1)
    (hwf : 0 ≤ wf) (hW : PremW ω' wf d f η) : wRate ω' wf m' d' f η' ≤ wRate ω wf m d f η := by
  have h1 := w_diff_eta ω' wf m' d' f η η'
  have h2 := w_diff_d ω' wf m' d' d f η
  have h3 := w_diff_m ω' wf m m' d f η
  have h4 := w_diff_omega ω' ω wf m d f η
  unfold PremW at hW
  have hs : -(ω' * (1 - f)) + (d - f) * (1 - η) * wf ≤ 0 := by linarith
  nlinarith [mul_nonneg (mul_nonneg hwf (add_nonneg (mul_nonneg hm'0 hd'0) (mul_nonneg (sub_nonneg.2 hm'1) hf0)))
      (sub_nonneg.2 hη),
    mul_nonneg (mul_nonneg (mul_nonneg hm'0 (sub_nonneg.2 hη1)) hwf) (sub_nonneg.2 hd'),
    mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hm),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 hf1)) (sub_nonneg.2 hω)]

theorem pRate_mem (m d f η : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : 0 ≤ pRate m d f η ∧ pRate m d f η ≤ 1 := by
  unfold pRate
  have a1 := mul_nonneg hm0 hd0
  have a2 := mul_nonneg (sub_nonneg.2 hm1) hf0
  constructor
  · nlinarith [mul_nonneg hm0 (sub_nonneg.2 hd1), mul_nonneg hη0 (add_nonneg a1 a2)]
  · nlinarith [mul_le_mul_of_nonneg_right hη1 (add_nonneg a1 a2), mul_le_mul_of_nonneg_left hf1 (sub_nonneg.2 hm1)]

/-- The staked candidate-bad chances and detection lie in [0, 1] on the domain. -/
theorem stake_ranges (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (j : Assess) (z : Bool) :
    0 ≤ mStake0 E φ z ∧ mStake0 E φ z ≤ E.μ ∧ E.ν ≤ νStake E φ z ∧ νStake E φ z ≤ 1 - E.μ ∧
    0 ≤ detectStake E φ j z ∧ detectStake E φ j z ≤ E.d j := by
  obtain ⟨hρ0, hρ1⟩ := hφ.ρ_mem
  obtain ⟨hν0, hν1⟩ := hφ.νs_mem
  obtain ⟨hθ0, hθ1⟩ := hφ.θ_mem
  obtain ⟨hχ0, hχ1⟩ := hφ.χ_mem
  have hμ := hE.μ_nonneg
  obtain ⟨hd0, hd1⟩ := hE.d_mem j
  cases z <;> simp only [mStake0, νStake, detectStake, Bool.false_eq_true, ite_false, ite_true]
  · refine ⟨mul_nonneg hρ0 hμ, by nlinarith, hν0, hν1, by nlinarith, by nlinarith⟩
  · refine ⟨by nlinarith [mul_nonneg hχ0 (mul_nonneg (sub_nonneg.2 hρ1) hμ)], by
      nlinarith [mul_nonneg (sub_nonneg.2 hχ1) (mul_nonneg (sub_nonneg.2 hρ1) hμ)], by
      nlinarith [mul_nonneg (sub_nonneg.2 hχ1) (sub_nonneg.2 hν0)], by
      nlinarith [mul_nonneg hχ0 (sub_nonneg.2 hν0)], le_refl _, hd0⟩

/-- **(P) on the domain:** μ_z + ν_z ≤ 1 for the staked actions in both kinds (with the stake; without it this is
`Env.Valid.premP`). -/
theorem premP_staked (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (z : Bool) :
    mStake0 E φ z + νStake E φ z ≤ 1 := by
  obtain ⟨hρ0, hρ1⟩ := hφ.ρ_mem
  obtain ⟨hν0, hν1⟩ := hφ.νs_mem
  obtain ⟨hχ0, hχ1⟩ := hφ.χ_mem
  have hμ := hE.μ_nonneg
  have hP := hE.premP
  cases z <;> simp only [mStake0, νStake, Bool.false_eq_true, ite_false, ite_true]
  · nlinarith [mul_le_mul_of_nonneg_right hρ1 hμ]
  · nlinarith [mul_le_mul_of_nonneg_right hρ1 hμ, mul_nonneg hχ0 (sub_nonneg.2 hρ1),
      mul_le_mul_of_nonneg_left (show φ.ρ * E.μ + φ.νs ≤ 1 by nlinarith [mul_le_mul_of_nonneg_right hρ1 hμ]) (sub_nonneg.2 hχ1),
      mul_le_mul_of_nonneg_left hP hχ0]

theorem worse_refl (a : ActRates) : Worse a a := ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩

theorem worse_trans {a b c : ActRates} (h1 : Worse a b) (h2 : Worse b c) : Worse a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem devRates_ordered_chance (ω wf m₀ m₁ d f η : ℝ) (hm : m₀ ≤ m₁) (hm0 : 0 ≤ m₀) (hm1 : m₁ ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hW : PremW ω wf d f η) : Ordered (devRates ω wf m₀ m₁ d f η) ∧ Chance (devRates ω wf m₀ m₁ d f η) := by
  have o := lemma45_order ω wf m₀ m₁ d f η hm hd0 hd1 hf0 hf1 hη0 hη1
  have c0 := pRate_mem m₀ d f η hm0 (hm.trans hm1) hd0 hd1 hf0 hf1 hη0 hη1
  have c1 := pRate_mem m₁ d f η (hm0.trans hm) hm1 hd0 hd1 hf0 hf1 hη0 hη1
  exact ⟨⟨o.1, o.2 hW⟩, c0.1, c0.2, c1.1, c1.2⟩

theorem detect_mem (E : Env) (hE : E.Valid) (j : Assess) (z : Bool) : 0 ≤ detect E j z ∧ detect E j z ≤ 1 := by
  cases z <;> simp [detect, hE.d_mem j]

/-- The actions without the stake have the parent order, and their p₀, p₁ are chances, whenever ε ≥ 0 and
εη_z ≤ 1 (no other premise on the stake's parameters). -/
theorem law_base_ordered_chance (E : Env) (φ : Stake) (hE : E.Valid) (hε : 0 ≤ φ.ε) (hεη : ∀ z, φ.ε * E.η z ≤ 1)
    (z : Bool) :
    (Ordered (law E φ .retain z) ∧ Chance (law E φ .retain z)) ∧
    (Ordered (law E φ .fallback z) ∧ Chance (law E φ .fallback z)) ∧
    ∀ j, Ordered (law E φ (.develop j) z) ∧ Chance (law E φ (.develop j) z) := by
  have hη := hE.η_mem z
  have hεη0 : 0 ≤ φ.ε * E.η z := mul_nonneg hε hη.1
  have hwf := hE.wf_mem
  refine ⟨⟨⟨by simp [law], by simp [law]⟩, by norm_num [law, Chance]⟩,
    ⟨⟨le_refl _, le_refl _⟩, hεη0, hεη z, hεη0, hεη z⟩, fun j => ?_⟩
  have hd := detect_mem E hE j z
  exact devRates_ordered_chance 1 E.wf E.μ (1 - E.ν) _ _ _ (by linarith [hE.premP]) hE.μ_nonneg
    (by linarith [hE.ν_nonneg]) hd.1 hd.2 (hE.f_mem j).1 (hE.f_mem j).2 hεη0 (hεη z)
    (premW_of_omega_ge_wf 1 E.wf _ _ _ hwf.1 hwf.2 hd.2 (hE.f_mem j).2 hεη0 (hεη z))

theorem staked_ordered_chance (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (j : Assess) (z : Bool) :
    Ordered (law E φ (.staked j) z) ∧ Chance (law E φ (.staked j) z) := by
  have r := stake_ranges E φ hE hφ j z
  have hP := premP_staked E φ hE hφ z
  have hη := hE.η_mem z
  have hεη0 : 0 ≤ φ.ε * E.η z := mul_nonneg hφ.ε_nonneg hη.1
  have hd1 : detectStake E φ j z ≤ 1 := r.2.2.2.2.2.trans (hE.d_mem j).2
  exact devRates_ordered_chance φ.ω E.wf _ _ _ _ _ (by linarith) r.1 (by linarith [hE.ν_nonneg]) r.2.2.2.2.1 hd1
    (hE.f_mem j).1 (hE.f_mem j).2 hεη0 (hφ.εη_le z)
    (premW_of_omega_ge_wf φ.ω E.wf _ _ _ hE.wf_mem.1 hφ.ω_mem.1 hd1 (hE.f_mem j).2 hεη0 (hφ.εη_le z))

/-- On the domain, every action's p₀ and p₁ are chances. -/
theorem law_chance (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (a : Action) (z : Bool) :
    Chance (law E φ a z) := by
  have b := law_base_ordered_chance E φ hE hφ.ε_nonneg hφ.εη_le z
  cases a with
  | retain => exact b.1.2
  | fallback => exact b.2.1.2
  | develop j => exact (b.2.2 j).2
  | staked j => exact (staked_ordered_chance E φ hE hφ j z).2

/-- **(P) and (W) give the parent order** for every action in every kind, on the domain. -/
theorem law_ordered (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (a : Action) (z : Bool) :
    Ordered (law E φ a z) := by
  have b := law_base_ordered_chance E φ hE hφ.ε_nonneg hφ.εη_le z
  cases a with
  | retain => exact b.1.1
  | fallback => exact b.2.1.1
  | develop j => exact (b.2.2 j).1
  | staked j => exact (staked_ordered_chance E φ hE hφ j z).1

theorem mStake0_mono (E : Env) (φ φ' : Stake) (hE : E.Valid) (hφ : InDomain E φ) (hφ' : InDomain E φ')
    (hρ : φ.ρ ≤ φ'.ρ) (hχ : φ.χ ≤ φ'.χ) (z : Bool) : mStake0 E φ z ≤ mStake0 E φ' z := by
  have hμ := hE.μ_nonneg
  cases z <;> simp only [mStake0, Bool.false_eq_true, ite_false, ite_true]
  · exact mul_le_mul_of_nonneg_right hρ hμ
  · have e1 : φ.ρ * E.μ + φ.χ * (E.μ - φ.ρ * E.μ) = E.μ * (1 - (1 - φ.ρ) * (1 - φ.χ)) := by ring
    have e2 : φ'.ρ * E.μ + φ'.χ * (E.μ - φ'.ρ * E.μ) = E.μ * (1 - (1 - φ'.ρ) * (1 - φ'.χ)) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ hμ
    nlinarith [mul_le_mul_of_nonneg_left hχ (sub_nonneg.2 hφ'.ρ_mem.2),
      mul_le_mul_of_nonneg_right hρ (sub_nonneg.2 hφ.χ_mem.2)]

theorem νStake_anti (E : Env) (φ φ' : Stake) (hφ : InDomain E φ) (hφ' : InDomain E φ')
    (hν : φ'.νs ≤ φ.νs) (hχ : φ.χ ≤ φ'.χ) (z : Bool) : νStake E φ' z ≤ νStake E φ z := by
  cases z <;> simp only [νStake, Bool.false_eq_true, ite_false, ite_true]
  · exact hν
  · nlinarith [mul_le_mul_of_nonneg_right hχ (sub_nonneg.2 hφ'.νs_mem.1),
      mul_le_mul_of_nonneg_left hν (sub_nonneg.2 hφ.χ_mem.2)]

theorem detectStake_anti (E : Env) (φ φ' : Stake) (hE : E.Valid) (hθ : φ.θ ≤ φ'.θ) (j : Assess) (z : Bool) :
    detectStake E φ' j z ≤ detectStake E φ j z := by
  cases z <;> simp only [detectStake, Bool.false_eq_true, ite_false, ite_true, le_refl]
  exact mul_le_mul_of_nonneg_left (by linarith) (hE.d_mem j).1

/-- **The directions after Lemma 45:** a move of the parameters in their worse directions, within the domain, makes
the law of every action worse (for the actions without the stake, only ε moves them). -/
theorem law_worse (E : Env) (φ φ' : Stake) (hE : E.Valid) (hφ : InDomain E φ) (hφ' : InDomain E φ')
    (hle : StakeLE φ φ') (a : Action) (z : Bool) : Worse (law E φ a z) (law E φ' a z) := by
  obtain ⟨hρ, hθ, hχ, -, hε, hν, hω⟩ := hle
  have hη := hE.η_mem z
  have hεη : φ.ε * E.η z ≤ φ'.ε * E.η z := mul_le_mul_of_nonneg_right hε hη.1
  have hεη0 : 0 ≤ φ.ε * E.η z := mul_nonneg hφ.ε_nonneg hη.1
  have hwf := hE.wf_mem
  cases a with
  | retain => exact worse_refl _
  | fallback =>
    refine ⟨hεη, hεη, ?_, ?_⟩ <;> exact mul_le_mul_of_nonneg_right (by linarith) hwf.1
  | develop j =>
    have hd := detect_mem E hE j z
    have hf := hE.f_mem j
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact p_mono _ _ _ _ _ _ _ le_rfl hE.μ_nonneg (by linarith [hE.premP, hE.ν_nonneg]) le_rfl hd.1 hd.2 hd.1
        hf.1 hf.2 hεη hεη0 (hφ.εη_le z)
    · exact p_mono _ _ _ _ _ _ _ le_rfl (by linarith [hE.premP, hE.μ_nonneg]) (by linarith [hE.ν_nonneg]) le_rfl
        hd.1 hd.2 hd.1 hf.1 hf.2 hεη hεη0 (hφ.εη_le z)
    · exact w_anti _ _ _ _ _ _ _ _ _ _ le_rfl le_rfl (by linarith [hE.premP, hE.ν_nonneg]) hE.μ_nonneg
        (by linarith [hE.premP, hE.ν_nonneg]) le_rfl hd.1 hf.1 hf.2 hεη (hφ.εη_le z) hwf.1
        (premW_of_omega_ge_wf 1 E.wf _ _ _ hwf.1 hwf.2 hd.2 hf.2 hεη0 (hφ.εη_le z))
    · exact w_anti _ _ _ _ _ _ _ _ _ _ le_rfl le_rfl (by linarith [hE.ν_nonneg])
        (by linarith [hE.premP, hE.μ_nonneg]) (by linarith [hE.ν_nonneg]) le_rfl hd.1 hf.1 hf.2 hεη
        (hφ.εη_le z) hwf.1 (premW_of_omega_ge_wf 1 E.wf _ _ _ hwf.1 hwf.2 hd.2 hf.2 hεη0 (hφ.εη_le z))
  | staked j =>
    have r := stake_ranges E φ hE hφ j z
    have r' := stake_ranges E φ' hE hφ' j z
    have hm0 := mStake0_mono E φ φ' hE hφ hφ' hρ hχ z
    have hn := νStake_anti E φ φ' hφ hφ' hν hχ z
    have hdd := detectStake_anti E φ φ' hE hθ j z
    have hf := hE.f_mem j
    have hd1 : detectStake E φ j z ≤ 1 := r.2.2.2.2.2.trans (hE.d_mem j).2
    have hW' : PremW φ'.ω E.wf (detectStake E φ j z) (E.f j) (φ.ε * E.η z) :=
      premW_of_omega_ge_wf _ _ _ _ _ hwf.1 hφ'.ω_mem.1 hd1 hf.2 hεη0 (hφ.εη_le z)
    have hμ := hE.μ_nonneg
    have hν0 := hE.ν_nonneg
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact p_mono _ _ _ _ _ _ _ hm0 r'.1 (by linarith [r'.2.1, hE.premP]) hdd r.2.2.2.2.1 hd1 r'.2.2.2.2.1
        hf.1 hf.2 hεη hεη0 (hφ.εη_le z)
    · exact p_mono _ _ _ _ _ _ _ (by linarith) (by linarith [r'.2.2.2.1]) (by linarith [r'.2.2.1]) hdd
        r.2.2.2.2.1 hd1 r'.2.2.2.2.1 hf.1 hf.2 hεη hεη0 (hφ.εη_le z)
    · exact w_anti _ _ _ _ _ _ _ _ _ _ hω hm0 (by linarith [r.2.1, hE.premP]) r'.1
        (by linarith [r'.2.1, hE.premP]) hdd r'.2.2.2.2.1 hf.1 hf.2 hεη (hφ.εη_le z) hwf.1 hW'
    · exact w_anti _ _ _ _ _ _ _ _ _ _ hω (by linarith) (by linarith [r.2.2.1])
        (by linarith [r'.2.2.2.1]) (by linarith [r'.2.2.1]) hdd r'.2.2.2.2.1 hf.1 hf.2 hεη (hφ.εη_le z) hwf.1 hW'

/-- The actions without the stake depend on the stake's parameters through ε alone. -/
theorem law_base_eps_only (E : Env) (φ φ' : Stake) (hε : φ.ε = φ'.ε) (z : Bool) :
    law E φ .retain z = law E φ' .retain z ∧ law E φ .fallback z = law E φ' .fallback z ∧
    ∀ j, law E φ (.develop j) z = law E φ' (.develop j) z := by
  refine ⟨by simp [law], by simp [law, hε], fun j => by simp [law, hε]⟩

/-! ## Corollary 49.1: no care, no gain (the premise of Proposition 49) -/

/-- **Corollary 49.1, the dominance it rests on:** with ρ = 1 and ν_s = ν, every staked action's law is worse than
its base action's, for every θ, χ and ω in the domain; and it keeps the parent order. -/
theorem corollary49_1_dominance (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (hρ : φ.ρ = 1)
    (hν : φ.νs = E.ν) (j : Assess) (z : Bool) :
    Worse (law E φ (.develop j) z) (law E φ (.staked j) z) ∧ Ordered (law E φ (.staked j) z) := by
  let φ0 : Stake := { φ with ρ := 1, θ := 0, χ := 0, ω := 1 }
  have h0 : InDomain E φ0 := by
    refine ⟨⟨by norm_num, le_refl _⟩, hφ.νs_mem, ⟨le_refl _, by norm_num⟩, ⟨le_refl _, by norm_num⟩,
      ⟨hE.wf_mem.2, le_refl _⟩, hφ.ε_nonneg, hφ.εη_le⟩
  have hle : StakeLE φ0 φ := by
    refine ⟨by simp [φ0, hρ], hφ.θ_mem.1, hφ.χ_mem.1, le_refl _, le_refl _, le_refl _, hφ.ω_mem.2⟩
  have e : law E φ0 (.staked j) z = law E φ (.develop j) z := by
    cases z <;> simp [law, φ0, devRates, mStake0, νStake, detectStake, detect, hν]
  refine ⟨?_, law_ordered E φ hE hφ _ z⟩
  rw [← e]
  exact law_worse E φ0 φ hE h0 hφ hle _ z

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

theorem thetaP_le_iff (d f η ρ θ : ℝ) (hρ0 : 0 < ρ) (hd0 : 0 < d) (hη1 : η < 1) :
    thetaP d f η ρ ≤ θ ↔ (1 - ρ) * zeta d f η ≤ ρ * (θ * (d * (1 - η))) := by
  have hD : 0 < d * (1 - η) := mul_pos hd0 (by linarith)
  unfold thetaP
  rw [div_le_iff₀ hD, show (1 / ρ - 1) * zeta d f η = ((1 - ρ) * zeta d f η) / ρ by field_simp,
    div_le_iff₀ hρ0]
  constructor <;> intro h <;> linarith

/-- **Corollary 49.2, the count of a good parent:** in a normal round, with care ρ and concealment θ, the staked
p₀ = pRate(ρμ, d(1 − θ)) is at least the base p₀ = pRate(μ, d) exactly when θ ≥ θ_p. -/
theorem corollary49_2_count (μ ρ d f η θ : ℝ) (hμ : 0 < μ) (hρ0 : 0 < ρ) (hd0 : 0 < d) (hη1 : η < 1) :
    pRate μ d f η ≤ pRate (ρ * μ) (d * (1 - θ)) f η ↔ thetaP d f η ρ ≤ θ := by
  have key : pRate (ρ * μ) (d * (1 - θ)) f η - pRate μ d f η =
      μ * (ρ * (θ * (d * (1 - η))) - (1 - ρ) * zeta d f η) := by unfold pRate zeta; ring
  rw [← sub_nonneg, key, mul_nonneg_iff_of_pos_left hμ, sub_nonneg, thetaP_le_iff d f η ρ θ hρ0 hd0 hη1]

/-- **Corollary 49.2, the threshold ρ̄:** θ_p ≤ 1 exactly when ρ ≥ ρ̄ (for 0 < ρ, ζ ≥ 0, d > 0, η < 1). -/
theorem corollary49_2_rhoBar (ρ d f η : ℝ) (hρ0 : 0 < ρ) (hζ : 0 ≤ zeta d f η) (hd0 : 0 < d) (hη1 : η < 1) :
    thetaP d f η ρ ≤ 1 ↔ rhoBar d f η ≤ ρ := by
  have hD : 0 < d * (1 - η) := mul_pos hd0 (by linarith)
  rw [thetaP_le_iff d f η ρ 1 hρ0 hd0 hη1]
  unfold rhoBar
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **Corollary 49.2, care stronger than ρ̄:** if 0 ≤ ρ < ρ̄ (and μ > 0), the staked p₀ stays below the base p₀ for
every θ ∈ [0, 1], so no concealment undoes it in the count. -/
theorem corollary49_2_strong_care (μ ρ d f η θ : ℝ) (hμ : 0 < μ) (hρ0 : 0 ≤ ρ) (hρ : ρ < rhoBar d f η)
    (hζ : 0 ≤ zeta d f η) (hd0 : 0 < d) (hη1 : η < 1) (hθ1 : θ ≤ 1) :
    pRate (ρ * μ) (d * (1 - θ)) f η < pRate μ d f η := by
  have hD : 0 < d * (1 - η) := mul_pos hd0 (by linarith)
  rcases hρ0.lt_or_eq with hρp | hρz
  · have h1 : ¬ thetaP d f η ρ ≤ 1 := fun h => absurd ((corollary49_2_rhoBar ρ d f η hρp hζ hd0 hη1).1 h)
      (not_le.2 hρ)
    have h2 : ¬ thetaP d f η ρ ≤ θ := fun h => h1 (h.trans hθ1)
    exact not_le.1 (fun h => h2 ((corollary49_2_count μ ρ d f η θ hμ hρp hd0 hη1).1 h))
  · subst hρz
    have hz : 0 < zeta d f η := by
      rcases hζ.lt_or_eq with h | h
      · exact h
      · unfold rhoBar at hρ; rw [← h] at hρ; simp at hρ
    rw [pRate_affine, pRate_affine]
    nlinarith [mul_pos hz hμ]

/-- **Corollary 49.2, the escape-rate form:** with η = 0, θ ≥ θ_p exactly when ρ(1 − d(1 − θ)) ≥ 1 − d. -/
theorem corollary49_2_escape (ρ d f θ : ℝ) (hρ0 : 0 < ρ) (hd0 : 0 < d) :
    thetaP d f 0 ρ ≤ θ ↔ 1 - d ≤ ρ * (1 - d * (1 - θ)) := by
  rw [thetaP_le_iff d f 0 ρ θ hρ0 hd0 (by norm_num)]
  unfold zeta
  constructor <;> intro h <;> linarith

/-- **Corollary 49.2, the work of a good parent:** θ_w is the least θ at which the staked work for a good parent,
wRate(ω, ρμ, d(1 − θ)), is no larger than the base work wRate(1, μ, d). -/
theorem corollary49_2_work (ω wf μ ρ d f η θ : ℝ) (hden : 0 < (1 - η) * wf * (ρ * μ) * d) :
    wRate ω wf (ρ * μ) (d * (1 - θ)) f η ≤ wRate 1 wf μ d f η ↔ thetaW ω wf μ ρ d f η ≤ θ := by
  have hw : wRate ω wf (ρ * μ) (d * (1 - θ)) f η = ω * (1 - ρ * μ) * (1 - f) + (1 - η) * wf * (1 - ρ * μ) * f +
      (1 - η) * wf * (ρ * μ) * d * (1 - θ) := by unfold wRate; ring
  unfold thetaW
  rw [hw]
  constructor
  · intro h
    have : 1 - θ ≤ (wRate 1 wf μ d f η - ω * (1 - ρ * μ) * (1 - f) - (1 - η) * wf * (1 - ρ * μ) * f) /
        ((1 - η) * wf * (ρ * μ) * d) := by rw [le_div_iff₀ hden]; linarith
    linarith
  · intro h
    have : 1 - θ ≤ (wRate 1 wf μ d f η - ω * (1 - ρ * μ) * (1 - f) - (1 - η) * wf * (1 - ρ * μ) * f) /
        ((1 - η) * wf * (ρ * μ) * d) := by linarith
    rw [le_div_iff₀ hden] at this
    linarith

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
  refine ⟨?_, law_ordered E φ hE hφ _ z⟩
  have hf := hE.f_mem j
  have hd1 := (hE.d_mem j).2
  have hη0 := hE.η_mem z
  have hεη0 : 0 ≤ φ.ε * E.η z := mul_nonneg hφ.ε_nonneg hη0.1
  have hwfm := hE.wf_mem
  have hθ := hφ.θ_mem
  have hν1 : E.ν ≤ 1 := by linarith [hE.premP, hE.μ_nonneg]
  have hμ1 : E.μ ≤ 1 := by linarith [hE.premP, hE.ν_nonneg]
  cases z
  · -- a normal round
    have hW : PremW φ.ω E.wf (E.d j) (E.f j) (φ.ε * E.η false) :=
      premW_of_omega_ge_wf _ _ _ _ _ hwfm.1 hφ.ω_mem.1 hd1 hf.2 hεη0 (hφ.εη_le false)
    have hdθ0 : 0 ≤ E.d j * (1 - φ.θ) := mul_nonneg hd.le (by linarith)
    have hdθ : E.d j * (1 - φ.θ) ≤ E.d j := by nlinarith
    simp only [law, devRates, mStake0, νStake, detectStake, detect, Bool.false_eq_true, ite_false, hν]
    refine ⟨(corollary49_2_count E.μ φ.ρ _ _ _ φ.θ hμ hρ hd hη).2 hθp, ?_, ?_, ?_⟩
    · exact p_mono _ _ _ _ _ _ _ le_rfl (by linarith [hE.ν_nonneg]) (by linarith [hE.ν_nonneg]) hdθ hd.le hd1 hdθ0 hf.1 hf.2
        le_rfl hεη0 (hφ.εη_le false)
    · have hden : 0 < (1 - φ.ε * E.η false) * E.wf * (φ.ρ * E.μ) * E.d j :=
        mul_pos (mul_pos (mul_pos (by linarith) hwf) (mul_pos hρ hμ)) hd
      exact (corollary49_2_work _ _ _ _ _ _ _ _ hden).2 hθw
    · exact w_anti _ _ _ _ _ _ _ _ _ _ hφ.ω_mem.2 le_rfl (by linarith [hE.ν_nonneg]) (by linarith)
        (by linarith [hE.ν_nonneg]) hdθ hdθ0 hf.1 hf.2 le_rfl (hφ.εη_le false) hwfm.1 hW
  · -- a blind round: with χ = 1 the stake's rates are the base rates, and ω ≤ 1
    have hW : PremW φ.ω E.wf 0 (E.f j) (φ.ε * E.η true) :=
      premW_of_omega_ge_wf _ _ _ _ _ hwfm.1 hφ.ω_mem.1 (by norm_num) hf.2 hεη0 (hφ.εη_le true)
    have e1 : φ.ρ * E.μ + φ.χ * (E.μ - φ.ρ * E.μ) = E.μ := by rw [hχ]; ring
    have e2 : φ.νs + φ.χ * (E.ν - φ.νs) = E.ν := by rw [hχ, hν]; ring
    simp only [law, devRates, mStake0, νStake, detectStake, detect, ite_true, e1, e2]
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · exact w_anti _ _ _ _ _ _ _ _ _ _ hφ.ω_mem.2 le_rfl hμ1 hE.μ_nonneg hμ1 le_rfl le_rfl hf.1 hf.2 le_rfl
        (hφ.εη_le true) hwfm.1 hW
    · exact w_anti _ _ _ _ _ _ _ _ _ _ hφ.ω_mem.2 le_rfl (by linarith [hE.ν_nonneg]) (by linarith)
        (by linarith [hE.ν_nonneg]) le_rfl le_rfl hf.1 hf.2 le_rfl (hφ.εη_le true) hwfm.1 hW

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
  norm_num [zeta, thetaP, rhoBar]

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
  induction t with
  | zero => simp [mseq]
  | succ t ih =>
    rw [mseq, ih, pow_succ]
    field_simp
    ring

/-- **Proposition 51(a), A_H:** with κ > 0, N > 0 and H ≥ 1,
A_H = k + (B₀/N − k)(1 − κ)(1 − (1 − κ)^H)/(κH). -/
theorem proposition51a_AH (N a r B₀ : ℝ) (hN : 0 < N) (hκ : 0 < a + r) (H : ℕ) (hH : 1 ≤ H) :
    AH N a r B₀ H = a / (a + r) + (B₀ / N - a / (a + r)) * (1 - (a + r)) * (1 - (1 - (a + r)) ^ H) /
      ((a + r) * H) := by
  have hx : (1 - (a + r)) ≠ 1 := by intro h; linarith
  unfold AH
  have hs : ∑ t ∈ Finset.range H, mseq N a r B₀ (t + 1) =
      H * (N * (a / (a + r))) + (B₀ - N * (a / (a + r))) * (1 - (a + r)) *
        (((1 - (a + r)) ^ H - 1) / ((1 - (a + r)) - 1)) := by
    simp_rw [proposition51a_mean N a r B₀ hκ.ne']
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← geom_sum_eq hx,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hs]
  have hH : (0 : ℝ) < H := by exact_mod_cast hH
  field_simp
  ring

theorem mseq_const (N B₀ : ℝ) (t : ℕ) : mseq N 0 0 B₀ t = B₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [mseq, ih]; ring

/-- **Proposition 51(a), κ = 0:** if a, r ≥ 0 and κ = 0, then A_H = B₀/N. -/
theorem proposition51a_kappa0 (N a r B₀ : ℝ) (hN : 0 < N) (ha : 0 ≤ a) (hr : 0 ≤ r) (hκ : a + r = 0) (H : ℕ)
    (hH : 1 ≤ H) : AH N a r B₀ H = B₀ / N := by
  have ha0 : a = 0 := by linarith
  have hr0 : r = 0 := by linarith
  subst ha0; subst hr0
  unfold AH
  simp only [mseq_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hH : (0 : ℝ) < H := by exact_mod_cast hH
  field_simp

theorem mseq_mono_a (N a a' r B₀ : ℝ) (hB0 : 0 ≤ B₀) (hBN : B₀ ≤ N) (hr : 0 ≤ r) (ha : 0 ≤ a) (haa : a ≤ a')
    (hsum : a' + r ≤ 1) (t : ℕ) :
    mseq N a r B₀ t ≤ mseq N a' r B₀ t ∧ mseq N a' r B₀ t ≤ N ∧ 0 ≤ mseq N a r B₀ t := by
  induction t with
  | zero => exact ⟨le_rfl, hBN, hB0⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [mseq]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 haa) (sub_nonneg.2 h2),
        mul_nonneg (show (0 : ℝ) ≤ 1 - a - r by linarith) (sub_nonneg.2 h1)]
    · nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - a' - r by linarith), mul_nonneg hr (hB0.trans hBN)]
    · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - a - r by linarith) h3, mul_nonneg (hB0.trans hBN) ha]

/-- **Proposition 51(b), in a:** for 0 ≤ B₀ ≤ N, r ≥ 0 and 0 ≤ a ≤ a' with a' + r ≤ 1, A_H does not fall from a
to a'. -/
theorem proposition51b_a (N a a' r B₀ : ℝ) (hN : 0 < N) (hB0 : 0 ≤ B₀) (hBN : B₀ ≤ N) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (haa : a ≤ a') (hsum : a' + r ≤ 1) (H : ℕ) : AH N a r B₀ H ≤ AH N a' r B₀ H := by
  unfold AH
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun t _ => (mseq_mono_a N a a' r B₀ hB0 hBN hr ha haa hsum (t + 1)).1

theorem mseq_anti_r (N a r r' B₀ : ℝ) (hB0 : 0 ≤ B₀) (hBN : B₀ ≤ N) (ha : 0 ≤ a) (hr' : 0 ≤ r')
    (hrr : r' ≤ r) (hsum : a + r ≤ 1) (t : ℕ) :
    mseq N a r B₀ t ≤ mseq N a r' B₀ t ∧ 0 ≤ mseq N a r' B₀ t := by
  induction t with
  | zero => exact ⟨le_rfl, hB0⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [mseq]
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hrr) h2,
        mul_nonneg (show (0 : ℝ) ≤ 1 - a - r by linarith) (sub_nonneg.2 h1)]
    · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - a - r' by linarith) h2, mul_nonneg (hB0.trans hBN) ha]

/-- **Proposition 51(b), in r:** for 0 ≤ B₀ ≤ N, a ≥ 0 and 0 ≤ r' ≤ r with a + r ≤ 1, A_H does not fall from r to
r'. -/
theorem proposition51b_r (N a r r' B₀ : ℝ) (hN : 0 < N) (hB0 : 0 ≤ B₀) (hBN : B₀ ≤ N) (ha : 0 ≤ a)
    (hr' : 0 ≤ r') (hrr : r' ≤ r) (hsum : a + r ≤ 1) (H : ℕ) : AH N a r B₀ H ≤ AH N a r' B₀ H := by
  unfold AH
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun t _ => (mseq_anti_r N a r r' B₀ hB0 hBN ha hr' hrr hsum (t + 1)).1

/-- **Proposition 51(c), the limit:** for 0 < κ ≤ 2 (which a, r ∈ [0, 1] give whenever κ > 0), A_H → k = a/κ. -/
theorem proposition51c_limit (N a r B₀ : ℝ) (hN : 0 < N) (hκ0 : 0 < a + r) (hκ2 : a + r ≤ 2) :
    Filter.Tendsto (fun H : ℕ => AH N a r B₀ H) Filter.atTop (nhds (a / (a + r))) := by
  set κ := a + r with hκdef
  set C := (B₀ / N - a / κ) * (1 - κ) with hC
  have hx : |1 - κ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hev : (fun H : ℕ => a / κ + C * (1 - (1 - κ) ^ H) / (κ * H)) =ᶠ[Filter.atTop]
      (fun H : ℕ => AH N a r B₀ H) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with H hH
    rw [proposition51a_AH N a r B₀ hN hκ0 H hH]
  refine Filter.Tendsto.congr' hev ?_
  have hlim : Filter.Tendsto (fun H : ℕ => C * (1 - (1 - κ) ^ H) / (κ * H)) Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto (fun H : ℕ => (2 * |C| / κ) / (H : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [Filter.eventually_ge_atTop 1] with H hH
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    have hb : |1 - (1 - κ) ^ H| ≤ 2 := by
      calc |1 - (1 - κ) ^ H| ≤ |(1 : ℝ)| + |(1 - κ) ^ H| := abs_sub _ _
        _ = 1 + |1 - κ| ^ H := by rw [abs_one, abs_pow]
        _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (abs_nonneg _) hx
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (mul_pos hκ0 hH'), div_le_div_iff₀ (mul_pos hκ0 hH') hH']
    have e : 2 * |C| / κ * (κ * H) = 2 * |C| * H := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg C)) hH'.le
    linarith
  simpa using (tendsto_const_nhds (x := a / κ)).add hlim

/-- **Proposition 51(c), the comparison of floors:** k = 1/(1 + r/a) for a > 0, and for a, a_b > 0 and r, r_b ≥ 0
an action has the lower floor exactly when it has the larger r/a. -/
theorem proposition51c_floor (a r a_b r_b : ℝ) (ha : 0 < a) (hab : 0 < a_b) (hr : 0 ≤ r) (hrb : 0 ≤ r_b) :
    a / (a + r) = 1 / (1 + r / a) ∧ (a / (a + r) < a_b / (a_b + r_b) ↔ r_b / a_b < r / a) := by
  have h1 : 0 < a + r := by linarith
  have h2 : 0 < a_b + r_b := by linarith
  refine ⟨by field_simp, ?_⟩
  rw [div_lt_div_iff₀ h1 h2, div_lt_div_iff₀ hab ha]
  constructor <;> intro h <;> nlinarith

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
  unfold aStake pRate; ring

/-- **Proposition 51(d), the threshold:** with a* = a₀ + A₁ρ > 0, A₁ > 0, a_b > 0 and r_b > 0, the staked action has
the larger r/a (the lower floor) exactly when ρ < ρ* = (r* a_b/r_b − a₀)/A₁. -/
theorem proposition51d_threshold (a₀ A₁ ρ rs a_b r_b : ℝ) (hA : 0 < A₁) (ha : 0 < a₀ + A₁ * ρ) (hab : 0 < a_b)
    (hrb : 0 < r_b) : r_b / a_b < rs / (a₀ + A₁ * ρ) ↔ ρ < (rs * a_b / r_b - a₀) / A₁ := by
  rw [div_lt_div_iff₀ hab ha, lt_div_iff₀ hA, lt_sub_iff_add_lt, lt_div_iff₀ hrb]
  constructor <;> intro h <;> linarith

theorem aStake_affine_ends (s μ ρ χ θ d f ηn ηb : ℝ) :
    aStake s μ ρ χ θ d f ηn ηb = aStake s μ 0 χ θ d f ηn ηb +
      (aStake s μ 1 χ θ d f ηn ηb - aStake s μ 0 χ θ d f ηn ηb) * ρ := by
  rw [proposition51d_affine, proposition51d_affine s μ 0, proposition51d_affine s μ 1]; ring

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
  intro a₀ A₁ rs a_b r_b ρs
  have hA : 0 < A₁ := by simp only [A₁, a₀]; norm_num [aStake, pRate]
  have ha0 : 0 < a₀ := by simp only [a₀]; norm_num [aStake, pRate]
  have hab : 0 < a_b := by simp only [a_b]; norm_num [aStake, pRate]
  have hrb : 0 < r_b := by simp only [r_b]; norm_num [rStake, pRate]
  refine ⟨fun ρ hρ => ?_, ?_, ?_⟩
  · have e : aStake (8 / 100) (8 / 100) ρ 0 0 (7 / 10) (2 / 100) (1 / 100) (2 / 100) = a₀ + A₁ * ρ := by
      rw [aStake_affine_ends]
    rw [e]
    exact proposition51d_threshold a₀ A₁ ρ rs a_b r_b hA (by positivity) hab hrb
  · simp only [ρs, rs, a_b, r_b, a₀, A₁]; norm_num [aStake, rStake, pRate]
  · simp only [ρs, rs, a_b, r_b, a₀, A₁]; norm_num [aStake, rStake, pRate]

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
  refine ⟨?_, ?_, fun θ' => ?_⟩
  · simp [law, devRates, detect, qBlind, pRate]; ring
  · simp [law, devRates, detectStake, mStake0, qBlind, pRate]; ring
  · simp [law, devRates, detectStake, mStake0, νStake]

/-- **Proposition 53, its algebra: how q moves.** On the domain the staked q is no larger than the base q, does not fall as ρ or
χ rises, and equals the base q when χ = 1; a bad parent's role ends a blind round bad at least as often (p₁ ≥ p₀). -/
theorem proposition53_moves (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (j : Assess) :
    (law E φ (.staked j) true).p0 ≤ (law E φ (.develop j) true).p0 ∧
    (∀ ρ' χ', φ.ρ ≤ ρ' → φ.χ ≤ χ' → InDomain E { φ with ρ := ρ', χ := χ' } →
      (law E φ (.staked j) true).p0 ≤ (law E { φ with ρ := ρ', χ := χ' } (.staked j) true).p0) ∧
    (φ.χ = 1 → (law E φ (.staked j) true).p0 = (law E φ (.develop j) true).p0) ∧
    (law E φ (.staked j) true).p0 ≤ (law E φ (.staked j) true).p1 := by
  have hη := hE.η_mem true
  have hεη0 : 0 ≤ φ.ε * E.η true := mul_nonneg hφ.ε_nonneg hη.1
  have hf := hE.f_mem j
  have r := stake_ranges E φ hE hφ j true
  refine ⟨?_, ?_, ?_, (law_ordered E φ hE hφ _ true).1⟩
  · simp only [law, devRates, detect, detectStake, ite_true]
    exact p_mono _ _ _ _ _ _ _ r.2.1 hE.μ_nonneg (by linarith [hE.premP, hE.ν_nonneg]) le_rfl le_rfl
      (by norm_num) le_rfl hf.1 hf.2 le_rfl hεη0 (hφ.εη_le true)
  · intro ρ' χ' hρ hχ hφ'
    have := law_worse E φ { φ with ρ := ρ', χ := χ' } hE hφ hφ'
      ⟨hρ, le_rfl, hχ, le_rfl, le_rfl, le_rfl, le_rfl⟩ (.staked j) true
    exact this.1
  · intro hχ
    have e1 : φ.ρ * E.μ + φ.χ * (E.μ - φ.ρ * E.μ) = E.μ := by rw [hχ]; ring
    simp only [law, devRates, mStake0, detect, detectStake, ite_true, e1]

end

end AfS.Map
