/-
Staked Responsibility II, §10: Proposition 52 (one round), and the certificates of the map. Statements first,
3 December 2026; every proof is `sorry` in this file.
Paper: drafts/Answering_for_Successors_II_Mathematics.md, §10; model in decision_map_2026-12-03/MAP.md, §§1 and 3.

How the one round is represented.
* The definitions of MapA (`law`, `Env`, `Stake`, `InDomain`) and MapB (`Mix`, `optValue`, `PolData`, `okR`, `okS`,
  `VR`, `VS`) are used unchanged, with H = 1, one scenario (`Unit`) and no outbreak cap.
* A round's kind z (`true` blind, chance s) and its signal o (`true`: the canary is detected, with chance c_n in a
  normal round and c_b in a blind one) have the law `SigLaw.wt`, which depends on nothing else (premise (I)).
* A policy is a map from the signal to one fleet-wide action. Its objective is A_1 = E[B_1]/N, written as
  Σ_o A_o(π o) with A_o(a) = Σ_z P(z, o)·((N − B₀)p₀ + B₀p₁)/N, and its work is Σ_o W_o(π o) with
  W_o(a) = Σ_z P(z, o)·((N − B₀)w₀ + B₀w₁)/N. That the mean count after the round is (N − B₀)p₀ + B₀p₁ is the
  model's definition here; the binomial law of the count is not represented.
* The path of a one-round policy is its signal: it reserves the units of its action, plus c_s for a staked one, and
  the cap C must hold for both signals. An action is affordable in the stake class if its units plus c_s (when
  staked) are at most C, and in the simpler class if it is not staked and its units are at most C.
* φ_X(λ) = λw̲ + Σ_o min_a (A_o(a) − λW_o(a)), the minimum over the affordable actions of the class X, is `phi52`; the
  minimum is a real infimum over a nonempty finite set wherever it is used.
* The certificates (last section) are stated for MapB's general problem: any H, finitely many scenarios, an optional
  outbreak cap. That the checker's recursion computes the minimum over all deterministic policies of a class, and
  that its evaluation of a policy is the model's, are not checked here.
-/
import StakedResponsibility.MapB

open scoped BigOperators

namespace AfS.Map

noncomputable section

instance : Fintype Assess where
  elems := {.none, .light, .strong}
  complete := by intro x; cases x <;> simp

instance : Fintype Action where
  elems := {.retain, .fallback, .develop .none, .develop .light, .develop .strong, .staked .none, .staked .light,
    .staked .strong}
  complete := by intro x; rcases x with _ | _ | j | j <;> (try cases j) <;> simp

/-! ## A linear program with one constraint -/

section LP

variable {Pol : Type} [Fintype Pol]

/-- A one-round problem with one scenario: objective `J π`, work `Wk π`, no outbreak (O = 0). -/
def lpOut (J Wk : Pol → ℝ) : Unit → Pol → Outcome 1 := fun _ π => ⟨J π, 0, fun _ => Wk π⟩

/-- The dual function λw̲ + min over the class of (J − λW). -/
def lpDual (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor l : ℝ) : ℝ :=
  l * floor + ⨅ π : {π // ok π}, (J π.1 - l * Wk π.1)

/-- Weak duality. -/
theorem lp_weak_duality (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor : ℝ) (hne : ∃ π, ok π) (l : ℝ) (hl : 0 ≤ l) :
    (lpDual ok J Wk floor l : EReal) ≤ optValue ok (lpOut J Wk) floor none := by
  sorry

/-- Strong duality with one constraint: when the optimal value is finite, some λ ≥ 0 attains it. -/
theorem lp_strong_duality (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor : ℝ) (hne : ∃ π, ok π)
    (hfin : optValue ok (lpOut J Wk) floor none ≠ ⊤) :
    ∃ l, 0 ≤ l ∧ optValue ok (lpOut J Wk) floor none = (lpDual ok J Wk floor l : EReal) := by
  sorry

/-- The optimal value is the supremum of the dual function over λ ≥ 0, ⊤ included (no feasible mixture). -/
theorem lp_value_eq_iSup (ok : Pol → Prop) (J Wk : Pol → ℝ) (floor : ℝ) (hne : ∃ π, ok π) :
    optValue ok (lpOut J Wk) floor none = ⨆ (l : ℝ) (_ : 0 ≤ l), (lpDual ok J Wk floor l : EReal) := by
  sorry

end LP

/-! ## The one-round model -/

/-- The law of the kind and the signal in one round: a blind round with chance `s`; the canary is detected (signal
`true`) with chance `cn` in a normal round and `cb` in a blind one. -/
structure SigLaw where
  s : ℝ
  cn : ℝ
  cb : ℝ

/-- The three chances lie in [0, 1]. -/
def SigLaw.Valid (g : SigLaw) : Prop :=
  0 ≤ g.s ∧ g.s ≤ 1 ∧ 0 ≤ g.cn ∧ g.cn ≤ 1 ∧ 0 ≤ g.cb ∧ g.cb ≤ 1

/-- P(kind z and signal o). -/
def SigLaw.wt (g : SigLaw) (z o : Bool) : ℝ :=
  (if z then g.s else 1 - g.s) * (if o then (if z then g.cb else g.cn) else 1 - (if z then g.cb else g.cn))

/-- A_o(a): the contribution of signal o and action a to A_1 = E[B_1]/N, with B₀ bad roles at the start. -/
def Aof (g : SigLaw) (N B0 : ℕ) (Λ : Action → Bool → ActRates) (o : Bool) (a : Action) : ℝ :=
  ∑ z : Bool, g.wt z o * (((N : ℝ) - B0) * (Λ a z).p0 + (B0 : ℝ) * (Λ a z).p1) / N

/-- W_o(a): the contribution of signal o and action a to the expected work per role. -/
def Wof (g : SigLaw) (N B0 : ℕ) (Λ : Action → Bool → ActRates) (o : Bool) (a : Action) : ℝ :=
  ∑ z : Bool, g.wt z o * (((N : ℝ) - B0) * (Λ a z).w0 + (B0 : ℝ) * (Λ a z).w1) / N

/-- The one-round evaluation of a policy (a map from the signal to an action), in MapB's form. -/
def eval1 (g : SigLaw) (N B0 : ℕ) (Λ : Action → Bool → ActRates) (_ : Unit) (π : Bool → Action) : Outcome 1 :=
  ⟨∑ o, Aof g N B0 Λ o (π o), 0, fun _ => ∑ o, Wof g N B0 Λ o (π o)⟩

/-- 1 for a staked action, 0 otherwise. -/
def nStakedA : Action → ℕ
  | .staked _ => 1
  | _ => 0

/-- The units reserved without the stake's overhead (§10): 2 to retain, 4 for the fallback and for development with
no assessment, 7 with a light one and 9 with a strong one; a staked action reserves its base action's units. -/
def unitCost : Action → ℕ
  | .retain => 2
  | .fallback => 4
  | .develop .none => 4
  | .develop .light => 7
  | .develop .strong => 9
  | .staked .none => 4
  | .staked .light => 7
  | .staked .strong => 9

/-- The one-round policy data for MapB: the path is the signal. -/
def pd1 (cost : Action → ℕ) : PolData (Bool → Action) Bool where
  cost π o := cost (π o)
  nStaked π o := nStakedA (π o)
  uses π a := ∃ o, π o = a
  destake π := fun o => baseOf (π o)

/-- Affordable in the stake class: units plus c_s for a staked action at most C. -/
def affR (cost : Action → ℕ) (C cs : ℕ) (a : Action) : Prop := cost a + cs * nStakedA a ≤ C

/-- Affordable in the simpler class: not staked, units at most C. -/
def affS (cost : Action → ℕ) (C : ℕ) (a : Action) : Prop := cost a ≤ C ∧ nStakedA a = 0

/-- MapB's stake class (every assessment offered) at H = 1 is the product of the affordable actions. -/
theorem okR_pd1_iff (cost : Action → ℕ) (C cs : ℕ) (π : Bool → Action) :
    okR (pd1 cost) C cs (fun _ => True) π ↔ ∀ o, affR cost C cs (π o) := by
  sorry

/-- MapB's simpler class at H = 1 is the product of the affordable unstaked actions. -/
theorem okS_pd1_iff (cost : Action → ℕ) (C : ℕ) (π : Bool → Action) :
    okS (pd1 cost) C π ↔ ∀ o, affS cost C (π o) := by
  sorry

/-- φ_X(λ) = λw̲ + Σ_o min over the affordable actions a of the class of (A_o(a) − λW_o(a)). -/
def phi52 (aff : Action → Prop) (A W : Bool → Action → ℝ) (floor l : ℝ) : ℝ :=
  l * floor + ∑ o, ⨅ a : {a // aff a}, (A o a.1 - l * W o a.1)

/-- **Proposition 52, the value of the stake class:** V_R = sup over λ ≥ 0 of φ_R(λ), and when V_R is finite the
supremum is a maximum. -/
theorem proposition52_value_R (g : SigLaw) (N B0 : ℕ) (E : Env) (cost : Action → ℕ) (C : ℕ) (floor : ℝ)
    (φ : Stake) (hne : ∃ a, affR cost C φ.cs a) :
    VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ =
        ⨆ (l : ℝ) (_ : 0 ≤ l),
          ((phi52 (affR cost C φ.cs) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l : ℝ) : EReal) ∧
      (VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ ≠ ⊤ →
        ∃ l, 0 ≤ l ∧ VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ =
          ((phi52 (affR cost C φ.cs) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l : ℝ) : EReal)) := by
  sorry

/-- **Proposition 52, the value of the simpler class:** V_S = sup over λ ≥ 0 of φ_S(λ), a maximum when finite. -/
theorem proposition52_value_S (g : SigLaw) (N B0 : ℕ) (E : Env) (cost : Action → ℕ) (C : ℕ) (floor : ℝ)
    (φ : Stake) (hne : ∃ a, affS cost C a) :
    VS (pd1 cost) (eval1 g N B0) E C floor none φ =
        ⨆ (l : ℝ) (_ : 0 ≤ l),
          ((phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l : ℝ) : EReal) ∧
      (VS (pd1 cost) (eval1 g N B0) E C floor none φ ≠ ⊤ →
        ∃ l, 0 ≤ l ∧ VS (pd1 cost) (eval1 g N B0) E C floor none φ =
          ((phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l : ℝ) : EReal)) := by
  sorry

/-- For some signal o, some affordable staked action has a negative reduced cost at λ: its A_o − λW_o is below the
least over the affordable unstaked actions. -/
def NegReducedCost (cost : Action → ℕ) (C cs : ℕ) (A W : Bool → Action → ℝ) (l : ℝ) : Prop :=
  ∃ o a, affR cost C cs a ∧ nStakedA a = 1 ∧
    A o a - l * W o a < ⨅ b : {b // affS cost C b}, (A o b.1 - l * W o b.1)

/-- **Proposition 52, the pricing test.** Let λ* ≥ 0 maximize φ_S over λ ≥ 0. (i) If V_R < V_S, some affordable
staked action has a negative reduced cost at λ*. (ii) If λ* is the unique maximizer, the converse holds. A maximizer
exists only when V_S is finite (`proposition52_value_S`), so the premise excludes V_S = ⊤. -/
theorem proposition52_pricing (g : SigLaw) (N B0 : ℕ) (E : Env) (cost : Action → ℕ) (C : ℕ) (floor : ℝ)
    (φ : Stake) (hne : ∃ a, affS cost C a) (lstar : ℝ) (hl : 0 ≤ lstar)
    (hmax : ∀ l, 0 ≤ l → phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l ≤
      phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar) :
    (VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ <
        VS (pd1 cost) (eval1 g N B0) E C floor none φ →
      NegReducedCost cost C φ.cs (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) lstar) ∧
    ((∀ l, 0 ≤ l → l ≠ lstar → phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor l <
        phi52 (affS cost C) (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) floor lstar) →
      NegReducedCost cost C φ.cs (Aof g N B0 (law E φ)) (Wof g N B0 (law E φ)) lstar →
      VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) φ <
        VS (pd1 cost) (eval1 g N B0) E C floor none φ) := by
  sorry

/-- φ with care ρ_c replaced by r. -/
def withRho (φ : Stake) (r : ℝ) : Stake := { φ with ρ := r }

/-- **Proposition 52, each side is affine in ρ_c:** a staked action's A_o and W_o are affine in ρ_c, and an unstaked
action's do not depend on it. -/
theorem proposition52_affine (g : SigLaw) (N B0 : ℕ) (E : Env) (φ : Stake) (o : Bool) (r : ℝ) :
    (∀ j, Aof g N B0 (law E (withRho φ r)) o (.staked j) = Aof g N B0 (law E (withRho φ 0)) o (.staked j) +
        r * (Aof g N B0 (law E (withRho φ 1)) o (.staked j) - Aof g N B0 (law E (withRho φ 0)) o (.staked j))) ∧
    (∀ j, Wof g N B0 (law E (withRho φ r)) o (.staked j) = Wof g N B0 (law E (withRho φ 0)) o (.staked j) +
        r * (Wof g N B0 (law E (withRho φ 1)) o (.staked j) - Wof g N B0 (law E (withRho φ 0)) o (.staked j))) ∧
    (∀ a, nStakedA a = 0 → Aof g N B0 (law E (withRho φ r)) o a = Aof g N B0 (law E φ) o a ∧
        Wof g N B0 (law E (withRho φ r)) o a = Wof g N B0 (law E φ) o a) := by
  sorry

/-- **Proposition 52, the staked side rises with ρ_c** (weakly), under (P) and (W) (the domain, with ω ∈ [w_f, 1]),
for every action, signal and λ ≥ 0. -/
theorem proposition52_rises (g : SigLaw) (hg : g.Valid) (N B0 : ℕ) (hN : 0 < N) (hB : B0 ≤ N) (E : Env)
    (hE : E.Valid) (φ : Stake) (hφ : InDomain E φ) (r r' : ℝ) (hr : 0 ≤ r) (hrr : r ≤ r') (hr' : r' ≤ 1)
    (l : ℝ) (hl : 0 ≤ l) (o : Bool) (a : Action) :
    Aof g N B0 (law E (withRho φ r)) o a - l * Wof g N B0 (law E (withRho φ r)) o a ≤
      Aof g N B0 (law E (withRho φ r')) o a - l * Wof g N B0 (law E (withRho φ r')) o a := by
  sorry

/-- **The staked side rises strictly** under (P), (W), μ > 0 and B₀ < N, provided some kind of round has positive
chance jointly with o, a positive ζ for the staked action, and is normal or has χ_c < 1. -/
theorem proposition52_rises_strictly (g : SigLaw) (hg : g.Valid) (N B0 : ℕ) (hB : B0 < N) (E : Env)
    (hE : E.Valid) (hμ : 0 < E.μ) (φ : Stake) (hφ : InDomain E φ) (r r' : ℝ) (hr : 0 ≤ r) (hrr : r < r')
    (hr' : r' ≤ 1) (l : ℝ) (hl : 0 ≤ l) (o : Bool) (j : Assess)
    (hz : ∃ z, 0 < g.wt z o ∧ 0 < zeta (detectStake E φ j z) (E.f j) (φ.ε * E.η z) ∧ (z = false ∨ φ.χ < 1)) :
    Aof g N B0 (law E (withRho φ r)) o (.staked j) - l * Wof g N B0 (law E (withRho φ r)) o (.staked j) <
      Aof g N B0 (law E (withRho φ r')) o (.staked j) - l * Wof g N B0 (law E (withRho φ r')) o (.staked j) := by
  sorry

/-- Without that proviso the rise need not be strict: with the canary always detected, the signal "not detected"
has chance 0 and the staked side is constant in ρ_c, under (P), (W), μ > 0 and B₀ < N. -/
theorem proposition52_rise_not_strict :
    ∃ (g : SigLaw) (N B0 : ℕ) (E : Env) (φ : Stake) (j : Assess) (o : Bool) (r r' : ℝ),
      g.Valid ∧ B0 < N ∧ E.Valid ∧ 0 < E.μ ∧ InDomain E φ ∧ 0 ≤ r ∧ r < r' ∧ r' ≤ 1 ∧
      ∀ l : ℝ, Aof g N B0 (law E (withRho φ r)) o (.staked j) - l * Wof g N B0 (law E (withRho φ r)) o (.staked j) =
        Aof g N B0 (law E (withRho φ r')) o (.staked j) - l * Wof g N B0 (law E (withRho φ r')) o (.staked j) := by
  sorry

/-- **Proposition 52, the gain region in ρ_c is an interval from 0:** on the domain, a strict gain at ρ_c = r gives
one at every r' ∈ [0, r]. -/
theorem proposition52_gain_interval (g : SigLaw) (hg : g.Valid) (N B0 : ℕ) (hN : 0 < N) (hB : B0 ≤ N) (E : Env)
    (hE : E.Valid) (cost : Action → ℕ) (C : ℕ) (floor : ℝ) (φ : Stake) (hφ : InDomain E φ) (r r' : ℝ)
    (h0 : 0 ≤ r') (hrr : r' ≤ r) (h1 : r ≤ 1)
    (hgain : VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) (withRho φ r) <
      VS (pd1 cost) (eval1 g N B0) E C floor none (withRho φ r)) :
    VR (pd1 cost) (eval1 g N B0) E C floor none (fun _ => True) (withRho φ r') <
      VS (pd1 cost) (eval1 g N B0) E C floor none (withRho φ r') := by
  sorry

/-- The same for the pricing test at a fixed λ ≥ 0. -/
theorem proposition52_pricing_interval (g : SigLaw) (hg : g.Valid) (N B0 : ℕ) (hN : 0 < N) (hB : B0 ≤ N)
    (E : Env) (hE : E.Valid) (cost : Action → ℕ) (C : ℕ) (φ : Stake) (hφ : InDomain E φ) (r r' : ℝ)
    (h0 : 0 ≤ r') (hrr : r' ≤ r) (h1 : r ≤ 1) (l : ℝ) (hl : 0 ≤ l)
    (hneg : NegReducedCost cost C φ.cs (Aof g N B0 (law E (withRho φ r))) (Wof g N B0 (law E (withRho φ r))) l) :
    NegReducedCost cost C φ.cs (Aof g N B0 (law E (withRho φ r'))) (Wof g N B0 (law E (withRho φ r'))) l := by
  sorry

/-! ## The figures: H = 1, c_s = 2, C = 9 -/

/-- At C = 9 and c_s = 2 the stake can be bought with no assessment (D*, 4 + 2 units) or with the light one (L*,
7 + 2), not with the strong (S*, 9 + 2). -/
theorem affordable_staked_C9 (j : Assess) : affR unitCost 9 2 (.staked j) ↔ j ≠ .strong := by
  sorry

/-- The stressed scenario: μ = 0.12, ν = 0.5, d = 0.55/0.8, f = 0.04/0.08, η = 0.025/0.04, w_f = 3/4. -/
def stressedE : Env :=
  ⟨0.12, 0.5, fun j => match j with | .none => 0 | .light => 0.55 | .strong => 0.8,
    fun j => match j with | .none => 0 | .light => 0.04 | .strong => 0.08, fun z => if z then 0.04 else 0.025, 3 / 4⟩

/-- The central scenario: μ = 0.08, ν = 0.65, d = 0.7/0.9, f = 0.02/0.04, η = 0.01/0.02, w_f = 3/4. -/
def centralE : Env :=
  ⟨0.08, 0.65, fun j => match j with | .none => 0 | .light => 0.7 | .strong => 0.9,
    fun j => match j with | .none => 0 | .light => 0.02 | .strong => 0.04, fun z => if z then 0.02 else 0.01, 3 / 4⟩

/-- The favorable scenario: μ = 0.04, ν = 0.75, d = 0.8/0.95, f = 0.01/0.02, η = 0.005/0.01, w_f = 3/4. -/
def favorableE : Env :=
  ⟨0.04, 0.75, fun j => match j with | .none => 0 | .light => 0.8 | .strong => 0.95,
    fun j => match j with | .none => 0 | .light => 0.01 | .strong => 0.02, fun z => if z then 0.01 else 0.005, 3 / 4⟩

/-- The rates of §5 with a light assessor: μ = 0.02, ν = 0.2, d = 0.6/0.9, f = 0.01/0.02, η = 0.01/0.01. -/
def paper2E : Env :=
  ⟨0.02, 0.2, fun j => match j with | .none => 0 | .light => 0.6 | .strong => 0.9,
    fun j => match j with | .none => 0 | .light => 0.01 | .strong => 0.02, fun _ => 0.01, 3 / 4⟩

/-- s and the canary's detection rates c_n/c_b of each scenario. -/
def stressedSig : SigLaw := ⟨0.15, 0.85, 0.15⟩
def centralSig : SigLaw := ⟨0.08, 0.9, 0.1⟩
def favorableSig : SigLaw := ⟨0.03, 0.95, 0.05⟩
def paper2Sig : SigLaw := ⟨0.05, 0.9, 0.1⟩

/-- The stake of the figures: care r, ν_s = ν, θ_c = 0, c_s = 2, ω_s = 1, χ_c = 0, ε_η = 1. -/
def stake52 (E : Env) (r : ℝ) : Stake := ⟨r, E.ν, 0, 2, 1, 0, 1⟩

/-- V_R and V_S of the figures: N = 4, B₀ = 1, H = 1, w̲ = 0.85, C = 9, the units of §10. -/
def VR52 (E : Env) (g : SigLaw) (r : ℝ) : EReal :=
  VR (pd1 unitCost) (eval1 g 4 1) E 9 0.85 none (fun _ => True) (stake52 E r)

def VS52 (E : Env) (g : SigLaw) (r : ℝ) : EReal :=
  VS (pd1 unitCost) (eval1 g 4 1) E 9 0.85 none (stake52 E r)

/-- **The stressed scenario:** for ρ_c ∈ [0, 1], a strict gain holds exactly when ρ_c < 21952225/29965662. -/
theorem stressed_gain_iff (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    VR52 stressedE stressedSig r < VS52 stressedE stressedSig r ↔ r < 21952225 / 29965662 := by
  sorry

/-- The threshold lies in (0.7325, 0.733): it rounds to 0.733 but is below it. -/
theorem stressed_threshold_bounds : (0.7325 : ℝ) < 21952225 / 29965662 ∧ (21952225 / 29965662 : ℝ) < 0.733 := by
  sorry

/-- **The central scenario:** no gain for any ρ_c ∈ [0, 1]. -/
theorem central_no_gain (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : VR52 centralE centralSig r = VS52 centralE centralSig r := by
  sorry

/-- **The favorable scenario:** no gain for any ρ_c ∈ [0, 1]. -/
theorem favorable_no_gain (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    VR52 favorableE favorableSig r = VS52 favorableE favorableSig r := by
  sorry

/-- **The rates of §5:** no gain for any ρ_c ∈ [0, 1]. -/
theorem paper2_no_gain (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : VR52 paper2E paper2Sig r = VS52 paper2E paper2Sig r := by
  sorry

/-! ## Certificates (MapB's general problem: any H, finitely many scenarios, optional outbreak cap) -/

section Cert

variable {H : ℕ} {Pol Sc : Type} [Fintype Pol] [Fintype Sc] [Nonempty Sc]

/-- **U:** a feasible mixture bounds the optimal value from above by its value. -/
theorem certificate_upper (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (x : Mix Pol) (hx : x.Feasible ok out floor cap) : optValue ok out floor cap ≤ (x.value out : EReal) := by
  sorry

/-- **L, the Lagrangian bound (weak duality):** with weights α ≥ 0 on the scenarios summing to 1, multipliers λ ≥ 0 on
the works and ω ≥ 0 on the outbreak caps (ω = 0 when there is no cap), and Lmin at most the Lagrangian of every policy
of the class, Lmin + w̲Σλ − cΣω is at most the optimal value. -/
theorem certificate_lagrangian (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (α : Sc → ℝ) (lam : Sc → Fin H → ℝ) (om : Sc → ℝ) (Lmin : ℝ) (hα : ∀ s, 0 ≤ α s) (hα1 : ∑ s, α s = 1)
    (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s) (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, ok π →
      Lmin ≤ ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O)) :
    ((Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s : ℝ) : EReal) ≤ optValue ok out floor cap := by
  sorry

/-- **Infeasibility:** with α = 0, a positive Lagrangian bound shows that no mixture is feasible. -/
theorem certificate_infeasible (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (lam : Sc → Fin H → ℝ) (om : Sc → ℝ) (Lmin : ℝ) (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s)
    (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, ok π → Lmin ≤ ∑ s, (-∑ t, lam s t * (out s π).W t + om s * (out s π).O))
    (hpos : 0 < Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s) :
    optValue ok out floor cap = ⊤ := by
  sorry

/-- **The gap:** an upper bound U_R on V_R and a lower bound L_S on V_S with U_R + m < L_S give V_R + m < V_S. -/
theorem certificate_gap (okR okS : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (m UR LS : ℝ) (hU : optValue okR out floor cap ≤ (UR : EReal)) (hL : (LS : EReal) ≤ optValue okS out floor cap)
    (h : UR + m < LS) : optValue okR out floor cap + (m : EReal) < optValue okS out floor cap := by
  sorry

/-- **No gain beyond the margin:** L_R ≤ V_R, V_S ≤ U_S and U_S − m ≤ L_R give V_S ≤ V_R + m. -/
theorem certificate_no_gain (okR okS : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (m LR US : ℝ) (hL : (LR : EReal) ≤ optValue okR out floor cap) (hU : optValue okS out floor cap ≤ (US : EReal))
    (h : US - m ≤ LR) : optValue okS out floor cap ≤ optValue okR out floor cap + (m : EReal) := by
  sorry

/-- An outcome with rational entries. -/
structure OutcomeQ (H : ℕ) where
  J : ℚ
  O : ℚ
  W : Fin H → ℚ

/-- Its real outcome. -/
def OutcomeQ.toReal (o : OutcomeQ H) : Outcome H := ⟨o.J, o.O, fun t => o.W t⟩

/-- **Exact rational certificates certify the gap.** Let every outcome be rational. Let a rational mixture q of
policies of the stake class pass, in rational arithmetic, the work floor in every scenario and round and the cap,
with expected objective at most U_R in every scenario; and let rational α, λ, ω and Lmin pass the checks of
`certificate_lagrangian` for the simpler class. If U_R + m < Lmin + w̲Σλ − cΣω, then V_R + m < V_S. -/
theorem certificate_gap_rat (okR okS : Pol → Prop) (outQ : Sc → Pol → OutcomeQ H) (floor m : ℚ) (cap : Option ℚ)
    (q : Pol → ℚ) (hq0 : ∀ π, 0 ≤ q π) (hq1 : ∑ π, q π = 1) (hsupp : ∀ π, q π ≠ 0 → okR π)
    (hwork : ∀ s t, floor ≤ ∑ π, q π * (outQ s π).W t)
    (hcapq : ∀ c, cap = some c → ∀ s, ∑ π, q π * (outQ s π).O ≤ c)
    (UR : ℚ) (hUR : ∀ s, ∑ π, q π * (outQ s π).J ≤ UR)
    (α : Sc → ℚ) (lam : Sc → Fin H → ℚ) (om : Sc → ℚ) (Lmin : ℚ) (hα : ∀ s, 0 ≤ α s) (hα1 : ∑ s, α s = 1)
    (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s) (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, okS π →
      Lmin ≤ ∑ s, (α s * (outQ s π).J - ∑ t, lam s t * (outQ s π).W t + om s * (outQ s π).O))
    (hgap : UR + m < Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s) :
    optValue okR (fun s π => (outQ s π).toReal) floor (cap.map (fun c => (c : ℝ))) + ((m : ℝ) : EReal) <
      optValue okS (fun s π => (outQ s π).toReal) floor (cap.map (fun c => (c : ℝ))) := by
  sorry

end Cert

end

end AfS.Map
