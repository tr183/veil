/-
Staked Responsibility II, §10: from Proposition 46 to the optimal values. Propositions 47, 48 and 49, Corollary 47.1
(the box rules) and the step of Corollaries 49.1 and 49.2 from dominance to V_R = V_S. Statements first,
3 December 2026; every proof is `sorry` in this file.

What is checked here, and what is assumed.
* The constrained optimum. A class has finitely many deterministic public-history policies (type `Pol`), and
  finitely many scenarios (type `Sc`, nonempty). For each scenario and policy an `Outcome` gives the objective J (A_H,
  or any nondecreasing function of the count path), the outbreak chance O and the expected work per role in each
  round t < H. A controller is a mixture: weights q ≥ 0 summing to 1, putting weight only on policies of the class
  (`ok`). It is feasible if in every scenario and round its expected work is at least the floor, and, if an outbreak
  cap c is declared (`cap = some c`), its outbreak chance is at most c in every scenario. Its value is the largest,
  over scenarios, of its expected objective. `optValue` is the infimum of the values of the feasible mixtures, in
  EReal, so it is ⊤ when no mixture is feasible ("the value is +∞").
* The cap on resources. `PolData` gives each policy, on each path of signals, the reserved units without the
  stake's overhead (`cost`) and the number of staked rounds (`nStaked`); the stake class at overhead c_s allows π
  when cost + c_s · nStaked ≤ C on every path. The simpler class allows π when cost ≤ C on every path and π uses no
  staked action. `uses π a` says that π takes action a on some path; `destake π` replaces each staked action by its
  base action.
* What is assumed, as hypotheses of the theorems (`Facts`), and not proved here:
  - `coupling` is Proposition 46: if, on every action that π uses, p₀ and p₁ are chances in both laws, law Λ' is
    worse than Λ, and one of the two laws has the parent order on those actions, then π's objective and outbreak chance do not fall from Λ to Λ', and none
    of its works rises. Proposition 46 itself (the common-random-numbers coupling) is not checked in Lean.
  - `local_eval`: a policy's outcome depends on the law only through the actions it uses.
  - `destake_eval`: the de-staked policy under Λ has the outcome of π under the law in which each staked action has
    its base action's rates. Both are true of the model by construction (the signals' law does not depend on the
    roles, the actions or φ: premise (I)), but they are not derived from a model of the process here.
  - `destake_cost`, `destake_clean`, `clean_nStaked`: de-staking costs no more on every path, uses no staked action,
    and a policy that uses no staked action has no staked round.
* Not covered: one `Env` serves every scenario, so scenarios with different rates (the three of the outside
  package, used in the reproduction of its certificates) are outside these statements; every map of §10 has one
  scenario. Propositions 50 and 52 are not formalized.
-/
import StakedResponsibility.MapA

open scoped BigOperators

namespace AfS.Map

noncomputable section

/-- The objective, the outbreak chance and the expected work per role in each of H rounds. -/
structure Outcome (H : ℕ) where
  J : ℝ
  O : ℝ
  W : Fin H → ℝ

variable {H : ℕ} {Pol Sc : Type} [Fintype Pol] [Fintype Sc] [Nonempty Sc]

/-- A mixture of deterministic policies. -/
structure Mix (Pol : Type) [Fintype Pol] where
  q : Pol → ℝ
  nonneg : ∀ π, 0 ≤ q π
  total : ∑ π, q π = 1

/-- A mixture is feasible for a class `ok`, the outcomes `out`, the work floor `floor` and an optional outbreak cap. -/
def Mix.Feasible (x : Mix Pol) (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ) :
    Prop :=
  (∀ π, x.q π ≠ 0 → ok π) ∧ (∀ s t, floor ≤ ∑ π, x.q π * (out s π).W t) ∧
    (∀ c, cap = some c → ∀ s, ∑ π, x.q π * (out s π).O ≤ c)

/-- The value of a mixture: the largest, over scenarios, of its expected objective. -/
def Mix.value (x : Mix Pol) (out : Sc → Pol → Outcome H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s => ∑ π, x.q π * (out s π).J)

/-- The optimal value of a class: ⊤ when no mixture is feasible. -/
def optValue (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ) : EReal :=
  ⨅ (x : Mix Pol) (_ : x.Feasible ok out floor cap), ((x.value out : ℝ) : EReal)

/-- **The optimization step of Proposition 47.** If the class can only shrink (`ok'` ⊆ `ok`), and on every policy of
the smaller class the objective and the outbreak chance do not fall and no work rises, then the optimal value does not
fall. -/
theorem optValue_mono (ok ok' : Pol → Prop) (out out' : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (hok : ∀ π, ok' π → ok π)
    (hJ : ∀ s π, ok' π → (out s π).J ≤ (out' s π).J)
    (hO : ∀ s π, ok' π → (out s π).O ≤ (out' s π).O)
    (hW : ∀ s π t, ok' π → (out' s π).W t ≤ (out s π).W t) :
    optValue ok out floor cap ≤ optValue ok' out' floor cap := by
  sorry

/-- **Proposition 48 (inclusion), abstractly:** a larger class has an optimal value no larger. -/
theorem proposition48_abstract (okS okR : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (hSR : ∀ π, okS π → okR π) : optValue okR out floor cap ≤ optValue okS out floor cap := by
  sorry

/-- **Proposition 49, abstractly:** if a map `g` sends each policy of the larger class R to one of the smaller class S
whose objective and outbreak chance are no larger and whose works are no smaller, in every scenario, and S ⊆ R, then
the two optimal values are equal. -/
theorem proposition49_abstract (okS okR : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (hSR : ∀ π, okS π → okR π) (g : Pol → Pol) (hg : ∀ π, okR π → okS (g π))
    (hJ : ∀ s π, okR π → (out s (g π)).J ≤ (out s π).J)
    (hO : ∀ s π, okR π → (out s (g π)).O ≤ (out s π).O)
    (hW : ∀ s π t, okR π → (out s π).W t ≤ (out s (g π)).W t) :
    optValue okR out floor cap = optValue okS out floor cap := by
  sorry

/-! ## The model's classes -/

/-- The per-path data of the policies. -/
structure PolData (Pol Path : Type) where
  cost : Pol → Path → ℕ
  nStaked : Pol → Path → ℕ
  uses : Pol → Action → Prop
  destake : Pol → Pol

/-- The base action of an action: a staked action's base is its developing action; the others are their own base. -/
def baseOf : Action → Action
  | .staked j => .develop j
  | a => a

/-- The stake class at overhead c_s, with the staked versions offered only for the assessments in `offered`
(Corollary 49.2 offers the stake only with an assessment; everywhere else every assessment is offered). -/
def okR {Path : Type} (pd : PolData Pol Path) (C cs : ℕ) (offered : Assess → Prop) (π : Pol) : Prop :=
  (∀ p, pd.cost π p + cs * pd.nStaked π p ≤ C) ∧ ∀ j, pd.uses π (.staked j) → offered j

/-- The simpler class: within the cap on every path, and no staked action. -/
def okS {Path : Type} (pd : PolData Pol Path) (C : ℕ) (π : Pol) : Prop :=
  (∀ p, pd.cost π p ≤ C) ∧ ∀ j, ¬ pd.uses π (.staked j)

/-- What is assumed of the evaluation (see the header): Proposition 46 and two properties of evaluation. -/
structure Facts {Path : Type} (pd : PolData Pol Path) (eval : (Action → Bool → ActRates) → Sc → Pol → Outcome H) :
    Prop where
  coupling : ∀ (Λ Λ' : Action → Bool → ActRates) (π : Pol),
    (∀ a z, pd.uses π a → Chance (Λ a z) ∧ Chance (Λ' a z)) →
    (∀ a z, pd.uses π a → Worse (Λ a z) (Λ' a z)) →
    ((∀ a z, pd.uses π a → Ordered (Λ a z)) ∨ (∀ a z, pd.uses π a → Ordered (Λ' a z))) →
    ∀ s, (eval Λ s π).J ≤ (eval Λ' s π).J ∧ (eval Λ s π).O ≤ (eval Λ' s π).O ∧
      ∀ t, (eval Λ' s π).W t ≤ (eval Λ s π).W t
  local_eval : ∀ (Λ Λ' : Action → Bool → ActRates) (π : Pol), (∀ a z, pd.uses π a → Λ a z = Λ' a z) →
    ∀ s, eval Λ s π = eval Λ' s π
  destake_eval : ∀ (Λ : Action → Bool → ActRates) (π : Pol) s,
    eval Λ s (pd.destake π) = eval (fun a z => Λ (baseOf a) z) s π
  destake_cost : ∀ π p, pd.cost (pd.destake π) p ≤ pd.cost π p
  destake_clean : ∀ π j, ¬ pd.uses (pd.destake π) (.staked j)
  clean_nStaked : ∀ π, (∀ j, ¬ pd.uses π (.staked j)) → ∀ p, pd.nStaked π p = 0

/-- V_R(φ): the stake class's optimal value at φ, with the stake offered for the assessments in `offered`. -/
def VR {Path : Type} (pd : PolData Pol Path) (eval : (Action → Bool → ActRates) → Sc → Pol → Outcome H)
    (E : Env) (C : ℕ) (floor : ℝ) (cap : Option ℝ) (offered : Assess → Prop) (φ : Stake) : EReal :=
  optValue (okR pd C φ.cs offered) (eval (law E φ)) floor cap

/-- V_S at φ (it depends on φ only through ε; `proposition47_VS_eps_only`). -/
def VS {Path : Type} (pd : PolData Pol Path) (eval : (Action → Bool → ActRates) → Sc → Pol → Outcome H)
    (E : Env) (C : ℕ) (floor : ℝ) (cap : Option ℝ) (φ : Stake) : EReal :=
  optValue (okS pd C) (eval (law E φ)) floor cap

variable {Path : Type} (pd : PolData Pol Path) (eval : (Action → Bool → ActRates) → Sc → Pol → Outcome H)

/-- **Proposition 48 (inclusion):** V_R(φ) ≤ V_S, at every φ and for every set of offered assessments. -/
theorem proposition48 (hF : Facts pd eval) (E : Env) (C : ℕ) (floor : ℝ) (cap : Option ℝ) (offered : Assess → Prop) (φ : Stake) :
    VR pd eval E C floor cap offered φ ≤ VS pd eval E C floor cap φ := by
  sorry

/-- **Proposition 47 (the optimal value is monotone).** Under (P), (W) (the domain, with ω ∈ [w_f, 1]) and
Proposition 46 (`Facts`), a move of the stake's parameters in their worse directions, within the domain, does not
lower V_R, with or without an outbreak cap, and does not lower V_S. -/
theorem proposition47 (hF : Facts pd eval) (E : Env) (hE : E.Valid) (C : ℕ) (floor : ℝ) (cap : Option ℝ)
    (offered : Assess → Prop) (φ φ' : Stake) (hφ : InDomain E φ) (hφ' : InDomain E φ') (hle : StakeLE φ φ') :
    VR pd eval E C floor cap offered φ ≤ VR pd eval E C floor cap offered φ' ∧
    VS pd eval E C floor cap φ ≤ VS pd eval E C floor cap φ' := by
  sorry

/-- **Proposition 47, V_S depends on ε alone.** -/
theorem proposition47_VS_eps_only (hF : Facts pd eval) (E : Env) (C : ℕ) (floor : ℝ) (cap : Option ℝ)
    (φ φ' : Stake) (hε : φ.ε = φ'.ε) : VS pd eval E C floor cap φ = VS pd eval E C floor cap φ' := by
  sorry

/-- **Corollary 47.1 (the box rules).** Let φ_b ≼ φ ≼ φ_w in the domain (φ_b the best corner of a box, φ_w the worst;
ε is one of the parameters, so ε_lo is φ_b's and ε_hi is φ_w's). Let U and L be real upper and lower bounds as named.
(i) If the stake class is infeasible at φ_b, both classes are infeasible at φ. (ii) If the simpler class is infeasible
at φ_b and the stake class is feasible at φ_w, then at φ the simpler class is infeasible and the stake class feasible.
(iii) If U_R(φ_w) + m < L_S(φ_b), then V_R(φ) + m < V_S(φ). (iv) If L_R(φ_b) ≥ U_S(φ_w) − m, then
V_S(φ) ≤ V_R(φ) + m. -/
theorem corollary47_1 (hF : Facts pd eval) (E : Env) (hE : E.Valid) (C : ℕ) (floor : ℝ) (cap : Option ℝ)
    (offered : Assess → Prop) (φb φ φw : Stake) (hb : InDomain E φb) (hφ : InDomain E φ) (hw : InDomain E φw)
    (h1 : StakeLE φb φ) (h2 : StakeLE φ φw) (m : ℝ) :
    (VR pd eval E C floor cap offered φb = ⊤ →
      VR pd eval E C floor cap offered φ = ⊤ ∧ VS pd eval E C floor cap φ = ⊤) ∧
    (VS pd eval E C floor cap φb = ⊤ → VR pd eval E C floor cap offered φw < ⊤ →
      VS pd eval E C floor cap φ = ⊤ ∧ VR pd eval E C floor cap offered φ < ⊤) ∧
    (∀ UR LS : ℝ, VR pd eval E C floor cap offered φw ≤ UR → (LS : EReal) ≤ VS pd eval E C floor cap φb →
      UR + m < LS → VR pd eval E C floor cap offered φ + m < VS pd eval E C floor cap φ) ∧
    (∀ LR US : ℝ, (LR : EReal) ≤ VR pd eval E C floor cap offered φb → VS pd eval E C floor cap φw ≤ US →
      US - m ≤ LR → VS pd eval E C floor cap φ ≤ VR pd eval E C floor cap offered φ + m) := by
  sorry

/-- **Proposition 49 (no gain under dominance).** If, for every offered assessment j and both kinds, the staked
action's law is worse than its base action's and has the parent order, then V_R = V_S (with or without an outbreak
cap; c_s ≥ 0 holds since c_s is a natural number). The base actions' parent order comes from the environment and
ε ≥ 0, εη ≤ 1; the offered staked actions' p₀, p₁ must be chances (`hch`), as every law of the model's are. -/
theorem proposition49 (hF : Facts pd eval) (E : Env) (hE : E.Valid) (C : ℕ) (floor : ℝ) (cap : Option ℝ)
    (offered : Assess → Prop) (φ : Stake) (hε : 0 ≤ φ.ε) (hεη : ∀ z, φ.ε * E.η z ≤ 1)
    (hdom : ∀ j, offered j → ∀ z, Worse (law E φ (.develop j) z) (law E φ (.staked j) z))
    (hord : ∀ j, offered j → ∀ z, Ordered (law E φ (.staked j) z))
    (hch : ∀ j, offered j → ∀ z, Chance (law E φ (.staked j) z)) :
    VR pd eval E C floor cap offered φ = VS pd eval E C floor cap φ := by
  sorry

/-- **Corollary 49.1 (no care, no gain):** with ρ = 1 and ν_s = ν, V_R = V_S for every θ, χ, c_s and ω in the
domain, every assessment offered. -/
theorem corollary49_1 (hF : Facts pd eval) (E : Env) (hE : E.Valid) (C : ℕ) (floor : ℝ) (cap : Option ℝ)
    (φ : Stake) (hφ : InDomain E φ) (hρ : φ.ρ = 1) (hν : φ.νs = E.ν) :
    VR pd eval E C floor cap (fun _ => True) φ = VS pd eval E C floor cap φ := by
  sorry

/-- **Corollary 49.2 (concealment that undoes care):** with χ = 1, ν_s = ν, the stake offered only with an assessment
(light or strong, each with d_j > 0), μ, w_f, ρ > 0 and εη_n < 1, if θ ≥ θ_p,j and θ ≥ θ_w,j for both assessments,
then V_R = V_S. -/
theorem corollary49_2 (hF : Facts pd eval) (E : Env) (hE : E.Valid) (C : ℕ) (floor : ℝ) (cap : Option ℝ)
    (φ : Stake) (hφ : InDomain E φ) (hχ : φ.χ = 1) (hν : φ.νs = E.ν) (hμ : 0 < E.μ) (hwf : 0 < E.wf)
    (hρ : 0 < φ.ρ) (hη : φ.ε * E.η false < 1)
    (hd : ∀ j, j ≠ .none → 0 < E.d j)
    (hθp : ∀ j, j ≠ .none → thetaP (E.d j) (E.f j) (φ.ε * E.η false) φ.ρ ≤ φ.θ)
    (hθw : ∀ j, j ≠ .none → thetaW φ.ω E.wf E.μ φ.ρ (E.d j) (E.f j) (φ.ε * E.η false) ≤ φ.θ) :
    VR pd eval E C floor cap (fun j => j ≠ .none) φ = VS pd eval E C floor cap φ := by
  sorry

end

end AfS.Map
