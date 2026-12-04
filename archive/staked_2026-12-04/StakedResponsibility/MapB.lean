/-
Staked Responsibility II, §10: from Proposition 46 to the optimal values. Propositions 47, 48 and 49, Corollary 47.1
(the box rules) and the step of Corollaries 49.1 and 49.2 from dominance to V_R = V_S. Statements first,
3 December 2026; this file holds the proofs, after each statement.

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

/-- A sum weighted by a mixture compares termwise on its support. -/
theorem Mix.sum_le_of_support (x : Mix Pol) (f g : Pol → ℝ) (h : ∀ π, x.q π ≠ 0 → f π ≤ g π) :
    ∑ π, x.q π * f π ≤ ∑ π, x.q π * g π := by
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hq : x.q π = 0
  · simp [hq]
  · exact mul_le_mul_of_nonneg_left (h π hq) (x.nonneg π)

/-- **The optimization step of Proposition 47.** If the class can only shrink (`ok'` ⊆ `ok`), and on every policy of
the smaller class the objective and the outbreak chance do not fall and no work rises, then the optimal value does not
fall. -/
theorem optValue_mono (ok ok' : Pol → Prop) (out out' : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (hok : ∀ π, ok' π → ok π)
    (hJ : ∀ s π, ok' π → (out s π).J ≤ (out' s π).J)
    (hO : ∀ s π, ok' π → (out s π).O ≤ (out' s π).O)
    (hW : ∀ s π t, ok' π → (out' s π).W t ≤ (out s π).W t) :
    optValue ok out floor cap ≤ optValue ok' out' floor cap := by
  unfold optValue
  refine le_iInf₂ fun x hx => ?_
  have hsupp : ∀ π, x.q π ≠ 0 → ok' π := hx.1
  have hfeas : x.Feasible ok out floor cap := by
    refine ⟨fun π h => hok π (hsupp π h), fun s t => ?_, fun c hc s => ?_⟩
    · exact (hx.2.1 s t).trans (x.sum_le_of_support _ _ fun π h => hW s π t (hsupp π h))
    · exact (x.sum_le_of_support _ _ fun π h => hO s π (hsupp π h)).trans (hx.2.2 c hc s)
  refine iInf₂_le_of_le x hfeas (EReal.coe_le_coe_iff.2 ?_)
  unfold Mix.value
  refine Finset.sup'_le _ _ fun s _ => ?_
  exact (x.sum_le_of_support _ _ fun π h => hJ s π (hsupp π h)).trans
    (Finset.le_sup' (fun s => ∑ π, x.q π * (out' s π).J) (Finset.mem_univ s))

/-- **Proposition 48 (inclusion), abstractly:** a larger class has an optimal value no larger. -/
theorem proposition48_abstract (okS okR : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (hSR : ∀ π, okS π → okR π) : optValue okR out floor cap ≤ optValue okS out floor cap := by
  exact optValue_mono okR okS out out floor cap hSR (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

open Classical in
/-- The image of a mixture under a map of policies. -/
def Mix.push (x : Mix Pol) (g : Pol → Pol) : Mix Pol where
  q π' := ∑ π, if g π = π' then x.q π else 0
  nonneg π' := Finset.sum_nonneg fun π _ => by split_ifs <;> simp [x.nonneg π]
  total := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact x.total

open Classical in
theorem Mix.push_sum (x : Mix Pol) (g : Pol → Pol) (F : Pol → ℝ) :
    ∑ π', (x.push g).q π' * F π' = ∑ π, x.q π * F (g π) := by
  simp only [Mix.push, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [ite_mul]

/-- **Proposition 49, abstractly:** if a map `g` sends each policy of the larger class R to one of the smaller class S
whose objective and outbreak chance are no larger and whose works are no smaller, in every scenario, and S ⊆ R, then
the two optimal values are equal. -/
theorem proposition49_abstract (okS okR : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (hSR : ∀ π, okS π → okR π) (g : Pol → Pol) (hg : ∀ π, okR π → okS (g π))
    (hJ : ∀ s π, okR π → (out s (g π)).J ≤ (out s π).J)
    (hO : ∀ s π, okR π → (out s (g π)).O ≤ (out s π).O)
    (hW : ∀ s π t, okR π → (out s π).W t ≤ (out s (g π)).W t) :
    optValue okR out floor cap = optValue okS out floor cap := by
  classical
  refine le_antisymm (proposition48_abstract okS okR out floor cap hSR) ?_
  unfold optValue
  refine le_iInf₂ fun x hx => ?_
  have hsupp : ∀ π, x.q π ≠ 0 → okR π := hx.1
  have hfeas : (x.push g).Feasible okS out floor cap := by
    refine ⟨fun π' h => ?_, fun s t => ?_, fun c hc s => ?_⟩
    · by_contra hn
      apply h
      refine Finset.sum_eq_zero fun π _ => ?_
      split_ifs with hg'
      · by_contra hq
        exact hn (hg' ▸ hg π (hsupp π hq))
      · rfl
    · rw [Mix.push_sum]
      exact (hx.2.1 s t).trans (x.sum_le_of_support _ _ fun π h => hW s π t (hsupp π h))
    · rw [Mix.push_sum]
      exact (x.sum_le_of_support _ _ fun π h => hO s π (hsupp π h)).trans (hx.2.2 c hc s)
  refine iInf₂_le_of_le (x.push g) hfeas (EReal.coe_le_coe_iff.2 ?_)
  unfold Mix.value
  refine Finset.sup'_le _ _ fun s _ => ?_
  rw [Mix.push_sum]
  exact (x.sum_le_of_support _ _ fun π h => hJ s π (hsupp π h)).trans
    (Finset.le_sup' (fun s => ∑ π, x.q π * (out s π).J) (Finset.mem_univ s))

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

theorem okS_okR (hF : Facts pd eval) (C cs : ℕ)
    (offered : Assess → Prop) (π : Pol) (h : okS pd C π) : okR pd C cs offered π := by
  refine ⟨fun p => ?_, fun j hj => absurd hj (h.2 j)⟩
  rw [hF.clean_nStaked π h.2 p]
  simpa using h.1 p

/-- **Proposition 48 (inclusion):** V_R(φ) ≤ V_S, at every φ and for every set of offered assessments. -/
theorem proposition48 (hF : Facts pd eval) (E : Env) (C : ℕ) (floor : ℝ) (cap : Option ℝ) (offered : Assess → Prop) (φ : Stake) :
    VR pd eval E C floor cap offered φ ≤ VS pd eval E C floor cap φ := by
  exact proposition48_abstract _ _ _ floor cap (okS_okR pd eval hF C φ.cs offered)

/-- **Proposition 47 (the optimal value is monotone).** Under (P), (W) (the domain, with ω ∈ [w_f, 1]) and
Proposition 46 (`Facts`), a move of the stake's parameters in their worse directions, within the domain, does not
lower V_R, with or without an outbreak cap, and does not lower V_S. -/
theorem proposition47 (hF : Facts pd eval) (E : Env) (hE : E.Valid) (C : ℕ) (floor : ℝ) (cap : Option ℝ)
    (offered : Assess → Prop) (φ φ' : Stake) (hφ : InDomain E φ) (hφ' : InDomain E φ') (hle : StakeLE φ φ') :
    VR pd eval E C floor cap offered φ ≤ VR pd eval E C floor cap offered φ' ∧
    VS pd eval E C floor cap φ ≤ VS pd eval E C floor cap φ' := by
  have hW1 : ∀ a z, Worse (law E φ a z) (law E φ' a z) := fun a z => law_worse E φ φ' hE hφ hφ' hle a z
  have hcoup : ∀ π s, (eval (law E φ) s π).J ≤ (eval (law E φ') s π).J ∧
      (eval (law E φ) s π).O ≤ (eval (law E φ') s π).O ∧
      ∀ t, (eval (law E φ') s π).W t ≤ (eval (law E φ) s π).W t := fun π =>
    hF.coupling _ _ π (fun a z _ => ⟨law_chance E φ hE hφ a z, law_chance E φ' hE hφ' a z⟩)
      (fun a z _ => hW1 a z) (Or.inl fun a z _ => law_ordered E φ hE hφ a z)
  refine ⟨?_, ?_⟩
  · refine optValue_mono _ _ _ _ floor cap (fun π h => ⟨fun p => ?_, h.2⟩) (fun s π _ => (hcoup π s).1)
      (fun s π _ => (hcoup π s).2.1) (fun s π t _ => (hcoup π s).2.2 t)
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle.2.2.2.1) _) (h.1 p)
  · exact optValue_mono _ _ _ _ floor cap (fun π h => h) (fun s π _ => (hcoup π s).1)
      (fun s π _ => (hcoup π s).2.1) (fun s π t _ => (hcoup π s).2.2 t)

theorem eval_eq_on_okS (hF : Facts pd eval) (E : Env) (C : ℕ)
    (φ φ' : Stake) (hε : φ.ε = φ'.ε) (π : Pol) (h : okS pd C π) (s : Sc) :
    eval (law E φ) s π = eval (law E φ') s π := by
  refine hF.local_eval _ _ π (fun a z ha => ?_) s
  have b := law_base_eps_only E φ φ' hε z
  cases a with
  | retain => exact b.1
  | fallback => exact b.2.1
  | develop j => exact b.2.2 j
  | staked j => exact absurd ha (h.2 j)

/-- **Proposition 47, V_S depends on ε alone.** -/
theorem proposition47_VS_eps_only (hF : Facts pd eval) (E : Env) (C : ℕ) (floor : ℝ) (cap : Option ℝ)
    (φ φ' : Stake) (hε : φ.ε = φ'.ε) : VS pd eval E C floor cap φ = VS pd eval E C floor cap φ' := by
  have e := eval_eq_on_okS pd eval hF E C φ φ' hε
  refine le_antisymm ?_ ?_
  · exact optValue_mono _ _ _ _ floor cap (fun π h => h) (fun s π h => by rw [e π h s])
      (fun s π h => by rw [e π h s]) (fun s π t h => by rw [e π h s])
  · exact optValue_mono _ _ _ _ floor cap (fun π h => h) (fun s π h => by rw [e π h s])
      (fun s π h => by rw [e π h s]) (fun s π t h => by rw [e π h s])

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
  have mR1 := (proposition47 pd eval hF E hE C floor cap offered φb φ hb hφ h1).1
  have mR2 := (proposition47 pd eval hF E hE C floor cap offered φ φw hφ hw h2).1
  have mS1 := (proposition47 pd eval hF E hE C floor cap offered φb φ hb hφ h1).2
  have mS2 := (proposition47 pd eval hF E hE C floor cap offered φ φw hφ hw h2).2
  have incl := proposition48 pd eval hF E C floor cap offered φ
  refine ⟨fun h => ?_, fun hS hR => ?_, fun UR LS hU hL hm => ?_, fun LR US hL hU hm => ?_⟩
  · have : VR pd eval E C floor cap offered φ = ⊤ := top_le_iff.1 (h ▸ mR1)
    exact ⟨this, top_le_iff.1 (this ▸ incl)⟩
  · exact ⟨top_le_iff.1 (hS ▸ mS1), lt_of_le_of_lt mR2 hR⟩
  · calc VR pd eval E C floor cap offered φ + m ≤ (UR : EReal) + m := add_le_add (mR2.trans hU) le_rfl
      _ = ((UR + m : ℝ) : EReal) := by norm_cast
      _ < (LS : EReal) := EReal.coe_lt_coe_iff.2 hm
      _ ≤ VS pd eval E C floor cap φ := hL.trans mS1
  · calc VS pd eval E C floor cap φ ≤ (US : EReal) := mS2.trans hU
      _ ≤ ((LR + m : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
      _ = (LR : EReal) + m := by norm_cast
      _ ≤ VR pd eval E C floor cap offered φ + m := add_le_add (hL.trans mR1) le_rfl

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
  set Λ := law E φ with hΛ
  have base := law_base_ordered_chance E φ hE hε hεη
  -- every action other than an offered staked one is ordered and has chances
  have hok : ∀ a z, (∀ j, a = .staked j → offered j) → Ordered (Λ a z) ∧ Chance (Λ a z) := by
    intro a z ha
    cases a with
    | retain => exact (base z).1
    | fallback => exact (base z).2.1
    | develop j => exact (base z).2.2 j
    | staked j => exact ⟨hord j (ha j rfl) z, hch j (ha j rfl) z⟩
  have hbase : ∀ a z, (∀ j, a = .staked j → offered j) → Ordered (Λ (baseOf a) z) ∧ Chance (Λ (baseOf a) z) := by
    intro a z _
    cases a with
    | retain => exact (base z).1
    | fallback => exact (base z).2.1
    | develop j => exact (base z).2.2 j
    | staked j => exact (base z).2.2 j
  have key : ∀ π, okR pd C φ.cs offered π → ∀ s, (eval Λ s (pd.destake π)).J ≤ (eval Λ s π).J ∧
      (eval Λ s (pd.destake π)).O ≤ (eval Λ s π).O ∧
      ∀ t, (eval Λ s π).W t ≤ (eval Λ s (pd.destake π)).W t := by
    intro π hπ s
    have hoff : ∀ a, pd.uses π a → ∀ j, a = .staked j → offered j := fun a ha j hj => hπ.2 j (hj ▸ ha)
    rw [hF.destake_eval Λ π s]
    refine hF.coupling (fun a z => Λ (baseOf a) z) Λ π (fun a z ha => ⟨(hbase a z (hoff a ha)).2,
      (hok a z (hoff a ha)).2⟩) (fun a z ha => ?_) (Or.inr fun a z ha => (hok a z (hoff a ha)).1) s
    cases a with
    | retain => exact worse_refl _
    | fallback => exact worse_refl _
    | develop j => exact worse_refl _
    | staked j => exact hdom j (hoff _ ha j rfl) z
  refine proposition49_abstract (okS pd C) (okR pd C φ.cs offered) (eval Λ) floor cap
    (okS_okR pd eval hF C φ.cs offered) pd.destake (fun π hπ => ⟨fun p => ?_, hF.destake_clean π⟩)
    (fun s π h => (key π h s).1) (fun s π h => (key π h s).2.1) (fun s π t h => (key π h s).2.2 t)
  exact (hF.destake_cost π p).trans (le_trans (Nat.le_add_right _ _) (hπ.1 p))

/-- **Corollary 49.1 (no care, no gain):** with ρ = 1 and ν_s = ν, V_R = V_S for every θ, χ, c_s and ω in the
domain, every assessment offered. -/
theorem corollary49_1 (hF : Facts pd eval) (E : Env) (hE : E.Valid) (C : ℕ) (floor : ℝ) (cap : Option ℝ)
    (φ : Stake) (hφ : InDomain E φ) (hρ : φ.ρ = 1) (hν : φ.νs = E.ν) :
    VR pd eval E C floor cap (fun _ => True) φ = VS pd eval E C floor cap φ := by
  exact proposition49 pd eval hF E hE C floor cap _ φ hφ.ε_nonneg hφ.εη_le
    (fun j _ z => (corollary49_1_dominance E φ hE hφ hρ hν j z).1)
    (fun j _ z => (corollary49_1_dominance E φ hE hφ hρ hν j z).2)
    (fun j _ z => law_chance E φ hE hφ _ z)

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
  exact proposition49 pd eval hF E hE C floor cap _ φ hφ.ε_nonneg hφ.εη_le
    (fun j hj z => (corollary49_2_dominance E φ hE hφ hχ hν j hj (hd j hj) hμ hwf hρ hη (hθp j hj) (hθw j hj) z).1)
    (fun j hj z => (corollary49_2_dominance E φ hE hφ hχ hν j hj (hd j hj) hμ hwf hρ hη (hθp j hj) (hθw j hj) z).2)
    (fun j _ z => law_chance E φ hE hφ _ z)

end

end AfS.Map
