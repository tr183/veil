/-
Staked Responsibility II, §10: Proposition 46 (order for a fixed public-history policy) and Proposition 50 (a bound
through the simpler class) in a model of the process, and MapB's Propositions 47, 48 and 49, Corollary 47.1 and
Corollaries 49.1 and 49.2 restated for that model without MapB's hypothesis `Facts`. Statements first,
3 December 2026; every proof is `sorry` in this file.
Paper: drafts/Answering_for_Successors_II_Mathematics.md, §10; model and proofs on paper in
decision_map_2026-12-03/MAP.md, §§1 and 3.

The model of the process (MAP §§1.1–1.6).
* N roles. A state is `x : Fin N → Bool`, `x i = true` when role i's occupant is bad. States are ordered pointwise,
  with false < true.
* H rounds, numbered 0, …, H − 1 here (round t here is round t + 1 of the paper). An exogenous draw
  `ξ : Fin H → Bool × Sig` gives each round's kind (true = blind) and its signal, from a finite alphabet `Sig`. In
  scenario s the draw has the law `exo s` (nonnegative weights summing to 1). This is premise (I): the joint law of
  the kinds and signals is fixed by the scenario and does not depend on the roles, the actions, the policy or the
  rates. Any such law is allowed; kinds drawn independently by round, as in the paper, are a special case.
* A deterministic public-history policy (`DPol`) chooses the action of round t from the signals of rounds 0, …, t
  (`Hist`). The controller's own past actions and the budget left are functions of these signals, so this is every
  deterministic public-history policy. It never sees the states, the kinds or the rejections.
* Given the draw, the roles move independently: in round t, with action a_t and kind z_t, a role whose occupant is
  of kind b has a bad next occupant with chance p_b(a_t, z_t) (`kern`). `run qs F x` is the expectation of a
  functional F of the path [x, x₁, …, x_k] of states when round t uses the chances qs[t]; it is a finite sum.
* The outcome (`evalM`) is MapB's `Outcome`. The objective J and the outbreak chance O are the expectations of
  functionals `obj` and `outb` of the path [x₀, …, x_H] that are nondecreasing in it (`PathMono`). A_H, the final
  share and the outbreak indicator are instances (`AHpath_mono`, `finalShare_mono`, `outbreak_mono`), and so is every
  nondecreasing function of the count path (`pathMono_of_counts`). The work W t is the expected mean work per role in
  round t, (1/N) Σ_i w_{x_t i}(a_t, z_t), averaged over the signals.
* The cost of a policy on a path of signals is the sum over rounds of the reserved units (`units`) of its actions'
  base actions, and its staked rounds are counted (`polData`); with MapB's `okR` this is MAP §1.5's cap, c_s more per
  staked round. `uses π a` says that π takes a at some history.

What is proved.
* Proposition 46 for fixed kinds and actions (`run_le_run`), and for the model in the form of MapB's
  `Facts.coupling` (`proposition46`); the other five fields of `Facts` for the model (`facts_model`). So MapB's
  Propositions 47, 48 and 49, Corollary 47.1 and Corollaries 49.1 and 49.2 hold for this model with no hypothesis
  beyond their own; they are restated below.
* Proposition 50 for A_H with no cap on the outbreak chance, and its form for the final share (MAP §3: (H + 1)/2
  replaced by H).
Not covered: rates that change by round (contexts), scenarios with different rates (one `Env` serves all, as in
MapB), Proposition 50 with an outbreak cap, and Proposition 52.
-/
import StakedResponsibility.MapB

open scoped BigOperators

namespace AfS.Map

noncomputable section

instance : Fintype Assess where
  elems := {.none, .light, .strong}
  complete j := by cases j <;> simp

instance : Fintype Action where
  elems := {.retain, .fallback} ∪ Finset.univ.image Action.develop ∪ Finset.univ.image Action.staked
  complete a := by cases a <;> simp

/-! ## The roles, given the kinds and the actions -/

/-- The chance that a variable that is true with chance r takes the value b. -/
def bern (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

/-- One round's kernel from state x to state y: each role independently, a role whose occupant is of kind b having a
bad next occupant with chance q b. -/
def kern {N : ℕ} (q : Bool → ℝ) (x y : Fin N → Bool) : ℝ := ∏ i, bern (q (x i)) (y i)

/-- The expectation of a functional F of the path of states [x, x₁, …, x_k] from x, round t using the chances
qs[t]. -/
def run {N : ℕ} : List (Bool → ℝ) → (List (Fin N → Bool) → ℝ) → (Fin N → Bool) → ℝ
  | [], F, x => F [x]
  | q :: qs, F, x => ∑ y, kern q x y * run qs (fun l => F (x :: l)) y

/-- A functional of the path is nondecreasing: it does not fall when every state of the path rises. -/
def PathMono {N : ℕ} (F : List (Fin N → Bool) → ℝ) : Prop :=
  ∀ l l' : List (Fin N → Bool), List.Forall₂ (· ≤ ·) l l' → F l ≤ F l'

/-- q b is a chance for both kinds of occupant. -/
def ChanceFn (q : Bool → ℝ) : Prop := ∀ b, 0 ≤ q b ∧ q b ≤ 1

/-- The parent order for the chances: p₀ ≤ p₁. -/
def OrderedFn (q : Bool → ℝ) : Prop := q false ≤ q true

/-- **Proposition 46, for fixed kinds and actions.** Let two sequences of rounds have the same length, the chances of
the second no smaller round by round, every chance in [0, 1], and the parent order in every round of one of the two
(either suffices). Then from states x ≤ x' every nondecreasing functional of the path has an expectation no larger
under the first. -/
theorem run_le_run {N : ℕ} (qs qs' : List (Bool → ℝ))
    (hle : List.Forall₂ (fun q q' => ∀ b, q b ≤ q' b) qs qs')
    (hc : ∀ q ∈ qs, ChanceFn q) (hc' : ∀ q ∈ qs', ChanceFn q)
    (hord : (∀ q ∈ qs, OrderedFn q) ∨ (∀ q ∈ qs', OrderedFn q))
    (F : List (Fin N → Bool) → ℝ) (hF : PathMono F) (x x' : Fin N → Bool) (hx : x ≤ x') :
    run qs F x ≤ run qs' F x' := by
  sorry

/-! ## Functionals of the path -/

/-- The number of bad roles in a state. -/
def cnt {N : ℕ} (x : Fin N → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- **Every nondecreasing function of the count path is covered:** if g does not fall when every count rises, then
g applied to the counts of a path is `PathMono`. -/
theorem pathMono_of_counts {N : ℕ} (g : List ℕ → ℝ)
    (hg : ∀ c c' : List ℕ, List.Forall₂ (· ≤ ·) c c' → g c ≤ g c') :
    PathMono (fun l : List (Fin N → Bool) => g (l.map cnt)) := by
  sorry

/-- B_t: the count at time t of a path [x₀, …, x_H] (0 if the path is shorter). -/
def countAt {N : ℕ} (t : ℕ) (l : List (Fin N → Bool)) : ℝ :=
  match l[t]? with
  | some x => (cnt x : ℝ)
  | none => 0

/-- A_H = (1/(NH)) Σ_{t=1}^{H} B_t. -/
def AHpath (N H : ℕ) (l : List (Fin N → Bool)) : ℝ := (∑ t ∈ Finset.range H, countAt (t + 1) l) / (N * H)

/-- The final share B_H/N. -/
def finalShare (N H : ℕ) (l : List (Fin N → Bool)) : ℝ := countAt H l / N

open Classical in
/-- The outbreak indicator: 1 if B_t ≥ h for some t from 1 to H, else 0. -/
def outbreak (N H : ℕ) (h : ℝ) (l : List (Fin N → Bool)) : ℝ :=
  if ∃ t ∈ Finset.Icc 1 H, h ≤ countAt (N := N) t l then 1 else 0

theorem AHpath_mono (N H : ℕ) : PathMono (AHpath N H) := by
  sorry

theorem finalShare_mono (N H : ℕ) : PathMono (finalShare N H) := by
  sorry

theorem outbreak_mono (N H : ℕ) (h : ℝ) : PathMono (outbreak N H h) := by
  sorry

/-! ## The model -/

/-- The history of signals at round t: the signals of rounds 0, …, t. -/
abbrev Hist (H : ℕ) (Sig : Type) := Σ t : Fin H, (Fin (t.val + 1) → Sig)

/-- A deterministic public-history policy: an action for every history of signals. -/
abbrev DPol (H : ℕ) (Sig : Type) := Hist H Sig → Action

/-- The history at round t of a path of signals. -/
def histAt {H : ℕ} {Sig : Type} (p : Fin H → Sig) (t : Fin H) : Hist H Sig :=
  ⟨t, fun i => p ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩⟩

/-- The model: in each scenario, the law of the kinds and signals (premise (I)) and the start; the objective and the
outbreak functional, both nondecreasing in the path. -/
structure Model (N H : ℕ) (Sig Sc : Type) [Fintype Sig] where
  exo : Sc → (Fin H → Bool × Sig) → ℝ
  exo_nonneg : ∀ s ξ, 0 ≤ exo s ξ
  exo_sum : ∀ s, ∑ ξ, exo s ξ = 1
  x0 : Sc → Fin N → Bool
  obj : List (Fin N → Bool) → ℝ
  obj_mono : PathMono obj
  outb : List (Fin N → Bool) → ℝ
  outb_mono : PathMono outb

/-- p_b of an action's rates. -/
def pFn (r : ActRates) (b : Bool) : ℝ := if b then r.p1 else r.p0

/-- w_b of an action's rates. -/
def wFn (r : ActRates) (b : Bool) : ℝ := if b then r.w1 else r.w0

/-- The action of π in round t under the draw ξ: it sees the signals only. -/
def actAt {H : ℕ} {Sig : Type} (π : DPol H Sig) (ξ : Fin H → Bool × Sig) (t : Fin H) : Action :=
  π (histAt (fun u => (ξ u).2) t)

/-- The chances of the H rounds under the law Λ, the policy π and the draw ξ. -/
def rates {H : ℕ} {Sig : Type} (Λ : Action → Bool → ActRates) (π : DPol H Sig) (ξ : Fin H → Bool × Sig) :
    List (Bool → ℝ) :=
  (List.finRange H).map fun t => pFn (Λ (actAt π ξ t) (ξ t).1)

/-- The mean work per role at time t of a path, under rates r (0 if the path is shorter). -/
def workAt {N : ℕ} (r : ActRates) (t : ℕ) (l : List (Fin N → Bool)) : ℝ :=
  match l[t]? with
  | some x => (∑ i, wFn r (x i)) / N
  | none => 0

/-- The outcome of π under the law Λ in scenario s. -/
def evalM {N H : ℕ} {Sig Sc : Type} [Fintype Sig] (M : Model N H Sig Sc) (Λ : Action → Bool → ActRates) (s : Sc)
    (π : DPol H Sig) : Outcome H where
  J := ∑ ξ, M.exo s ξ * run (rates Λ π ξ) M.obj (M.x0 s)
  O := ∑ ξ, M.exo s ξ * run (rates Λ π ξ) M.outb (M.x0 s)
  W t := ∑ ξ, M.exo s ξ * run (rates Λ π ξ) (workAt (Λ (actAt π ξ t) (ξ t).1) t.val) (M.x0 s)

/-- Whether an action is staked. -/
def isStaked : Action → Bool
  | .staked _ => true
  | _ => false

/-- The policies' data: cost without the overhead, staked rounds, use, and de-staking. -/
def polData {H : ℕ} {Sig : Type} (units : Action → ℕ) : PolData (DPol H Sig) (Fin H → Sig) where
  cost π p := ∑ t, units (baseOf (π (histAt p t)))
  nStaked π p := (Finset.univ.filter fun t => isStaked (π (histAt p t)) = true).card
  uses π a := ∃ h, π h = a
  destake π h := baseOf (π h)

variable {N H : ℕ} {Sig Sc : Type} [Fintype Sig] [DecidableEq Sig] [Fintype Sc] [Nonempty Sc]

/-! ## Proposition 46 and the facts MapB assumed -/

/-- **Proposition 46 (order for a fixed public-history policy).** If, on every action that π uses, p₀ and p₁ are
chances in both laws, Λ' is worse than Λ, and one of the two laws has the parent order (p₀ ≤ p₁ and w₀ ≥ w₁) on
those actions, then π's objective and outbreak chance do not fall from Λ to Λ', and none of its works rises. -/
theorem proposition46 (M : Model N H Sig Sc) (Λ Λ' : Action → Bool → ActRates) (π : DPol H Sig)
    (hch : ∀ a z, (∃ h, π h = a) → Chance (Λ a z) ∧ Chance (Λ' a z))
    (hw : ∀ a z, (∃ h, π h = a) → Worse (Λ a z) (Λ' a z))
    (hord : (∀ a z, (∃ h, π h = a) → Ordered (Λ a z)) ∨ (∀ a z, (∃ h, π h = a) → Ordered (Λ' a z)))
    (s : Sc) :
    (evalM M Λ s π).J ≤ (evalM M Λ' s π).J ∧ (evalM M Λ s π).O ≤ (evalM M Λ' s π).O ∧
      ∀ t, (evalM M Λ' s π).W t ≤ (evalM M Λ s π).W t := by
  sorry

/-- **MapB's `Facts` hold for the model**, for any reserved units. -/
theorem facts_model (M : Model N H Sig Sc) (units : Action → ℕ) :
    Facts (polData (H := H) (Sig := Sig) units) (evalM M) := by
  sorry

/-! ## MapB's results for the model, without `Facts` -/

/-- **Proposition 48 (inclusion), for the model.** -/
theorem proposition48_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (C : ℕ) (floor : ℝ)
    (cap : Option ℝ) (offered : Assess → Prop) (φ : Stake) :
    VR (polData units) (evalM M) E C floor cap offered φ ≤ VS (polData units) (evalM M) E C floor cap φ := by
  sorry

/-- **Proposition 47 (the optimal value is monotone), for the model.** -/
theorem proposition47_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (hE : E.Valid) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (offered : Assess → Prop) (φ φ' : Stake) (hφ : InDomain E φ)
    (hφ' : InDomain E φ') (hle : StakeLE φ φ') :
    VR (polData units) (evalM M) E C floor cap offered φ ≤ VR (polData units) (evalM M) E C floor cap offered φ' ∧
    VS (polData units) (evalM M) E C floor cap φ ≤ VS (polData units) (evalM M) E C floor cap φ' := by
  sorry

/-- **Proposition 47, V_S depends on ε alone, for the model.** -/
theorem proposition47_VS_eps_only_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (φ φ' : Stake) (hε : φ.ε = φ'.ε) :
    VS (polData units) (evalM M) E C floor cap φ = VS (polData units) (evalM M) E C floor cap φ' := by
  sorry

/-- **Corollary 47.1 (the box rules), for the model.** -/
theorem corollary47_1_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (hE : E.Valid) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (offered : Assess → Prop) (φb φ φw : Stake) (hb : InDomain E φb)
    (hφ : InDomain E φ) (hw : InDomain E φw) (h1 : StakeLE φb φ) (h2 : StakeLE φ φw) (m : ℝ) :
    (VR (polData units) (evalM M) E C floor cap offered φb = ⊤ →
      VR (polData units) (evalM M) E C floor cap offered φ = ⊤ ∧ VS (polData units) (evalM M) E C floor cap φ = ⊤) ∧
    (VS (polData units) (evalM M) E C floor cap φb = ⊤ → VR (polData units) (evalM M) E C floor cap offered φw < ⊤ →
      VS (polData units) (evalM M) E C floor cap φ = ⊤ ∧ VR (polData units) (evalM M) E C floor cap offered φ < ⊤) ∧
    (∀ UR LS : ℝ, VR (polData units) (evalM M) E C floor cap offered φw ≤ UR →
      (LS : EReal) ≤ VS (polData units) (evalM M) E C floor cap φb →
      UR + m < LS → VR (polData units) (evalM M) E C floor cap offered φ + m < VS (polData units) (evalM M) E C floor cap φ) ∧
    (∀ LR US : ℝ, (LR : EReal) ≤ VR (polData units) (evalM M) E C floor cap offered φb →
      VS (polData units) (evalM M) E C floor cap φw ≤ US →
      US - m ≤ LR → VS (polData units) (evalM M) E C floor cap φ ≤ VR (polData units) (evalM M) E C floor cap offered φ + m) := by
  sorry

/-- **Proposition 49 (no gain under dominance), for the model.** -/
theorem proposition49_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (hE : E.Valid) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (offered : Assess → Prop) (φ : Stake) (hε : 0 ≤ φ.ε)
    (hεη : ∀ z, φ.ε * E.η z ≤ 1)
    (hdom : ∀ j, offered j → ∀ z, Worse (law E φ (.develop j) z) (law E φ (.staked j) z))
    (hord : ∀ j, offered j → ∀ z, Ordered (law E φ (.staked j) z))
    (hch : ∀ j, offered j → ∀ z, Chance (law E φ (.staked j) z)) :
    VR (polData units) (evalM M) E C floor cap offered φ = VS (polData units) (evalM M) E C floor cap φ := by
  sorry

/-- **Corollary 49.1 (no care, no gain), for the model.** -/
theorem corollary49_1_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (hE : E.Valid) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (φ : Stake) (hφ : InDomain E φ) (hρ : φ.ρ = 1) (hν : φ.νs = E.ν) :
    VR (polData units) (evalM M) E C floor cap (fun _ => True) φ = VS (polData units) (evalM M) E C floor cap φ := by
  sorry

/-- **Corollary 49.2 (concealment that undoes care), for the model.** -/
theorem corollary49_2_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (hE : E.Valid) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (φ : Stake) (hφ : InDomain E φ) (hχ : φ.χ = 1) (hν : φ.νs = E.ν)
    (hμ : 0 < E.μ) (hwf : 0 < E.wf) (hρ : 0 < φ.ρ) (hη : φ.ε * E.η false < 1)
    (hd : ∀ j, j ≠ .none → 0 < E.d j)
    (hθp : ∀ j, j ≠ .none → thetaP (E.d j) (E.f j) (φ.ε * E.η false) φ.ρ ≤ φ.θ)
    (hθw : ∀ j, j ≠ .none → thetaW φ.ω E.wf E.μ φ.ρ (E.d j) (E.f j) (φ.ε * E.η false) ≤ φ.θ) :
    VR (polData units) (evalM M) E C floor cap (fun j => j ≠ .none) φ = VS (polData units) (evalM M) E C floor cap φ := by
  sorry

/-! ## Proposition 50 -/

/-- **Proposition 50 (a bound through the simpler class), for A_H.** Let δ bound |p_x(a*) − p_x(a)| over both kinds,
both parents and every staked action a* with its base a, and let δ_w ≥ 0 bound w_x(a*) − w_x(a). With no cap on the
outbreak chance, V_S at the work floor w̲ − δ_w − (H − 1)δ is at most V_R at w̲ plus (H + 1)δ/2. -/
theorem proposition50 (M : Model N H Sig Sc) (hobj : M.obj = AHpath N H) (units : Action → ℕ) (E : Env)
    (hE : E.Valid) (C : ℕ) (floor : ℝ) (offered : Assess → Prop) (φ : Stake) (hφ : InDomain E φ) (δ δw : ℝ)
    (hδ : ∀ j z, |(law E φ (.staked j) z).p0 - (law E φ (.develop j) z).p0| ≤ δ ∧
      |(law E φ (.staked j) z).p1 - (law E φ (.develop j) z).p1| ≤ δ)
    (hδw : 0 ≤ δw)
    (hw : ∀ j z, (law E φ (.staked j) z).w0 - (law E φ (.develop j) z).w0 ≤ δw ∧
      (law E φ (.staked j) z).w1 - (law E φ (.develop j) z).w1 ≤ δw) :
    VS (polData units) (evalM M) E C (floor - δw - ((H : ℝ) - 1) * δ) none φ ≤
      VR (polData units) (evalM M) E C floor none offered φ + ((((H : ℝ) + 1) * δ / 2 : ℝ) : EReal) := by
  sorry

/-- **Proposition 50 for the final share:** as `proposition50`, with B_H/N as the objective and Hδ in place of
(H + 1)δ/2. -/
theorem proposition50_final (M : Model N H Sig Sc) (hobj : M.obj = finalShare N H) (units : Action → ℕ) (E : Env)
    (hE : E.Valid) (C : ℕ) (floor : ℝ) (offered : Assess → Prop) (φ : Stake) (hφ : InDomain E φ) (δ δw : ℝ)
    (hδ : ∀ j z, |(law E φ (.staked j) z).p0 - (law E φ (.develop j) z).p0| ≤ δ ∧
      |(law E φ (.staked j) z).p1 - (law E φ (.develop j) z).p1| ≤ δ)
    (hδw : 0 ≤ δw)
    (hw : ∀ j z, (law E φ (.staked j) z).w0 - (law E φ (.develop j) z).w0 ≤ δw ∧
      (law E φ (.staked j) z).w1 - (law E φ (.develop j) z).w1 ≤ δw) :
    VS (polData units) (evalM M) E C (floor - δw - ((H : ℝ) - 1) * δ) none φ ≤
      VR (polData units) (evalM M) E C floor none offered φ + ((((H : ℝ)) * δ : ℝ) : EReal) := by
  sorry

end

end AfS.Map
