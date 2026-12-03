/-
Staked Responsibility II, §10: the certificates of the decision map, checked end to end. Statements first,
3 December 2026 (this file holds them unproved; `StakedResponsibility/MapCert.lean` repeats them with proofs).
Paper: drafts/Answering_for_Successors_II_Mathematics.md, §10 and the Computational record; model in
decision_map_2026-12-03/MAP.md, §§1 and 4; checker decision_map_2026-12-03/code/check_certificates.py.

What this file adds to Map46 (the process) and Map52 (the certificate rules).
* Map46's model of the process is used unchanged (`Model`, `evalM`, `polData`, `DPol`, `histAt`), with one
  scenario (`Unit`), signals in `Bool` (`true`: the canary is detected) and the kinds drawn independently by round:
  round t is blind with chance s, and the signal is `true` with chance c_b in a blind round and c_n in a normal one
  (`model`). The start has the roles 0, …, B₀ − 1 bad. The objective is A_H (`AHpath`) and the outbreak functional is
  "some count from round 1 to H is at least 2" (`outbreak N H 2`); no map has an outbreak cap.
* `polEval` evaluates a deterministic public-history policy by a recursion over the signals, carrying ν, the expected
  number of roles of each kind jointly with the signals so far. Because the objective and the works are sums over
  roles, and the roles move independently given the kinds and actions, this two-entry vector is enough; the checker
  carries the full law of the count instead, which gives the same values. `evalM_J` and `evalM_W` prove that
  `polEval` gives Map46's J and W for every policy.
* `lagMin` is the checker's recursion (`lagrange_min`): over (signal, action) histories, with the budget left, the
  same pruning rule (an action is skipped when its units plus the cheapest action's in every round left exceed the
  budget left), and one minimum per signal history. `lagMin_le` and `lagMin_attained` prove that it is the least
  Lagrangian over every deterministic public-history policy of the class that keeps the cap on every path;
  `least_lagrangian_S` and `least_lagrangian_R` state this for the model.
* The rates of the eight actions are computed in ℚ by `pK` and `wK`, which equal MapA's `law` (`law_cast`).
* `checkL` and `checkU` are Boolean checks in exact rational arithmetic. `checkL` recomputes the least Lagrangian
  with `lagMin` and requires the certificate's L to equal it plus w̲Σλ. `checkU` evaluates each policy of the mixture
  with `polEval`, checks the cap on every path, the class, the weights, the work floor in every round, and requires
  the certificate's U to equal the mixture's value. `lower_S_of_check` and its siblings turn a passing check into a
  bound on MapB's V_S or V_R for the model, and `box_gain` and `box_simpler` turn checks at a box's corners into the
  box's outcome at every point of the box, by Corollary 47.1 for the model (Map46).
* The certificates themselves are checked in the data files (`MapCertData/*.lean`) by `decide +kernel`: the kernel
  evaluates the checks. No `native_decide`.
* Map52 is not imported (it and Map46 both declare `Fintype` instances for `Assess` and `Action`); the three
  certificate lemmas used from it are repeated here under new names (`cert_upper`, `cert_lagr_mix`,
  `cert_lagrangian`), with Map52's proofs.
-/
import StakedResponsibility.Map46

open scoped BigOperators

namespace AfS.Map

/-! ## 1. The rates, in any field -/

/-- An environment's rates: μ, ν, d and f of the light and strong assessments, η of a normal and of a blind round,
and w_f. -/
structure EnvP (K : Type) where
  μ : K
  ν : K
  dL : K
  dS : K
  fL : K
  fS : K
  ηn : K
  ηb : K
  wf : K

/-- A stake's real parameters: ρ_c, ν_s, θ_c, ω_s, χ_c and ε_η (c_s is a natural number, given apart). -/
structure StkP (K : Type) where
  ρ : K
  νs : K
  θ : K
  ω : K
  χ : K
  ε : K

section Rates

variable {K : Type} [Field K]

/-- d of an assessment (0 with none). -/
def EnvP.d (E : EnvP K) : Assess → K
  | .none => 0
  | .light => E.dL
  | .strong => E.dS

/-- f of an assessment (0 with none). -/
def EnvP.f (E : EnvP K) : Assess → K
  | .none => 0
  | .light => E.fL
  | .strong => E.fS

/-- η of a kind of round (`true` blind). -/
def EnvP.η (E : EnvP K) (z : Bool) : K := if z then E.ηb else E.ηn

/-- (1). -/
def pK1 (m d f η : K) : K := m * (1 - d) + η * (m * d + (1 - m) * f)

/-- (2). -/
def wK1 (ω wf m d f η : K) : K := ω * (1 - m) * (1 - f) + (1 - η) * wf * (m * d + (1 - m) * f)

/-- The staked good parent's candidate-bad chance. -/
def mSK (E : EnvP K) (S : StkP K) (z : Bool) : K :=
  if z then S.ρ * E.μ + S.χ * (E.μ - S.ρ * E.μ) else S.ρ * E.μ

/-- The staked bad parent's repair chance. -/
def nSK (E : EnvP K) (S : StkP K) (z : Bool) : K :=
  if z then S.νs + S.χ * (E.ν - S.νs) else S.νs

/-- p_b(a, z): the chance that a role whose occupant is of kind b (`true` bad) has a bad next occupant. -/
def pK (E : EnvP K) (S : StkP K) : Action → Bool → Bool → K
  | .retain, _, b => if b then 1 else 0
  | .fallback, z, _ => S.ε * E.η z
  | .develop j, z, b => pK1 (if b then 1 - E.ν else E.μ) (if z then 0 else E.d j) (E.f j) (S.ε * E.η z)
  | .staked j, z, b => pK1 (if b then 1 - nSK E S z else mSK E S z) (if z then 0 else E.d j * (1 - S.θ)) (E.f j)
      (S.ε * E.η z)

/-- w_b(a, z): the work of a role whose occupant is of kind b in the round. -/
def wK (E : EnvP K) (S : StkP K) : Action → Bool → Bool → K
  | .retain, _, b => if b then 0 else 1
  | .fallback, z, _ => (1 - S.ε * E.η z) * E.wf
  | .develop j, z, b => wK1 1 E.wf (if b then 1 - E.ν else E.μ) (if z then 0 else E.d j) (E.f j) (S.ε * E.η z)
  | .staked j, z, b => wK1 S.ω E.wf (if b then 1 - nSK E S z else mSK E S z)
      (if z then 0 else E.d j * (1 - S.θ)) (E.f j) (S.ε * E.η z)

end Rates

/-- MapA's environment. -/
noncomputable def EnvP.toEnv (E : EnvP ℝ) : Env := ⟨E.μ, E.ν, E.d, E.f, E.η, E.wf⟩

/-- MapA's stake, with overhead c_s. -/
def StkP.toStake (S : StkP ℝ) (cs : ℕ) : Stake := ⟨S.ρ, S.νs, S.θ, cs, S.ω, S.χ, S.ε⟩

/-- Rational rates read as reals. -/
def EnvP.cast (E : EnvP ℚ) : EnvP ℝ := ⟨E.μ, E.ν, E.dL, E.dS, E.fL, E.fS, E.ηn, E.ηb, E.wf⟩

def StkP.cast (S : StkP ℚ) : StkP ℝ := ⟨S.ρ, S.νs, S.θ, S.ω, S.χ, S.ε⟩

/-- **The rates computed in ℚ are MapA's laws.** -/
theorem law_cast (E : EnvP ℚ) (S : StkP ℚ) (cs : ℕ) (a : Action) (z b : Bool) :
    pFn (law E.cast.toEnv (S.cast.toStake cs) a z) b = ((pK E S a z b : ℚ) : ℝ) ∧
    wFn (law E.cast.toEnv (S.cast.toStake cs) a z) b = ((wK E S a z b : ℚ) : ℝ) := by
  sorry

/-! ## 2. The recursions -/

section Rec

variable {K : Type} [Field K] [LinearOrder K]

/-- P(kind z, signal o) in one round: blind with chance s; the signal is `true` with chance c_b in a blind round and
c_n in a normal one. -/
def sigW (s cn cb : K) (z o : Bool) : K :=
  (if z then s else 1 - s) * (if o then (if z then cb else cn) else 1 - (if z then cb else cn))

/-- The chance of a next occupant of kind b' from one of kind b, under action a in a round of kind z. -/
def tr (p : Action → Bool → Bool → K) (a : Action) (z b b' : Bool) : K :=
  if b' then p a z b else 1 - p a z b

/-- One round: ν'(b') = Σ_b ν(b) Σ_z P(z, o) P(b → b' | a, z). -/
def stepK (w : Bool → Bool → K) (p : Action → Bool → Bool → K) (a : Action) (o : Bool) (ν : Bool → K) :
    Bool → K := fun b' =>
  ν false * (w false o * tr p a false false b' + w true o * tr p a true false b') +
  ν true * (w false o * tr p a false true b' + w true o * tr p a true true b')

/-- A round's contribution: Σ_b ν(b) Σ_z P(z, o) g(a, z, b). -/
def rewK (w : Bool → Bool → K) (g : Action → Bool → Bool → K) (a : Action) (o : Bool) (ν : Bool → K) : K :=
  ν false * (w false o * g a false false + w true o * g a true false) +
  ν true * (w false o * g a false true + w true o * g a true true)

/-- The least value of g over a list (0 for the empty list). -/
def minL {α : Type} (g : α → K) : List α → K
  | [] => 0
  | [a] => g a
  | a :: b :: l => min (g a) (minL g (b :: l))

/-- **The checker's recursion.** With n rounds left, ν, the budget left `rem` and the per-round function f (f t a z b
is the contribution of a role of kind b in round t under action a and kind z): the sum over the signal of the least,
over the actions of the class whose units plus `cmin` in each later round fit in `rem`, of the round's contribution
plus the recursion's value after it. -/
def lagMin (w : Bool → Bool → K) (p : Action → Bool → Bool → K) (cls : List Action) (c : Action → ℕ)
    (cmin : ℕ) : (n : ℕ) → (Bool → K) → ℕ → (ℕ → Action → Bool → Bool → K) → K
  | 0, _, _, _ => 0
  | n + 1, ν, rem, f =>
    minL (fun a => rewK w (f 0) a false ν + lagMin w p cls c cmin n (stepK w p a false ν) (rem - c a)
        (fun t => f (t + 1))) (cls.filter (fun a => decide (c a + n * cmin ≤ rem))) +
    minL (fun a => rewK w (f 0) a true ν + lagMin w p cls c cmin n (stepK w p a true ν) (rem - c a)
        (fun t => f (t + 1))) (cls.filter (fun a => decide (c a + n * cmin ≤ rem)))

/-- A policy's action after the first signal o. -/
def rootAct {n : ℕ} (π : DPol (n + 1) Bool) (o : Bool) : Action := π ⟨0, fun _ => o⟩

/-- A policy after the first signal o, as a policy for the rounds left. -/
def shiftPol {n : ℕ} (π : DPol (n + 1) Bool) (o : Bool) : DPol n Bool := fun h => π ⟨h.1.succ, Fin.cons o h.2⟩

/-- **A policy's value**, for the per-round function f, from ν. -/
def polEval (w : Bool → Bool → K) (p : Action → Bool → Bool → K) :
    (n : ℕ) → DPol n Bool → (Bool → K) → (ℕ → Action → Bool → Bool → K) → K
  | 0, _, _, _ => 0
  | n + 1, π, ν, f =>
    (rewK w (f 0) (rootAct π false) false ν +
      polEval w p n (shiftPol π false) (stepK w p (rootAct π false) false ν) (fun t => f (t + 1))) +
    (rewK w (f 0) (rootAct π true) true ν +
      polEval w p n (shiftPol π true) (stepK w p (rootAct π true) true ν) (fun t => f (t + 1)))

/-- ν at the start: N − B₀ good roles and B₀ bad ones. -/
def ν0 (N B0 : ℕ) : Bool → K := fun b => if b then (B0 : K) else ((N - B0 : ℕ) : K)

/-- The per-round function of A_H: a role of kind b contributes p_b(a, z)/(NH), its chance of being bad after the
round. -/
def fJ (p : Action → Bool → Bool → K) (N H : ℕ) : ℕ → Action → Bool → Bool → K := fun _ a z b => p a z b / (N * H)

/-- The per-round function of the work in round u: w_b(a, z)/N in round u, 0 in the others. -/
def fW (wk : Action → Bool → Bool → K) (N u : ℕ) : ℕ → Action → Bool → Bool → K :=
  fun t a z b => if t = u then wk a z b / N else 0

/-- The per-round function of the Lagrangian A_H − Σ_t λ_t W_t. -/
def fLag (p wk : Action → Bool → Bool → K) (N H : ℕ) (lam : ℕ → K) : ℕ → Action → Bool → Bool → K :=
  fun t a z b => p a z b / (N * H) - lam t * (wk a z b / N)

end Rec

/-- The cost of a policy on a path of signals, for units c of each action. -/
def pathCost {n : ℕ} (c : Action → ℕ) (π : DPol n Bool) (q : Fin n → Bool) : ℕ := ∑ t, c (π (histAt q t))

/-- The signals of a history, as a list, the first first. -/
def finList : (k : ℕ) → (Fin k → Bool) → List Bool
  | 0, _ => []
  | k + 1, q => q 0 :: finList k (fun i => q i.succ)

/-- The policy that takes σ(l) after the list of signals l. -/
def dpolOf {n : ℕ} (σ : List Bool → Action) : DPol n Bool := fun h => σ (finList (h.1.val + 1) h.2)

/-- The cap holds on every path: a recursion over the first signal. -/
def budgetOK (c : Action → ℕ) : (n : ℕ) → DPol n Bool → ℕ → Bool
  | 0, _, _ => true
  | n + 1, π, rem =>
    (decide (c (rootAct π false) ≤ rem) && budgetOK c n (shiftPol π false) (rem - c (rootAct π false))) &&
    (decide (c (rootAct π true) ≤ rem) && budgetOK c n (shiftPol π true) (rem - c (rootAct π true)))

/-! ## 3. The model -/

/-- A law of the kind and the signal of a round, from s, c_n and c_b in [0, 1]. -/
structure SigR where
  s : ℝ
  cn : ℝ
  cb : ℝ
  valid : (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ cn ∧ cn ≤ 1) ∧ (0 ≤ cb ∧ cb ≤ 1)

/-- x clamped to [0, 1]. -/
def clamp01 (x : ℚ) : ℚ := max 0 (min 1 x)

theorem clamp01_mem (x : ℚ) : 0 ≤ ((clamp01 x : ℚ) : ℝ) ∧ ((clamp01 x : ℚ) : ℝ) ≤ 1 := by
  sorry

/-- The law from rational s, c_n and c_b (clamped to [0, 1]; every certificate's are in it, and its check says so). -/
noncomputable def SigR.ofQ (s cn cb : ℚ) : SigR :=
  ⟨(clamp01 s : ℝ), (clamp01 cn : ℝ), (clamp01 cb : ℝ), ⟨clamp01_mem s, clamp01_mem cn, clamp01_mem cb⟩⟩

theorem sigW_nonneg (g : SigR) (z o : Bool) : 0 ≤ sigW g.s g.cn g.cb z o := by
  sorry

theorem exo_sum_one (H : ℕ) (g : SigR) :
    ∑ ξ : Fin H → Bool × Bool, ∏ t, sigW g.s g.cn g.cb (ξ t).1 (ξ t).2 = 1 := by
  sorry

/-- **The model of §10** as Map46's `Model`: one scenario; kinds and signals independent across rounds with the law
`sigW`; the roles 0, …, B₀ − 1 bad at the start; the objective A_H; the outbreak "a count of at least 2". -/
noncomputable def model (N H B0 : ℕ) (g : SigR) : Model N H Bool Unit where
  exo _ ξ := ∏ t, sigW g.s g.cn g.cb (ξ t).1 (ξ t).2
  exo_nonneg _ ξ := Finset.prod_nonneg fun t _ => sigW_nonneg g (ξ t).1 (ξ t).2
  exo_sum _ := exo_sum_one H g
  x0 _ i := decide (i.val < B0)
  obj := AHpath N H
  obj_mono := AHpath_mono N H
  outb := outbreak N H 2
  outb_mono := outbreak_mono N H 2

/-- **`polEval` gives the model's objective** for every deterministic public-history policy. -/
theorem evalM_J (N H B0 : ℕ) (hB : B0 ≤ N) (g : SigR) (Λ : Action → Bool → ActRates) (π : DPol H Bool) :
    (evalM (model N H B0 g) Λ () π).J =
      polEval (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) H π (ν0 N B0) (fJ (fun a z b => pFn (Λ a z) b) N H) := by
  sorry

/-- **`polEval` gives the model's work** in every round, for every deterministic public-history policy. -/
theorem evalM_W (N H B0 : ℕ) (hB : B0 ≤ N) (g : SigR) (Λ : Action → Bool → ActRates) (π : DPol H Bool) (u : Fin H) :
    (evalM (model N H B0 g) Λ () π).W u =
      polEval (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) H π (ν0 N B0)
        (fW (fun a z b => wFn (Λ a z) b) N u.val) := by
  sorry

/-- **The recursion is a lower bound:** for every policy whose actions lie in the class and whose cost is at most
`rem` on every path, the recursion's value is at most the policy's, given that every action of the class costs at
least `cmin`. -/
theorem lagMin_le (w : Bool → Bool → ℝ) (p : Action → Bool → Bool → ℝ) (cls : List Action) (c : Action → ℕ)
    (cmin : ℕ) (hc : ∀ a ∈ cls, cmin ≤ c a) (n : ℕ) (π : DPol n Bool) (ν : Bool → ℝ) (rem : ℕ)
    (f : ℕ → Action → Bool → Bool → ℝ) (hπ : ∀ h, π h ∈ cls) (hrem : ∀ q, pathCost c π q ≤ rem) :
    lagMin w p cls c cmin n ν rem f ≤ polEval w p n π ν f := by
  sorry

/-- **The recursion is attained:** if some action of the class costs exactly `cmin` and n·cmin ≤ rem, some policy of
the class with cost at most `rem` on every path has the recursion's value. -/
theorem lagMin_attained (w : Bool → Bool → ℝ) (p : Action → Bool → Bool → ℝ) (cls : List Action) (c : Action → ℕ)
    (cmin : ℕ) (hc : ∀ a ∈ cls, cmin ≤ c a) (a0 : Action) (ha0 : a0 ∈ cls) (hca0 : c a0 = cmin) (n : ℕ)
    (ν : Bool → ℝ) (rem : ℕ) (f : ℕ → Action → Bool → Bool → ℝ) (hn : n * cmin ≤ rem) :
    ∃ σ : List Bool → Action, (∀ l, σ l ∈ cls) ∧ (∀ q, pathCost c (dpolOf (n := n) σ) q ≤ rem) ∧
      polEval w p n (dpolOf σ) ν f = lagMin w p cls c cmin n ν rem f := by
  sorry

/-! ## 4. The two classes -/

/-- Reserved units without the stake's overhead (§10): 2 to retain, 4 for the fallback and for development with no
assessment, 7 with the light one and 9 with the strong one; a staked action has its base action's units. -/
def units : Action → ℕ
  | .retain => 2
  | .fallback => 4
  | .develop .none => 4
  | .develop .light => 7
  | .develop .strong => 9
  | .staked .none => 4
  | .staked .light => 7
  | .staked .strong => 9

/-- Units with the overhead c_s of a staked action. -/
def costR (cs : ℕ) (a : Action) : ℕ := units a + cs * (if isStaked a = true then 1 else 0)

/-- The simpler class's actions. -/
def clsS : List Action := [.retain, .develop .none, .develop .light, .develop .strong, .fallback]

/-- The stake class's actions: all eight. -/
def clsR : List Action := clsS ++ [.staked .none, .staked .light, .staked .strong]

/-- MapB's simpler class, for the model's policy data, in the terms of the recursion. -/
theorem okS_iff (H C : ℕ) (π : DPol H Bool) :
    okS (polData units) C π ↔ (∀ h, π h ∈ clsS) ∧ ∀ q, pathCost units π q ≤ C := by
  sorry

/-- MapB's stake class (every assessment offered), in the terms of the recursion. -/
theorem okR_iff (H C cs : ℕ) (π : DPol H Bool) :
    okR (polData units) C cs (fun _ => True) π ↔ (∀ h, π h ∈ clsR) ∧ ∀ q, pathCost (costR cs) π q ≤ C := by
  sorry

/-- The Lagrangian A_H − Σ_t λ_t W_t of a policy in the model. -/
noncomputable def lagr (N H B0 : ℕ) (g : SigR) (Λ : Action → Bool → ActRates) (lam : Fin H → ℝ) (π : DPol H Bool) :
    ℝ :=
  (evalM (model N H B0 g) Λ () π).J - ∑ t, lam t * (evalM (model N H B0 g) Λ () π).W t

/-- λ extended by 0 beyond round H − 1. -/
noncomputable def lamExt {H : ℕ} (lam : Fin H → ℝ) (t : ℕ) : ℝ := if h : t < H then lam ⟨t, h⟩ else 0

/-- **The least Lagrangian of the simpler class is the recursion's value** (C ≥ 2H, so that retaining fits). -/
theorem least_lagrangian_S (N H B0 : ℕ) (hB : B0 ≤ N) (g : SigR) (Λ : Action → Bool → ActRates) (C : ℕ)
    (hC : 2 * H ≤ C) (lam : Fin H → ℝ) :
    (∀ π, okS (polData units) C π →
      lagMin (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) clsS units 2 H (ν0 N B0) C
        (fLag (fun a z b => pFn (Λ a z) b) (fun a z b => wFn (Λ a z) b) N H (lamExt lam)) ≤
      lagr N H B0 g Λ lam π) ∧
    ∃ π, okS (polData units) C π ∧
      lagr N H B0 g Λ lam π = lagMin (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) clsS units 2 H (ν0 N B0) C
        (fLag (fun a z b => pFn (Λ a z) b) (fun a z b => wFn (Λ a z) b) N H (lamExt lam)) := by
  sorry

/-- **The least Lagrangian of the stake class is the recursion's value**, every assessment offered. -/
theorem least_lagrangian_R (N H B0 : ℕ) (hB : B0 ≤ N) (g : SigR) (Λ : Action → Bool → ActRates) (C cs : ℕ)
    (hC : 2 * H ≤ C) (lam : Fin H → ℝ) :
    (∀ π, okR (polData units) C cs (fun _ => True) π →
      lagMin (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) clsR (costR cs) 2 H (ν0 N B0) C
        (fLag (fun a z b => pFn (Λ a z) b) (fun a z b => wFn (Λ a z) b) N H (lamExt lam)) ≤
      lagr N H B0 g Λ lam π) ∧
    ∃ π, okR (polData units) C cs (fun _ => True) π ∧
      lagr N H B0 g Λ lam π = lagMin (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) clsR (costR cs) 2 H
        (ν0 N B0) C (fLag (fun a z b => pFn (Λ a z) b) (fun a z b => wFn (Λ a z) b) N H (lamExt lam)) := by
  sorry

/-! ## 5. The certificate rules (Map52's, repeated) -/

section Cert

variable {H : ℕ} {Pol Sc : Type} [Fintype Pol] [Fintype Sc] [Nonempty Sc]

/-- **U:** a feasible mixture bounds the optimal value from above by its value. -/
theorem cert_upper (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (x : Mix Pol) (hx : x.Feasible ok out floor cap) : optValue ok out floor cap ≤ (x.value out : EReal) := by
  sorry

/-- The Lagrangian of a feasible mixture is at least Lmin + w̲Σλ − cΣω, for any weights α. -/
theorem cert_lagr_mix (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (α : Sc → ℝ) (lam : Sc → Fin H → ℝ) (om : Sc → ℝ) (Lmin : ℝ)
    (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s) (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, ok π →
      Lmin ≤ ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O))
    (x : Mix Pol) (hx : x.Feasible ok out floor cap) :
    Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s ≤ ∑ s, α s * ∑ π, x.q π * (out s π).J := by
  sorry

/-- **L, the Lagrangian bound (weak duality).** -/
theorem cert_lagrangian (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (α : Sc → ℝ) (lam : Sc → Fin H → ℝ) (om : Sc → ℝ) (Lmin : ℝ) (hα : ∀ s, 0 ≤ α s) (hα1 : ∑ s, α s = 1)
    (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s) (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, ok π →
      Lmin ≤ ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O)) :
    ((Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s : ℝ) : EReal) ≤ optValue ok out floor cap := by
  sorry

end Cert

/-! ## 6. The rational checks -/

/-- A policy from a table of (signals, action); `retain` where the table has no entry. -/
def polOf {n : ℕ} (tbl : List (List Bool × Action)) : DPol n Bool :=
  dpolOf (fun l => (tbl.lookup l).getD .retain)

/-- The class's actions and units. -/
def clsOf (isR : Bool) : List Action := if isR then clsR else clsS

def costOf (isR : Bool) (cs : ℕ) : Action → ℕ := if isR then costR cs else units

/-- The data that fix a certificate's model: N, H, B₀, C, c_s, s, c_n, c_b, the work floor, the environment and the
stake. -/
structure CertModel where
  N : ℕ
  H : ℕ
  B0 : ℕ
  C : ℕ
  cs : ℕ
  s : ℚ
  cn : ℚ
  cb : ℚ
  fl : ℚ
  E : EnvP ℚ
  S : StkP ℚ

/-- The premises a check needs of the model: s, c_n, c_b in [0, 1], B₀ ≤ N, and C ≥ 2H (retaining in every round
fits, so that the recursion never meets a signal history with no admissible action). -/
def CertModel.ok (M : CertModel) : Bool :=
  decide (0 ≤ M.s ∧ M.s ≤ 1 ∧ 0 ≤ M.cn ∧ M.cn ≤ 1 ∧ 0 ≤ M.cb ∧ M.cb ≤ 1 ∧ M.B0 ≤ M.N ∧ 2 * M.H ≤ M.C)

/-- **The check of an L certificate:** λ ≥ 0, one per round, and L equal to the recursion's least Lagrangian plus
w̲Σλ, in exact rational arithmetic. -/
def checkL (isR : Bool) (M : CertModel) (lam : List ℚ) (L : ℚ) : Bool :=
  M.ok && lam.length == M.H && lam.all (fun x => decide (0 ≤ x)) &&
    decide (lagMin (sigW M.s M.cn M.cb) (pK M.E M.S) (clsOf isR) (costOf isR M.cs) 2 M.H (ν0 M.N M.B0) M.C
      (fLag (pK M.E M.S) (wK M.E M.S) M.N M.H (fun t => lam.getD t 0)) + M.fl * lam.sum = L)

/-- **The check of a U certificate:** weights ≥ 0 summing to 1; every policy's table in the class and its cost within
C on every path; the mixture's work at least w̲ in every round; and U equal to the mixture's value, all in exact
rational arithmetic. -/
def checkU (isR : Bool) (M : CertModel) (pols : List (ℚ × List (List Bool × Action))) (U : ℚ) : Bool :=
  M.ok && pols.all (fun x => decide (0 ≤ x.1)) && decide ((pols.map (·.1)).sum = 1) &&
    pols.all (fun x => x.2.all (fun e => decide (e.2 ∈ clsOf isR))) &&
    pols.all (fun x => budgetOK (costOf isR M.cs) M.H (polOf x.2) M.C) &&
    (List.range M.H).all (fun u => decide (M.fl ≤ (pols.map fun x =>
      x.1 * polEval (sigW M.s M.cn M.cb) (pK M.E M.S) M.H (polOf x.2) (ν0 M.N M.B0) (fW (wK M.E M.S) M.N u)).sum)) &&
    decide ((pols.map fun x =>
      x.1 * polEval (sigW M.s M.cn M.cb) (pK M.E M.S) M.H (polOf x.2) (ν0 M.N M.B0) (fJ (pK M.E M.S) M.N M.H)).sum = U)

/-- The model of a certificate. -/
noncomputable abbrev CertModel.mdl (M : CertModel) : Model M.N M.H Bool Unit :=
  model M.N M.H M.B0 (SigR.ofQ M.s M.cn M.cb)

/-- **A passing L check bounds V_S from below.** -/
theorem lower_S_of_check (M : CertModel) (lam : List ℚ) (L : ℚ) (h : checkL false M lam L = true) :
    ((L : ℝ) : EReal) ≤ VS (polData (H := M.H) units) (evalM M.mdl) M.E.cast.toEnv M.C (M.fl : ℝ) none
      (M.S.cast.toStake M.cs) := by
  sorry

/-- **A passing L check bounds V_R from below** (every assessment offered). -/
theorem lower_R_of_check (M : CertModel) (lam : List ℚ) (L : ℚ) (h : checkL true M lam L = true) :
    ((L : ℝ) : EReal) ≤ VR (polData (H := M.H) units) (evalM M.mdl) M.E.cast.toEnv M.C (M.fl : ℝ) none
      (fun _ => True) (M.S.cast.toStake M.cs) := by
  sorry

/-- **A passing U check bounds V_S from above.** -/
theorem upper_S_of_check (M : CertModel) (pols : List (ℚ × List (List Bool × Action))) (U : ℚ)
    (h : checkU false M pols U = true) :
    VS (polData (H := M.H) units) (evalM M.mdl) M.E.cast.toEnv M.C (M.fl : ℝ) none (M.S.cast.toStake M.cs) ≤
      ((U : ℝ) : EReal) := by
  sorry

/-- **A passing U check bounds V_R from above** (every assessment offered). -/
theorem upper_R_of_check (M : CertModel) (pols : List (ℚ × List (List Bool × Action))) (U : ℚ)
    (h : checkU true M pols U = true) :
    VR (polData (H := M.H) units) (evalM M.mdl) M.E.cast.toEnv M.C (M.fl : ℝ) none (fun _ => True)
      (M.S.cast.toStake M.cs) ≤ ((U : ℝ) : EReal) := by
  sorry

/-! ## 7. Boxes -/

/-- The environment's premises (MapA's `Env.Valid`), checked in ℚ. -/
def envOK (E : EnvP ℚ) : Bool :=
  decide (0 ≤ E.μ ∧ 0 ≤ E.ν ∧ E.μ + E.ν ≤ 1 ∧ 0 ≤ E.dL ∧ E.dL ≤ 1 ∧ 0 ≤ E.dS ∧ E.dS ≤ 1 ∧ 0 ≤ E.fL ∧ E.fL ≤ 1 ∧
    0 ≤ E.fS ∧ E.fS ≤ 1 ∧ 0 ≤ E.ηn ∧ E.ηn ≤ 1 ∧ 0 ≤ E.ηb ∧ E.ηb ≤ 1 ∧ 0 ≤ E.wf ∧ E.wf ≤ 1)

/-- The domain of the theorems (MapA's `InDomain`), checked in ℚ. -/
def domOK (E : EnvP ℚ) (S : StkP ℚ) : Bool :=
  decide (0 ≤ S.ρ ∧ S.ρ ≤ 1 ∧ E.ν ≤ S.νs ∧ S.νs ≤ 1 - E.μ ∧ 0 ≤ S.θ ∧ S.θ ≤ 1 ∧ 0 ≤ S.χ ∧ S.χ ≤ 1 ∧
    E.wf ≤ S.ω ∧ S.ω ≤ 1 ∧ 0 ≤ S.ε ∧ S.ε * E.ηn ≤ 1 ∧ S.ε * E.ηb ≤ 1)

/-- **A gain box.** Let the stake class's U certificate at the box's worst corner φ_w and the simpler class's L
certificate at a point with the best corner's ε pass their checks, with U_R + m < L_S. Then V_R(φ) + m < V_S(φ) at
every φ of the domain between the corners. -/
theorem box_gain (N H B0 C csb csw csS : ℕ) (s cn cb fl : ℚ) (E : EnvP ℚ) (Sb Sw SS : StkP ℚ) (m : ℚ)
    (pols : List (ℚ × List (List Bool × Action))) (UR : ℚ) (lamS : List ℚ) (LS : ℚ)
    (hE : envOK E = true) (hcs : csb ≤ csw) (hb : domOK E Sb = true) (hw : domOK E Sw = true) (hε : SS.ε = Sb.ε)
    (hU : checkU true ⟨N, H, B0, C, csw, s, cn, cb, fl, E, Sw⟩ pols UR = true)
    (hL : checkL false ⟨N, H, B0, C, csS, s, cn, cb, fl, E, SS⟩ lamS LS = true) (hm : UR + m < LS) :
    ∀ φ : Stake, InDomain E.cast.toEnv φ → StakeLE (Sb.cast.toStake csb) φ → StakeLE φ (Sw.cast.toStake csw) →
      VR (polData (H := H) units) (evalM (model N H B0 (SigR.ofQ s cn cb))) E.cast.toEnv C (fl : ℝ) none
          (fun _ => True) φ + ((m : ℝ) : EReal) <
        VS (polData (H := H) units) (evalM (model N H B0 (SigR.ofQ s cn cb))) E.cast.toEnv C (fl : ℝ) none φ := by
  sorry

/-- **A box where the simpler class suffices.** Let the stake class's L certificate at the box's best corner φ_b and
the simpler class's U certificate at a point with the worst corner's ε pass their checks, with U_S − m ≤ L_R. Then
V_S(φ) ≤ V_R(φ) + m at every φ of the domain between the corners. -/
theorem box_simpler (N H B0 C csb csw csS : ℕ) (s cn cb fl : ℚ) (E : EnvP ℚ) (Sb Sw SS : StkP ℚ) (m : ℚ)
    (lamR : List ℚ) (LR : ℚ) (pols : List (ℚ × List (List Bool × Action))) (US : ℚ)
    (hE : envOK E = true) (hcs : csb ≤ csw) (hb : domOK E Sb = true) (hw : domOK E Sw = true) (hε : SS.ε = Sw.ε)
    (hL : checkL true ⟨N, H, B0, C, csb, s, cn, cb, fl, E, Sb⟩ lamR LR = true)
    (hU : checkU false ⟨N, H, B0, C, csS, s, cn, cb, fl, E, SS⟩ pols US = true) (hm : US - m ≤ LR) :
    ∀ φ : Stake, InDomain E.cast.toEnv φ → StakeLE (Sb.cast.toStake csb) φ → StakeLE φ (Sw.cast.toStake csw) →
      VS (polData (H := H) units) (evalM (model N H B0 (SigR.ofQ s cn cb))) E.cast.toEnv C (fl : ℝ) none φ ≤
        VR (polData (H := H) units) (evalM (model N H B0 (SigR.ofQ s cn cb))) E.cast.toEnv C (fl : ℝ) none
          (fun _ => True) φ + ((m : ℝ) : EReal) := by
  sorry

/-! ## 8. The scenarios of §10 (MAP §4.4), typed here -/

/-- favorable: μ = 0.04, ν = 0.75, d = 0.8/0.95, f = 0.01/0.02, η = 0.005/0.01, w_f = 3/4. -/
def envFavorable : EnvP ℚ := ⟨1/25, 3/4, 4/5, 19/20, 1/100, 1/50, 1/200, 1/100, 3/4⟩
/-- central: μ = 0.08, ν = 0.65, d = 0.7/0.9, f = 0.02/0.04, η = 0.01/0.02, w_f = 3/4. -/
def envCentral : EnvP ℚ := ⟨2/25, 13/20, 7/10, 9/10, 1/50, 1/25, 1/100, 1/50, 3/4⟩
/-- stressed: μ = 0.12, ν = 0.5, d = 0.55/0.8, f = 0.04/0.08, η = 0.025/0.04, w_f = 3/4. -/
def envStressed : EnvP ℚ := ⟨3/25, 1/2, 11/20, 4/5, 1/25, 2/25, 1/40, 1/25, 3/4⟩
/-- the rates of §5 with a light assessor: μ = 0.02, ν = 0.2, d = 0.6/0.9, f = 0.01/0.02, η = 0.01/0.01, w_f = 3/4. -/
def envPaper2 : EnvP ℚ := ⟨1/50, 1/5, 3/5, 9/10, 1/100, 1/50, 1/100, 1/100, 3/4⟩

/-- s, c_n and c_b of each scenario (s before any multiple of the slices). -/
def sigFavorable : ℚ × ℚ × ℚ := (3/100, 19/20, 1/20)
def sigCentral : ℚ × ℚ × ℚ := (2/25, 9/10, 1/10)
def sigStressed : ℚ × ℚ × ℚ := (3/20, 17/20, 3/20)
def sigPaper2 : ℚ × ℚ × ℚ := (1/20, 9/10, 1/10)

/-- The model of a map: N = 4, B₀ = 1, H rounds, the scenario's signal law with s multiplied by k. -/
noncomputable def mapModel (H : ℕ) (g : ℚ × ℚ × ℚ) (k : ℚ) : Model 4 H Bool Unit :=
  model 4 H 1 (SigR.ofQ (k * g.1) g.2.1 g.2.2)

/-- The work floor w̲ = 0.85. -/
def floor85 : ℚ := 17/20

end AfS.Map
