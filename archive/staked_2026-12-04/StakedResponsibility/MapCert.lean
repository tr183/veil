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
  cases a with
  | retain => cases b <;> simp [law, pFn, wFn, pK, wK]
  | fallback => cases z <;> cases b <;> simp [law, pFn, wFn, pK, wK, EnvP.toEnv, StkP.toStake, EnvP.cast,
      StkP.cast, EnvP.η]
  | develop j =>
    cases j <;> cases z <;> cases b <;>
      simp [law, pFn, wFn, pK, wK, devRates, pRate, wRate, pK1, wK1, detect, EnvP.toEnv, StkP.toStake,
        EnvP.cast, StkP.cast, EnvP.η, EnvP.d, EnvP.f]
  | staked j =>
    cases j <;> cases z <;> cases b <;>
      simp [law, pFn, wFn, pK, wK, devRates, pRate, wRate, pK1, wK1, detectStake, mStake0, νStake, mSK, nSK,
        EnvP.toEnv, StkP.toStake, EnvP.cast, StkP.cast, EnvP.η, EnvP.d, EnvP.f]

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
  unfold clamp01
  constructor
  · exact_mod_cast le_max_left _ _
  · exact_mod_cast max_le zero_le_one (min_le_left _ _)

/-- The law from rational s, c_n and c_b (clamped to [0, 1]; every certificate's are in it, and its check says so). -/
noncomputable def SigR.ofQ (s cn cb : ℚ) : SigR :=
  ⟨(clamp01 s : ℝ), (clamp01 cn : ℝ), (clamp01 cb : ℝ), ⟨clamp01_mem s, clamp01_mem cn, clamp01_mem cb⟩⟩

theorem sigW_nonneg (g : SigR) (z o : Bool) : 0 ≤ sigW g.s g.cn g.cb z o := by
  obtain ⟨⟨s0, s1⟩, ⟨n0, n1⟩, ⟨b0, b1⟩⟩ := g.valid
  unfold sigW
  apply mul_nonneg <;> cases z <;> cases o <;> simp <;> linarith

theorem exo_sum_one (H : ℕ) (g : SigR) :
    ∑ ξ : Fin H → Bool × Bool, ∏ t, sigW g.s g.cn g.cb (ξ t).1 (ξ t).2 = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin H) (e : Bool × Bool) => sigW g.s g.cn g.cb e.1 e.2)]
  have : ∑ e : Bool × Bool, sigW g.s g.cn g.cb e.1 e.2 = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, sigW]
    simp
    ring
  simp [this]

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

/-! ### Helpers for the recursions -/

theorem minL_le {α : Type} (g : α → ℝ) : ∀ (l : List α) (a : α), a ∈ l → minL g l ≤ g a
  | [], a, h => absurd h List.not_mem_nil
  | [b], a, h => by
    simp only [List.mem_singleton] at h
    subst h
    exact le_rfl
  | b :: c :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (minL_le g (c :: l) a h)

theorem minL_attained {α : Type} (g : α → ℝ) : ∀ (l : List α), l ≠ [] → ∃ a ∈ l, minL g l = g a
  | [], h => absurd rfl h
  | [b], _ => ⟨b, by simp, rfl⟩
  | b :: c :: l, _ => by
    obtain ⟨a, ha, he⟩ := minL_attained g (c :: l) (by simp)
    show ∃ x ∈ b :: c :: l, min (g b) (minL g (c :: l)) = g x
    rcases le_total (g b) (minL g (c :: l)) with h | h
    · exact ⟨b, by simp, min_eq_left h⟩
    · exact ⟨a, List.mem_cons_of_mem _ ha, by rw [min_eq_right h, he]⟩

theorem histAt_cons_zero {n : ℕ} (o : Bool) (q : Fin n → Bool) :
    histAt (Fin.cons o q : Fin (n + 1) → Bool) 0 = ⟨0, fun _ => o⟩ := by
  unfold histAt
  congr 1
  funext i
  have hi : i.val = 0 := by have := i.isLt; simp at this; omega
  have : (⟨i.val, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp [hi])
  rw [this, Fin.cons_zero]

theorem histAt_cons_succ {n : ℕ} (o : Bool) (q : Fin n → Bool) (t : Fin n) :
    histAt (Fin.cons o q : Fin (n + 1) → Bool) t.succ = ⟨t.succ, Fin.cons o (histAt q t).2⟩ := by
  unfold histAt
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have : (⟨(0 : Fin (t.val + 1 + 1)).val, by simp⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
    rw [this, Fin.cons_zero, Fin.cons_zero]
  · have : (⟨(j.succ : Fin (t.val + 1 + 1)).val, by have := j.isLt; have := t.isLt; simp; omega⟩ : Fin (n + 1)) =
        Fin.succ ⟨j.val, by have := j.isLt; have := t.isLt; omega⟩ := Fin.ext (by simp)
    rw [this, Fin.cons_succ, Fin.cons_succ]

theorem pathCost_cons {n : ℕ} (c : Action → ℕ) (π : DPol (n + 1) Bool) (o : Bool) (q : Fin n → Bool) :
    pathCost c π (Fin.cons o q) = c (rootAct π o) + pathCost c (shiftPol π o) q := by
  unfold pathCost
  rw [Fin.sum_univ_succ, histAt_cons_zero]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [histAt_cons_succ]
  rfl

theorem pathCost_ge {n : ℕ} (c : Action → ℕ) (cmin : ℕ) (cls : List Action) (hc : ∀ a ∈ cls, cmin ≤ c a)
    (π : DPol n Bool) (hπ : ∀ h, π h ∈ cls) (q : Fin n → Bool) : n * cmin ≤ pathCost c π q := by
  unfold pathCost
  calc n * cmin = ∑ _t : Fin n, cmin := by simp
    _ ≤ _ := Finset.sum_le_sum fun t _ => hc _ (hπ _)

theorem finList_cons {k : ℕ} (o : Bool) (q : Fin (k + 1) → Bool) :
    finList (k + 1 + 1) (Fin.cons o q) = o :: finList (k + 1) q := by
  simp only [finList, Fin.cons_zero, Fin.cons_succ]

/-! ### Helpers: one round of the model at a time -/

theorem sum_pi_succ {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (F : (Fin (n + 1) → α) → ℝ) :
    ∑ ξ, F ξ = ∑ e : α, ∑ ξ' : Fin n → α, F (Fin.cons e ξ') := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sigs_cons {n : ℕ} (e : Bool × Bool) (ξ' : Fin n → Bool × Bool) :
    (fun u => ((Fin.cons e ξ' : Fin (n + 1) → Bool × Bool) u).2) = Fin.cons e.2 (fun u => (ξ' u).2) := by
  funext u
  refine Fin.cases ?_ (fun j => ?_) u
  · simp
  · simp

theorem actAt_cons_zero {n : ℕ} (π : DPol (n + 1) Bool) (e : Bool × Bool) (ξ' : Fin n → Bool × Bool) :
    actAt π (Fin.cons e ξ') 0 = rootAct π e.2 := by
  unfold actAt
  rw [sigs_cons, histAt_cons_zero]
  rfl

theorem actAt_cons_succ {n : ℕ} (π : DPol (n + 1) Bool) (e : Bool × Bool) (ξ' : Fin n → Bool × Bool) (t : Fin n) :
    actAt π (Fin.cons e ξ') t.succ = actAt (shiftPol π e.2) ξ' t := by
  unfold actAt
  rw [sigs_cons, histAt_cons_succ]
  rfl

theorem rates_cons {n : ℕ} (Λ : Action → Bool → ActRates) (π : DPol (n + 1) Bool) (e : Bool × Bool)
    (ξ' : Fin n → Bool × Bool) :
    rates Λ π (Fin.cons e ξ') = pFn (Λ (rootAct π e.2) e.1) :: rates Λ (shiftPol π e.2) ξ' := by
  unfold rates
  rw [List.finRange_succ, List.map_cons, List.map_map]
  congr 1
  · rw [actAt_cons_zero, Fin.cons_zero]
  · refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp, actAt_cons_succ, Fin.cons_succ]

theorem exo_cons {n : ℕ} (w : Bool → Bool → ℝ) (e : Bool × Bool) (ξ' : Fin n → Bool × Bool) :
    ∏ t : Fin (n + 1), w ((Fin.cons e ξ' : Fin (n + 1) → Bool × Bool) t).1 ((Fin.cons e ξ' : Fin (n + 1) → Bool × Bool) t).2 =
      w e.1 e.2 * ∏ t, w (ξ' t).1 (ξ' t).2 := by
  rw [Fin.prod_univ_succ]
  simp

theorem alg_key {X T : Type} [Fintype X] [Fintype T] (w : Bool → Bool → ℝ) (p : Action → Bool → Bool → ℝ)
    (a : Action) (o : Bool) (ν : Bool → ℝ) (g : Action → Bool → Bool → ℝ) (E : X → ℝ) (hE : ∑ x, E x = 1)
    (M : X → T → Bool → ℝ) :
    rewK w g a o ν + ∑ x, E x * ∑ t, (stepK w p a o ν false * M x t false + stepK w p a o ν true * M x t true) =
      ∑ x, (w true o * E x) * (ν false * g a true false + ν true * g a true true +
        ∑ t, (ν false * ((1 - p a true false) * M x t false + p a true false * M x t true) +
          ν true * ((1 - p a true true) * M x t false + p a true true * M x t true))) +
      ∑ x, (w false o * E x) * (ν false * g a false false + ν true * g a false true +
        ∑ t, (ν false * ((1 - p a false false) * M x t false + p a false false * M x t true) +
          ν true * ((1 - p a false true) * M x t false + p a false true * M x t true))) := by
  rw [show rewK w g a o ν = rewK w g a o ν * ∑ x, E x by rw [hE, mul_one], Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : ∑ t, (stepK w p a o ν false * M x t false + stepK w p a o ν true * M x t true) =
      w true o * ∑ t, (ν false * ((1 - p a true false) * M x t false + p a true false * M x t true) +
          ν true * ((1 - p a true true) * M x t false + p a true true * M x t true)) +
      w false o * ∑ t, (ν false * ((1 - p a false false) * M x t false + p a false false * M x t true) +
          ν true * ((1 - p a false true) * M x t false + p a false true * M x t true)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [stepK, tr, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [hs]
  simp only [rewK]
  ring

theorem polEval_eq_sum (g : SigR) (Λ : Action → Bool → ActRates) : ∀ (n : ℕ) (π : DPol n Bool) (ν : Bool → ℝ)
    (f : ℕ → Action → Bool → Bool → ℝ),
    polEval (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) n π ν f =
      ∑ ξ : Fin n → Bool × Bool, (∏ t, sigW g.s g.cn g.cb (ξ t).1 (ξ t).2) *
        ∑ t : Fin n, (ν false * mrun (rates Λ π ξ) t (f t (actAt π ξ t) (ξ t).1) false +
          ν true * mrun (rates Λ π ξ) t (f t (actAt π ξ t) (ξ t).1) true)
  | 0, π, ν, f => by simp [polEval]
  | n + 1, π, ν, f => by
    have ih := fun o => polEval_eq_sum g Λ n (shiftPol π o)
      (stepK (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) (rootAct π o) o ν) (fun t => f (t + 1))
    simp only [polEval]
    rw [ih false, ih true, sum_pi_succ]
    simp only [exo_cons, Fin.sum_univ_succ, rates_cons, actAt_cons_zero, actAt_cons_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.val_zero, Fin.val_succ, mrun, Fintype.sum_prod_type, Fintype.sum_bool]
    have hone := exo_sum_one n g
    have k0 := alg_key (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) (rootAct π false) false ν (f 0)
      (fun x : Fin n → Bool × Bool => ∏ t, sigW g.s g.cn g.cb (x t).1 (x t).2) hone
      (fun x (t : Fin n) b => mrun (rates Λ (shiftPol π false) x) (↑t) (f (↑t + 1) (actAt (shiftPol π false) x t) (x t).1) b)
    have k1 := alg_key (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) (rootAct π true) true ν (f 0)
      (fun x : Fin n → Bool × Bool => ∏ t, sigW g.s g.cn g.cb (x t).1 (x t).2) hone
      (fun x (t : Fin n) b => mrun (rates Λ (shiftPol π true) x) (↑t) (f (↑t + 1) (actAt (shiftPol π true) x t) (x t).1) b)
    beta_reduce at k0 k1
    linear_combination k0 + k1

/-! ### Helpers: from Map46's paths to one role's chain -/

theorem mrun_succ : ∀ (qs : List (Bool → ℝ)) (t : ℕ) (q : Bool → ℝ) (φ : Bool → ℝ) (b : Bool), qs[t]? = some q →
    mrun qs (t + 1) φ b = mrun qs t (fun c => (1 - q c) * φ false + q c * φ true) b
  | [], t, q, φ, b, h => by simp at h
  | q0 :: qs, 0, q, φ, b, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [mrun]
  | q0 :: qs, k + 1, q, φ, b, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [mrun]
    rw [mrun_succ qs k q φ false h, mrun_succ qs k q φ true h]

theorem mrun_smul : ∀ (qs : List (Bool → ℝ)) (k : ℕ) (c : ℝ) (φ : Bool → ℝ) (b : Bool),
    mrun qs k (fun x => c * φ x) b = c * mrun qs k φ b
  | _, 0, c, φ, b => by simp [mrun]
  | [], _ + 1, c, φ, b => by simp [mrun]
  | q :: qs, k + 1, c, φ, b => by
    simp only [mrun]
    rw [mrun_smul qs k c φ false, mrun_smul qs k c φ true]
    ring

theorem mrun_zero : ∀ (qs : List (Bool → ℝ)) (k : ℕ) (b : Bool), mrun qs k (fun _ => 0) b = 0
  | _, 0, b => by simp [mrun]
  | [], _ + 1, b => by simp [mrun]
  | q :: qs, k + 1, b => by simp [mrun, mrun_zero qs k]

theorem sum_roles (N B0 : ℕ) (hB : B0 ≤ N) (φ : Bool → ℝ) :
    ∑ i : Fin N, φ (decide (i.val < B0)) = ((N - B0 : ℕ) : ℝ) * φ false + (B0 : ℝ) * φ true := by
  rw [Fin.sum_univ_eq_sum_range (fun i => φ (decide (i < B0))), ← Finset.sum_range_add_sum_Ico _ hB]
  have h1 : ∑ i ∈ Finset.range B0, φ (decide (i < B0)) = ∑ _i ∈ Finset.range B0, φ true :=
    Finset.sum_congr rfl fun i hi => by rw [decide_eq_true (Finset.mem_range.1 hi)]
  have h2 : ∑ i ∈ Finset.Ico B0 N, φ (decide (i < B0)) = ∑ _i ∈ Finset.Ico B0 N, φ false :=
    Finset.sum_congr rfl fun i hi => by rw [decide_eq_false (Nat.not_lt.2 (Finset.mem_Ico.1 hi).1)]
  rw [h1, h2]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

theorem run_AH {N H : ℕ} (qs : List (Bool → ℝ)) (hl : qs.length = H) (x : Fin N → Bool) :
    run qs (AHpath N H) x = (1 / ((N : ℝ) * H)) * ∑ t ∈ Finset.range H, ∑ i, mrun qs (t + 1) ind (x i) := by
  have e : AHpath N H = fun l => (1 / ((N : ℝ) * H)) * ∑ t ∈ Finset.range H, ∑ i, roleAt (t + 1) i ind l := by
    funext l
    unfold AHpath
    rw [div_eq_mul_one_div, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold countAt roleAt cnt
    cases l[t + 1]? with
    | none => simp
    | some y => simp [ind, Finset.sum_boole]
  rw [e, run_const_mul, run_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [run_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact run_roleAt qs (t + 1) (by have := Finset.mem_range.1 ht; omega) i ind x

theorem run_work {N : ℕ} (qs : List (Bool → ℝ)) (r : ActRates) (u : ℕ) (hu : u ≤ qs.length) (x : Fin N → Bool) :
    run qs (workAt r u) x = (1 / (N : ℝ)) * ∑ i, mrun qs u (wFn r) (x i) := by
  have e : workAt (N := N) r u = fun l => (1 / (N : ℝ)) * ∑ i, roleAt u i (wFn r) l := by
    funext l
    rcases h : l[u]? with _ | y
    · simp [workAt, roleAt, h]
    · simp only [workAt, roleAt, h]
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, run_const_mul, run_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => run_roleAt qs u hu i (wFn r) x

theorem rates_get {H : ℕ} (Λ : Action → Bool → ActRates) (π : DPol H Bool) (ξ : Fin H → Bool × Bool) (t : Fin H) :
    (rates Λ π ξ)[t.val]? = some (pFn (Λ (actAt π ξ t) (ξ t).1)) := by
  simp [rates]

/-- **`polEval` gives the model's objective** for every deterministic public-history policy. -/
theorem evalM_J (N H B0 : ℕ) (hB : B0 ≤ N) (g : SigR) (Λ : Action → Bool → ActRates) (π : DPol H Bool) :
    (evalM (model N H B0 g) Λ () π).J =
      polEval (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) H π (ν0 N B0) (fJ (fun a z b => pFn (Λ a z) b) N H) := by
  rw [polEval_eq_sum]
  unfold evalM
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 1
  show run (rates Λ π ξ) (AHpath N H) (fun i => decide (i.val < B0)) = _
  rw [run_AH _ (rates_length Λ π ξ), ← Fin.sum_univ_eq_sum_range (fun t => ∑ i : Fin N,
    mrun (rates Λ π ξ) (t + 1) ind (decide (i.val < B0))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_roles N B0 hB (fun b => mrun (rates Λ π ξ) (t + 1) ind b)]
  rw [mrun_succ _ t _ _ false (rates_get Λ π ξ t), mrun_succ _ t _ _ true (rates_get Λ π ξ t)]
  have e : ∀ b, mrun (rates Λ π ξ) t (fJ (fun a z b => pFn (Λ a z) b) N H t (actAt π ξ t) (ξ t).1) b =
      (1 / ((N : ℝ) * H)) * mrun (rates Λ π ξ) t (fun c => (1 - pFn (Λ (actAt π ξ t) (ξ t).1) c) * ind false +
        pFn (Λ (actAt π ξ t) (ξ t).1) c * ind true) b := by
    intro b
    rw [← mrun_smul]
    congr 1
    funext c
    simp only [fJ, ind, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [e false, e true]
  simp only [ν0]
  simp
  ring

/-- **`polEval` gives the model's work** in every round, for every deterministic public-history policy. -/
theorem evalM_W (N H B0 : ℕ) (hB : B0 ≤ N) (g : SigR) (Λ : Action → Bool → ActRates) (π : DPol H Bool) (u : Fin H) :
    (evalM (model N H B0 g) Λ () π).W u =
      polEval (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) H π (ν0 N B0)
        (fW (fun a z b => wFn (Λ a z) b) N u.val) := by
  rw [polEval_eq_sum]
  unfold evalM
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 1
  show run (rates Λ π ξ) (workAt (Λ (actAt π ξ u) (ξ u).1) u.val) (fun i => decide (i.val < B0)) = _
  rw [run_work _ _ _ (by rw [rates_length]; exact u.isLt.le), sum_roles N B0 hB]
  rw [Finset.sum_eq_single u]
  · have e : ∀ b, mrun (rates Λ π ξ) u (fW (fun a z b => wFn (Λ a z) b) N u.val u (actAt π ξ u) (ξ u).1) b =
        (1 / (N : ℝ)) * mrun (rates Λ π ξ) u (wFn (Λ (actAt π ξ u) (ξ u).1)) b := by
      intro b
      rw [← mrun_smul]
      congr 1
      funext c
      simp only [fW, ite_true]
      ring
    rw [e false, e true]
    simp only [ν0]
    simp
    ring
  · intro t _ htu
    have hv : (t : ℕ) ≠ u.val := fun h => htu (Fin.ext h)
    have e : ∀ b, mrun (rates Λ π ξ) t (fW (fun a z b => wFn (Λ a z) b) N u.val t (actAt π ξ t) (ξ t).1) b = 0 := by
      intro b
      have : fW (fun a z b => wFn (Λ a z) b) N u.val t (actAt π ξ t) (ξ t).1 = fun _ => 0 := by
        funext c
        simp [fW, hv]
      rw [this, mrun_zero]
    rw [e false, e true]
    ring
  · simp

/-- **The recursion is a lower bound:** for every policy whose actions lie in the class and whose cost is at most
`rem` on every path, the recursion's value is at most the policy's, given that every action of the class costs at
least `cmin`. -/
theorem lagMin_le (w : Bool → Bool → ℝ) (p : Action → Bool → Bool → ℝ) (cls : List Action) (c : Action → ℕ)
    (cmin : ℕ) (hc : ∀ a ∈ cls, cmin ≤ c a) (n : ℕ) (π : DPol n Bool) (ν : Bool → ℝ) (rem : ℕ)
    (f : ℕ → Action → Bool → Bool → ℝ) (hπ : ∀ h, π h ∈ cls) (hrem : ∀ q, pathCost c π q ≤ rem) :
    lagMin w p cls c cmin n ν rem f ≤ polEval w p n π ν f := by
  induction n generalizing ν rem f with
  | zero => simp [lagMin, polEval]
  | succ n ih =>
    have key : ∀ o, minL (fun a => rewK w (f 0) a o ν + lagMin w p cls c cmin n (stepK w p a o ν) (rem - c a)
        (fun t => f (t + 1))) (cls.filter (fun a => decide (c a + n * cmin ≤ rem))) ≤
        rewK w (f 0) (rootAct π o) o ν + polEval w p n (shiftPol π o) (stepK w p (rootAct π o) o ν)
          (fun t => f (t + 1)) := by
      intro o
      have hq := hrem (Fin.cons o (fun _ => false))
      rw [pathCost_cons] at hq
      have hge := pathCost_ge c cmin cls hc (shiftPol π o) (fun h => hπ _) (fun _ => false)
      refine (minL_le _ _ (rootAct π o) ?_).trans ?_
      · simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨hπ _, by omega⟩
      · refine add_le_add le_rfl (ih (shiftPol π o) _ _ _ (fun h => hπ _) fun q => ?_)
        have := hrem (Fin.cons o q)
        rw [pathCost_cons] at this
        omega
    simp only [lagMin, polEval]
    exact add_le_add (key false) (key true)

/-- **The recursion is attained:** if some action of the class costs exactly `cmin` and n·cmin ≤ rem, some policy of
the class with cost at most `rem` on every path has the recursion's value. -/
theorem lagMin_attained (w : Bool → Bool → ℝ) (p : Action → Bool → Bool → ℝ) (cls : List Action) (c : Action → ℕ)
    (cmin : ℕ) (hc : ∀ a ∈ cls, cmin ≤ c a) (a0 : Action) (ha0 : a0 ∈ cls) (hca0 : c a0 = cmin) (n : ℕ)
    (ν : Bool → ℝ) (rem : ℕ) (f : ℕ → Action → Bool → Bool → ℝ) (hn : n * cmin ≤ rem) :
    ∃ σ : List Bool → Action, (∀ l, σ l ∈ cls) ∧ (∀ q, pathCost c (dpolOf (n := n) σ) q ≤ rem) ∧
      polEval w p n (dpolOf σ) ν f = lagMin w p cls c cmin n ν rem f := by
  induction n generalizing ν rem f with
  | zero => exact ⟨fun _ => a0, fun _ => ha0, fun _ => by simp [pathCost], by simp [lagMin, polEval]⟩
  | succ n ih =>
    have hex : ∀ o, ∃ a : Action, ∃ σ' : List Bool → Action,
        a ∈ cls ∧ c a + n * cmin ≤ rem ∧ (∀ l, σ' l ∈ cls) ∧ (∀ q, pathCost c (dpolOf (n := n) σ') q ≤ rem - c a) ∧
        minL (fun a => rewK w (f 0) a o ν + lagMin w p cls c cmin n (stepK w p a o ν) (rem - c a)
          (fun t => f (t + 1))) (cls.filter (fun a => decide (c a + n * cmin ≤ rem))) =
        rewK w (f 0) a o ν + polEval w p n (dpolOf σ') (stepK w p a o ν) (fun t => f (t + 1)) := by
      intro o
      obtain ⟨a, ha, he⟩ := minL_attained (fun a => rewK w (f 0) a o ν + lagMin w p cls c cmin n
        (stepK w p a o ν) (rem - c a) (fun t => f (t + 1))) (cls.filter (fun a => decide (c a + n * cmin ≤ rem)))
        (List.ne_nil_of_mem (a := a0) (by simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨ha0, by
          rw [hca0]; nlinarith⟩))
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      obtain ⟨σ', h1, h2, h3⟩ := ih (stepK w p a o ν) (rem - c a) (fun t => f (t + 1)) (by omega)
      exact ⟨a, σ', ha.1, ha.2, h1, h2, by rw [he, h3]⟩
    choose A S hA hAc hS hSc hSe using hex
    let σ : List Bool → Action := fun l => match l with
      | [] => a0
      | [o] => A o
      | o :: o' :: l' => S o (o' :: l')
    have hroot : ∀ o, rootAct (dpolOf (n := n + 1) σ) o = A o := fun o => rfl
    have hshift : ∀ o, shiftPol (dpolOf (n := n + 1) σ) o = dpolOf (n := n) (S o) := by
      intro o
      funext h
      obtain ⟨t, q⟩ := h
      show σ (finList (t.val + 1 + 1) (Fin.cons o q)) = S o (finList (t.val + 1) q)
      rw [finList_cons]
      simp only [finList, σ]
    refine ⟨σ, fun l => ?_, fun q => ?_, ?_⟩
    · rcases l with _ | ⟨o, _ | ⟨o', l'⟩⟩
      · exact ha0
      · exact hA o
      · exact hS o _
    · rw [← Fin.cons_self_tail q, pathCost_cons, hroot, hshift]
      have := hSc (q 0) (Fin.tail q)
      have := hAc (q 0)
      omega
    · simp only [polEval, lagMin, hroot, hshift]
      rw [hSe false, hSe true]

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
  have hu : ∀ a, units (baseOf a) = units a := by
    intro a; rcases a with _ | _ | j | j <;> (try cases j) <;> rfl
  have hcost : ∀ q, (polData (H := H) (Sig := Bool) units).cost π q = pathCost units π q := by
    intro q; simp [polData, pathCost, hu]
  have hmem : ∀ a, a ∈ clsS ↔ ∀ j, a ≠ .staked j := by
    intro a; rcases a with _ | _ | j | j <;> (try cases j) <;> simp [clsS]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => (hmem _).2 fun j hj => h2 j ⟨h, hj⟩, fun q => hcost q ▸ h1 q⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun q => (hcost q).symm ▸ h2 q, fun j ⟨h, hj⟩ => (hmem _).1 (h1 h) j hj⟩

/-- MapB's stake class (every assessment offered), in the terms of the recursion. -/
theorem okR_iff (H C cs : ℕ) (π : DPol H Bool) :
    okR (polData units) C cs (fun _ => True) π ↔ (∀ h, π h ∈ clsR) ∧ ∀ q, pathCost (costR cs) π q ≤ C := by
  have hu : ∀ a, units (baseOf a) = units a := by
    intro a; rcases a with _ | _ | j | j <;> (try cases j) <;> rfl
  have hmem : ∀ a, a ∈ clsR := by
    intro a; rcases a with _ | _ | j | j <;> (try cases j) <;> simp [clsR, clsS]
  have hcost : ∀ q, (polData (H := H) (Sig := Bool) units).cost π q + cs * (polData (H := H) (Sig := Bool) units).nStaked π q =
      pathCost (costR cs) π q := by
    intro q
    simp only [polData, pathCost, costR, hu, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · rintro ⟨h1, -⟩
    exact ⟨fun h => hmem _, fun q => hcost q ▸ h1 q⟩
  · rintro ⟨-, h2⟩
    exact ⟨fun q => (hcost q).symm ▸ h2 q, fun _ _ => trivial⟩

/-- The Lagrangian A_H − Σ_t λ_t W_t of a policy in the model. -/
noncomputable def lagr (N H B0 : ℕ) (g : SigR) (Λ : Action → Bool → ActRates) (lam : Fin H → ℝ) (π : DPol H Bool) :
    ℝ :=
  (evalM (model N H B0 g) Λ () π).J - ∑ t, lam t * (evalM (model N H B0 g) Λ () π).W t

/-- λ extended by 0 beyond round H − 1. -/
noncomputable def lamExt {H : ℕ} (lam : Fin H → ℝ) (t : ℕ) : ℝ := if h : t < H then lam ⟨t, h⟩ else 0

/-! ### Helpers: linearity of `polEval` in the per-round function -/

theorem polEval_add (w : Bool → Bool → ℝ) (p : Action → Bool → Bool → ℝ) : ∀ (n : ℕ) (π : DPol n Bool)
    (ν : Bool → ℝ) (F G : ℕ → Action → Bool → Bool → ℝ),
    polEval w p n π ν (fun t a z b => F t a z b + G t a z b) = polEval w p n π ν F + polEval w p n π ν G
  | 0, _, _, _, _ => by simp [polEval]
  | n + 1, π, ν, F, G => by
    simp only [polEval]
    have h0 := polEval_add w p n (shiftPol π false) (stepK w p (rootAct π false) false ν)
      (fun t => F (t + 1)) (fun t => G (t + 1))
    have h1 := polEval_add w p n (shiftPol π true) (stepK w p (rootAct π true) true ν)
      (fun t => F (t + 1)) (fun t => G (t + 1))
    beta_reduce at h0 h1
    rw [h0, h1]
    simp only [rewK]
    ring

theorem polEval_smul (w : Bool → Bool → ℝ) (p : Action → Bool → Bool → ℝ) : ∀ (n : ℕ) (π : DPol n Bool)
    (ν : Bool → ℝ) (c : ℝ) (G : ℕ → Action → Bool → Bool → ℝ),
    polEval w p n π ν (fun t a z b => c * G t a z b) = c * polEval w p n π ν G
  | 0, _, _, _, _ => by simp [polEval]
  | n + 1, π, ν, c, G => by
    simp only [polEval]
    have h0 := polEval_smul w p n (shiftPol π false) (stepK w p (rootAct π false) false ν) c (fun t => G (t + 1))
    have h1 := polEval_smul w p n (shiftPol π true) (stepK w p (rootAct π true) true ν) c (fun t => G (t + 1))
    beta_reduce at h0 h1
    rw [h0, h1]
    simp only [rewK]
    ring

theorem polEval_zero (w : Bool → Bool → ℝ) (p : Action → Bool → Bool → ℝ) (n : ℕ) (π : DPol n Bool)
    (ν : Bool → ℝ) : polEval w p n π ν (fun _ _ _ _ => 0) = 0 := by
  have := polEval_smul w p n π ν 0 (fun _ _ _ _ => 0)
  simp only [zero_mul] at this
  exact this

theorem polEval_sum {ι : Type} (w : Bool → Bool → ℝ) (p : Action → Bool → Bool → ℝ) (n : ℕ) (π : DPol n Bool)
    (ν : Bool → ℝ) (s : Finset ι) (G : ι → ℕ → Action → Bool → Bool → ℝ) :
    polEval w p n π ν (fun t a z b => ∑ k ∈ s, G k t a z b) = ∑ k ∈ s, polEval w p n π ν (G k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polEval_zero w p n π ν
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [polEval_add, ih]

theorem lagr_eq (N H B0 : ℕ) (hB : B0 ≤ N) (g : SigR) (Λ : Action → Bool → ActRates) (lam : Fin H → ℝ)
    (π : DPol H Bool) :
    lagr N H B0 g Λ lam π = polEval (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) H π (ν0 N B0)
      (fLag (fun a z b => pFn (Λ a z) b) (fun a z b => wFn (Λ a z) b) N H (lamExt lam)) := by
  have hf : fLag (fun a z b => pFn (Λ a z) b) (fun a z b => wFn (Λ a z) b) N H (lamExt lam) =
      fun t a z b => fJ (fun a z b => pFn (Λ a z) b) N H t a z b +
        ∑ u : Fin H, (-lam u) * fW (fun a z b => wFn (Λ a z) b) N u.val t a z b := by
    funext t a z b
    simp only [fLag, fJ, fW, lamExt]
    by_cases ht : t < H
    · rw [Finset.sum_eq_single ⟨t, ht⟩]
      · simp [ht]; ring
      · intro u _ hu
        have : t ≠ u.val := fun h => hu (Fin.ext h.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [ht]
      · intro u _
        have : t ≠ u.val := fun h => ht (h ▸ u.isLt)
        simp [this]
  rw [hf, polEval_add, polEval_sum]
  simp only [polEval_smul]
  unfold lagr
  rw [evalM_J N H B0 hB]
  simp only [evalM_W N H B0 hB]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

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
  refine ⟨fun π hπ => ?_, ?_⟩
  · rw [lagr_eq N H B0 hB]
    obtain ⟨h1, h2⟩ := (okS_iff H C π).1 hπ
    refine lagMin_le _ _ clsS units 2 (by decide) H π _ C _ h1 h2
  · obtain ⟨σ, h1, h2, h3⟩ := lagMin_attained (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) clsS units 2
      (by decide) .retain (by decide) rfl H (ν0 N B0) C
      (fLag (fun a z b => pFn (Λ a z) b) (fun a z b => wFn (Λ a z) b) N H (lamExt lam)) (by omega)
    exact ⟨dpolOf σ, (okS_iff H C _).2 ⟨fun h => h1 _, h2⟩, by rw [lagr_eq N H B0 hB, h3]⟩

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
  have hc : ∀ a ∈ clsR, 2 ≤ costR cs a := by
    intro a _; rcases a with _ | _ | j | j <;> (try cases j) <;> simp [costR, units, isStaked] <;> omega
  have hmem : ∀ a, a ∈ clsR := by
    intro a; rcases a with _ | _ | j | j <;> (try cases j) <;> simp [clsR, clsS]
  refine ⟨fun π hπ => ?_, ?_⟩
  · rw [lagr_eq N H B0 hB]
    obtain ⟨h1, h2⟩ := (okR_iff H C cs π).1 hπ
    exact lagMin_le _ _ clsR (costR cs) 2 hc H π _ C _ h1 h2
  · obtain ⟨σ, h1, h2, h3⟩ := lagMin_attained (sigW g.s g.cn g.cb) (fun a z b => pFn (Λ a z) b) clsR (costR cs) 2
      hc .retain (hmem _) (by simp [costR, units, isStaked]) H (ν0 N B0) C
      (fLag (fun a z b => pFn (Λ a z) b) (fun a z b => wFn (Λ a z) b) N H (lamExt lam)) (by omega)
    exact ⟨dpolOf σ, (okR_iff H C cs _).2 ⟨fun h => h1 _, h2⟩, by rw [lagr_eq N H B0 hB, h3]⟩

/-! ## 5. The certificate rules (Map52's, repeated) -/

section Cert

variable {H : ℕ} {Pol Sc : Type} [Fintype Pol] [Fintype Sc] [Nonempty Sc]

/-- **U:** a feasible mixture bounds the optimal value from above by its value. -/
theorem cert_upper (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (x : Mix Pol) (hx : x.Feasible ok out floor cap) : optValue ok out floor cap ≤ (x.value out : EReal) := by
  exact iInf₂_le x hx

/-- The Lagrangian of a feasible mixture is at least Lmin + w̲Σλ − cΣω, for any weights α. -/
theorem cert_lagr_mix (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (α : Sc → ℝ) (lam : Sc → Fin H → ℝ) (om : Sc → ℝ) (Lmin : ℝ)
    (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s) (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, ok π →
      Lmin ≤ ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O))
    (x : Mix Pol) (hx : x.Feasible ok out floor cap) :
    Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s ≤ ∑ s, α s * ∑ π, x.q π * (out s π).J := by
  obtain ⟨hs, hw, hc⟩ := hx
  have hL : Lmin ≤ ∑ π, x.q π *
      ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O) := by
    calc Lmin = ∑ π, x.q π * Lmin := by rw [← Finset.sum_mul, x.total, one_mul]
      _ ≤ _ := x.sum_le_of_support _ _ fun π h => hmin π (hs π h)
  have e : ∑ π, x.q π * ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O) =
      ∑ s, α s * ∑ π, x.q π * (out s π).J - ∑ s, ∑ t, lam s t * ∑ π, x.q π * (out s π).W t +
        ∑ s, om s * ∑ π, x.q π * (out s π).O := by
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    rw [Finset.sum_comm (f := fun π s => x.q π * (α s * (out s π).J)),
      Finset.sum_comm (f := fun π s => x.q π * (om s * (out s π).O))]
    have e2 : ∑ π, ∑ s, ∑ t, x.q π * (lam s t * (out s π).W t) =
        ∑ s, ∑ t, ∑ π, lam s t * (x.q π * (out s π).W t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun π _ => by ring
    rw [e2]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun π _ => by ring
    · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun π _ => by ring
  have hW : floor * ∑ s, ∑ t, lam s t ≤ ∑ s, ∑ t, lam s t * ∑ π, x.q π * (out s π).W t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => by nlinarith [mul_le_mul_of_nonneg_left (hw s t) (hlam s t)]
  have hO : ∑ s, om s * ∑ π, x.q π * (out s π).O ≤ cap.getD 0 * ∑ s, om s := by
    cases cap with
    | none => simp [hcap rfl]
    | some c =>
      simp only [Option.getD_some]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => by nlinarith [mul_le_mul_of_nonneg_left (hc c rfl s) (hom s)]
  linarith

/-- **L, the Lagrangian bound (weak duality).** -/
theorem cert_lagrangian (ok : Pol → Prop) (out : Sc → Pol → Outcome H) (floor : ℝ) (cap : Option ℝ)
    (α : Sc → ℝ) (lam : Sc → Fin H → ℝ) (om : Sc → ℝ) (Lmin : ℝ) (hα : ∀ s, 0 ≤ α s) (hα1 : ∑ s, α s = 1)
    (hlam : ∀ s t, 0 ≤ lam s t) (hom : ∀ s, 0 ≤ om s) (hcap : cap = none → ∀ s, om s = 0)
    (hmin : ∀ π, ok π →
      Lmin ≤ ∑ s, (α s * (out s π).J - ∑ t, lam s t * (out s π).W t + om s * (out s π).O)) :
    ((Lmin + floor * ∑ s, ∑ t, lam s t - cap.getD 0 * ∑ s, om s : ℝ) : EReal) ≤ optValue ok out floor cap := by
  unfold optValue
  refine le_iInf₂ fun x hx => EReal.coe_le_coe_iff.2 ?_
  have h1 := cert_lagr_mix ok out floor cap α lam om Lmin hlam hom hcap hmin x hx
  have hv : ∀ s, ∑ π, x.q π * (out s π).J ≤ x.value out := fun s =>
    Finset.le_sup' (fun s => ∑ π, x.q π * (out s π).J) (Finset.mem_univ s)
  have h2 : ∑ s, α s * ∑ π, x.q π * (out s π).J ≤ x.value out := by
    calc ∑ s, α s * ∑ π, x.q π * (out s π).J ≤ ∑ s, α s * x.value out :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hv s) (hα s)
      _ = x.value out := by rw [← Finset.sum_mul, hα1, one_mul]
  linarith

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

/-! ### Helpers: from rational checks to real bounds -/

theorem minL_cast {α : Type} (g : α → ℚ) : ∀ l : List α, ((minL g l : ℚ) : ℝ) = minL (fun a => (g a : ℝ)) l
  | [] => by simp [minL]
  | [a] => rfl
  | a :: b :: l => by
    simp only [minL]
    rw [Rat.cast_min, minL_cast g (b :: l)]

theorem stepK_cast (w : Bool → Bool → ℚ) (p : Action → Bool → Bool → ℚ) (a : Action) (o : Bool) (ν : Bool → ℚ) :
    (fun b => ((stepK w p a o ν b : ℚ) : ℝ)) =
      stepK (fun z o => (w z o : ℝ)) (fun a z b => (p a z b : ℝ)) a o (fun b => (ν b : ℝ)) := by
  funext b
  cases b <;> simp [stepK, tr]

theorem rewK_cast (w : Bool → Bool → ℚ) (g : Action → Bool → Bool → ℚ) (a : Action) (o : Bool) (ν : Bool → ℚ) :
    ((rewK w g a o ν : ℚ) : ℝ) = rewK (fun z o => (w z o : ℝ)) (fun a z b => (g a z b : ℝ)) a o (fun b => (ν b : ℝ)) := by
  simp [rewK]

theorem lagMin_cast (w : Bool → Bool → ℚ) (p : Action → Bool → Bool → ℚ) (cls : List Action) (c : Action → ℕ)
    (cmin : ℕ) : ∀ (n : ℕ) (ν : Bool → ℚ) (rem : ℕ) (f : ℕ → Action → Bool → Bool → ℚ),
    ((lagMin w p cls c cmin n ν rem f : ℚ) : ℝ) = lagMin (fun z o => (w z o : ℝ)) (fun a z b => (p a z b : ℝ)) cls c
      cmin n (fun b => (ν b : ℝ)) rem (fun t a z b => (f t a z b : ℝ))
  | 0, _, _, _ => by simp [lagMin]
  | n + 1, ν, rem, f => by
    simp only [lagMin]
    rw [Rat.cast_add, minL_cast, minL_cast]
    congr 1 <;> congr 1 <;> funext a <;>
      rw [Rat.cast_add, rewK_cast, lagMin_cast w p cls c cmin n, stepK_cast]

theorem polEval_cast (w : Bool → Bool → ℚ) (p : Action → Bool → Bool → ℚ) : ∀ (n : ℕ) (π : DPol n Bool)
    (ν : Bool → ℚ) (f : ℕ → Action → Bool → Bool → ℚ),
    ((polEval w p n π ν f : ℚ) : ℝ) = polEval (fun z o => (w z o : ℝ)) (fun a z b => (p a z b : ℝ)) n π
      (fun b => (ν b : ℝ)) (fun t a z b => (f t a z b : ℝ))
  | 0, _, _, _ => by simp [polEval]
  | n + 1, π, ν, f => by
    simp only [polEval]
    push_cast
    rw [rewK_cast, rewK_cast, polEval_cast w p n, polEval_cast w p n, stepK_cast, stepK_cast]

theorem clamp01_eq {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

theorem sigW_cast (s cn cb : ℚ) (hs : 0 ≤ s ∧ s ≤ 1) (hn : 0 ≤ cn ∧ cn ≤ 1) (hb : 0 ≤ cb ∧ cb ≤ 1) :
    (fun z o => ((sigW s cn cb z o : ℚ) : ℝ)) =
      sigW (SigR.ofQ s cn cb).s (SigR.ofQ s cn cb).cn (SigR.ofQ s cn cb).cb := by
  funext z o
  simp only [SigR.ofQ, clamp01_eq hs.1 hs.2, clamp01_eq hn.1 hn.2, clamp01_eq hb.1 hb.2]
  cases z <;> cases o <;> simp [sigW]

theorem pK_cast (E : EnvP ℚ) (S : StkP ℚ) (cs : ℕ) :
    (fun a z b => ((pK E S a z b : ℚ) : ℝ)) = fun a z b => pFn (law E.cast.toEnv (S.cast.toStake cs) a z) b := by
  funext a z b
  exact (law_cast E S cs a z b).1.symm

theorem ν0_cast (N B0 : ℕ) : (fun b => ((ν0 N B0 b : ℚ) : ℝ)) = ν0 N B0 := by
  funext b
  cases b <;> simp [ν0]

theorem fJ_cast (E : EnvP ℚ) (S : StkP ℚ) (cs N H : ℕ) :
    (fun t a z b => ((fJ (pK E S) N H t a z b : ℚ) : ℝ)) =
      fJ (fun a z b => pFn (law E.cast.toEnv (S.cast.toStake cs) a z) b) N H := by
  funext t a z b
  simp only [fJ, (law_cast E S cs a z b).1]
  push_cast
  rfl

theorem fW_cast (E : EnvP ℚ) (S : StkP ℚ) (cs N u : ℕ) :
    (fun t a z b => ((fW (wK E S) N u t a z b : ℚ) : ℝ)) =
      fW (fun a z b => wFn (law E.cast.toEnv (S.cast.toStake cs) a z) b) N u := by
  funext t a z b
  simp only [fW, (law_cast E S cs a z b).2]
  split_ifs <;> push_cast <;> rfl

theorem fLag_cast (E : EnvP ℚ) (S : StkP ℚ) (cs N H : ℕ) (lam : List ℚ) (hlen : lam.length = H) :
    (fun t a z b => ((fLag (pK E S) (wK E S) N H (fun t => lam.getD t 0) t a z b : ℚ) : ℝ)) =
      fLag (fun a z b => pFn (law E.cast.toEnv (S.cast.toStake cs) a z) b)
        (fun a z b => wFn (law E.cast.toEnv (S.cast.toStake cs) a z) b) N H
        (lamExt (fun t : Fin H => ((lam.getD t.val 0 : ℚ) : ℝ))) := by
  funext t a z b
  simp only [fLag, lamExt, (law_cast E S cs a z b).1, (law_cast E S cs a z b).2]
  by_cases ht : t < H
  · simp only [ht, ↓reduceDIte]
    push_cast
    ring
  · simp only [ht, ↓reduceDIte, not_false_eq_true]
    rw [List.getD_eq_default _ _ (by omega)]
    push_cast
    ring

theorem sum_getD_range (l : List ℚ) : ∑ t ∈ Finset.range l.length, ((l.getD t 0 : ℚ) : ℝ) = ((l.sum : ℚ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons, Rat.cast_add]
    ring

theorem sum_fin_list {β : Type} (l : List β) (g : β → ℝ) : ∑ k : Fin l.length, g (l.get k) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [Fin.sum_univ_succ, ih]

theorem budget_sound (c : Action → ℕ) : ∀ (n : ℕ) (π : DPol n Bool) (rem : ℕ), budgetOK c n π rem = true →
    ∀ q, pathCost c π q ≤ rem
  | 0, π, rem, _, q => by simp [pathCost]
  | n + 1, π, rem, h, q => by
    rw [← Fin.cons_self_tail q, pathCost_cons]
    simp only [budgetOK, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hq : q 0
    · have := budget_sound c n _ _ h.1.2 (Fin.tail q)
      have := h.1.1
      omega
    · have := budget_sound c n _ _ h.2.2 (Fin.tail q)
      have := h.2.1
      omega

theorem lookup_mem (l : List Bool) : ∀ (tbl : List (List Bool × Action)) (a : Action),
    tbl.lookup l = some a → (l, a) ∈ tbl
  | [], a, h => by simp [List.lookup] at h
  | (k, v) :: tbl, a, h => by
    by_cases hk : l = k
    · subst hk
      simp [List.lookup] at h
      simp [h]
    · have : (l == k) = false := by simp [hk]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem l tbl a h)

theorem polOf_mem {n : ℕ} (tbl : List (List Bool × Action)) (cls : List Action) (h : ∀ e ∈ tbl, e.2 ∈ cls)
    (hr : Action.retain ∈ cls) (x : Hist n Bool) : polOf (n := n) tbl x ∈ cls := by
  unfold polOf dpolOf
  rcases hl : tbl.lookup (finList (x.1.val + 1) x.2) with _ | a
  · simpa [hl] using hr
  · simpa [hl] using h _ (lookup_mem _ tbl a hl)

/-- The mixture of a list of weighted policies. -/
noncomputable def mixOf {n : ℕ} (pols : List (ℚ × List (List Bool × Action))) (h0 : ∀ x ∈ pols, 0 ≤ x.1)
    (h1 : (pols.map (·.1)).sum = 1) : Mix (DPol n Bool) := by
  classical
  exact
  { q := fun π => ∑ k : Fin pols.length, if polOf (pols.get k).2 = π then (((pols.get k).1 : ℚ) : ℝ) else 0
    nonneg := fun π => Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact_mod_cast h0 _ (List.get_mem _ _)
      · exact le_rfl
    total := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [sum_fin_list pols (fun x => ((x.1 : ℚ) : ℝ))]
      have : (pols.map (·.1)).sum = 1 := h1
      rw [← Rat.cast_one (α := ℝ), ← this, Rat.cast_list_sum, List.map_map]
      rfl }

theorem mixOf_sum {n : ℕ} (pols : List (ℚ × List (List Bool × Action))) (h0 : ∀ x ∈ pols, 0 ≤ x.1)
    (h1 : (pols.map (·.1)).sum = 1) (F : DPol n Bool → ℝ) :
    ∑ π, (mixOf pols h0 h1).q π * F π = (pols.map fun x => ((x.1 : ℚ) : ℝ) * F (polOf x.2)).sum := by
  classical
  simp only [mixOf, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_fin_list pols (fun x => ((x.1 : ℚ) : ℝ) * F (polOf x.2))]

theorem mixOf_supp {n : ℕ} (pols : List (ℚ × List (List Bool × Action))) (h0 : ∀ x ∈ pols, 0 ≤ x.1)
    (h1 : (pols.map (·.1)).sum = 1) (π : DPol n Bool) (h : (mixOf pols h0 h1).q π ≠ 0) :
    ∃ x ∈ pols, polOf x.2 = π := by
  classical
  by_contra hc
  push Not at hc
  apply h
  simp only [mixOf]
  exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right_iff.2 fun h' => absurd h' (hc _ (List.get_mem _ _))]

/-- The real side of a passing check: the model's law and signal law are the casts of the rational ones. -/
theorem J_cast (M : CertModel) (hM : M.ok = true) (π : DPol M.H Bool) :
    (evalM M.mdl (law M.E.cast.toEnv (M.S.cast.toStake M.cs)) () π).J =
      ((polEval (sigW M.s M.cn M.cb) (pK M.E M.S) M.H π (ν0 M.N M.B0) (fJ (pK M.E M.S) M.N M.H) : ℚ) : ℝ) := by
  simp only [CertModel.ok, decide_eq_true_eq] at hM
  obtain ⟨hs0, hs1, hn0, hn1, hb0, hb1, hB, -⟩ := hM
  rw [polEval_cast, sigW_cast _ _ _ ⟨hs0, hs1⟩ ⟨hn0, hn1⟩ ⟨hb0, hb1⟩, pK_cast M.E M.S M.cs, ν0_cast,
    fJ_cast M.E M.S M.cs]
  exact evalM_J M.N M.H M.B0 hB _ _ π

theorem W_cast (M : CertModel) (hM : M.ok = true) (π : DPol M.H Bool) (u : Fin M.H) :
    (evalM M.mdl (law M.E.cast.toEnv (M.S.cast.toStake M.cs)) () π).W u =
      ((polEval (sigW M.s M.cn M.cb) (pK M.E M.S) M.H π (ν0 M.N M.B0) (fW (wK M.E M.S) M.N u.val) : ℚ) : ℝ) := by
  simp only [CertModel.ok, decide_eq_true_eq] at hM
  obtain ⟨hs0, hs1, hn0, hn1, hb0, hb1, hB, -⟩ := hM
  rw [polEval_cast, sigW_cast _ _ _ ⟨hs0, hs1⟩ ⟨hn0, hn1⟩ ⟨hb0, hb1⟩, pK_cast M.E M.S M.cs, ν0_cast,
    fW_cast M.E M.S M.cs]
  exact evalM_W M.N M.H M.B0 hB _ _ π u

theorem lagMin_real (M : CertModel) (hM : M.ok = true) (isR : Bool) (lam : List ℚ) (hlen : lam.length = M.H) :
    ((lagMin (sigW M.s M.cn M.cb) (pK M.E M.S) (clsOf isR) (costOf isR M.cs) 2 M.H (ν0 M.N M.B0) M.C
        (fLag (pK M.E M.S) (wK M.E M.S) M.N M.H (fun t => lam.getD t 0)) : ℚ) : ℝ) =
      lagMin (sigW (SigR.ofQ M.s M.cn M.cb).s (SigR.ofQ M.s M.cn M.cb).cn (SigR.ofQ M.s M.cn M.cb).cb)
        (fun a z b => pFn (law M.E.cast.toEnv (M.S.cast.toStake M.cs) a z) b) (clsOf isR) (costOf isR M.cs) 2 M.H
        (ν0 M.N M.B0) M.C (fLag (fun a z b => pFn (law M.E.cast.toEnv (M.S.cast.toStake M.cs) a z) b)
          (fun a z b => wFn (law M.E.cast.toEnv (M.S.cast.toStake M.cs) a z) b) M.N M.H
          (lamExt (fun t : Fin M.H => ((lam.getD t.val 0 : ℚ) : ℝ)))) := by
  simp only [CertModel.ok, decide_eq_true_eq] at hM
  obtain ⟨hs0, hs1, hn0, hn1, hb0, hb1, -, -⟩ := hM
  rw [lagMin_cast, sigW_cast _ _ _ ⟨hs0, hs1⟩ ⟨hn0, hn1⟩ ⟨hb0, hb1⟩, pK_cast M.E M.S M.cs, ν0_cast,
    fLag_cast M.E M.S M.cs M.N M.H lam hlen]

theorem lam_sum (lam : List ℚ) (H : ℕ) (hlen : lam.length = H) :
    ∑ t : Fin H, ((lam.getD t.val 0 : ℚ) : ℝ) = ((lam.sum : ℚ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => ((lam.getD t 0 : ℚ) : ℝ)) H, ← hlen, sum_getD_range]


theorem getD_nonneg : ∀ (l : List ℚ), (∀ x ∈ l, 0 ≤ x) → ∀ t, 0 ≤ l.getD t 0
  | [], _, t => by simp
  | a :: l, h, 0 => by simpa using h a (by simp)
  | a :: l, h, t + 1 => by simpa using getD_nonneg l (fun x hx => h x (by simp [hx])) t

theorem cast_map_sum {β : Type} (l : List β) (f g : β → ℚ) :
    (l.map fun y => ((f y : ℚ) : ℝ) * ((g y : ℚ) : ℝ)).sum = (((l.map fun y => f y * g y).sum : ℚ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The common step of the two lower bounds: weak duality with one scenario, α = 1 and ω = 0. -/
theorem lower_common (M : CertModel) (lam : List ℚ) (hlen : lam.length = M.H) (hnn : ∀ x ∈ lam, 0 ≤ x)
    (L Lq : ℚ) (heq : Lq + M.fl * lam.sum = L) (ok : DPol M.H Bool → Prop)
    (hle : ∀ π, ok π → (Lq : ℝ) ≤ lagr M.N M.H M.B0 (SigR.ofQ M.s M.cn M.cb)
      (law M.E.cast.toEnv (M.S.cast.toStake M.cs)) (fun t => ((lam.getD t.val 0 : ℚ) : ℝ)) π) :
    ((L : ℝ) : EReal) ≤ optValue ok (evalM M.mdl (law M.E.cast.toEnv (M.S.cast.toStake M.cs))) (M.fl : ℝ) none := by
  have key := cert_lagrangian (H := M.H) (Sc := Unit) ok (evalM M.mdl (law M.E.cast.toEnv (M.S.cast.toStake M.cs)))
    (M.fl : ℝ) none (fun _ => 1) (fun _ t => ((lam.getD t.val 0 : ℚ) : ℝ)) (fun _ => 0) (Lq : ℝ)
    (fun _ => zero_le_one) (by simp) (fun _ t => by exact_mod_cast getD_nonneg lam hnn t.val) (fun _ => le_rfl)
    (fun _ _ => rfl) (fun π hπ => by simpa [lagr] using hle π hπ)
  have hv : ((Lq : ℚ) : ℝ) + (M.fl : ℝ) * ∑ _s : Unit, ∑ t : Fin M.H, ((lam.getD t.val 0 : ℚ) : ℝ) -
      (none : Option ℝ).getD 0 * ∑ _s : Unit, (0 : ℝ) = (L : ℝ) := by
    simp only [Finset.univ_unique, Finset.sum_singleton, lam_sum lam M.H hlen, Option.getD_none, zero_mul, sub_zero]
    rw [← heq]; push_cast; ring
  rwa [hv] at key

/-- The common step of the two upper bounds: the certificate's mixture is feasible and its value is U. -/
theorem upper_common (M : CertModel) (isR : Bool) (pols : List (ℚ × List (List Bool × Action))) (U : ℚ)
    (h : checkU isR M pols U = true) (ok : DPol M.H Bool → Prop)
    (hok : ∀ π : DPol M.H Bool, (∀ x, π x ∈ clsOf isR) → (∀ q, pathCost (costOf isR M.cs) π q ≤ M.C) → ok π) :
    optValue ok (evalM M.mdl (law M.E.cast.toEnv (M.S.cast.toStake M.cs))) (M.fl : ℝ) none ≤ ((U : ℝ) : EReal) := by
  simp only [checkU, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hM, h0⟩, h1⟩, hcls⟩, hbud⟩, hW⟩, hU⟩ := h
  have hr : Action.retain ∈ clsOf isR := by cases isR <;> simp [clsOf, clsR, clsS]
  refine (cert_upper _ _ _ _ (mixOf (n := M.H) pols h0 h1) ⟨fun π hπ => ?_, fun s t => ?_, fun c hc => by cases hc⟩).trans
    (EReal.coe_le_coe_iff.2 ?_)
  · obtain ⟨y, hy, rfl⟩ := mixOf_supp pols h0 h1 π hπ
    exact hok _ (polOf_mem _ _ (hcls y hy) hr) (budget_sound _ _ _ _ (hbud y hy))
  · cases s
    rw [mixOf_sum]
    simp only [W_cast M hM]
    have e := cast_map_sum pols (fun y => y.1) (fun y => polEval (sigW M.s M.cn M.cb) (pK M.E M.S) M.H (polOf y.2)
      (ν0 M.N M.B0) (fW (wK M.E M.S) M.N t.val))
    beta_reduce at e
    rw [e]
    exact_mod_cast hW t.val t.isLt
  · unfold Mix.value
    refine Finset.sup'_le _ _ fun s _ => ?_
    cases s
    rw [mixOf_sum]
    simp only [J_cast M hM]
    have e := cast_map_sum pols (fun y => y.1) (fun y => polEval (sigW M.s M.cn M.cb) (pK M.E M.S) M.H (polOf y.2)
      (ν0 M.N M.B0) (fJ (pK M.E M.S) M.N M.H))
    beta_reduce at e
    rw [e, hU]

/-- **A passing L check bounds V_S from below.** -/
theorem lower_S_of_check (M : CertModel) (lam : List ℚ) (L : ℚ) (h : checkL false M lam L = true) :
    ((L : ℝ) : EReal) ≤ VS (polData (H := M.H) units) (evalM M.mdl) M.E.cast.toEnv M.C (M.fl : ℝ) none
      (M.S.cast.toStake M.cs) := by
  simp only [checkL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hM, hlen⟩, hnn⟩, heq⟩ := h
  have hM' := hM
  simp only [CertModel.ok, decide_eq_true_eq] at hM'
  obtain ⟨-, -, -, -, -, -, hB, hC⟩ := hM'
  refine lower_common M lam hlen hnn L _ heq _ fun π hπ => ?_
  rw [lagMin_real M hM false lam hlen]
  exact (least_lagrangian_S M.N M.H M.B0 hB (SigR.ofQ M.s M.cn M.cb) (law M.E.cast.toEnv (M.S.cast.toStake M.cs))
    M.C hC _).1 π hπ

/-- **A passing L check bounds V_R from below** (every assessment offered). -/
theorem lower_R_of_check (M : CertModel) (lam : List ℚ) (L : ℚ) (h : checkL true M lam L = true) :
    ((L : ℝ) : EReal) ≤ VR (polData (H := M.H) units) (evalM M.mdl) M.E.cast.toEnv M.C (M.fl : ℝ) none
      (fun _ => True) (M.S.cast.toStake M.cs) := by
  simp only [checkL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hM, hlen⟩, hnn⟩, heq⟩ := h
  have hM' := hM
  simp only [CertModel.ok, decide_eq_true_eq] at hM'
  obtain ⟨-, -, -, -, -, -, hB, hC⟩ := hM'
  refine lower_common M lam hlen hnn L _ heq _ fun π hπ => ?_
  rw [lagMin_real M hM true lam hlen]
  exact (least_lagrangian_R M.N M.H M.B0 hB (SigR.ofQ M.s M.cn M.cb) (law M.E.cast.toEnv (M.S.cast.toStake M.cs))
    M.C M.cs hC _).1 π hπ

/-- **A passing U check bounds V_S from above.** -/
theorem upper_S_of_check (M : CertModel) (pols : List (ℚ × List (List Bool × Action))) (U : ℚ)
    (h : checkU false M pols U = true) :
    VS (polData (H := M.H) units) (evalM M.mdl) M.E.cast.toEnv M.C (M.fl : ℝ) none (M.S.cast.toStake M.cs) ≤
      ((U : ℝ) : EReal) := by
  exact upper_common M false pols U h _ fun π h1 h2 => (okS_iff M.H M.C π).2 ⟨h1, h2⟩

/-- **A passing U check bounds V_R from above** (every assessment offered). -/
theorem upper_R_of_check (M : CertModel) (pols : List (ℚ × List (List Bool × Action))) (U : ℚ)
    (h : checkU true M pols U = true) :
    VR (polData (H := M.H) units) (evalM M.mdl) M.E.cast.toEnv M.C (M.fl : ℝ) none (fun _ => True)
      (M.S.cast.toStake M.cs) ≤ ((U : ℝ) : EReal) := by
  exact upper_common M true pols U h _ fun π h1 h2 => (okR_iff M.H M.C M.cs π).2 ⟨h1, h2⟩

/-! ## 7. Boxes -/

/-- The environment's premises (MapA's `Env.Valid`), checked in ℚ. -/
def envOK (E : EnvP ℚ) : Bool :=
  decide (0 ≤ E.μ ∧ 0 ≤ E.ν ∧ E.μ + E.ν ≤ 1 ∧ 0 ≤ E.dL ∧ E.dL ≤ 1 ∧ 0 ≤ E.dS ∧ E.dS ≤ 1 ∧ 0 ≤ E.fL ∧ E.fL ≤ 1 ∧
    0 ≤ E.fS ∧ E.fS ≤ 1 ∧ 0 ≤ E.ηn ∧ E.ηn ≤ 1 ∧ 0 ≤ E.ηb ∧ E.ηb ≤ 1 ∧ 0 ≤ E.wf ∧ E.wf ≤ 1)

/-- The domain of the theorems (MapA's `InDomain`), checked in ℚ. -/
def domOK (E : EnvP ℚ) (S : StkP ℚ) : Bool :=
  decide (0 ≤ S.ρ ∧ S.ρ ≤ 1 ∧ E.ν ≤ S.νs ∧ S.νs ≤ 1 - E.μ ∧ 0 ≤ S.θ ∧ S.θ ≤ 1 ∧ 0 ≤ S.χ ∧ S.χ ≤ 1 ∧
    E.wf ≤ S.ω ∧ S.ω ≤ 1 ∧ 0 ≤ S.ε ∧ S.ε * E.ηn ≤ 1 ∧ S.ε * E.ηb ≤ 1)

theorem envValid (E : EnvP ℚ) (h : envOK E = true) : E.cast.toEnv.Valid := by
  simp only [envOK, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  refine ⟨?_, ?_, ?_, rfl, rfl, fun j => ?_, fun j => ?_, fun z => ?_, ?_⟩
  · show (0 : ℝ) ≤ ((E.μ : ℚ) : ℝ); exact_mod_cast h1
  · show (0 : ℝ) ≤ ((E.ν : ℚ) : ℝ); exact_mod_cast h2
  · show ((E.μ : ℚ) : ℝ) + ((E.ν : ℚ) : ℝ) ≤ 1; exact_mod_cast h3
  · cases j
    · exact ⟨le_rfl, zero_le_one⟩
    · show (0 : ℝ) ≤ ((E.dL : ℚ) : ℝ) ∧ ((E.dL : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
    · show (0 : ℝ) ≤ ((E.dS : ℚ) : ℝ) ∧ ((E.dS : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h6, by exact_mod_cast h7⟩
  · cases j
    · exact ⟨le_rfl, zero_le_one⟩
    · show (0 : ℝ) ≤ ((E.fL : ℚ) : ℝ) ∧ ((E.fL : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h8, by exact_mod_cast h9⟩
    · show (0 : ℝ) ≤ ((E.fS : ℚ) : ℝ) ∧ ((E.fS : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h10, by exact_mod_cast h11⟩
  · cases z
    · show (0 : ℝ) ≤ ((E.ηn : ℚ) : ℝ) ∧ ((E.ηn : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h12, by exact_mod_cast h13⟩
    · show (0 : ℝ) ≤ ((E.ηb : ℚ) : ℝ) ∧ ((E.ηb : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h14, by exact_mod_cast h15⟩
  · show (0 : ℝ) ≤ ((E.wf : ℚ) : ℝ) ∧ ((E.wf : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h16, by exact_mod_cast h17⟩

theorem inDomain_of (E : EnvP ℚ) (S : StkP ℚ) (cs : ℕ) (h : domOK E S = true) :
    InDomain E.cast.toEnv (S.cast.toStake cs) := by
  simp only [domOK, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun z => ?_⟩
  · show (0 : ℝ) ≤ ((S.ρ : ℚ) : ℝ) ∧ ((S.ρ : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · show ((E.ν : ℚ) : ℝ) ≤ ((S.νs : ℚ) : ℝ) ∧ ((S.νs : ℚ) : ℝ) ≤ 1 - ((E.μ : ℚ) : ℝ)
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  · show (0 : ℝ) ≤ ((S.θ : ℚ) : ℝ) ∧ ((S.θ : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
  · show (0 : ℝ) ≤ ((S.χ : ℚ) : ℝ) ∧ ((S.χ : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h7, by exact_mod_cast h8⟩
  · show ((E.wf : ℚ) : ℝ) ≤ ((S.ω : ℚ) : ℝ) ∧ ((S.ω : ℚ) : ℝ) ≤ 1; exact ⟨by exact_mod_cast h9, by exact_mod_cast h10⟩
  · show (0 : ℝ) ≤ ((S.ε : ℚ) : ℝ); exact_mod_cast h11
  · cases z
    · show ((S.ε : ℚ) : ℝ) * ((E.ηn : ℚ) : ℝ) ≤ 1; exact_mod_cast h12
    · show ((S.ε : ℚ) : ℝ) * ((E.ηb : ℚ) : ℝ) ≤ 1; exact_mod_cast h13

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
  intro φ hφ h1 h2
  have hLS := lower_S_of_check ⟨N, H, B0, C, csS, s, cn, cb, fl, E, SS⟩ lamS LS hL
  have heps : (SS.cast.toStake csS).ε = (Sb.cast.toStake csb).ε := by
    simp [StkP.toStake, StkP.cast, hε]
  rw [proposition47_VS_eps_only_model _ units _ _ _ _ _ _ heps] at hLS
  exact (corollary47_1_model (model N H B0 (SigR.ofQ s cn cb)) units E.cast.toEnv (envValid E hE) C (fl : ℝ) none
    (fun _ => True) _ φ _ (inDomain_of E Sb csb hb) hφ (inDomain_of E Sw csw hw) h1 h2 (m : ℝ)).2.2.1 UR LS
    (upper_R_of_check ⟨N, H, B0, C, csw, s, cn, cb, fl, E, Sw⟩ pols UR hU) hLS (by exact_mod_cast hm)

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
  intro φ hφ h1 h2
  have hUS := upper_S_of_check ⟨N, H, B0, C, csS, s, cn, cb, fl, E, SS⟩ pols US hU
  have heps : (SS.cast.toStake csS).ε = (Sw.cast.toStake csw).ε := by
    simp [StkP.toStake, StkP.cast, hε]
  rw [proposition47_VS_eps_only_model _ units _ _ _ _ _ _ heps] at hUS
  exact (corollary47_1_model (model N H B0 (SigR.ofQ s cn cb)) units E.cast.toEnv (envValid E hE) C (fl : ℝ) none
    (fun _ => True) _ φ _ (inDomain_of E Sb csb hb) hφ (inDomain_of E Sw csw hw) h1 h2 (m : ℝ)).2.2.2 LR US
    (lower_R_of_check ⟨N, H, B0, C, csb, s, cn, cb, fl, E, Sb⟩ lamR LR hL) hUS (by exact_mod_cast hm)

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
