/-
Staked Responsibility II, §10: Proposition 50 with a cap on the chance of an outbreak. Statements first,
3 December 2026; the proofs follow each statement in P50Cap.lean.
Paper: drafts/Answering_for_Successors_II_Mathematics.md, §10 (Proposition 50 and the counterexample after it).
The model is Map46's (`evalM`, `run`, `kern`), and V_S and V_R are MapB's, with an outbreak cap `some c`.

What is stated.
* `run_sensitivity`: for any functional F of the path with values in [0, 1] (monotone or not), two sequences of k
  rounds whose chances differ by at most δ ∈ [0, 1] (both kinds, every round) give expectations from one start that
  differ by at most 1 − (1 − δ)^(N k), N the number of roles. This is the maximal coupling of each role in each
  round: all N k role-rounds agree with chance at least (1 − δ)^(N k).
* `run_sensitivity_attained`: the bound of `run_sensitivity`, for a general functional, is attained for every N, k
  and δ, by the indicator that every role is bad throughout, from an all-bad start, when a bad role stays bad with
  chance 1 − δ instead of 1. This is about `run_sensitivity` alone: that functional is not the outbreak indicator, its
  chances are not drawn from the laws of the actions, and it says nothing of the sharpness of the cap's loosening,
  which `proposition50_cap_sharp` shows for N = H = 1 only.
* `outbreak_sensitivity`: so a policy's outbreak chance O, for an outbreak functional with values in [0, 1], rises
  by at most capSlack N H δ = 1 − (1 − δ)^(N H) from Λ to any law whose chances differ from Λ's by at most δ; and
  `capSlack_le` gives capSlack N H δ ≤ N H δ (the union bound over roles and rounds).
* `proposition50_cap`: Proposition 50 with an outbreak cap c on the stake class: V_S at the floor
  w̲ − δ_w − (H − 1)δ and the cap c + 1 − (1 − δ)^(N H) is at most V_R at w̲ and c plus (H + 1)δ/2.
  `proposition50_cap_union`: the same with c + N H δ. `proposition50_final_cap`: the final share, Hδ.
* `proposition50_cap_sharp`: the loosening cannot be smaller. In the counterexample of §10 with ν_s = δ (N = H = 1,
  a bad role at the start, μ = ν = f = 0, η = ε_η = 1, ω_s = 1, every d = 0, outbreak B₁ ≥ 1), the hypotheses of
  Proposition 50 hold with this δ and δ_w = δ, V_R at any floor w ≤ δ and cap 1 − δ is at most 1 − δ, and for
  every e < 1 − (1 − δ)^(1·1) = δ, every floor and every real K, V_S at cap (1 − δ) + e exceeds V_R + K: it is +∞.
-/
import StakedResponsibility.Map46

open scoped BigOperators

namespace AfS.Map

noncomputable section

/-- The loosening of the outbreak cap: 1 − (1 − δ)^(N H). -/
def capSlack (N H : ℕ) (δ : ℝ) : ℝ := 1 - (1 - δ) ^ (N * H)

/-- **The sensitivity of a bounded path functional to the chances.** -/
theorem run_sensitivity {N : ℕ} (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (qs qs' : List (Bool → ℝ))
    (h : List.Forall₂ (fun q q' => ∀ b, |q b - q' b| ≤ δ) qs qs')
    (hc : ∀ q ∈ qs, ChanceFn q) (hc' : ∀ q ∈ qs', ChanceFn q)
    (F : List (Fin N → Bool) → ℝ) (hF : ∀ l, 0 ≤ F l ∧ F l ≤ 1) (x : Fin N → Bool) :
    |run qs F x - run qs' F x| ≤ 1 - (1 - δ) ^ (N * qs.length) := by
  sorry

/-- The union bound: 1 − (1 − δ)^(N H) ≤ N H δ for δ ∈ [0, 1]. -/
theorem capSlack_le (N H : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ capSlack N H δ ∧ capSlack N H δ ≤ (N : ℝ) * H * δ := by
  sorry

/-- The paper's outbreak indicator takes values in [0, 1]. -/
theorem outbreak_mem (N H : ℕ) (h : ℝ) (l : List (Fin N → Bool)) :
    0 ≤ outbreak N H h l ∧ outbreak N H h l ≤ 1 := by
  sorry

variable {N H : ℕ} {Sig Sc : Type} [Fintype Sig] [DecidableEq Sig] [Fintype Sc] [Nonempty Sc]

/-- **The outbreak chance of one policy under two laws.** If the outbreak functional takes values in [0, 1] and the
chances of Λb differ from Λ's by at most δ ∈ [0, 1], then π's outbreak chance under Λb is at most its chance under Λ
plus 1 − (1 − δ)^(N H). -/
theorem outbreak_sensitivity (M : Model N H Sig Sc) (houtb : ∀ l, 0 ≤ M.outb l ∧ M.outb l ≤ 1)
    (Λ Λb : Action → Bool → ActRates) (π : DPol H Sig) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hch : ∀ a z, Chance (Λ a z) ∧ Chance (Λb a z))
    (hd : ∀ a z b, |pFn (Λb a z) b - pFn (Λ a z) b| ≤ δ) (s : Sc) :
    (evalM M Λb s π).O ≤ (evalM M Λ s π).O + capSlack N H δ := by
  sorry

/-- **Proposition 50(b) (a bound through the simpler class, with an outbreak cap), for A_H.** Let δ ≤ 1 bound
|p_x(a*) − p_x(a)| over both kinds, both parents and every staked action a* with its base a, and let δ_w ≥ 0 bound
w_x(a*) − w_x(a). Let the outbreak functional take values in [0, 1]. Then for every cap c, V_S at the work floor
w̲ − δ_w − (H − 1)δ and the outbreak cap c + 1 − (1 − δ)^(N H) is at most V_R at w̲ and c, plus (H + 1)δ/2. -/
theorem proposition50_cap (M : Model N H Sig Sc) (hobj : M.obj = AHpath N H)
    (houtb : ∀ l, 0 ≤ M.outb l ∧ M.outb l ≤ 1) (units : Action → ℕ) (E : Env)
    (hE : E.Valid) (C : ℕ) (floor : ℝ) (offered : Assess → Prop) (φ : Stake) (hφ : InDomain E φ) (δ δw : ℝ)
    (hδ : ∀ j z, |(law E φ (.staked j) z).p0 - (law E φ (.develop j) z).p0| ≤ δ ∧
      |(law E φ (.staked j) z).p1 - (law E φ (.develop j) z).p1| ≤ δ)
    (hδ1 : δ ≤ 1) (hδw : 0 ≤ δw)
    (hw : ∀ j z, (law E φ (.staked j) z).w0 - (law E φ (.develop j) z).w0 ≤ δw ∧
      (law E φ (.staked j) z).w1 - (law E φ (.develop j) z).w1 ≤ δw) (c : ℝ) :
    VS (polData units) (evalM M) E C (floor - δw - ((H : ℝ) - 1) * δ) (some (c + capSlack N H δ)) φ ≤
      VR (polData units) (evalM M) E C floor (some c) offered φ + ((((H : ℝ) + 1) * δ / 2 : ℝ) : EReal) := by
  sorry

/-- **Proposition 50(b) with the union bound:** as `proposition50_cap`, with the cap loosened by N H δ. -/
theorem proposition50_cap_union (M : Model N H Sig Sc) (hobj : M.obj = AHpath N H)
    (houtb : ∀ l, 0 ≤ M.outb l ∧ M.outb l ≤ 1) (units : Action → ℕ) (E : Env)
    (hE : E.Valid) (C : ℕ) (floor : ℝ) (offered : Assess → Prop) (φ : Stake) (hφ : InDomain E φ) (δ δw : ℝ)
    (hδ : ∀ j z, |(law E φ (.staked j) z).p0 - (law E φ (.develop j) z).p0| ≤ δ ∧
      |(law E φ (.staked j) z).p1 - (law E φ (.develop j) z).p1| ≤ δ)
    (hδ1 : δ ≤ 1) (hδw : 0 ≤ δw)
    (hw : ∀ j z, (law E φ (.staked j) z).w0 - (law E φ (.develop j) z).w0 ≤ δw ∧
      (law E φ (.staked j) z).w1 - (law E φ (.develop j) z).w1 ≤ δw) (c : ℝ) :
    VS (polData units) (evalM M) E C (floor - δw - ((H : ℝ) - 1) * δ) (some (c + (N : ℝ) * H * δ)) φ ≤
      VR (polData units) (evalM M) E C floor (some c) offered φ + ((((H : ℝ) + 1) * δ / 2 : ℝ) : EReal) := by
  sorry

/-- **Proposition 50(b) for the final share:** as `proposition50_cap`, with B_H/N as the objective and Hδ in place
of (H + 1)δ/2. -/
theorem proposition50_final_cap (M : Model N H Sig Sc) (hobj : M.obj = finalShare N H)
    (houtb : ∀ l, 0 ≤ M.outb l ∧ M.outb l ≤ 1) (units : Action → ℕ) (E : Env)
    (hE : E.Valid) (C : ℕ) (floor : ℝ) (offered : Assess → Prop) (φ : Stake) (hφ : InDomain E φ) (δ δw : ℝ)
    (hδ : ∀ j z, |(law E φ (.staked j) z).p0 - (law E φ (.develop j) z).p0| ≤ δ ∧
      |(law E φ (.staked j) z).p1 - (law E φ (.develop j) z).p1| ≤ δ)
    (hδ1 : δ ≤ 1) (hδw : 0 ≤ δw)
    (hw : ∀ j z, (law E φ (.staked j) z).w0 - (law E φ (.develop j) z).w0 ≤ δw ∧
      (law E φ (.staked j) z).w1 - (law E φ (.develop j) z).w1 ≤ δw) (c : ℝ) :
    VS (polData units) (evalM M) E C (floor - δw - ((H : ℝ) - 1) * δ) (some (c + capSlack N H δ)) φ ≤
      VR (polData units) (evalM M) E C floor (some c) offered φ + ((((H : ℝ)) * δ : ℝ) : EReal) := by
  sorry

/-- The chances of a round in which a bad role stays bad with chance 1 − δ and a good role stays good. -/
def stayQ (δ : ℝ) : Bool → ℝ := fun b => if b then 1 - δ else 0

open Classical in
/-- The indicator that every role is bad at every time of the path. -/
def allBad {N : ℕ} (l : List (Fin N → Bool)) : ℝ := if ∀ x ∈ l, ∀ i, x i = true then 1 else 0

/-- **The bound of `run_sensitivity` is attained, for every N and k** (for a general functional; not a statement
about the outbreak indicator or the laws of the actions). With every role bad at the start, k rounds of
`stayQ 0` and of `stayQ δ` (chances in [0, 1] that differ by at most δ) give the indicator that every role is bad
throughout, which is nondecreasing in the path and takes values in [0, 1], expectations that differ by exactly
1 − (1 − δ)^(N k). -/
theorem run_sensitivity_attained (N k : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ChanceFn (stayQ 0) ∧ ChanceFn (stayQ δ) ∧ (∀ b, |stayQ 0 b - stayQ δ b| ≤ δ) ∧
    PathMono (allBad (N := N)) ∧ (∀ l : List (Fin N → Bool), 0 ≤ allBad l ∧ allBad l ≤ 1) ∧
    run (List.replicate k (stayQ 0)) allBad (fun _ : Fin N => true) -
      run (List.replicate k (stayQ δ)) allBad (fun _ : Fin N => true) = 1 - (1 - δ) ^ (N * k) := by
  sorry

end

/-! ## The loosening is needed: §10's counterexample with ν_s = δ -/

noncomputable section

/-- The one draw of the counterexample: one normal round, one signal. -/
def ξ0 : Fin 1 → Bool × Unit := fun _ => (false, ())

open Classical in
/-- The counterexample's model: N = H = 1, one scenario, one normal round with one signal, a bad role at the start,
the objective A_H and the outbreak indicator of B₁ ≥ 1. -/
def cexModel : Model 1 1 Unit Unit where
  exo _ ξ := if ξ = ξ0 then 1 else 0
  exo_nonneg _ ξ := by split_ifs <;> norm_num
  exo_sum _ := by simp
  x0 _ _ := true
  obj := AHpath 1 1
  obj_mono := AHpath_mono 1 1
  outb := outbreak 1 1 1
  outb_mono := outbreak_mono 1 1 1

/-- The counterexample's environment: μ = ν = 0, every d and f 0, η = 1 in both kinds, w_f = 0. -/
def cexEnv : Env := ⟨0, 0, fun _ => 0, fun _ => 0, fun _ => 1, 0⟩

/-- The counterexample's stake: ν_s = δ, ε_η = 1, ω_s = 1, no overhead, ρ_c = 1, θ_c = χ_c = 0. -/
def cexStake (δ : ℝ) : Stake := ⟨1, δ, 0, 0, 1, 0, 1⟩

/-- **The loosening 1 − (1 − δ)^(N H) of Proposition 50(b) cannot be lowered.** For δ ∈ (0, 1], in the
counterexample of §10 with ν_s = δ: the environment is valid and the stake in the domain; Proposition 50's
hypotheses hold with this δ and δ_w = δ; and for every floor w ≤ δ, V_R at floor w and cap 1 − δ, with no units
reserved, C = 0 and every assessment offered, is at most 1 − δ, and for every e < capSlack 1 1 δ (which is δ),
every floor and every real K, V_S at cap (1 − δ) + e is not at most V_R + K. -/
theorem proposition50_cap_sharp (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    cexEnv.Valid ∧ InDomain cexEnv (cexStake δ) ∧
    (∀ j z, |(law cexEnv (cexStake δ) (.staked j) z).p0 - (law cexEnv (cexStake δ) (.develop j) z).p0| ≤ δ ∧
      |(law cexEnv (cexStake δ) (.staked j) z).p1 - (law cexEnv (cexStake δ) (.develop j) z).p1| ≤ δ) ∧
    (∀ j z, (law cexEnv (cexStake δ) (.staked j) z).w0 - (law cexEnv (cexStake δ) (.develop j) z).w0 ≤ δ ∧
      (law cexEnv (cexStake δ) (.staked j) z).w1 - (law cexEnv (cexStake δ) (.develop j) z).w1 ≤ δ) ∧
    capSlack 1 1 δ = δ ∧
    ∀ w : ℝ, w ≤ δ →
      VR (polData (fun _ => 0)) (evalM cexModel) cexEnv 0 w (some (1 - δ)) (fun _ => True) (cexStake δ) ≤
        ((1 - δ : ℝ) : EReal) ∧
      ∀ e : ℝ, e < capSlack 1 1 δ → ∀ (floor K : ℝ),
        ¬ VS (polData (fun _ => 0)) (evalM cexModel) cexEnv 0 floor (some (1 - δ + e)) (cexStake δ) ≤
          VR (polData (fun _ => 0)) (evalM cexModel) cexEnv 0 w (some (1 - δ)) (fun _ => True) (cexStake δ) +
            (K : EReal) := by
  sorry

end

end AfS.Map
