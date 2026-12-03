/-
Staked Responsibility II, §10: Proposition 50 with a cap on the chance of an outbreak. Statements first,
3 December 2026; this file holds the proofs, after each statement.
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

/-! ### Helpers: one coordinate, a product of Bernoulli laws, and the range of `run` -/

theorem one_coord (a a' Sf St Sf' St' e : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (ha' : 0 ≤ a' ∧ a' ≤ 1)
    (hSf : 0 ≤ Sf ∧ Sf ≤ 1) (hSt : 0 ≤ St ∧ St ≤ 1) (hSf' : 0 ≤ Sf' ∧ Sf' ≤ 1) (hSt' : 0 ≤ St' ∧ St' ≤ 1)
    (hf : |Sf - Sf'| ≤ e) (ht : |St - St'| ≤ e) :
    |((1 - a) * Sf + a * St) - ((1 - a') * Sf' + a' * St')| ≤ 1 - (1 - e) * (1 - |a - a'|) := by
  rcases le_total a a' with h | h
  · rw [abs_of_nonpos (by linarith : a - a' ≤ 0)]
    have e1 : ((1 - a) * Sf + a * St) - ((1 - a') * Sf' + a' * St') =
        (1 - a') * (Sf - Sf') + a * (St - St') + (a' - a) * (Sf - St') := by ring
    rw [e1]
    have t1 : |(1 - a') * (Sf - Sf')| ≤ (1 - a') * e := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_mul_of_nonneg_left hf (by linarith)
    have t2 : |a * (St - St')| ≤ a * e := by
      rw [abs_mul, abs_of_nonneg ha.1]; exact mul_le_mul_of_nonneg_left ht ha.1
    have t3 : |(a' - a) * (Sf - St')| ≤ (a' - a) * 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    calc _ ≤ |(1 - a') * (Sf - Sf')| + |a * (St - St')| + |(a' - a) * (Sf - St')| := abs_add_three _ _ _
      _ ≤ (1 - a') * e + a * e + (a' - a) * 1 := by linarith
      _ = 1 - (1 - e) * (1 - -(a - a')) := by ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ a - a')]
    have e1 : ((1 - a) * Sf + a * St) - ((1 - a') * Sf' + a' * St') =
        (1 - a) * (Sf - Sf') + a' * (St - St') + (a - a') * (St - Sf') := by ring
    rw [e1]
    have t1 : |(1 - a) * (Sf - Sf')| ≤ (1 - a) * e := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_mul_of_nonneg_left hf (by linarith)
    have t2 : |a' * (St - St')| ≤ a' * e := by
      rw [abs_mul, abs_of_nonneg ha'.1]; exact mul_le_mul_of_nonneg_left ht ha'.1
    have t3 : |(a - a') * (St - Sf')| ≤ (a - a') * 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    calc _ ≤ |(1 - a) * (Sf - Sf')| + |a' * (St - St')| + |(a - a') * (St - Sf')| := abs_add_three _ _ _
      _ ≤ (1 - a) * e + a' * e + (a - a') * 1 := by linarith
      _ = 1 - (1 - e) * (1 - (a - a')) := by ring

theorem sum_cons_decomp {n : ℕ} (s : Fin (n + 1) → ℝ) (G : (Fin (n + 1) → Bool) → ℝ) :
    ∑ y : Fin (n + 1) → Bool, (∏ i, bern (s i) (y i)) * G y =
      ∑ b : Bool, bern (s 0) b * ∑ y : Fin n → Bool, (∏ i, bern (s i.succ) (y i)) * G (Fin.cons b y) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

theorem sum_prod_bern_mem {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (G : (Fin n → Bool) → ℝ)
    (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 1) :
    0 ≤ ∑ y, (∏ i, bern (r i) (y i)) * G y ∧ ∑ y, (∏ i, bern (r i) (y i)) * G y ≤ 1 := by
  have hp : ∀ y : Fin n → Bool, 0 ≤ ∏ i, bern (r i) (y i) :=
    prod_bern_nonneg r (fun i => (hr i).1) (fun i => (hr i).2)
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (hp y) (hG y).1
  · calc ∑ y, (∏ i, bern (r i) (y i)) * G y ≤ ∑ y : Fin n → Bool, (∏ i, bern (r i) (y i)) * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hG y).2 (hp y)
      _ = 1 := by simp only [mul_one]; exact sum_prod_bern r

/-- The product of independent roles: if G and G' take values in [0, 1] and differ by at most e, their expectations
under two product laws differ by at most 1 − (1 − e) ∏ (1 − |r_i − r'_i|) (the maximal coupling of each role). -/
theorem prod_tv : ∀ {n : ℕ} (r r' : Fin n → ℝ), (∀ i, 0 ≤ r i ∧ r i ≤ 1) → (∀ i, 0 ≤ r' i ∧ r' i ≤ 1) →
    ∀ (G G' : (Fin n → Bool) → ℝ), (∀ y, 0 ≤ G y ∧ G y ≤ 1) → (∀ y, 0 ≤ G' y ∧ G' y ≤ 1) →
    ∀ e : ℝ, (∀ y, |G y - G' y| ≤ e) →
    |∑ y, (∏ i, bern (r i) (y i)) * G y - ∑ y, (∏ i, bern (r' i) (y i)) * G' y| ≤
      1 - (1 - e) * ∏ i, (1 - |r i - r' i|)
  | 0, r, r', _, _, G, G', _, _, e, he => by
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      mul_one]
    rw [sub_sub_cancel]
    exact he _
  | n + 1, r, r', hr, hr', G, G', hG, hG', e, he => by
    rw [sum_cons_decomp r G, sum_cons_decomp r' G']
    set S : Bool → ℝ := fun b => ∑ y : Fin n → Bool, (∏ i, bern (r i.succ) (y i)) * G (Fin.cons b y)
    set S' : Bool → ℝ := fun b => ∑ y : Fin n → Bool, (∏ i, bern (r' i.succ) (y i)) * G' (Fin.cons b y)
    set P := ∏ i : Fin n, (1 - |r i.succ - r' i.succ|)
    have hS : ∀ b, |S b - S' b| ≤ 1 - (1 - e) * P := fun b =>
      prod_tv (fun i => r i.succ) (fun i => r' i.succ) (fun i => hr _) (fun i => hr' _) _ _
        (fun y => hG _) (fun y => hG' _) e (fun y => he _)
    have mS : ∀ b, 0 ≤ S b ∧ S b ≤ 1 := fun b =>
      sum_prod_bern_mem (fun i => r i.succ) (fun i => hr _) _ (fun y => hG _)
    have mS' : ∀ b, 0 ≤ S' b ∧ S' b ≤ 1 := fun b =>
      sum_prod_bern_mem (fun i => r' i.succ) (fun i => hr' _) _ (fun y => hG' _)
    have key := one_coord (r 0) (r' 0) (S false) (S true) (S' false) (S' true) _ (hr 0) (hr' 0)
      (mS false) (mS true) (mS' false) (mS' true) (hS false) (hS true)
    have eL : ∑ b, bern (r 0) b * S b = (1 - r 0) * S false + r 0 * S true := by
      simp [Fintype.sum_bool, bern]; ring
    have eR : ∑ b, bern (r' 0) b * S' b = (1 - r' 0) * S' false + r' 0 * S' true := by
      simp [Fintype.sum_bool, bern]; ring
    rw [eL, eR, Fin.prod_univ_succ]
    calc _ ≤ 1 - (1 - (1 - (1 - e) * P)) * (1 - |r 0 - r' 0|) := key
      _ = 1 - (1 - e) * ((1 - |r 0 - r' 0|) * P) := by ring

theorem run_mem {N : ℕ} (qs : List (Bool → ℝ)) (hc : ∀ q ∈ qs, ChanceFn q) (F : List (Fin N → Bool) → ℝ)
    (hF : ∀ l, 0 ≤ F l ∧ F l ≤ 1) (x : Fin N → Bool) : 0 ≤ run qs F x ∧ run qs F x ≤ 1 := by
  constructor
  · have := run_mono_fun qs hc (fun _ => (0 : ℝ)) F (fun l => (hF l).1) x
    rwa [run_const] at this
  · have := run_mono_fun qs hc F (fun _ => (1 : ℝ)) (fun l => (hF l).2) x
    rwa [run_const] at this


/-- **The sensitivity of a bounded path functional to the chances.** -/
theorem run_sensitivity {N : ℕ} (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (qs qs' : List (Bool → ℝ))
    (h : List.Forall₂ (fun q q' => ∀ b, |q b - q' b| ≤ δ) qs qs')
    (hc : ∀ q ∈ qs, ChanceFn q) (hc' : ∀ q ∈ qs', ChanceFn q)
    (F : List (Fin N → Bool) → ℝ) (hF : ∀ l, 0 ≤ F l ∧ F l ≤ 1) (x : Fin N → Bool) :
    |run qs F x - run qs' F x| ≤ 1 - (1 - δ) ^ (N * qs.length) := by
  induction h generalizing F x with
  | nil => simp [run]
  | @cons q q' qs qs' hqq _ ih =>
    have hcT : ∀ r ∈ qs, ChanceFn r := fun r h => hc r (by simp [h])
    have hcT' : ∀ r ∈ qs', ChanceFn r := fun r h => hc' r (by simp [h])
    have hq := hc q (by simp)
    have hq' := hc' q' (by simp)
    simp only [run, kern, List.length_cons]
    have hFx : ∀ l, 0 ≤ F (x :: l) ∧ F (x :: l) ≤ 1 := fun l => hF _
    have key := prod_tv (fun i => q (x i)) (fun i => q' (x i)) (fun i => hq _) (fun i => hq' _)
      (fun y => run qs (fun l => F (x :: l)) y) (fun y => run qs' (fun l => F (x :: l)) y)
      (fun y => run_mem qs hcT _ hFx y) (fun y => run_mem qs' hcT' _ hFx y) _
      (fun y => ih hcT hcT' _ hFx y)
    refine key.trans ?_
    have hδ' : 0 ≤ 1 - δ := by linarith
    have hP : (1 - δ) ^ N ≤ ∏ i, (1 - |q (x i) - q' (x i)|) := by
      calc (1 - δ) ^ N = ∏ _i : Fin N, (1 - δ) := by simp
        _ ≤ ∏ i, (1 - |q (x i) - q' (x i)|) :=
          Finset.prod_le_prod₀ (fun _ _ => hδ') (fun i _ => by linarith [hqq (x i)])
    have hpow : 0 ≤ (1 - δ) ^ (N * qs.length) := pow_nonneg hδ' _
    have e2 : (1 - δ) ^ (N * (qs.length + 1)) = (1 - δ) ^ (N * qs.length) * (1 - δ) ^ N := by
      rw [Nat.mul_succ, pow_add]
    rw [e2]
    have := mul_le_mul_of_nonneg_left hP hpow
    linarith

/-- The union bound: 1 − (1 − δ)^(N H) ≤ N H δ for δ ∈ [0, 1]. -/
theorem capSlack_le (N H : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ capSlack N H δ ∧ capSlack N H δ ≤ (N : ℝ) * H * δ := by
  unfold capSlack
  have hδ' : 0 ≤ 1 - δ := by linarith
  constructor
  · linarith [pow_le_one₀ hδ' (by linarith : 1 - δ ≤ 1) (n := N * H)]
  · have := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ 1 - δ) (N * H)
    push_cast at this
    linarith

/-- The paper's outbreak indicator takes values in [0, 1]. -/
theorem outbreak_mem (N H : ℕ) (h : ℝ) (l : List (Fin N → Bool)) :
    0 ≤ outbreak N H h l ∧ outbreak N H h l ≤ 1 := by
  unfold outbreak
  split_ifs <;> norm_num

variable {N H : ℕ} {Sig Sc : Type} [Fintype Sig] [DecidableEq Sig] [Fintype Sc] [Nonempty Sc]

/-- **The outbreak chance of one policy under two laws.** If the outbreak functional takes values in [0, 1] and the
chances of Λb differ from Λ's by at most δ ∈ [0, 1], then π's outbreak chance under Λb is at most its chance under Λ
plus 1 − (1 − δ)^(N H). -/
theorem outbreak_sensitivity (M : Model N H Sig Sc) (houtb : ∀ l, 0 ≤ M.outb l ∧ M.outb l ≤ 1)
    (Λ Λb : Action → Bool → ActRates) (π : DPol H Sig) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hch : ∀ a z, Chance (Λ a z) ∧ Chance (Λb a z))
    (hd : ∀ a z b, |pFn (Λb a z) b - pFn (Λ a z) b| ≤ δ) (s : Sc) :
    (evalM M Λb s π).O ≤ (evalM M Λ s π).O + capSlack N H δ := by
  have hcR : ∀ (L : Action → Bool → ActRates), (∀ a z, Chance (L a z)) → ∀ ξ, ∀ q ∈ rates L π ξ, ChanceFn q :=
    fun L hL ξ q hq => by obtain ⟨t, rfl⟩ := rates_mem hq; exact chanceFn_pFn (hL _ _)
  have hc := hcR Λ fun a z => (hch a z).1
  have hcb := hcR Λb fun a z => (hch a z).2
  have per : ∀ ξ, run (rates Λb π ξ) M.outb (M.x0 s) ≤ run (rates Λ π ξ) M.outb (M.x0 s) + capSlack N H δ := by
    intro ξ
    have := run_sensitivity δ hδ0 hδ1 _ _ (rates_diff Λb Λ π ξ δ hd) (hcb ξ) (hc ξ) M.outb houtb (M.x0 s)
    rw [rates_length] at this
    unfold capSlack
    linarith [le_abs_self (run (rates Λb π ξ) M.outb (M.x0 s) - run (rates Λ π ξ) M.outb (M.x0 s))]
  unfold evalM
  simp only
  calc ∑ ξ, M.exo s ξ * run (rates Λb π ξ) M.outb (M.x0 s)
      ≤ ∑ ξ, M.exo s ξ * (run (rates Λ π ξ) M.outb (M.x0 s) + capSlack N H δ) :=
        Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (per ξ) (M.exo_nonneg s ξ)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.exo_sum s, one_mul]

omit [Fintype Sig] [DecidableEq Sig] in
/-- The shift of the optimum with an outbreak cap: if g maps the larger class into the smaller one, raising each
objective by at most c, each outbreak chance by at most e and lowering each work by at most d, then the smaller class
at floor − d and cap κ + e is at most the larger at floor and cap κ, plus c. -/
theorem optValue_shift_cap {Pol : Type} [Fintype Pol] (okS okR : Pol → Prop) (out : Sc → Pol → Outcome H)
    (floor d c e κ : ℝ) (g : Pol → Pol) (hg : ∀ π, okR π → okS (g π))
    (hJ : ∀ s π, okR π → (out s (g π)).J ≤ (out s π).J + c)
    (hO : ∀ s π, okR π → (out s (g π)).O ≤ (out s π).O + e)
    (hW : ∀ s π t, okR π → (out s π).W t - d ≤ (out s (g π)).W t) :
    optValue okS out (floor - d) (some (κ + e)) ≤ optValue okR out floor (some κ) + (c : EReal) := by
  classical
  have key : ∀ x : Mix Pol, x.Feasible okR out floor (some κ) →
      optValue okS out (floor - d) (some (κ + e)) ≤ ((x.value out + c : ℝ) : EReal) := by
    intro x hx
    have hsupp : ∀ π, x.q π ≠ 0 → okR π := hx.1
    have hfeas : (x.push g).Feasible okS out (floor - d) (some (κ + e)) := by
      refine ⟨fun π' h => ?_, fun s t => ?_, fun c' hc' s => ?_⟩
      · by_contra hn
        apply h
        refine Finset.sum_eq_zero fun π _ => ?_
        split_ifs with hg'
        · by_contra hq
          exact hn (hg' ▸ hg π (hsupp π hq))
        · rfl
      · rw [Mix.push_sum]
        have h1 := hx.2.1 s t
        have h2 : ∑ π, x.q π * ((out s π).W t - d) ≤ ∑ π, x.q π * (out s (g π)).W t :=
          x.sum_le_of_support _ _ fun π h => hW s π t (hsupp π h)
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x.total, one_mul] at h2
        linarith
      · obtain rfl : κ + e = c' := Option.some.inj hc'
        rw [Mix.push_sum]
        have h1 := hx.2.2 κ rfl s
        have h2 : ∑ π, x.q π * (out s (g π)).O ≤ ∑ π, x.q π * ((out s π).O + e) :=
          x.sum_le_of_support _ _ fun π h => hO s π (hsupp π h)
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, x.total, one_mul] at h2
        linarith
    refine iInf₂_le_of_le (x.push g) hfeas (EReal.coe_le_coe_iff.2 ?_)
    unfold Mix.value
    refine Finset.sup'_le _ _ fun s _ => ?_
    rw [Mix.push_sum]
    have h2 : ∑ π, x.q π * (out s (g π)).J ≤ ∑ π, x.q π * ((out s π).J + c) :=
      x.sum_le_of_support _ _ fun π h => hJ s π (hsupp π h)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, x.total, one_mul] at h2
    have h3 := Finset.le_sup' (fun s => ∑ π, x.q π * (out s π).J) (Finset.mem_univ s)
    linarith
  have h4 : optValue okS out (floor - d) (some (κ + e)) + ((-c : ℝ) : EReal) ≤ optValue okR out floor (some κ) := by
    unfold optValue
    refine le_iInf₂ fun x hx => ?_
    calc optValue okS out (floor - d) (some (κ + e)) + ((-c : ℝ) : EReal)
        ≤ ((x.value out + c : ℝ) : EReal) + ((-c : ℝ) : EReal) := add_le_add_left (key x hx) _
      _ = ((x.value out : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  calc optValue okS out (floor - d) (some (κ + e))
      = optValue okS out (floor - d) (some (κ + e)) + ((-c : ℝ) : EReal) + (c : EReal) := by
        rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    _ ≤ optValue okR out floor (some κ) + (c : EReal) := add_le_add_left h4 _

omit [Fintype Sig] [DecidableEq Sig] in
/-- A looser outbreak cap does not raise the optimal value. -/
theorem optValue_cap_anti {Pol : Type} [Fintype Pol] (ok : Pol → Prop) (out : Sc → Pol → Outcome H)
    (floor κ κ' : ℝ) (h : κ ≤ κ') : optValue ok out floor (some κ') ≤ optValue ok out floor (some κ) := by
  unfold optValue
  refine le_iInf₂ fun x hx => iInf₂_le_of_le x ⟨hx.1, hx.2.1, fun c hc s => ?_⟩ le_rfl
  obtain rfl : κ' = c := Option.some.inj hc
  exact (hx.2.2 κ rfl s).trans h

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
  set Λ := law E φ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ .none false).1
  have hch : ∀ a z, Chance (Λ a z) ∧ Chance (Λ (baseOf a) z) :=
    fun a z => ⟨law_chance E φ hE hφ a z, law_chance E φ hE hφ _ z⟩
  have hd : ∀ a z b, |pFn (Λ (baseOf a) z) b - pFn (Λ a z) b| ≤ δ := by
    intro a z b
    cases a with
    | staked j =>
      rw [abs_sub_comm]
      cases b <;> simp only [pFn, baseOf, Bool.false_eq_true, ite_false, ite_true] <;>
        [exact (hδ j z).1; exact (hδ j z).2]
    | _ => simp [baseOf, hδ0]
  have hdw : ∀ a z b, wFn (Λ a z) b - wFn (Λ (baseOf a) z) b ≤ δw := by
    intro a z b
    cases a with
    | staked j =>
      cases b <;> simp only [wFn, baseOf, Bool.false_eq_true, ite_false, ite_true] <;>
        [exact (hw j z).1; exact (hw j z).2]
    | _ => simp [baseOf, hδw]
  have hF := facts_model M units
  unfold VS VR
  rw [show floor - δw - ((H : ℝ) - 1) * δ = floor - (δw + ((H : ℝ) - 1) * δ) by ring]
  refine optValue_shift_cap _ _ _ floor _ _ _ c (polData units).destake
    (fun π hπ => ⟨fun p => ?_, hF.destake_clean π⟩) (fun s π _ => ?_) (fun s π _ => ?_) (fun s π t _ => ?_)
  · exact (hF.destake_cost π p).trans (le_trans (Nat.le_add_right _ _) (hπ.1 p))
  · rw [hF.destake_eval]
    exact J_bound M hobj Λ (fun a z => Λ (baseOf a) z) π δ hδ0 hch hd s
  · rw [hF.destake_eval]
    exact outbreak_sensitivity M houtb Λ (fun a z => Λ (baseOf a) z) π δ hδ0 hδ1 hch hd s
  · rw [hF.destake_eval]
    exact W_bound M Λ (fun a z => Λ (baseOf a) z) π δ δw hδ0 hδw hch hd
      (fun a z b => law_base_work_mem E φ hE hφ a z b) hdw s t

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
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ .none false).1
  refine le_trans ?_ (proposition50_cap M hobj houtb units E hE C floor offered φ hφ δ δw hδ hδ1 hδw hw c)
  unfold VS
  exact optValue_cap_anti _ _ _ _ _ (by linarith [(capSlack_le N H δ hδ0 hδ1).2])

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
  set Λ := law E φ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ .none false).1
  have hch : ∀ a z, Chance (Λ a z) ∧ Chance (Λ (baseOf a) z) :=
    fun a z => ⟨law_chance E φ hE hφ a z, law_chance E φ hE hφ _ z⟩
  have hd : ∀ a z b, |pFn (Λ (baseOf a) z) b - pFn (Λ a z) b| ≤ δ := by
    intro a z b
    cases a with
    | staked j =>
      rw [abs_sub_comm]
      cases b <;> simp only [pFn, baseOf, Bool.false_eq_true, ite_false, ite_true] <;>
        [exact (hδ j z).1; exact (hδ j z).2]
    | _ => simp [baseOf, hδ0]
  have hdw : ∀ a z b, wFn (Λ a z) b - wFn (Λ (baseOf a) z) b ≤ δw := by
    intro a z b
    cases a with
    | staked j =>
      cases b <;> simp only [wFn, baseOf, Bool.false_eq_true, ite_false, ite_true] <;>
        [exact (hw j z).1; exact (hw j z).2]
    | _ => simp [baseOf, hδw]
  have hF := facts_model M units
  unfold VS VR
  rw [show floor - δw - ((H : ℝ) - 1) * δ = floor - (δw + ((H : ℝ) - 1) * δ) by ring]
  refine optValue_shift_cap _ _ _ floor _ _ _ c (polData units).destake
    (fun π hπ => ⟨fun p => ?_, hF.destake_clean π⟩) (fun s π _ => ?_) (fun s π _ => ?_) (fun s π t _ => ?_)
  · exact (hF.destake_cost π p).trans (le_trans (Nat.le_add_right _ _) (hπ.1 p))
  · rw [hF.destake_eval]
    exact J_bound_final M hobj Λ (fun a z => Λ (baseOf a) z) π δ hδ0 hch hd s
  · rw [hF.destake_eval]
    exact outbreak_sensitivity M houtb Λ (fun a z => Λ (baseOf a) z) π δ hδ0 hδ1 hch hd s
  · rw [hF.destake_eval]
    exact W_bound M Λ (fun a z => Λ (baseOf a) z) π δ δw hδ0 hδw hch hd
      (fun a z b => law_base_work_mem E φ hE hφ a z b) hdw s t

/-- The chances of a round in which a bad role stays bad with chance 1 − δ and a good role stays good. -/
def stayQ (δ : ℝ) : Bool → ℝ := fun b => if b then 1 - δ else 0

open Classical in
/-- The indicator that every role is bad at every time of the path. -/
def allBad {N : ℕ} (l : List (Fin N → Bool)) : ℝ := if ∀ x ∈ l, ∀ i, x i = true then 1 else 0

theorem allBad_cons_true {N : ℕ} (l : List (Fin N → Bool)) : allBad ((fun _ => true) :: l) = allBad l := by
  unfold allBad
  simp

theorem allBad_cons_of_ne {N : ℕ} (y : Fin N → Bool) (hy : y ≠ fun _ => true) (l : List (Fin N → Bool)) :
    allBad (y :: l) = 0 := by
  unfold allBad
  rw [if_neg]
  intro h
  exact hy (funext fun i => h y (by simp) i)

theorem run_zero_head {N : ℕ} (qs : List (Bool → ℝ)) (G : List (Fin N → Bool) → ℝ) (y : Fin N → Bool)
    (hG : ∀ l, G (y :: l) = 0) : run qs G y = 0 := by
  cases qs with
  | nil => exact hG []
  | cons q qs =>
    simp only [run]
    have e : (fun l => G (y :: l)) = fun _ => (0 : ℝ) := funext hG
    simp [e, run_const]

theorem run_allBad {N : ℕ} (δ : ℝ) (k : ℕ) :
    run (List.replicate k (stayQ δ)) allBad (fun _ : Fin N => true) = (1 - δ) ^ (N * k) := by
  induction k with
  | zero => simp [run, allBad]
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [run]
    have e : (fun l => allBad ((fun _ : Fin N => true) :: l)) = allBad := funext allBad_cons_true
    rw [e, Finset.sum_eq_single (fun _ : Fin N => true)]
    · rw [ih]
      have hk : kern (stayQ δ) (fun _ : Fin N => true) (fun _ => true) = (1 - δ) ^ N := by
        simp [kern, bern, stayQ]
      rw [hk, Nat.mul_succ, pow_add]; ring
    · intro y _ hy
      rw [run_zero_head _ _ y (allBad_cons_of_ne y hy), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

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
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, ?_, fun l => ?_, ?_⟩
  · cases b <;> simp [stayQ]
  · cases b <;> simp [stayQ] <;> constructor <;> linarith
  · cases b <;> simp [stayQ, abs_of_nonneg hδ0] <;> exact hδ0
  · intro l l' h
    have key : (∀ x ∈ l, ∀ i, x i = true) → ∀ x ∈ l', ∀ i, x i = true := by
      induction h with
      | nil => intro _ x hx; simp at hx
      | @cons a a' l l' hab _ ih =>
        intro hall x hx i
        rcases List.mem_cons.1 hx with rfl | hx
        · have h1 := hab i
          have h2 := hall a (by simp) i
          rw [h2] at h1
          cases hxi : x i
          · rw [hxi] at h1; exact absurd h1 (fun h => Bool.false_lt_true.not_ge h)
          · rfl
        · exact ih (fun y hy => hall y (by simp [hy])) x hx i
    unfold allBad
    split_ifs with h1 h2 <;> norm_num
    exact h2 (key h1)
  · unfold allBad; split_ifs <;> norm_num
  · rw [run_allBad, run_allBad]; simp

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

theorem cnt_one (y : Fin 1 → Bool) : (cnt y : ℝ) = ind (y 0) := by
  unfold cnt ind
  cases h : y 0
  · have e : Finset.univ.filter (fun i : Fin 1 => y i = true) = ∅ := by
      ext i; fin_cases i; simp [h]
    rw [e]; simp
  · have e : Finset.univ.filter (fun i : Fin 1 => y i = true) = Finset.univ := by
      ext i; fin_cases i; simp [h]
    rw [e]; simp

theorem outbreak_one : outbreak 1 1 1 = roleAt (N := 1) 1 0 ind := by
  funext l
  unfold outbreak roleAt
  cases h : l[1]? with
  | none => simp [countAt, h]
  | some y =>
    have hc : countAt (N := 1) 1 l = ind (y 0) := by simp [countAt, h, cnt_one]
    simp only [Finset.Icc_self, Finset.mem_singleton, exists_eq_left, hc]
    cases y 0 <;> simp [ind]

theorem AHpath_one : AHpath 1 1 = roleAt (N := 1) 1 0 ind := by
  funext l
  unfold AHpath roleAt
  cases h : l[1]? with
  | none => simp [countAt, h]
  | some y => simp [countAt, h, cnt_one]

theorem workAt_one (r : ActRates) : workAt (N := 1) r 0 = roleAt 0 0 (wFn r) := by
  funext l
  unfold workAt roleAt
  cases l[0]? with
  | none => rfl
  | some y => simp

/-- The outcome of any policy in the counterexample's model: the chance of a bad role after the round, under the
action taken in round 0, is both the objective and the outbreak chance, and the work is that action's w₁. -/
theorem cex_eval (Λ : Action → Bool → ActRates) (π : DPol 1 Unit) :
    (evalM cexModel Λ () π).O = (Λ (actAt π ξ0 0) false).p1 ∧
    (evalM cexModel Λ () π).J = (Λ (actAt π ξ0 0) false).p1 ∧
    ∀ t, (evalM cexModel Λ () π).W t = (Λ (actAt π ξ0 0) false).w1 := by
  have hsum : ∀ f : (Fin 1 → Bool × Unit) → ℝ, ∑ ξ, cexModel.exo () ξ * f ξ = f ξ0 := by
    intro f; simp [cexModel]
  have hr : rates Λ π ξ0 = [pFn (Λ (actAt π ξ0 0) false)] := by
    simp [rates, ξ0, List.finRange_succ]
  have hx : cexModel.x0 () = fun _ => true := rfl
  refine ⟨?_, ?_, fun t => ?_⟩
  · simp only [evalM]
    rw [hsum, hr, hx]
    show run _ (outbreak 1 1 1) _ = _
    rw [outbreak_one, run_roleAt _ 1 (by simp) 0 ind]
    simp [mrun, ind, pFn]
  · simp only [evalM]
    rw [hsum, hr, hx]
    show run _ (AHpath 1 1) _ = _
    rw [AHpath_one, run_roleAt _ 1 (by simp) 0 ind]
    simp [mrun, ind, pFn]
  · obtain rfl : t = 0 := Subsingleton.elim _ _
    simp only [evalM]
    rw [hsum, hr, hx]
    show run _ (workAt (Λ (actAt π ξ0 0) (ξ0 0).1) (0 : Fin 1).val) _ = _
    rw [show (ξ0 0).1 = false from rfl, show ((0 : Fin 1).val) = 0 from rfl, workAt_one,
      run_roleAt _ 0 (by simp) 0 _]
    simp [mrun, wFn]

theorem cex_law_develop (δ : ℝ) (j : Assess) (z : Bool) :
    law cexEnv (cexStake δ) (.develop j) z = ⟨0, 1, 1, 0⟩ := by
  simp only [law, devRates, cexEnv, cexStake, pRate, wRate, detect]
  cases z <;> simp only [if_true, if_false, Bool.false_eq_true, ite_false, ite_true] <;> congr 1 <;> ring

theorem cex_law_staked (δ : ℝ) (j : Assess) (z : Bool) :
    law cexEnv (cexStake δ) (.staked j) z = ⟨0, 1 - δ, 1, δ⟩ := by
  simp only [law, devRates, cexEnv, cexStake, pRate, wRate, detectStake, mStake0, νStake]
  cases z <;> simp only [if_true, if_false, Bool.false_eq_true, ite_false, ite_true] <;> congr 1 <;> ring

theorem cex_law_p1 (δ : ℝ) (a : Action) (ha : ∀ j, a ≠ .staked j) (z : Bool) :
    (law cexEnv (cexStake δ) a z).p1 = 1 := by
  cases a with
  | retain => rfl
  | fallback => simp [law, cexEnv, cexStake]
  | develop j => rw [cex_law_develop]
  | staked j => exact absurd rfl (ha j)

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
  classical
  have hcs : capSlack 1 1 δ = δ := by unfold capSlack; norm_num
  refine ⟨?_, ?_, fun j z => ?_, fun j z => ?_, hcs, fun w hw => ?_⟩
  · constructor <;> norm_num [cexEnv]
  · refine ⟨⟨show (0 : ℝ) ≤ 1 by norm_num, show (1 : ℝ) ≤ 1 by norm_num⟩,
      ⟨show (0 : ℝ) ≤ δ by linarith, show δ ≤ 1 - 0 by linarith⟩,
      ⟨show (0 : ℝ) ≤ 0 by norm_num, show (0 : ℝ) ≤ 1 by norm_num⟩,
      ⟨show (0 : ℝ) ≤ 0 by norm_num, show (0 : ℝ) ≤ 1 by norm_num⟩,
      ⟨show (0 : ℝ) ≤ 1 by norm_num, show (1 : ℝ) ≤ 1 by norm_num⟩, show (0 : ℝ) ≤ 1 by norm_num,
      fun z => show (1 : ℝ) * 1 ≤ 1 by norm_num⟩
  · rw [cex_law_develop, cex_law_staked]
    exact ⟨by simp; linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rw [cex_law_develop, cex_law_staked]
    exact ⟨by simp; linarith, by simp⟩
  set Λ := law cexEnv (cexStake δ)
  -- V_R: the policy that always takes the staked action with no assessment
  set πs : DPol 1 Unit := fun _ => .staked .none
  have hs := cex_eval Λ πs
  have ha : actAt πs ξ0 0 = .staked .none := rfl
  rw [ha, show Λ (.staked .none) false = ⟨0, 1 - δ, 1, δ⟩ from cex_law_staked δ _ _] at hs
  let x : Mix (DPol 1 Unit) :=
    ⟨fun π => if π = πs then 1 else 0, fun π => by split_ifs <;> norm_num, by simp⟩
  have hxs : ∀ f : DPol 1 Unit → ℝ, ∑ π, x.q π * f π = f πs := by
    intro f; simp [x]
  have hfeas : x.Feasible (okR (polData (fun _ => 0)) 0 (cexStake δ).cs (fun _ => True))
      (evalM cexModel Λ) w (some (1 - δ)) := by
    refine ⟨fun π hπ => ?_, fun s t => ?_, fun c hc s => ?_⟩
    · have : π = πs := by by_contra h; exact hπ (by simp [x, h])
      subst this
      exact ⟨fun p => by simp [polData, cexStake], fun _ _ => trivial⟩
    · rw [hxs]; obtain rfl : s = () := rfl; rw [hs.2.2 t]; exact hw
    · obtain rfl : 1 - δ = c := Option.some.inj hc
      rw [hxs]; obtain rfl : s = () := rfl; rw [hs.1]
  have hVR : VR (polData (fun _ => 0)) (evalM cexModel) cexEnv 0 w (some (1 - δ)) (fun _ => True) (cexStake δ) ≤
      ((1 - δ : ℝ) : EReal) := by
    unfold VR optValue
    refine iInf₂_le_of_le x hfeas (EReal.coe_le_coe_iff.2 ?_)
    unfold Mix.value
    refine Finset.sup'_le _ _ fun s _ => ?_
    rw [hxs]; obtain rfl : s = () := rfl; rw [hs.2.1]
  refine ⟨hVR, fun e he floor K hle => ?_⟩
  rw [hcs] at he
  -- V_S = ⊤: every policy of the simpler class has an outbreak with chance 1
  have hVS : VS (polData (fun _ => 0)) (evalM cexModel) cexEnv 0 floor (some (1 - δ + e)) (cexStake δ) = ⊤ := by
    unfold VS optValue
    refine le_antisymm le_top (le_iInf₂ fun y hy => ?_)
    exfalso
    have hO : ∀ π, y.q π ≠ 0 → (evalM cexModel Λ () π).O = 1 := by
      intro π hπ
      have hok := hy.1 π hπ
      rw [(cex_eval Λ π).1]
      refine cex_law_p1 δ _ (fun j hj => hok.2 j ⟨_, hj⟩) false
    have h1 := hy.2.2 (1 - δ + e) rfl ()
    have h2 : ∑ π, y.q π * (evalM cexModel Λ () π).O = ∑ π, y.q π * 1 :=
      le_antisymm (y.sum_le_of_support _ _ fun π h => (hO π h).le)
        (y.sum_le_of_support _ _ fun π h => (hO π h).ge)
    simp only [mul_one, y.total] at h2
    linarith
  rw [hVS] at hle
  have : VR (polData (fun _ => 0)) (evalM cexModel) cexEnv 0 w (some (1 - δ)) (fun _ => True) (cexStake δ) +
      (K : EReal) ≤ ((1 - δ + K : ℝ) : EReal) := by
    rw [EReal.coe_add]; exact add_le_add hVR le_rfl
  exact absurd (lt_of_le_of_lt (hle.trans this) (EReal.coe_lt_top _)) (lt_irrefl _)

end

end AfS.Map
