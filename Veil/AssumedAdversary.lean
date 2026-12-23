/-
veil: release 56, the adversary that the rule assumes (Section 10: the paragraphs after Proposition 10.7, and
Proposition 10.10(e)). PROOFS, 23 December 2026.
The statements are those of statements/AssumedAdversary_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Install

/-!
# Veil.AssumedAdversary: an adversary that chooses its route and tries again

The model is that of `Veil.Install`: parties `p`, demands `D p`, plans `0 ≤ e ≤ D`, of which the adversary holds `m`
parties; potency `g`, escape chance `ib` (`ῑ`), outside shares `lam p` (`λ_p`), own hazards `u p` inside and `uo p`
(`u°_p`) elsewhere; `topSum m` is `Top_m`. New are the honest work that the checks refuse, at a share of at most `fv`
(`f̄_v`), and the adversary's entry `g (λ_p D_p + ῑ (1 − λ_p) e_p)`.

1. What a served unit carries: `refused_share_worst` and `refused_share_keeps_sign` for its party's own hazard,
   `ownHazard` (`ũ_p`); `entry_of_hostile` for the adversary's; `common_share_is_riskHazard`: with one share `λ` for all
   parties it is the hazard of Proposition 10.7 at the escape chance `ῑ ⊕ λ`.
2. Each party's own hazard decides: `refusing_never_raises`, `refuse_all_least`, `serving_never_raises`,
   `serve_all_least`.
3. Proposition 10.10(e): `coverage_lowers_every_plan` and `coverage_lowers_least`; `least_attained`.
4. The figures: `worked_split_helps` (after Proposition 10.10) and `worked_least_plan_changes` (before Proposition
   10.7).
-/

open Finset
open Veil.Install

namespace Veil.AssumedAdversary

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (definition) `ũ_p = u_p + f̄_v (λ_p u°_p − u_p)⁺`: what a served unit carries at most of its party's own hazard,
when the checks refuse a share of at most `f̄_v` of the honest work served, which then runs elsewhere with chance at
most `λ_p`. -/
noncomputable def ownHazard (fv : ℝ) (lam u uo : ι → ℝ) (p : ι) : ℝ :=
  u p + fv * max (lam p * uo p - u p) 0

/-- (definition) The worst-case total of a plan `e` against the adversary that the rule assumes. -/
noncomputable def assumedHazard (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) : ℝ :=
  topSum m (fun p => g * (lam p * D p + ib * (1 - lam p) * e p)) +
    ∑ p, (ownHazard fv lam u uo p * e p + lam p * uo p * (D p - e p))

/-- (definition) The least of it over the plans `0 ≤ e ≤ D`. -/
noncomputable def leastAssumed (m : ℕ) (g ib fv : ℝ) (lam u uo D : ι → ℝ) : ℝ :=
  sInf ((fun e => assumedHazard m g ib fv lam u uo D e) '' Set.Icc 0 D)

/-! ### 1. What a served unit carries -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Refused work, stated once (before Proposition 10.7).** If the checks refuse the share `x ≤ f̄_v` of the honest
work served, a served unit carries `u_p + x (λ_p u°_p − u_p)`. This is at most `ũ_p`, and `ũ_p` is attained at one of
the shares. -/
theorem refused_share_worst (fv : ℝ) (lam u uo : ι → ℝ) (p : ι) (hfv : 0 ≤ fv) :
    (∀ x ∈ Set.Icc 0 fv, u p + x * (lam p * uo p - u p) ≤ ownHazard fv lam u uo p) ∧
      ∃ x ∈ Set.Icc 0 fv, u p + x * (lam p * uo p - u p) = ownHazard fv lam u uo p := by
  unfold ownHazard
  refine ⟨fun x hx => add_le_add le_rfl ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hx.1).trans
      (mul_le_mul_of_nonneg_right hx.2 (le_max_right _ _))
  · rcases le_total 0 (lam p * uo p - u p) with h | h
    · exact ⟨fv, ⟨hfv, le_rfl⟩, by rw [max_eq_left h]⟩
    · exact ⟨0, ⟨le_rfl, hfv⟩, by rw [max_eq_right h]; ring⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **Counting refused work never turns the sign (before Proposition 10.7).** Serving a unit in place of refusing it
changes the own term by `ũ_p − λ_p u°_p`: this is `u_p − λ_p u°_p`, or, where that is negative, `1 − f̄_v` times it. -/
theorem refused_share_keeps_sign (fv : ℝ) (lam u uo : ι → ℝ) (p : ι) :
    (lam p * uo p ≤ u p → ownHazard fv lam u uo p - lam p * uo p = u p - lam p * uo p) ∧
      (u p ≤ lam p * uo p → ownHazard fv lam u uo p - lam p * uo p = (1 - fv) * (u p - lam p * uo p)) := by
  unfold ownHazard
  constructor <;> intro h
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith)]; ring

/-- **The assumed adversary's entry (after Proposition 10.7).** It is that of the hostile party, which tries once, and
`min(ῑ, λ) (1 − max(ῑ, λ))` more for each unit served, nothing at share one. It is also the entry with `ῑ ⊕ λ = ῑ + λ −
ῑ λ` in place of `ῑ`, and what goes unchecked inside plus the share `λ` of all the rest. -/
theorem entry_of_hostile (ib lam D e : ℝ) :
    lam * D + ib * (1 - lam) * e = (lam * D + max (ib - lam) 0 * e) + min ib lam * (1 - max ib lam) * e ∧
      lam * D + ib * (1 - lam) * e = lam * (D - e) + (ib + lam - ib * lam) * e ∧
        lam * D + ib * (1 - lam) * e = ib * e + lam * (D - ib * e) := by
  refine ⟨?_, by ring, by ring⟩
  rcases le_total ib lam with h | h
  · rw [max_eq_right (by linarith), min_eq_left h, max_eq_right h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h, max_eq_left h]; ring

omit [DecidableEq ι] in
/-- **One share for all parties (after Proposition 10.7).** The total is then that of Proposition 10.7 with `ῑ ⊕ λ` in
place of `ῑ` and `ũ` in place of `u`, so every result on that total holds. -/
theorem common_share_is_riskHazard (m : ℕ) (g ib fv l : ℝ) (u uo D e : ι → ℝ) :
    assumedHazard m g ib fv (fun _ => l) u uo D e =
      riskHazard m g (ib + l - ib * l) (fun _ => l) (ownHazard fv (fun _ => l) u uo) uo D e := by
  unfold assumedHazard riskHazard
  congr 2
  funext p
  ring

/-! ### 2. Each party's own hazard decides -/

/-- **Refusing (after Proposition 10.7).** Refusing any set `S` of parties whose work is no riskier refused than
served, `λ_p u°_p ≤ u_p`, never raises the total. -/
theorem refusing_never_raises (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hfv : 0 ≤ fv)
    (hlam : ∀ p, lam p ≤ 1) (he : ∀ p, 0 ≤ e p) (S : Finset ι) (hS : ∀ p ∈ S, lam p * uo p ≤ u p) :
    assumedHazard m g ib fv lam u uo D (fun p => if p ∈ S then 0 else e p) ≤ assumedHazard m g ib fv lam u uo D e := by
  unfold assumedHazard
  refine add_le_add (blind_topSum_mono m _ _ fun p => ?_) (sum_le_sum fun p _ => ?_)
  · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hg
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hib (sub_nonneg.2 (hlam p)))
    by_cases h : p ∈ S <;> simp [h, he p]
  · by_cases h : p ∈ S
    · have h1 : lam p * uo p ≤ ownHazard fv lam u uo p :=
        (hS p h).trans (le_add_of_nonneg_right (mul_nonneg hfv (le_max_right _ _)))
      have h2 := mul_le_mul_of_nonneg_right h1 (he p)
      simp only [h, ite_true]
      nlinarith
    · simp [h]

/-- (helper) `Top_m` rises by at most the sum of the entries' rises. -/
theorem topSum_le_add (m : ℕ) (hm : m ≤ Fintype.card ι) (x y : ι → ℝ) (hxy : ∀ p, x p ≤ y p) :
    topSum m y ≤ topSum m x + ∑ p, (y p - x p) := by
  have h1 := topSum_sub_le m hm x y
  have h2 : ∑ p, max (y p - x p) 0 = ∑ p, (y p - x p) :=
    sum_congr rfl fun p _ => max_eq_left (sub_nonneg.2 (hxy p))
  linarith

/-- **Serving in full (after Proposition 10.7).** Serving in full any set `S` of parties with `λ_p u°_p − ũ_p ≥ γ ῑ (1
− λ_p)` never raises the total. -/
theorem serving_never_raises (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g)
    (hib : 0 ≤ ib) (hlam : ∀ p, lam p ≤ 1) (he : ∀ p, e p ≤ D p) (S : Finset ι)
    (hS : ∀ p ∈ S, g * ib * (1 - lam p) ≤ lam p * uo p - ownHazard fv lam u uo p) :
    assumedHazard m g ib fv lam u uo D (fun p => if p ∈ S then D p else e p) ≤
      assumedHazard m g ib fv lam u uo D e := by
  unfold assumedHazard
  have h1 := topSum_le_add m hm (fun p => g * (lam p * D p + ib * (1 - lam p) * e p))
    (fun p => g * (lam p * D p + ib * (1 - lam p) * (if p ∈ S then D p else e p))) fun p => by
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hg
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hib (sub_nonneg.2 (hlam p)))
      by_cases h : p ∈ S <;> simp [h, he p]
  refine (add_le_add h1 le_rfl).trans ?_
  rw [add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun p _ => ?_)
  by_cases h : p ∈ S
  · have h2 := mul_le_mul_of_nonneg_right (hS p h) (sub_nonneg.2 (he p))
    simp only [h, ite_true]
    nlinarith
  · simp [h]

/-- **When refusing all is least (after Proposition 10.7).** If every party's work is no riskier refused than served,
no plan has a smaller total than the one that refuses all. -/
theorem refuse_all_least (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hfv : 0 ≤ fv)
    (hlam : ∀ p, lam p ≤ 1) (he : ∀ p, 0 ≤ e p) (h : ∀ p, lam p * uo p ≤ u p) :
    assumedHazard m g ib fv lam u uo D 0 ≤ assumedHazard m g ib fv lam u uo D e := by
  have h1 := refusing_never_raises m g ib fv lam u uo D e hg hib hfv hlam he univ fun p _ => h p
  simp only [mem_univ, ite_true] at h1
  exact h1

/-- **When serving all is least (after Proposition 10.7).** If `λ_p u°_p − ũ_p ≥ γ ῑ (1 − λ_p)` for every party, no
plan within the demands has a smaller total than the one that serves all. -/
theorem serve_all_least (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g)
    (hib : 0 ≤ ib) (hlam : ∀ p, lam p ≤ 1) (he : ∀ p, e p ≤ D p)
    (h : ∀ p, g * ib * (1 - lam p) ≤ lam p * uo p - ownHazard fv lam u uo p) :
    assumedHazard m g ib fv lam u uo D D ≤ assumedHazard m g ib fv lam u uo D e := by
  have h1 := serving_never_raises m hm g ib fv lam u uo D e hg hib hlam he univ fun p _ => h p
  simp only [mem_univ, ite_true] at h1
  exact h1

/-! ### 3. Coverage -/

/-- (helper) For `1 ≤ m ≤ n`, entries that all rise raise `Top_m`. -/
theorem topSum_strict (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ Fintype.card ι) (x y : ι → ℝ) (hxy : ∀ p, x p < y p) :
    topSum m x < topSum m y := by
  obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq m x hm
  rw [← hAe]
  exact (sum_lt_sum_of_nonempty (card_pos.1 (by omega)) fun p _ => hxy p).trans_le (blind_le_topSum m y A hA)

/-- **Coverage lowers every plan's total (Proposition 10.10(e)).** Let `1 ≤ m ≤ n`, `γ > 0`, `ῑ < 1`, and every demand
be positive, with any own hazards `u_p` and any `u°_p ≥ 0`. Against the adversary that the rule assumes, a fall of the
common share lowers the total of every plan. -/
theorem coverage_lowers_every_plan (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ Fintype.card ι) (g ib fv l l' : ℝ)
    (u uo D e : ι → ℝ) (hg : 0 < g) (hib1 : ib < 1) (hfv : 0 ≤ fv) (huo : ∀ p, 0 ≤ uo p) (hD : ∀ p, 0 < D p)
    (he0 : ∀ p, 0 ≤ e p) (he : ∀ p, e p ≤ D p) (hl : l' < l) :
    assumedHazard m g ib fv (fun _ => l') u uo D e < assumedHazard m g ib fv (fun _ => l) u uo D e := by
  unfold assumedHazard
  refine add_lt_add_of_lt_of_le (topSum_strict m hm1 hm _ _ fun p => ?_) (sum_le_sum fun p _ => ?_)
  · refine mul_lt_mul_of_pos_left ?_ hg
    have h1 : ib * e p < D p := by
      rcases (he0 p).eq_or_lt with h | h
      · rw [← h, mul_zero]; exact hD p
      · exact (mul_lt_of_lt_one_left h hib1).trans_le (he p)
    nlinarith [mul_lt_mul_of_pos_right hl (sub_pos.2 h1)]
  · have h1 : l' * uo p ≤ l * uo p := mul_le_mul_of_nonneg_right hl.le (huo p)
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (he0 p))
      (mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (he p)))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hfv)

omit [DecidableEq ι] in
/-- (helper) `Top_m` is continuous. -/
theorem topSum_continuous (m : ℕ) : Continuous fun v : ι → ℝ => topSum m v := by
  unfold topSum
  by_cases h : ((univ : Finset ι).powersetCard m).Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_sup'_apply h fun A _ => continuous_finsetSum _ fun p _ => continuous_apply p
  · simp only [h, dite_false]; exact continuous_const

omit [DecidableEq ι] in
/-- **Some plan is least.** The least total over the plans `0 ≤ e ≤ D` is attained. -/
theorem least_attained (m : ℕ) (g ib fv : ℝ) (lam u uo D : ι → ℝ) (hD : ∀ p, 0 ≤ D p) :
    ∃ e ∈ Set.Icc 0 D, leastAssumed m g ib fv lam u uo D = assumedHazard m g ib fv lam u uo D e ∧
      ∀ e' ∈ Set.Icc 0 D, assumedHazard m g ib fv lam u uo D e ≤ assumedHazard m g ib fv lam u uo D e' := by
  have hc : Continuous fun e => assumedHazard m g ib fv lam u uo D e := by
    unfold assumedHazard
    refine ((topSum_continuous m).comp (continuous_pi fun p => ?_)).add (continuous_finsetSum _ fun p _ => ?_)
    · exact continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_apply p)))
    · exact (continuous_const.mul (continuous_apply p)).add
        (continuous_const.mul (continuous_const.sub (continuous_apply p)))
  obtain ⟨e, he, hmin⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := D)).exists_isMinOn
    ⟨0, le_rfl, fun p => hD p⟩ hc.continuousOn
  have h1 : ∀ e' ∈ Set.Icc 0 D, assumedHazard m g ib fv lam u uo D e ≤ assumedHazard m g ib fv lam u uo D e' :=
    fun e' he' => hmin he'
  refine ⟨e, he, ?_, h1⟩
  exact IsLeast.csInf_eq ⟨⟨e, he, rfl⟩, by rintro _ ⟨e', he', rfl⟩; exact h1 e' he'⟩

/-- **Every step of coverage lowers the least hazard (Proposition 10.10(e)).** Under the same premises, every fall of a
common share lowers the least hazard. -/
theorem coverage_lowers_least (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ Fintype.card ι) (g ib fv l l' : ℝ) (u uo D : ι → ℝ)
    (hg : 0 < g) (hib1 : ib < 1) (hfv : 0 ≤ fv) (huo : ∀ p, 0 ≤ uo p) (hD : ∀ p, 0 < D p) (hl : l' < l) :
    leastAssumed m g ib fv (fun _ => l') u uo D < leastAssumed m g ib fv (fun _ => l) u uo D := by
  obtain ⟨e, he, h1, -⟩ := least_attained m g ib fv (fun _ => l) u uo D fun p => (hD p).le
  obtain ⟨e', -, h2, h3⟩ := least_attained m g ib fv (fun _ => l') u uo D fun p => (hD p).le
  rw [h1, h2]
  exact (h3 e he).trans_lt (coverage_lowers_every_plan m hm1 hm g ib fv l l' u uo D e hg hib1 hfv huo hD he.1 he.2 hl)

/-! ### 4. figures -/

/-- (helper) A total that is linear in what is served to one party is least at one of its ends. -/
theorem least_of_ends (a b : ℝ) : IsLeast ((fun x : ℝ => a * x + b * (1 - x)) '' Set.Icc 0 1) (min a b) := by
  refine ⟨?_, ?_⟩
  · rcases le_total a b with h | h
    · exact ⟨1, by simp, by rw [min_eq_left h]; ring⟩
    · exact ⟨0, by simp, by rw [min_eq_right h]; ring⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := mul_le_mul_of_nonneg_right (min_le_left a b) hx.1
    have h2 := mul_le_mul_of_nonneg_right (min_le_right a b) (sub_nonneg.2 hx.2)
    show min a b ≤ a * x + b * (1 - x)
    nlinarith

/-- **Splitting a budget can help (after Proposition 10.10).** One party, `γ = 1`, `u = 0`, `u° = 1`, `f̄_v = 1/2`, and
an adversary whose work runs where the plan puts it: the pairs `(ῑ, λ) = (1/10, 1/2)`, `(1/8, 1/9)`, and `(1/2, 1/10)`
have least hazards `7/20`, `13/72`, and `1/5`. -/
theorem worked_split_helps :
    let H : ℝ → ℝ → ℝ → ℝ := fun ib l x => riskHazard 1 1 ib (fun _ : Fin 1 => l)
      (ownHazard (1 / 2) (fun _ => l) (fun _ => 0) fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => x)
    IsLeast (H (1 / 10) (1 / 2) '' Set.Icc 0 1) (7 / 20) ∧ IsLeast (H (1 / 8) (1 / 9) '' Set.Icc 0 1) (13 / 72) ∧
      IsLeast (H (1 / 2) (1 / 10) '' Set.Icc 0 1) (1 / 5) ∧ (13 / 72 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 7 / 20 := by
  intro H
  have h1 : ∀ ib l : ℝ, 0 ≤ l → H ib l = fun x => (ib + l / 2) * x + (2 * l) * (1 - x) := by
    intro ib l hl
    funext x
    have h2 : topSum 1 (fun _ : Fin 1 => (1 : ℝ) * (ib * x + l * (1 - x))) = ib * x + l * (1 - x) := by
      rw [blind_topSum_const 1 _ (by simp)]; simp
    simp only [H, riskHazard, ownHazard, h2, univ_unique, sum_singleton]
    rw [max_eq_left (by linarith)]; ring
  have h2 : ∀ ib l c : ℝ, 0 ≤ l → min (ib + l / 2) (2 * l) = c → IsLeast (H ib l '' Set.Icc 0 1) c :=
    fun ib l c hl hc => by rw [h1 ib l hl, ← hc]; exact least_of_ends _ _
  exact ⟨h2 _ _ _ (by norm_num) (by norm_num), h2 _ _ _ (by norm_num) (by norm_num),
    h2 _ _ _ (by norm_num) (by norm_num), by norm_num, by norm_num⟩

/-- **Counting refused work can change the least plan (before Proposition 10.7).** One party, `γ = 1`, `ῑ = 1/2`, `λ =
3/10`, `u = 0`, `u° = 1`, and an adversary whose work runs where the plan puts it: at `f̄_v = 0` serving costs `1/2`
and refusing `3/5`; at `f̄_v = 1/2` serving costs `13/20`. -/
theorem worked_least_plan_changes :
    let H : ℝ → ℝ → ℝ := fun fv x => riskHazard 1 1 (1 / 2) (fun _ : Fin 1 => 3 / 10)
      (ownHazard fv (fun _ => 3 / 10) (fun _ => 0) fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => x)
    H 0 1 = 1 / 2 ∧ H 0 0 = 3 / 5 ∧ H (1 / 2) 1 = 13 / 20 ∧ H (1 / 2) 0 = 3 / 5 := by
  intro H
  have h2 : ∀ x : ℝ, topSum 1 (fun _ : Fin 1 => (1 : ℝ) * (1 / 2 * x + 3 / 10 * (1 - x))) =
      1 / 2 * x + 3 / 10 * (1 - x) := fun x => by rw [blind_topSum_const 1 _ (by simp)]; simp
  simp only [H, riskHazard, ownHazard, h2, univ_unique, sum_singleton]
  norm_num

end Veil.AssumedAdversary
