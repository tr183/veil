/-
veil: release 56, negative controls for `Veil.Judgment` (Section 13). PROOFS, 23 December 2026.
The statements are those of statements/JudgmentControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Judgment

/-!
# Veil.JudgmentControls: what each premise is for

1. Proposition 13.18(a) needs at least one party to be counted: `needs_one_counted`.
2. Proposition 13.19(a). The first condition gives nothing where the checks refuse all honest work, `f̄_v = 1`
   (`all_refused_is_a_tie`), and it is not enough against the adversary that Section 10 assumes
   (`first_condition_assumed_fails`).
3. Proposition 13.19(b). Against the adversary assumed, `D − e` is not enough in the first term
   (`assumed_needs_all_demand`); the plan must be least at the earlier terms (`needs_least_before`); the terms must rise
   (`needs_terms_to_rise`), and a hazard outside must not be negative (`needs_outside_hazard`).
4. Proposition 13.6(3). An allocation that no single move improves can be a hundred times worse than the least
   (`single_moves_stuck`); the rule needs that no `ῑ_j` rises with the reviews (`reviews_must_not_harm`).
-/

open Finset
open Veil.Judgment

namespace Veil.JudgmentControls

/-! ### 1. A judgment set too low -/

/-- **At least one party must be counted.** With `m = 0` the stated charge of a party with no hazard of its own is zero,
and with one party that is the adversary's the true charge is `c > 0`: no factor bounds one by the other. -/
theorem needs_one_counted (c : ℝ) (hc : 0 < c) :
    Veil.hazard 0 c (fun _ : Fin 1 => 0) (fun _ => 1) = 0 ∧ Veil.hazard 1 c (fun _ : Fin 1 => 0) (fun _ => 1) = c ∧
      ∀ x : ℝ, x * Veil.hazard 0 c (fun _ : Fin 1 => 0) (fun _ => 1) <
        Veil.hazard 1 c (fun _ : Fin 1 => 0) fun _ => 1 := by
  have h0 : Veil.hazard 0 c (fun _ : Fin 1 => 0) (fun _ => 1) = 0 := by
    rw [Veil.hazard_const 0 c 1 _ (Nat.zero_le _)]; simp
  have h1 : Veil.hazard 1 c (fun _ : Fin 1 => 0) (fun _ => 1) = c := by
    rw [Veil.hazard_const 1 c 1 _ (by simp)]; simp
  exact ⟨h0, h1, fun x => by rw [h0, h1, mul_zero]; exact hc⟩

/-! ### 2. The rule pays for the route -/

/-- **Where the checks refuse all honest work, serving lowers no own term.** One party with demand `2`, `γ = 1/10`,
`ῑ = λ = 9/10`, `u = 1/25`, `u° = 57/100`, and `f̄_v = 1`. Then `λ ≥ ῑ` and `λ u° = 0.513 > u`, and every plan has the
total `603/500`, so every plan is least, and refusing the party too. So the first condition of Proposition 13.19(a)
needs `f̄_v < 1`. -/
theorem all_refused_is_a_tie :
    let T := Veil.riskHazard 1 (1 / 10) (9 / 10) (fun _ : Fin 1 => 9 / 10)
      (withRefusals 1 (fun _ => 9 / 10) (fun _ => 1 / 25) fun _ => 57 / 100) (fun _ => 57 / 100) fun _ => 2
    (1 / 25 : ℝ) < 9 / 10 * (57 / 100) ∧ (∀ x : ℝ, T (fun _ => x) = 603 / 500) ∧ Least T (fun _ => 2) fun _ => 0 := by
  intro T
  have hu : withRefusals 1 (fun _ : Fin 1 => 9 / 10) (fun _ => 1 / 25) (fun _ => 57 / 100) = fun _ => 513 / 1000 := by
    ext p; rw [withRefusals, max_eq_left (by norm_num)]; norm_num
  have hT : ∀ x : ℝ, T (fun _ => x) = 603 / 500 := fun x => by
    change Veil.riskHazard 1 (1 / 10) (9 / 10) (fun _ : Fin 1 => 9 / 10) (withRefusals 1 _ _ _) _ _ _ = _
    rw [hu]
    exact (one_party_totals _ _ _ _ _ _ x).1.trans (by ring)
  refine ⟨by norm_num, hT, ?_⟩
  exact ((least_line T 2 (603 / 500) 0 (by norm_num) (fun x => by rw [hT]; ring) _).2.2 rfl).2 ⟨le_rfl, by norm_num⟩

/-- **The first condition is not enough against the adversary assumed.** One party with demand `3`, `γ = 1`, `ῑ =
3/10`, `λ = 2/5`, `u = 3/100`, `u° = 3/10`, and `f̄_v = 1/5`. Then `λ ≥ ῑ` and `λ u° = 0.12 > u`, and against the
adversary that chooses its route and tries again the only least plan refuses the party, at a total of `39/25`. -/
theorem first_condition_assumed_fails :
    let T := assumedHazard 1 1 (3 / 10) (fun _ : Fin 1 => 2 / 5)
      (withRefusals (1 / 5) (fun _ => 2 / 5) (fun _ => 3 / 100) fun _ => 3 / 10) (fun _ => 3 / 10) fun _ => 3
    (3 / 10 : ℝ) ≤ 2 / 5 ∧ (3 / 100 : ℝ) < 2 / 5 * (3 / 10) ∧ T (fun _ => 0) = 39 / 25 ∧
      ∀ e, Least T (fun _ => 3) e ↔ e 0 = 0 := by
  intro T
  have hu : withRefusals (1 / 5) (fun _ : Fin 1 => 2 / 5) (fun _ => 3 / 100) (fun _ => 3 / 10) =
      fun _ => 48 / 1000 := by
    ext p; rw [withRefusals, max_eq_left (by norm_num)]; norm_num
  have hT : ∀ x : ℝ, T (fun _ => x) = 39 / 25 + 27 / 250 * x := fun x => by
    change assumedHazard 1 1 (3 / 10) (fun _ : Fin 1 => 2 / 5) (withRefusals (1 / 5) _ _ _) _ _ _ = _
    rw [hu]
    exact (one_party_totals _ _ _ _ _ _ x).2.trans (by ring)
  exact ⟨by norm_num, by norm_num, by rw [hT]; ring,
    fun e => (least_line T 3 (39 / 25) (27 / 250) (by norm_num) hT e).1 (by norm_num)⟩

/-! ### 3. Keeping the earlier terms -/

/-- (helper) Two parties, the adversary assumed, one of them the adversary's: the total as a maximum. -/
theorem two_party_total (g ib : ℝ) (lam u uo D e : Fin 2 → ℝ) :
    assumedHazard 1 g ib lam u uo D e =
      max (g * (lam 0 * D 0 + ib * (1 - lam 0) * e 0)) (g * (lam 1 * D 1 + ib * (1 - lam 1) * e 1)) +
        (u 0 * e 0 + lam 0 * uo 0 * (D 0 - e 0) + (u 1 * e 1 + lam 1 * uo 1 * (D 1 - e 1))) := by
  rw [assumedHazard, Veil.Rule.topSum_one_fin2, Fin.sum_univ_two]

/-- **Against the adversary assumed the first term needs all of `D`.** Two parties with unit demand, `m = 1`, `γ = 1`,
`ῑ = 1/2`, `f̄_v = 0`, no hazard inside. The first has the share `0` and is served; the second has the share `1/2` and
the hazard `1/4` outside, and is refused. That plan is least. The first raises its share to `1`. The plan kept now
costs `1/8` more than serving both, while the bound with `D − e` for `D` is zero, since the first party is served in
full. The bound with `D` is `1`. -/
theorem assumed_needs_all_demand :
    let uo : Fin 2 → ℝ := ![0, 1 / 4]
    let e : Fin 2 → ℝ := ![1, 0]
    let T := fun lam : Fin 2 → ℝ => assumedHazard 1 1 (1 / 2) lam (withRefusals 0 lam (fun _ => 0) uo) uo fun _ => 1
    Least (T ![0, 1 / 2]) (fun _ => 1) e ∧
      T ![1, 1 / 2] e = T ![1, 1 / 2] (fun _ => 1) + 1 / 8 ∧
      1 * Veil.topSum 1 (fun p => (![1, 1 / 2] p - ![0, 1 / 2] p) * (1 - e p)) +
        ∑ p ∈ ({0} : Finset (Fin 2)), (![1, 1 / 2] p * uo p - ![0, 1 / 2] p * uo p) * (1 - (1 - 0) * e p) = 0 ∧
      1 * Veil.topSum 1 (fun p => ((![1, 1 / 2] : Fin 2 → ℝ) p - ![0, 1 / 2] p) * 1) = 1 := by
  intro uo e T
  have hu : ∀ lam : Fin 2 → ℝ, withRefusals 0 lam (fun _ => 0) uo = fun _ => 0 := fun lam => by
    ext p; rw [withRefusals]; ring
  have hT : ∀ l (x : Fin 2 → ℝ), T ![l, 1 / 2] x =
      max (l + 1 / 2 * (1 - l) * x 0) (1 / 2 + 1 / 4 * x 1) + 1 / 8 * (1 - x 1) := fun l x => by
    change assumedHazard 1 1 (1 / 2) ![l, 1 / 2] (withRefusals 0 _ _ uo) uo _ x = _
    rw [hu, two_party_total]
    simp only [uo, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    · congr 1 <;> ring
    · ring
  refine ⟨⟨fun p => ?_, fun e' he' => ?_⟩, ?_, ?_, ?_⟩
  · fin_cases p <;> simp [e]
  · rw [hT, hT]
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [max_eq_left (by norm_num)]
    have h1 := le_max_right (0 + 1 / 2 * (1 - 0) * e' 0) (1 / 2 + 1 / 4 * e' 1)
    linarith [(he' 1).1]
  · rw [hT, hT]
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [max_eq_left (by norm_num), max_eq_left (by norm_num)]
    norm_num
  · rw [Veil.Rule.topSum_one_fin2, sum_singleton]
    simp [e, uo]
  · rw [Veil.Rule.topSum_one_fin2]
    simp

/-- **The plan kept must be least at the earlier terms.** One party with unit demand, `γ = 1`, `ῑ = 1/2`, share `0`, no
own hazard. Nothing is raised, so the bound is zero, and the plan that serves it costs `1/2` more than refusing it. -/
theorem needs_least_before :
    let T := Veil.riskHazard 1 1 (1 / 2) (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) fun _ => 1
    ¬ Least T (fun _ => 1) (fun _ => 1) ∧ T (fun _ => 1) = T (fun _ => 0) + 1 / 2 ∧
      1 * Veil.topSum 1 (fun _ : Fin 1 => ((0 : ℝ) - 0) * (1 - 1)) = 0 := by
  intro T
  have hT : ∀ x : ℝ, T (fun _ => x) = 0 + 1 / 2 * x := fun x =>
    (one_party_totals _ _ _ _ _ _ x).1.trans (by ring)
  refine ⟨fun h => ?_, by rw [hT, hT]; norm_num, by rw [Veil.Rule.topSum_one_fin1]; norm_num⟩
  exact one_ne_zero (((least_line T 1 0 (1 / 2) zero_le_one hT _).1 (by norm_num)).1 h)

/-- **The terms must rise.** One party with unit demand, `γ = 1`, `ῑ = 1/2`, no own hazard. At share `1` the least plan
serves it. Its share falls to `0`. The plan kept costs `1/2` more than refusing it, and the bound of (b), for terms that
rise, would be zero. -/
theorem needs_terms_to_rise :
    let T := fun l : ℝ => Veil.riskHazard 1 1 (1 / 2) (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) fun _ => 1
    Least (T 1) (fun _ => 1) (fun _ => 1) ∧ T 0 (fun _ => 1) = T 0 (fun _ => 0) + 1 / 2 ∧
      1 * Veil.topSum 1 (fun _ : Fin 1 => ((0 : ℝ) - 1) * (1 - 1)) = 0 := by
  intro T
  have hT : ∀ l x : ℝ, T l (fun _ => x) = l + (1 / 2 - l) * x := fun l x =>
    (one_party_totals _ _ _ _ _ _ x).1.trans (by ring)
  refine ⟨((least_line (T 1) 1 1 (1 / 2 - 1) zero_le_one (hT 1) _).2.1 (by norm_num)).2 rfl, by rw [hT, hT]; norm_num,
    by rw [Veil.Rule.topSum_one_fin1]; norm_num⟩

/-- **A hazard outside must not be negative.** One party with unit demand, `γ = 0`, and `u° = −1`, a credit for refused
work. The share rises from `0` to `1`, and `u°` stays. Every plan was least; the plan that serves the party now costs
`1` more than refusing it, and the bound is zero. So "each at least as large" needs `λ⁰ u⁰ ≤ λ' u'`, which it gives for
hazards that are not negative. -/
theorem needs_outside_hazard :
    let T := fun l : ℝ => Veil.riskHazard 1 0 0 (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => -1) fun _ => 1
    Least (T 0) (fun _ => 1) (fun _ => 1) ∧ T 1 (fun _ => 1) = T 1 (fun _ => 0) + 1 ∧
      0 * Veil.topSum 1 (fun _ : Fin 1 => ((1 : ℝ) - 0) * (1 - 1)) +
        ∑ _p ∈ ({0} : Finset (Fin 1)), ((1 : ℝ) * -1 - 0 * -1) * (1 - (1 - 0) * 1) = 0 := by
  intro T
  have hT : ∀ l x : ℝ, T l (fun _ => x) = -l + l * x := fun l x =>
    (one_party_totals _ _ _ _ _ _ x).1.trans (by ring)
  refine ⟨((least_line (T 0) 1 0 0 zero_le_one (fun x => by rw [hT]; ring) _).2.2 rfl).2 ⟨zero_le_one, le_rfl⟩,
    by rw [hT, hT]; norm_num, by rw [sum_singleton]; ring⟩

/-! ### 4. Reviews against an adversary that chooses its class -/

/-- (definition) Three classes of equal exposure. A review of either of the first two takes its escape chance from `1`
to `1/100`; the third is at `1/100` without one. -/
noncomputable def threeClasses (j : Fin 3) (k : ℕ) : ℝ := if j ≠ 2 ∧ k = 0 then 1 else 1 / 100

/-- **An allocation that no single move improves can be far from the least.** Two units of seat-time, one for each
review, both given to the third class. The worst class stands at `1`. After any move of one review from one class to
another it stands at `1` still. With one review for each of the first two, every class is at `1/100`. So the rule must
look at the worst class at each step, and not at single moves. -/
theorem single_moves_stuck :
    let k : Fin 3 → ℕ := ![0, 0, 2]
    (∀ j, Antitone (threeClasses j)) ∧ cost (fun _ => 1) k = 2 ∧ (∃ l, 1 * threeClasses l (k l) = 1) ∧
      (∀ i j, i ≠ j → 0 < k i →
        ∃ l, 1 * threeClasses l (Function.update (Function.update k i (k i - 1)) j (k j + 1) l) = 1) ∧
      cost (fun _ => 1) ![1, 1, 0] = 2 ∧ ∀ l, 1 * threeClasses l ((![1, 1, 0] : Fin 3 → ℕ) l) = 1 / 100 := by
  intro k
  refine ⟨fun j a b hab => ?_, ?_, ⟨0, ?_⟩, fun i j hij hi => ?_, ?_, fun l => ?_⟩
  · unfold threeClasses
    by_cases ha : a = 0
    · by_cases hj : j ≠ 2
      · rw [ite_eq_left (show j ≠ 2 ∧ a = 0 from ⟨hj, ha⟩)]; split_ifs <;> norm_num
      · rw [ite_eq_right (fun h => hj h.1), ite_eq_right fun h => hj h.1]
    · have hb : b ≠ 0 := fun h => ha (Nat.le_zero.1 (h ▸ hab))
      rw [ite_eq_right (fun h => hb h.2), ite_eq_right fun h => ha h.2]
  · simp [cost, k, Fin.sum_univ_three]
  · simp [threeClasses, k]
  · fin_cases i
    · simp [k] at hi
    · simp [k] at hi
    · fin_cases j
      · exact ⟨1, by simp [threeClasses, k, Function.update]⟩
      · exact ⟨0, by simp [threeClasses, k, Function.update]⟩
      · exact absurd rfl hij
  · simp [cost, Fin.sum_univ_three]; norm_num
  · fin_cases l <;> simp [threeClasses]

/-- **The rule needs reviews that do no harm.** One class whose escape chance would rise with a review, from `1` to `2`
in relative terms, and one unit of seat-time. The rule spends it and stops at `2`; the allocation with no review stands
at `1`. -/
theorem reviews_must_not_harm :
    let ib : Fin 1 → ℕ → ℝ := fun _ k => if k = 0 then 1 else 2
    ∃ k, Given (fun _ => 1) ib (fun _ => 1) 1 k ∧ Stops (fun _ => 1) ib (fun _ => 1) 1 k ∧ 1 * ib 0 (k 0) = 2 ∧
      cost (fun _ => 1) (fun _ : Fin 1 => 0) ≤ 1 ∧ 1 * ib 0 0 = 1 := by
  intro ib
  have hw : ∀ k : Fin 1 → ℕ, Worst (fun _ => 1) ib k 0 := fun k i => by
    rw [Subsingleton.elim i 0]
  have hc : cost (fun _ => 1) (fun _ : Fin 1 => 0) = 0 := by simp [cost]
  refine ⟨Function.update (fun _ => 0) 0 (0 + 1), Given.next _ 0 Given.start (hw _) (by rw [hc]; norm_num),
    ⟨0, hw _, ?_⟩, ?_, by rw [hc]; norm_num, ?_⟩
  · rw [cost_next (fun _ => 1) (fun _ : Fin 1 => 0) 0, hc]; norm_num
  · simp [ib]
  · simp [ib]

end Veil.JudgmentControls
