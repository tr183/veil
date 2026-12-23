/-
veil: release 57, refused work that runs elsewhere, with shares that differ between the parties (Section 10: the
paragraphs after Proposition 10.7, Proposition 10.9(d), and "How many authorizers"). PROOFS, 23 December 2026.
The statements are those of statements/SharesApart_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Risk
import Veil.Chooser
import Veil.Install
import Veil.AssumedAdversary

/-!
# Veil.SharesApart: the two adversaries that choose their route, with a share for each party

The model is that of `Veil.AssumedAdversary`: parties `p`, demands `D p`, plans `0 ≤ e ≤ D`, of which the adversary
holds `m` parties; potency `g`, escape chance `ib` (`ῑ`), outside shares `lam p` (`λ_p`, one for each party), own
hazards `u p` inside and `uo p` (`u°_p`) elsewhere, a share of at most `fv` (`f̄_v`) of the honest work served that the
checks refuse, and `ownHazard fv lam u uo p` (`ũ_p`). The adversary that the rule assumes has the entry
`g (λ_p D_p + ῑ (1 − λ_p) e_p)`; the hostile party, which chooses its route and tries once, has
`g (λ_p D_p + (ῑ − λ_p)⁺ e_p)`. Setting `fv = 0` gives the printed own hazards.

1. `conditions_read_alike`: the conditions of Proposition 10.7(b) and (c) read the same with `ũ` and with `u`.
2. The adversary assumed, shares apart: `refuse_strict` and `serve_strict` for a set of parties, `prop_10_7b_assumed`,
   `prop_10_7c_assumed`, `least_plan_refuses`, `least_plan_serves`, `tie_where_nothing_is_added`; and 10.7(e):
   `assumed_rises`, `bound_keeps_plans`, `least_assumed_rises`, with `worked_escape_lowers_service`.
3. The hostile party: 10.7(a), `prop_10_7a_hostile` and `hostile_rises`; `hostile_le_assumed`; the least value,
   `least_hostile_rises`; and `prop_10_7a_assumed`.
4. Proposition 10.9 with the adversary's share `lA` and the honest share `lH`: the parenthesis of (d),
   `margin_with_refusals` and `custody_alone_with_refusals`; the hostile party and the assumed adversary,
   `hostile_two_shares`, `assumed_two_shares`, `prop_10_9_hostile`, `prop_10_9_assumed`, `custody_alone_choosing`.
5. "How many authorizers": `authorizer_lowers_iff`, `authorizer_lowers_iff_assumed`, `best_number`, and
   `worked_authorizers`.

What a reader should know: "How many authorizers" is proved with `λ̄ u°_p ≥ u_p` asked of every party. With
`λ̄ U° > U` alone, as release 56's text had it, it fails (`Veil.SharesApartControls.every_party_must_gain`).
-/

open Finset
open Veil.Install
open Veil.AssumedAdversary

namespace Veil.SharesApart

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### 1. The conditions read the same with either own hazard -/

omit [Fintype ι] [DecidableEq ι] in
/-- **The conditions of Proposition 10.7(b) and (c) read the same with `ũ` and with `u` (before Proposition 10.7).**
While `f̄_v < 1`, each of the four comparisons of a party's own hazard with that of its refused work, strict or not,
holds for `ũ_p` exactly when it holds for `u_p`. -/
theorem conditions_read_alike (fv : ℝ) (lam u uo : ι → ℝ) (p : ι) (hfv0 : 0 ≤ fv) (hfv1 : fv < 1) :
    (lam p * uo p ≤ ownHazard fv lam u uo p ↔ lam p * uo p ≤ u p) ∧
      (lam p * uo p < ownHazard fv lam u uo p ↔ lam p * uo p < u p) ∧
        (ownHazard fv lam u uo p ≤ lam p * uo p ↔ u p ≤ lam p * uo p) ∧
          (ownHazard fv lam u uo p < lam p * uo p ↔ u p < lam p * uo p) := by
  unfold ownHazard
  rcases le_total (lam p * uo p) (u p) with h | h
  · rw [max_eq_right (by linarith)]; simp
  · rw [max_eq_left (by linarith)]
    have h1 : 0 < 1 - fv := by linarith
    refine ⟨⟨fun h2 => ?_, fun h2 => ?_⟩, ⟨fun h2 => ?_, fun h2 => ?_⟩, ⟨fun _ => h, fun _ => ?_⟩,
      ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
    · by_contra h3; push Not at h3
      nlinarith [mul_pos h1 (sub_pos.2 h3)]
    · nlinarith
    · nlinarith [mul_nonneg h1.le (sub_nonneg.2 h)]
    · linarith
    · nlinarith [mul_nonneg h1.le (sub_nonneg.2 h)]
    · rcases h.eq_or_lt with h3 | h3
      · rw [← h3] at h2; simp at h2
      · exact h3
    · nlinarith [mul_pos h1 (sub_pos.2 h2)]

omit [Fintype ι] [DecidableEq ι] in
/-- (helper) `ũ_p` is at least `u_p`, and it rises with `f̄_v ≤ 1`, with the share, and with both own hazards. -/
theorem ownHazard_mono (fv fv' : ℝ) (lam lam' u u' uo uo' : ι → ℝ) (p : ι) (hfv : 0 ≤ fv) (hfvv : fv ≤ fv')
    (hfv1 : fv' ≤ 1) (hlam : 0 ≤ lam p) (hlaml : lam p ≤ lam' p) (huu : u p ≤ u' p) (huo : 0 ≤ uo p)
    (huouo : uo p ≤ uo' p) : ownHazard fv lam u uo p ≤ ownHazard fv' lam' u' uo' p := by
  unfold ownHazard
  have h1 : lam p * uo p ≤ lam' p * uo' p := mul_le_mul hlaml huouo huo (hlam.trans hlaml)
  have h2 : max (lam p * uo p - u p) 0 ≤ max (lam' p * uo' p - u' p) 0 + (u' p - u p) := by
    refine max_le ?_ ?_
    · linarith [le_max_left (lam' p * uo' p - u' p) 0]
    · linarith [le_max_right (lam' p * uo' p - u' p) 0]
  have h3 := le_max_right (lam p * uo p - u p) 0
  have h4 := mul_le_mul_of_nonneg_left h2 (hfv.trans hfvv)
  have h5 := mul_le_mul_of_nonneg_right hfvv h3
  nlinarith

/-! ### 2. The adversary that the rule assumes, a share for each party -/

/-- **Refusing strictly lowers the total (Proposition 10.7(c), for the adversary that the rule assumes).** Withdraw
service from a set `S` of parties whose work is no riskier refused than served. If one of them is served something and
its work is strictly less risky refused, `λ_q u°_q < u_q`, the total falls strictly. -/
theorem refuse_strict (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hfv : 0 ≤ fv)
    (S : Finset ι) (hlam : ∀ p ∈ S, lam p ≤ 1) (he : ∀ p ∈ S, 0 ≤ e p) (hS : ∀ p ∈ S, lam p * uo p ≤ u p)
    (q : ι) (hq : q ∈ S) (hown : lam q * uo q < u q) (heq : 0 < e q) :
    assumedHazard m g ib fv lam u uo D (fun p => if p ∈ S then 0 else e p) < assumedHazard m g ib fv lam u uo D e := by
  unfold assumedHazard
  have hle : ∀ p ∈ S, lam p * uo p ≤ ownHazard fv lam u uo p := fun p hp =>
    (hS p hp).trans (le_add_of_nonneg_right (mul_nonneg hfv (le_max_right _ _)))
  refine add_lt_add_of_le_of_lt (blind_topSum_mono m _ _ fun p => ?_)
    (sum_lt_sum (fun p _ => ?_) ⟨q, mem_univ q, ?_⟩)
  · by_cases h : p ∈ S
    · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hg
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hib (sub_nonneg.2 (hlam p h)))
      simp [h, he p h]
    · simp [h]
  · by_cases h : p ∈ S
    · have h2 := mul_le_mul_of_nonneg_right (hle p h) (he p h)
      simp only [h, ite_true]
      nlinarith
    · simp [h]
  · have h1 : lam q * uo q < ownHazard fv lam u uo q :=
      hown.trans_le (le_add_of_nonneg_right (mul_nonneg hfv (le_max_right _ _)))
    have h2 := mul_lt_mul_of_pos_right h1 heq
    simp only [hq, ite_true]
    nlinarith

/-- **Serving in full strictly lowers the total (Proposition 10.7(c), for the adversary that the rule assumes).** Serve
in full a set `S` of parties with `λ_p u°_p − ũ_p ≥ γ ῑ (1 − λ_p)`. If one of them was not served in full and its
inequality is strict, the total falls strictly. -/
theorem serve_strict (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g)
    (hib : 0 ≤ ib) (S : Finset ι) (hlam : ∀ p ∈ S, lam p ≤ 1) (he : ∀ p ∈ S, e p ≤ D p)
    (hS : ∀ p ∈ S, g * ib * (1 - lam p) ≤ lam p * uo p - ownHazard fv lam u uo p) (q : ι) (hq : q ∈ S)
    (hown : g * ib * (1 - lam q) < lam q * uo q - ownHazard fv lam u uo q) (heq : e q < D q) :
    assumedHazard m g ib fv lam u uo D (fun p => if p ∈ S then D p else e p) <
      assumedHazard m g ib fv lam u uo D e := by
  unfold assumedHazard
  have h1 := topSum_le_add m hm (fun p => g * (lam p * D p + ib * (1 - lam p) * e p))
    (fun p => g * (lam p * D p + ib * (1 - lam p) * (if p ∈ S then D p else e p))) fun p => by
      by_cases h : p ∈ S
      · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hg
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hib (sub_nonneg.2 (hlam p h)))
        simp [h, he p h]
      · simp [h]
  refine (add_le_add h1 le_rfl).trans_lt ?_
  rw [add_assoc, ← sum_add_distrib]
  refine add_lt_add_of_le_of_lt le_rfl (sum_lt_sum (fun p _ => ?_) ⟨q, mem_univ q, ?_⟩)
  · by_cases h : p ∈ S
    · have h2 := mul_le_mul_of_nonneg_right (hS p h) (sub_nonneg.2 (he p h))
      simp only [h, ite_true]
      nlinarith
    · simp [h]
  · have h2 := mul_lt_mul_of_pos_right hown (sub_pos.2 heq)
    simp only [hq, ite_true]
    nlinarith

omit [Fintype ι] in
/-- (helper) One party's service set to `z`, written as a change of the plan on a set of one party. -/
theorem update_eq_ite (e : ι → ℝ) (q : ι) (w : ι → ℝ) :
    Function.update e q (w q) = fun p => if p ∈ ({q} : Finset ι) then w p else e p := by
  funext p
  by_cases h : p = q
  · subst h; simp
  · simp [h]

/-- **Proposition 10.7(b) for the adversary that the rule assumes, shares apart.** With `ῑ ⊕ λ_p = ῑ + λ_p − ῑ λ_p` in
place of `ῑ`: if `λ_p ≥ ῑ ⊕ λ_p` and `λ_p u°_p ≥ ũ_p` for every party, serving all is least; if `λ_p ≤ ῑ ⊕ λ_p` and
`λ_p u°_p ≤ u_p` for every party, refusing all is. For `0 ≤ ῑ` and `λ_p ≤ 1` the inequality `λ_p ≤ ῑ ⊕ λ_p` always
holds, and the other holds only where `ῑ (1 − λ_p) = 0`: for the general condition see `serve_all_least`. -/
theorem prop_10_7b_assumed (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g)
    (hib : 0 ≤ ib) (hfv : 0 ≤ fv) (hlam : ∀ p, lam p ≤ 1) :
    ((∀ p, ib + lam p - ib * lam p ≤ lam p) → (∀ p, ownHazard fv lam u uo p ≤ lam p * uo p) → ∀ e ∈ Set.Icc 0 D,
        assumedHazard m g ib fv lam u uo D D ≤ assumedHazard m g ib fv lam u uo D e) ∧
      (∀ p, lam p ≤ ib + lam p - ib * lam p) ∧
        ((∀ p, lam p * uo p ≤ u p) → ∀ e ∈ Set.Icc 0 D,
          assumedHazard m g ib fv lam u uo D 0 ≤ assumedHazard m g ib fv lam u uo D e) := by
  refine ⟨fun h1 h2 e he => ?_, fun p => ?_, fun h e he => ?_⟩
  · refine serve_all_least m hm g ib fv lam u uo D e hg hib hlam he.2 fun p => ?_
    have h3 : ib * (1 - lam p) ≤ 0 := by nlinarith [h1 p]
    nlinarith [mul_nonneg hg (neg_nonneg.2 h3), h2 p]
  · nlinarith [mul_nonneg hib (sub_nonneg.2 (hlam p))]
  · exact refuse_all_least m g ib fv lam u uo D e hg hib hfv hlam he.1 h

/-- **Proposition 10.7(c) for the adversary that the rule assumes, shares apart.** Withdrawing service from a party `q`
never raises the total if `λ_q u°_q ≤ u_q`, and strictly lowers it if that is strict and `q` was served; serving `q` in
full never raises it if `λ_q u°_q − ũ_q ≥ γ ῑ (1 − λ_q)`, and strictly lowers it if that is strict and `q` was not
served in full. Nothing is asked of the other parties. -/
theorem prop_10_7c_assumed (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (q : ι)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hfv : 0 ≤ fv) (hlam : lam q ≤ 1) (he0 : 0 ≤ e q) (heD : e q ≤ D q) :
    (lam q * uo q ≤ u q →
        assumedHazard m g ib fv lam u uo D (Function.update e q 0) ≤ assumedHazard m g ib fv lam u uo D e) ∧
      (lam q * uo q < u q → e q ≠ 0 →
        assumedHazard m g ib fv lam u uo D (Function.update e q 0) < assumedHazard m g ib fv lam u uo D e) ∧
      (g * ib * (1 - lam q) ≤ lam q * uo q - ownHazard fv lam u uo q →
        assumedHazard m g ib fv lam u uo D (Function.update e q (D q)) ≤ assumedHazard m g ib fv lam u uo D e) ∧
      (g * ib * (1 - lam q) < lam q * uo q - ownHazard fv lam u uo q → e q ≠ D q →
        assumedHazard m g ib fv lam u uo D (Function.update e q (D q)) < assumedHazard m g ib fv lam u uo D e) := by
  have h0 : Function.update e q 0 = fun p => if p ∈ ({q} : Finset ι) then 0 else e p := update_eq_ite e q fun _ => 0
  have hD : Function.update e q (D q) = fun p => if p ∈ ({q} : Finset ι) then D p else e p := update_eq_ite e q D
  have h1 : ∀ P : ι → Prop, P q → ∀ p ∈ ({q} : Finset ι), P p := fun P h p hp => by
    rw [mem_singleton] at hp; rwa [hp]
  refine ⟨fun h => ?_, fun h hne => ?_, fun h => ?_, fun h hne => ?_⟩
  · unfold assumedHazard
    refine add_le_add (blind_topSum_mono m _ _ fun p => ?_) (sum_le_sum fun p _ => ?_)
    · by_cases hp : p = q
      · subst hp
        rw [Function.update_self]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left he0 (mul_nonneg hib (sub_nonneg.2 hlam)))) hg
      · rw [Function.update_of_ne hp]
    · by_cases hp : p = q
      · subst hp
        have h2 : lam p * uo p ≤ ownHazard fv lam u uo p :=
          h.trans (le_add_of_nonneg_right (mul_nonneg hfv (le_max_right _ _)))
        have h3 := mul_le_mul_of_nonneg_right h2 he0
        rw [Function.update_self]
        nlinarith
      · rw [Function.update_of_ne hp]
  · rw [h0]
    exact refuse_strict m g ib fv lam u uo D e hg hib hfv {q} (h1 (fun p => lam p ≤ 1) hlam)
      (h1 (fun p => 0 ≤ e p) he0) (h1 (fun p => lam p * uo p ≤ u p) h.le) q (mem_singleton_self q) h
      (lt_of_le_of_ne he0 hne.symm)
  · rcases h.eq_or_lt with h2 | h2
    · unfold assumedHazard
      have h3 := topSum_le_add m hm (fun p => g * (lam p * D p + ib * (1 - lam p) * e p))
        (fun p => g * (lam p * D p + ib * (1 - lam p) * Function.update e q (D q) p)) fun p => by
          by_cases hp : p = q
          · subst hp
            rw [Function.update_self]
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left heD (mul_nonneg hib (sub_nonneg.2 hlam)))) hg
          · rw [Function.update_of_ne hp]
      refine (add_le_add h3 le_rfl).trans ?_
      rw [add_assoc, ← sum_add_distrib]
      refine add_le_add le_rfl (sum_le_sum fun p _ => ?_)
      by_cases hp : p = q
      · subst hp
        have h4 := mul_le_mul_of_nonneg_right h (sub_nonneg.2 heD)
        rw [Function.update_self]
        nlinarith
      · rw [Function.update_of_ne hp]; simp
    · rcases heD.eq_or_lt with h4 | h4
      · rw [← h4, Function.update_eq_self]
      · rw [hD]
        exact (serve_strict m hm g ib fv lam u uo D e hg hib {q} (h1 (fun p => lam p ≤ 1) hlam)
          (h1 (fun p => e p ≤ D p) heD)
          (h1 (fun p => g * ib * (1 - lam p) ≤ lam p * uo p - ownHazard fv lam u uo p) h) q (mem_singleton_self q) h2
          h4).le
  · rw [hD]
    exact serve_strict m hm g ib fv lam u uo D e hg hib {q} (h1 (fun p => lam p ≤ 1) hlam)
      (h1 (fun p => e p ≤ D p) heD)
      (h1 (fun p => g * ib * (1 - lam p) ≤ lam p * uo p - ownHazard fv lam u uo p) h.le) q (mem_singleton_self q) h
      (lt_of_le_of_ne heD hne)

/-- (definition) A least plan against the adversary that the rule assumes: within the demands, with a total at most that
of every plan within them. -/
def LeastPlan (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) : Prop :=
  e ∈ Set.Icc 0 D ∧ ∀ e' ∈ Set.Icc 0 D, assumedHazard m g ib fv lam u uo D e ≤ assumedHazard m g ib fv lam u uo D e'

/-- **Every least plan refuses `q` (Proposition 10.7(c), for the adversary that the rule assumes)** if its refused work
is strictly less risky, `λ_q u°_q < u_q`, whatever the shares of the others. -/
theorem least_plan_refuses (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (q : ι)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hfv : 0 ≤ fv) (hlam : lam q ≤ 1) (hown : lam q * uo q < u q)
    (h : LeastPlan m g ib fv lam u uo D e) : e q = 0 := by
  by_contra hne
  have h1 := (prop_10_7c_assumed m hm g ib fv lam u uo D e q hg hib hfv hlam (h.1.1 q) (h.1.2 q)).2.1 hown hne
  refine absurd (h.2 (Function.update e q 0) ⟨fun p => ?_, fun p => ?_⟩) (not_le.2 h1)
  · by_cases hp : p = q
    · subst hp; simp
    · rw [Function.update_of_ne hp]; exact h.1.1 p
  · by_cases hp : p = q
    · subst hp; rw [Function.update_self]; exact (h.1.1 p).trans (h.1.2 p)
    · rw [Function.update_of_ne hp]; exact h.1.2 p

/-- **Every least plan serves `q` in full (Proposition 10.7(c), for the adversary that the rule assumes)** if
`λ_q u°_q − ũ_q > γ ῑ (1 − λ_q)`, whatever the shares of the others. -/
theorem least_plan_serves (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (q : ι)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hfv : 0 ≤ fv) (hlam : lam q ≤ 1)
    (hown : g * ib * (1 - lam q) < lam q * uo q - ownHazard fv lam u uo q)
    (h : LeastPlan m g ib fv lam u uo D e) : e q = D q := by
  by_contra hne
  have h1 := (prop_10_7c_assumed m hm g ib fv lam u uo D e q hg hib hfv hlam (h.1.1 q) (h.1.2 q)).2.2.2 hown hne
  refine absurd (h.2 (Function.update e q (D q)) ⟨fun p => ?_, fun p => ?_⟩) (not_le.2 h1)
  · by_cases hp : p = q
    · subst hp; rw [Function.update_self]; exact (h.1.1 p).trans (h.1.2 p)
    · rw [Function.update_of_ne hp]; exact h.1.1 p
  · by_cases hp : p = q
    · subst hp; rw [Function.update_self]
    · rw [Function.update_of_ne hp]; exact h.1.2 p

/-- **Ties (Proposition 10.7(c), for the adversary that the rule assumes).** Where serving `q` adds nothing to the
adversary's term, `ῑ (1 − λ_q) = 0`, as at share one, and its own hazards are equal, `ũ_q = λ_q u°_q`, every service of
`q` has the same total: plans that serve it and plans that refuse it can both be least. -/
theorem tie_where_nothing_is_added (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (h1 : ib * (1 - lam q) = 0)
    (h2 : ownHazard fv lam u uo q = lam q * uo q) (z : ℝ) :
    assumedHazard m g ib fv lam u uo D (Function.update e q z) = assumedHazard m g ib fv lam u uo D e := by
  unfold assumedHazard
  congr 1
  · congr 1
    funext p
    by_cases hp : p = q
    · subst hp; rw [h1]; ring
    · rw [Function.update_of_ne hp]
  · refine sum_congr rfl fun p _ => ?_
    by_cases hp : p = q
    · subst hp; rw [h2]; ring
    · rw [Function.update_of_ne hp]

omit [Fintype ι] [DecidableEq ι] in
/-- (helper) The assumed adversary's entry rises with the potency, the escape chance, and the share. -/
theorem assumed_entry_mono (g g' ib ib' l l' D e : ℝ) (hg : 0 ≤ g) (hgg : g ≤ g') (hib : 0 ≤ ib) (hibb : ib ≤ ib')
    (hib1 : ib' ≤ 1) (hl : 0 ≤ l) (hll : l ≤ l') (hl1 : l' ≤ 1) (he : 0 ≤ e) (heD : e ≤ D) :
    g * (l * D + ib * (1 - l) * e) ≤ g' * (l' * D + ib' * (1 - l') * e) := by
  have hl2 : 0 ≤ 1 - l := by linarith
  have h0 : 0 ≤ l * D + ib * (1 - l) * e :=
    add_nonneg (mul_nonneg hl (he.trans heD)) (mul_nonneg (mul_nonneg hib hl2) he)
  have h1 : ib' * e ≤ D := (mul_le_of_le_one_left he hib1).trans heD
  have h2 := mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 h1)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hibb) hl2) he
  exact mul_le_mul hgg (by nlinarith) h0 (hg.trans hgg)

/-- **Every plan's total rises with every input (Proposition 10.7(e), for the adversary that the rule assumes).** For
`0 ≤ e ≤ D`, raising the potency, the escape chance, the shares, the checks' refusals, and the own hazards inside and
elsewhere never lowers the total. The escape chance, the shares, and the refusals are chances, at most one; `u° ≥ 0`. -/
theorem assumed_rises (m : ℕ) (g g' ib ib' fv fv' : ℝ) (lam lam' u u' uo uo' D e : ι → ℝ)
    (hg : 0 ≤ g) (hgg : g ≤ g') (hib : 0 ≤ ib) (hibb : ib ≤ ib') (hib1 : ib' ≤ 1) (hfv : 0 ≤ fv) (hfvv : fv ≤ fv')
    (hfv1 : fv' ≤ 1) (hlam : ∀ p, 0 ≤ lam p) (hlaml : ∀ p, lam p ≤ lam' p) (hlam1 : ∀ p, lam' p ≤ 1)
    (huu : ∀ p, u p ≤ u' p) (huo : ∀ p, 0 ≤ uo p) (huouo : ∀ p, uo p ≤ uo' p) (he : e ∈ Set.Icc 0 D) :
    assumedHazard m g ib fv lam u uo D e ≤ assumedHazard m g' ib' fv' lam' u' uo' D e := by
  unfold assumedHazard
  refine add_le_add (blind_topSum_mono m _ _ fun p => ?_) (sum_le_sum fun p _ => add_le_add ?_ ?_)
  · exact assumed_entry_mono g g' ib ib' (lam p) (lam' p) (D p) (e p) hg hgg hib hibb hib1 (hlam p) (hlaml p) (hlam1 p)
      (he.1 p) (he.2 p)
  · exact mul_le_mul_of_nonneg_right (ownHazard_mono fv fv' lam lam' u u' uo uo' p hfv hfvv hfv1 (hlam p) (hlaml p)
      (huu p) (huo p) (huouo p)) (he.1 p)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul (hlaml p) (huouo p) (huo p) ((hlam p).trans (hlaml p)))
      (sub_nonneg.2 (he.2 p))

/-- **Within a fixed bound every plan allowed before stays allowed (Proposition 10.7(e), for the adversary that the
rule assumes)** when the inputs fall: the plans whose total is at most `B` only grow. -/
theorem bound_keeps_plans (m : ℕ) (g g' ib ib' fv fv' B : ℝ) (lam lam' u u' uo uo' D : ι → ℝ)
    (hg : 0 ≤ g) (hgg : g ≤ g') (hib : 0 ≤ ib) (hibb : ib ≤ ib') (hib1 : ib' ≤ 1) (hfv : 0 ≤ fv) (hfvv : fv ≤ fv')
    (hfv1 : fv' ≤ 1) (hlam : ∀ p, 0 ≤ lam p) (hlaml : ∀ p, lam p ≤ lam' p) (hlam1 : ∀ p, lam' p ≤ 1)
    (huu : ∀ p, u p ≤ u' p) (huo : ∀ p, 0 ≤ uo p) (huouo : ∀ p, uo p ≤ uo' p) :
    {e ∈ Set.Icc 0 D | assumedHazard m g' ib' fv' lam' u' uo' D e ≤ B} ⊆
      {e ∈ Set.Icc 0 D | assumedHazard m g ib fv lam u uo D e ≤ B} := by
  rintro e ⟨he, h⟩
  exact ⟨he, (assumed_rises m g g' ib ib' fv fv' lam lam' u u' uo uo' D e hg hgg hib hibb hib1 hfv hfvv hfv1 hlam hlaml
    hlam1 huu huo huouo he).trans h⟩

/-- **The least value rises with every input (Proposition 10.7(e), for the adversary that the rule assumes), shares
apart.** The least total over the plans `0 ≤ e ≤ D` never falls as the potency, the escape chance, any party's share,
the checks' refusals, or any party's own hazards rise. -/
theorem least_assumed_rises (m : ℕ) (g g' ib ib' fv fv' : ℝ) (lam lam' u u' uo uo' D : ι → ℝ)
    (hg : 0 ≤ g) (hgg : g ≤ g') (hib : 0 ≤ ib) (hibb : ib ≤ ib') (hib1 : ib' ≤ 1) (hfv : 0 ≤ fv) (hfvv : fv ≤ fv')
    (hfv1 : fv' ≤ 1) (hlam : ∀ p, 0 ≤ lam p) (hlaml : ∀ p, lam p ≤ lam' p) (hlam1 : ∀ p, lam' p ≤ 1)
    (huu : ∀ p, u p ≤ u' p) (huo : ∀ p, 0 ≤ uo p) (huouo : ∀ p, uo p ≤ uo' p) (hD : ∀ p, 0 ≤ D p) :
    leastAssumed m g ib fv lam u uo D ≤ leastAssumed m g' ib' fv' lam' u' uo' D := by
  obtain ⟨e, he, h1, -⟩ := least_attained m g' ib' fv' lam' u' uo' D hD
  obtain ⟨e0, -, h2, h3⟩ := least_attained m g ib fv lam u uo D hD
  rw [h1, h2]
  exact (h3 e he).trans (assumed_rises m g g' ib ib' fv fv' lam lam' u u' uo uo' D e hg hgg hib hibb hib1 hfv hfvv hfv1
    hlam hlaml hlam1 huu huo huouo he)

/-- (helper) Two parties of which the adversary holds one: `Top_1` is at least each entry, and is the common value of
two equal ones. -/
theorem topSum_two (v : Fin 2 → ℝ) :
    v 0 ≤ Install.topSum 1 v ∧ v 1 ≤ Install.topSum 1 v ∧ (v 0 = v 1 → Install.topSum 1 v = v 0) := by
  refine ⟨by simpa using blind_le_topSum 1 v {0} (by simp), by simpa using blind_le_topSum 1 v {1} (by simp),
    fun h => ?_⟩
  have h1 : v = fun _ => v 0 := by funext i; fin_cases i <;> simp [h]
  rw [h1, blind_topSum_const 1 (v 0) (by simp)]; simp

/-- **The least plans need not move with the least value (Proposition 10.7(e), for the adversary that the rule
assumes).** Two parties, one held; `D = (1, 2)`, `γ = 1`, `λ = (1/4, 1/5)`, `u = 0`, `u° = (4, 1/2)`, and nothing
refused by the checks. The only least plan is `(1, 9/16)` at `ῑ = 1/2` and `(1, 3/16)` at `ῑ = 1/4`: the lower escape
bound lowers the second party's service. -/
theorem worked_escape_lowers_service :
    let H : ℝ → (Fin 2 → ℝ) → Prop := fun ib e =>
      LeastPlan 1 1 ib 0 ![1 / 4, 1 / 5] (fun _ => 0) ![4, 1 / 2] ![1, 2] e
    (∀ e, H (1 / 2) e ↔ e = ![1, 9 / 16]) ∧ ∀ e, H (1 / 4) e ↔ e = ![1, 3 / 16] := by
  intro H
  have key : ∀ ib y : ℝ, 0 < ib → ib < 4 / 3 → 0 ≤ y → y ≤ 2 → 1 / 8 < ib →
      1 / 4 + ib * (3 / 4) = 2 / 5 + ib * (4 / 5) * y → ∀ e, H ib e ↔ e = ![1, y] := by
    intro ib y h0 h1 hy0 hy2 h8 hy
    have hval : assumedHazard 1 1 ib 0 ![1 / 4, 1 / 5] (fun _ => 0) ![4, 1 / 2] ![1, 2] ![1, y] =
        1 / 4 + ib * (3 / 4) + (2 - y) / 10 := by
      have h2 := (topSum_two (fun p => (1 : ℝ) * ((![1 / 4, 1 / 5] : Fin 2 → ℝ) p * (![1, 2] : Fin 2 → ℝ) p +
        ib * (1 - (![1 / 4, 1 / 5] : Fin 2 → ℝ) p) * (![1, y] : Fin 2 → ℝ) p))).2.2 (by
          simp; linarith)
      unfold assumedHazard ownHazard
      rw [h2, Fin.sum_univ_two]
      simp
      ring
    have hlow : ∀ e : Fin 2 → ℝ,
        1 / 4 + ib * (3 / 4) * e 0 + (1 - e 0) + (2 - e 1) / 10 ≤
            assumedHazard 1 1 ib 0 ![1 / 4, 1 / 5] (fun _ => 0) ![4, 1 / 2] ![1, 2] e ∧
          2 / 5 + ib * (4 / 5) * e 1 + (1 - e 0) + (2 - e 1) / 10 ≤
            assumedHazard 1 1 ib 0 ![1 / 4, 1 / 5] (fun _ => 0) ![4, 1 / 2] ![1, 2] e := by
      intro e
      obtain ⟨h2, h3, -⟩ := topSum_two (fun p => (1 : ℝ) * ((![1 / 4, 1 / 5] : Fin 2 → ℝ) p * (![1, 2] : Fin 2 → ℝ) p +
        ib * (1 - (![1 / 4, 1 / 5] : Fin 2 → ℝ) p) * e p))
      unfold assumedHazard ownHazard
      rw [Fin.sum_univ_two]
      simp at h2 h3 ⊢
      constructor <;> linarith
    have hmem : (![1, y] : Fin 2 → ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) ![1, 2] := by
      constructor <;> intro i <;> fin_cases i <;> simp [hy0, hy2]
    intro e
    constructor
    · rintro ⟨he, hmin⟩
      have h2 := hmin _ hmem
      rw [hval] at h2
      obtain ⟨h3, h4⟩ := hlow e
      have h5 : e 0 ≤ 1 := by simpa using he.2 0
      have h6 : 0 ≤ (1 - ib * (3 / 4)) * (1 - e 0) := mul_nonneg (by linarith) (by linarith)
      have h7 : y ≤ e 1 := by nlinarith
      have h8' : 0 ≤ (ib * (4 / 5) - 1 / 10) * (e 1 - y) := mul_nonneg (by linarith) (by linarith)
      have h9 : e 0 = 1 := by nlinarith
      have h10 : (ib * (4 / 5) - 1 / 10) * (e 1 - y) = 0 := le_antisymm (by rw [h9] at h4; nlinarith) h8'
      have h11 : e 1 = y := by
        rcases mul_eq_zero.1 h10 with h | h
        · linarith
        · linarith
      funext i; fin_cases i <;> simp [h9, h11]
    · rintro rfl
      refine ⟨hmem, fun e he => ?_⟩
      rw [hval]
      obtain ⟨h3, h4⟩ := hlow e
      have h5 : e 0 ≤ 1 := by simpa using he.2 0
      have h6 : 0 ≤ (1 - ib * (3 / 4)) * (1 - e 0) := mul_nonneg (by linarith) (by linarith)
      rcases le_total (e 1) y with h7 | h7
      · nlinarith
      · have h8' : 0 ≤ (ib * (4 / 5) - 1 / 10) * (e 1 - y) := mul_nonneg (by linarith) (by linarith)
        nlinarith
  exact ⟨key (1 / 2) (9 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    key (1 / 4) (3 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### 3. The hostile party -/

/-- (definition) The worst-case total of a plan `e` against a hostile party, which chooses its route and tries once: its
entry is `γ (λ_p D_p + (ῑ − λ_p)⁺ e_p)`. -/
noncomputable def hostileHazard (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) : ℝ :=
  Install.topSum m (fun p => g * (lam p * D p + max (ib - lam p) 0 * e p)) +
    ∑ p, (ownHazard fv lam u uo p * e p + lam p * uo p * (D p - e p))

/-- (definition) The least of it over the plans `0 ≤ e ≤ D`. -/
noncomputable def leastHostile (m : ℕ) (g ib fv : ℝ) (lam u uo D : ι → ℝ) : ℝ :=
  sInf ((fun e => hostileHazard m g ib fv lam u uo D e) '' Set.Icc 0 D)

omit [DecidableEq ι] in
/-- **The hostile party's total is that of `Veil.Chooser`,** with `ũ` for the printed own hazards, so Proposition
10.7(b) and (c) for it are `Veil.Chooser.prop_10_7b`, `prop_10_7c`, and `prop_10_7c_strict`. -/
theorem hostile_is_chooser (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) :
    hostileHazard m g ib fv lam u uo D e = Chooser.chooserHazard m g ib lam (ownHazard fv lam u uo) uo D e := by
  unfold hostileHazard Chooser.chooserHazard Chooser.chosen Chooser.own
  congr 1
  have h1 : (fun p => g * (lam p * D p + max (ib - lam p) 0 * e p)) =
      fun p => g * (max ib (lam p) * e p + lam p * (D p - e p)) := by
    funext p
    rcases le_total ib (lam p) with h | h
    · rw [max_eq_right (by linarith), max_eq_right h]; ring
    · rw [max_eq_left (by linarith), max_eq_left h]; ring
  rw [h1]
  rfl

/-- **The hostile party's total is at most the assumed adversary's (after Proposition 10.7),** at every plan `0 ≤ e`,
for an escape chance and shares in `[0, 1]`. -/
theorem hostile_le_assumed (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hib1 : ib ≤ 1)
    (hlam : ∀ p, 0 ≤ lam p) (hlam1 : ∀ p, lam p ≤ 1) (he : ∀ p, 0 ≤ e p) :
    hostileHazard m g ib fv lam u uo D e ≤ assumedHazard m g ib fv lam u uo D e := by
  unfold hostileHazard assumedHazard
  refine add_le_add (blind_topSum_mono m _ _ fun p => ?_) le_rfl
  rw [(entry_of_hostile ib (lam p) (D p) (e p)).1]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hg
  exact mul_nonneg (mul_nonneg (le_min hib (hlam p)) (sub_nonneg.2 (max_le hib1 (hlam1 p)))) (he p)

/-- **Proposition 10.7(a) for a hostile party, first half: at least the total of Proposition 10.6.** For `0 ≤ e ≤ D` the
total is at least that of Proposition 10.6 with the deliberate charge `c = γ ῑ` and the outside hazards
`h_p = λ_p u°_p`. The own hazards `u` may be any, `ũ` included. -/
theorem prop_10_7a_hostile (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib)
    (hlam : ∀ p, 0 ≤ lam p) (he : e ∈ Set.Icc 0 D) :
    Veil.hazard m (g * ib) (ownHazard fv lam u uo) e + ∑ p, lam p * uo p * (D p - e p) ≤
      hostileHazard m g ib fv lam u uo D e := by
  rw [hostile_is_chooser]
  refine (Veil.riskHazard_ge m g ib lam (ownHazard fv lam u uo) uo D e hg hib hlam he.1 he.2).trans ?_
  rw [← Chooser.plannedHazard_eq]
  exact Chooser.planned_le_chooser m g ib lam (ownHazard fv lam u uo) uo D e hg he.1

/-- **Proposition 10.7(a) for a hostile party, second half: the total rises with every input.** For `0 ≤ e ≤ D`,
raising the potency, the escape chance, the shares, the checks' refusals, and the own hazards inside and elsewhere
(`u° ≥ 0`) never lowers it. No bound on the shares or on the escape chance is needed. -/
theorem hostile_rises (m : ℕ) (g g' ib ib' fv fv' : ℝ) (lam lam' u u' uo uo' D e : ι → ℝ)
    (hg : 0 ≤ g) (hgg : g ≤ g') (hibb : ib ≤ ib') (hfv : 0 ≤ fv) (hfvv : fv ≤ fv')
    (hfv1 : fv' ≤ 1) (hlam : ∀ p, 0 ≤ lam p) (hlaml : ∀ p, lam p ≤ lam' p)
    (huu : ∀ p, u p ≤ u' p) (huo : ∀ p, 0 ≤ uo p) (huouo : ∀ p, uo p ≤ uo' p) (he : e ∈ Set.Icc 0 D) :
    hostileHazard m g ib fv lam u uo D e ≤ hostileHazard m g' ib' fv' lam' u' uo' D e := by
  unfold hostileHazard
  refine add_le_add (blind_topSum_mono m _ _ fun p => ?_) (sum_le_sum fun p _ => add_le_add ?_ ?_)
  · have he0 : 0 ≤ e p := he.1 p
    have heD : 0 ≤ D p - e p := sub_nonneg.2 (he.2 p)
    have h1 : ∀ a l : ℝ, l * D p + max (a - l) 0 * e p = max a l * e p + l * (D p - e p) := by
      intro a l
      rcases le_total a l with h | h
      · rw [max_eq_right (by linarith), max_eq_right h]; ring
      · rw [max_eq_left (by linarith), max_eq_left h]; ring
    rw [h1, h1]
    refine mul_le_mul hgg (add_le_add (mul_le_mul_of_nonneg_right (max_le_max hibb (hlaml p)) he0)
      (mul_le_mul_of_nonneg_right (hlaml p) heD)) ?_ (hg.trans hgg)
    exact add_nonneg (mul_nonneg ((hlam p).trans (le_max_right _ _)) he0) (mul_nonneg (hlam p) heD)
  · exact mul_le_mul_of_nonneg_right (ownHazard_mono fv fv' lam lam' u u' uo uo' p hfv hfvv hfv1 (hlam p) (hlaml p)
      (huu p) (huo p) (huouo p)) (he.1 p)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul (hlaml p) (huouo p) (huo p) ((hlam p).trans (hlaml p)))
      (sub_nonneg.2 (he.2 p))

/-- **Proposition 10.7(a) for the adversary that the rule assumes:** its total too is at least that of Proposition 10.6;
that it rises with every input is `assumed_rises`. -/
theorem prop_10_7a_assumed (m : ℕ) (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hib1 : ib ≤ 1)
    (hlam : ∀ p, 0 ≤ lam p) (hlam1 : ∀ p, lam p ≤ 1) (he : e ∈ Set.Icc 0 D) :
    Veil.hazard m (g * ib) (ownHazard fv lam u uo) e + ∑ p, lam p * uo p * (D p - e p) ≤
      assumedHazard m g ib fv lam u uo D e := by
  exact (prop_10_7a_hostile m g ib fv lam u uo D e hg hib hlam he).trans
    (hostile_le_assumed m g ib fv lam u uo D e hg hib hib1 hlam hlam1 he.1)

/-- **The least value rises with every input (Proposition 10.7(e), for a hostile party),** shares apart. -/
theorem least_hostile_rises (m : ℕ) (g g' ib ib' fv fv' : ℝ) (lam lam' u u' uo uo' D : ι → ℝ)
    (hg : 0 ≤ g) (hgg : g ≤ g') (hibb : ib ≤ ib') (hfv : 0 ≤ fv) (hfvv : fv ≤ fv')
    (hfv1 : fv' ≤ 1) (hlam : ∀ p, 0 ≤ lam p) (hlaml : ∀ p, lam p ≤ lam' p)
    (huu : ∀ p, u p ≤ u' p) (huo : ∀ p, 0 ≤ uo p) (huouo : ∀ p, uo p ≤ uo' p) (hD : ∀ p, 0 ≤ D p) :
    leastHostile m g ib fv lam u uo D ≤ leastHostile m g' ib' fv' lam' u' uo' D := by
  have hc : Continuous fun e => hostileHazard m g ib fv lam u uo D e := by
    unfold hostileHazard
    refine ((topSum_continuous m).comp (continuous_pi fun p => ?_)).add (continuous_finsetSum _ fun p _ => ?_)
    · exact continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_apply p)))
    · exact (continuous_const.mul (continuous_apply p)).add
        (continuous_const.mul (continuous_const.sub (continuous_apply p)))
  have hbdd := (isCompact_Icc (a := (0 : ι → ℝ)) (b := D)).bddBelow_image hc.continuousOn
  refine le_csInf (Set.Nonempty.image _ ⟨0, le_rfl, fun p => hD p⟩) ?_
  rintro _ ⟨e, he, rfl⟩
  exact (csInf_le hbdd ⟨e, he, rfl⟩).trans (hostile_rises m g g' ib ib' fv fv' lam lam' u u' uo uo' D e hg hgg hibb hfv
    hfvv hfv1 hlam hlaml huu huo huouo he)

/-! ### 4. Proposition 10.9: the adversary's share and the honest share -/

/-- **Proposition 10.9(d), its parenthesis.** Let `f_out = 1`, so that `u°_p = u_p + γ`, let `λ_H = 1`, and let the
checks refuse a share of at most `f̄_v ≥ 0` of honest work, so that `ũ_p = u_p + f̄_v (u°_p − u_p)⁺`. Then
`λ_H u°_p − ũ_p = (1 − f̄_v) γ`, and for `γ > 0` the condition of (d) holds at every `λ_A ≥ 0` exactly when
`ῑ ≤ 1 − f̄_v`. -/
theorem margin_with_refusals (g ib fv x : ℝ) (hg : 0 < g) (hfv1 : fv ≤ 1) :
    1 * (x + g * 1) - (x + fv * max (1 * (x + g * 1) - x) 0) = (1 - fv) * g ∧
      ((∀ lA : ℝ, 0 ≤ lA → g * max (ib - lA) 0 ≤ 1 * (x + g * 1) - (x + fv * max (1 * (x + g * 1) - x) 0)) ↔
        ib ≤ 1 - fv) := by
  have h1 : 1 * (x + g * 1) - (x + fv * max (1 * (x + g * 1) - x) 0) = (1 - fv) * g := by
    rw [max_eq_left (by linarith)]; ring
  refine ⟨h1, fun h => ?_, fun h lA hlA => ?_⟩
  · have h2 := h 0 le_rfl
    rw [h1, sub_zero, mul_comm] at h2
    exact (le_max_left ib 0).trans (le_of_mul_le_mul_right h2 hg)
  · rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) hg.le

/-- **Custody alone never makes refusal the least plan, with the checks' refusals counted (Proposition 10.9(d), its
parenthesis).** At `f_out = 1` and `λ_H = 1`, wherever `ῑ ≤ 1 − f̄_v`, serving all is least at every share `λ_A ≥ 0` of
the adversary, one for each party, whatever the demands and the records. -/
theorem custody_alone_with_refusals (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv : ℝ) (lamA u D e : ι → ℝ)
    (hg : 0 ≤ g) (hfv1 : fv ≤ 1) (hib : ib ≤ 1 - fv) (hlamA : ∀ p, 0 ≤ lamA p) (he : ∀ p, e p ≤ D p) :
    let uo : ι → ℝ := fun p => u p + g * 1
    let ut : ι → ℝ := ownHazard fv (fun _ => 1) u uo
    riskHazard2 m g ib lamA (fun _ => 1) ut uo D D ≤ riskHazard2 m g ib lamA (fun _ => 1) ut uo D e := by
  intro uo ut
  refine serve_all_least_of_margin m hm g ib lamA (fun _ => 1) ut uo D e hg he fun p => ?_
  have h1 : 1 * uo p - ut p = (1 - fv) * g := by
    simp only [uo, ut, ownHazard]
    rw [max_eq_left (by linarith)]; ring
  rw [h1, mul_comm]
  exact mul_le_mul_of_nonneg_right (max_le (by linarith [hlamA p]) (by linarith)) hg

/-- (definition) The hostile party's total where the adversary's share `lA` and the honest share `lH` differ. -/
noncomputable def hostileHazard2 (m : ℕ) (g ib : ℝ) (lA lH u uo D e : ι → ℝ) : ℝ :=
  Install.topSum m (fun p => g * (lA p * D p + max (ib - lA p) 0 * e p)) + ∑ p, (u p * e p + lH p * uo p * (D p - e p))

/-- (definition) The total against the adversary that the rule assumes where the two shares differ. -/
noncomputable def assumedHazard2 (m : ℕ) (g ib : ℝ) (lA lH u uo D e : ι → ℝ) : ℝ :=
  Install.topSum m (fun p => g * (lA p * D p + ib * (1 - lA p) * e p)) + ∑ p, (u p * e p + lH p * uo p * (D p - e p))

omit [DecidableEq ι] in
/-- **Against a hostile party `max(ῑ, λ_A)` takes the place of `ῑ` (after Proposition 10.9),** for one share `λ_A` of
the adversary and any honest shares, demands, and records. -/
theorem hostile_two_shares (m : ℕ) (g ib lA : ℝ) (lH u uo D e : ι → ℝ) :
    hostileHazard2 m g ib (fun _ => lA) lH u uo D e = riskHazard2 m g (max ib lA) (fun _ => lA) lH u uo D e := by
  unfold hostileHazard2 riskHazard2
  congr 2
  funext p
  rcases le_total ib lA with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

omit [DecidableEq ι] in
/-- **Against the adversary that the rule assumes `ῑ ⊕ λ_A` takes the place of `ῑ` (after Proposition 10.9),** for one
share `λ_A` of the adversary and any honest shares, demands, and records. -/
theorem assumed_two_shares (m : ℕ) (g ib lA : ℝ) (lH u uo D e : ι → ℝ) :
    assumedHazard2 m g ib (fun _ => lA) lH u uo D e =
      riskHazard2 m g (ib + lA - ib * lA) (fun _ => lA) lH u uo D e := by
  unfold assumedHazard2 riskHazard2
  congr 2
  funext p
  ring

omit [DecidableEq ι] in
/-- (helper) With `n ≥ 1` parties of equal records, unit demands, and common shares, the least total of Proposition 10.9
over the plans `0 ≤ e ≤ 1` is the smaller of serving all and refusing all. -/
theorem least_equal_records2 (m : ℕ) (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) (g ib lA lH u0 uo0 : ℝ)
    (hg : 0 ≤ g) :
    IsLeast ((fun e : ι → ℝ => riskHazard2 m g ib (fun _ => lA) (fun _ => lH) (fun _ => u0) (fun _ => uo0)
        (fun _ => 1) e) '' Set.Icc 0 1)
      (min (m * g * ib + (Fintype.card ι : ℝ) * u0) (m * g * lA + lH * ((Fintype.card ι : ℝ) * uo0))) := by
  classical
  refine ⟨?_, ?_⟩
  · rcases le_total (m * g * ib + (Fintype.card ι : ℝ) * u0) (m * g * lA + lH * ((Fintype.card ι : ℝ) * uo0)) with h | h
    · refine ⟨fun _ => 1, ⟨fun _ => zero_le_one, fun _ => le_rfl⟩, ?_⟩
      rw [min_eq_left h]
      have h1 := riskHazard_const (ι := ι) m hm g ib lA lH u0 uo0 1
      simp only at h1 ⊢
      rw [h1]; ring
    · refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ => zero_le_one⟩, ?_⟩
      rw [min_eq_right h]
      have h1 := riskHazard_const (ι := ι) m hm g ib lA lH u0 uo0 0
      simp only at h1 ⊢
      rw [h1]; ring
  · rintro _ ⟨e, he, rfl⟩
    exact least_sym2 m hm hn g ib lA lH u0 uo0 hg e he.1 he.2

/-- **Proposition 10.9 against a hostile party (after Proposition 10.9).** With one share `λ_A` of the adversary and one
honest share `λ_H`:
1. `λ_A ≤ max(ῑ, λ_A)` always, so (a) covers every case and (b) does not arise;
2. (a): with unit demands the total is `m γ λ_A` plus Proposition 10.6's total at `c = γ (max(ῑ, λ_A) − λ_A)`;
3. (c): with equal records the least total over the plans is `min(m γ max(ῑ, λ_A) + U, m γ λ_A + λ_H U°)`;
4. (d) is unchanged: if `γ (ῑ − λ_A)⁺ ≤ λ_H u°_p − u_p` for every `p`, serving all is least, for any demands. -/
theorem prop_10_9_hostile (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lA lH : ℝ) (hg : 0 ≤ g) :
    lA ≤ max ib lA ∧
      (∀ u uo e : ι → ℝ, hostileHazard2 m g ib (fun _ => lA) (fun _ => lH) u uo (fun _ => 1) e =
        m * g * lA + lH * ∑ p, uo p + (g * (max ib lA - lA) * Install.topSum m e + ∑ p, (u p - lH * uo p) * e p)) ∧
      (∀ u0 uo0 : ℝ, 0 < Fintype.card ι →
        IsLeast ((fun e : ι → ℝ => hostileHazard2 m g ib (fun _ => lA) (fun _ => lH) (fun _ => u0) (fun _ => uo0)
            (fun _ => 1) e) '' Set.Icc 0 1)
          (min (m * g * max ib lA + (Fintype.card ι : ℝ) * u0) (m * g * lA + lH * ((Fintype.card ι : ℝ) * uo0)))) ∧
      ∀ u uo D e : ι → ℝ, (∀ p, e p ≤ D p) → (∀ p, g * max (ib - lA) 0 ≤ lH * uo p - u p) →
        hostileHazard2 m g ib (fun _ => lA) (fun _ => lH) u uo D D ≤
          hostileHazard2 m g ib (fun _ => lA) (fun _ => lH) u uo D e := by
  refine ⟨le_max_right _ _, fun u uo e => ?_, fun u0 uo0 hn => ?_, fun u uo D e he h => ?_⟩
  · rw [hostile_two_shares]
    exact riskHazard_unit_tight m hm g (max ib lA) lA lH u uo e hg (le_max_right _ _)
  · simp only [hostile_two_shares]
    exact least_equal_records2 m hm hn g (max ib lA) lA lH u0 uo0 hg
  · rw [hostile_two_shares, hostile_two_shares]
    refine serve_all_least_of_margin m hm g (max ib lA) (fun _ => lA) (fun _ => lH) u uo D e hg he fun p => ?_
    have h1 : max (max ib lA - lA) 0 = max (ib - lA) 0 := by
      rcases le_total ib lA with h2 | h2
      · rw [max_eq_right h2, max_eq_right (by linarith), max_eq_right (by linarith)]
      · rw [max_eq_left h2]
    rw [h1]
    exact h p

/-- **Proposition 10.9 against the adversary that the rule assumes (after Proposition 10.9).** With one share
`λ_A ∈ [0, 1]` of the adversary, one honest share `λ_H`, and `ῑ ≥ 0`, write `ῑ ⊕ λ_A = ῑ + λ_A − ῑ λ_A`:
1. `λ_A ≤ ῑ ⊕ λ_A` always, so (a) covers every case and (b) does not arise;
2. (a): with unit demands the total is `m γ λ_A` plus Proposition 10.6's total at `c = γ ῑ (1 − λ_A)`;
3. (c): with equal records the least total over the plans is `min(m γ (ῑ ⊕ λ_A) + U, m γ λ_A + λ_H U°)`;
4. (d): if `γ ῑ (1 − λ_A) ≤ λ_H u°_p − u_p` for every `p`, serving all is least, for any demands. -/
theorem prop_10_9_assumed (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lA lH : ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib)
    (hlA : lA ≤ 1) :
    lA ≤ ib + lA - ib * lA ∧
      (∀ u uo e : ι → ℝ, assumedHazard2 m g ib (fun _ => lA) (fun _ => lH) u uo (fun _ => 1) e =
        m * g * lA + lH * ∑ p, uo p + (g * ib * (1 - lA) * Install.topSum m e + ∑ p, (u p - lH * uo p) * e p)) ∧
      (∀ u0 uo0 : ℝ, 0 < Fintype.card ι →
        IsLeast ((fun e : ι → ℝ => assumedHazard2 m g ib (fun _ => lA) (fun _ => lH) (fun _ => u0) (fun _ => uo0)
            (fun _ => 1) e) '' Set.Icc 0 1)
          (min (m * g * (ib + lA - ib * lA) + (Fintype.card ι : ℝ) * u0)
            (m * g * lA + lH * ((Fintype.card ι : ℝ) * uo0)))) ∧
      ∀ u uo D e : ι → ℝ, (∀ p, e p ≤ D p) → (∀ p, g * ib * (1 - lA) ≤ lH * uo p - u p) →
        assumedHazard2 m g ib (fun _ => lA) (fun _ => lH) u uo D D ≤
          assumedHazard2 m g ib (fun _ => lA) (fun _ => lH) u uo D e := by
  have h0 : lA ≤ ib + lA - ib * lA := by nlinarith [mul_nonneg hib (sub_nonneg.2 hlA)]
  refine ⟨h0, fun u uo e => ?_, fun u0 uo0 hn => ?_, fun u uo D e he h => ?_⟩
  · rw [assumed_two_shares, riskHazard_unit_tight m hm g (ib + lA - ib * lA) lA lH u uo e hg h0]
    ring
  · simp only [assumed_two_shares]
    exact least_equal_records2 m hm hn g (ib + lA - ib * lA) lA lH u0 uo0 hg
  · rw [assumed_two_shares, assumed_two_shares]
    refine serve_all_least_of_margin m hm g (ib + lA - ib * lA) (fun _ => lA) (fun _ => lH) u uo D e hg he fun p => ?_
    rw [max_eq_left (by linarith)]
    refine le_trans (le_of_eq ?_) (h p)
    ring

/-- **Custody alone against the two adversaries that choose (after Proposition 10.9).** At `f_out = 1` and `λ_H = 1`,
with the checks' refusals counted and `ῑ ≤ 1 − f̄_v`, serving all is least at every share `λ_A` of the adversary in
`[0, 1]`, against a hostile party and against the adversary that the rule assumes. -/
theorem custody_alone_choosing (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib fv lA : ℝ) (u D e : ι → ℝ) (hg : 0 ≤ g)
    (hib0 : 0 ≤ ib) (hfv1 : fv ≤ 1) (hib : ib ≤ 1 - fv) (hlA0 : 0 ≤ lA) (hlA1 : lA ≤ 1) (he : ∀ p, e p ≤ D p) :
    let uo : ι → ℝ := fun p => u p + g * 1
    let ut : ι → ℝ := ownHazard fv (fun _ => 1) u uo
    hostileHazard2 m g ib (fun _ => lA) (fun _ => 1) ut uo D D ≤
        hostileHazard2 m g ib (fun _ => lA) (fun _ => 1) ut uo D e ∧
      assumedHazard2 m g ib (fun _ => lA) (fun _ => 1) ut uo D D ≤
        assumedHazard2 m g ib (fun _ => lA) (fun _ => 1) ut uo D e := by
  intro uo ut
  have h1 : ∀ p, 1 * uo p - ut p = (1 - fv) * g := by
    intro p
    simp only [uo, ut, ownHazard]
    rw [max_eq_left (by linarith)]; ring
  refine ⟨(prop_10_9_hostile m hm g ib lA 1 hg).2.2.2 ut uo D e he fun p => ?_,
    (prop_10_9_assumed m hm g ib lA 1 hg hib0 hlA1).2.2.2 ut uo D e he fun p => ?_⟩
  · rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) hg
  · rw [h1]
    have h2 : ib * (1 - lA) ≤ 1 - fv := (mul_le_of_le_one_right hib0 (by linarith)).trans hib
    nlinarith [mul_le_mul_of_nonneg_left h2 hg]

/-! ### 5. How many authorizers -/

/-- (definition) The total when each of `n` parties is served one unit under `k` authorizers, where the plan decides the
route: the escape chance is `s + (1 − s) ρ^k`, and the authorizers refuse the share `1 − (1 − f)^k` of honest work, each
independently with chance `f`; the outside share `L` is one for all. -/
noncomputable def servedTotal (m : ℕ) (g s ρ f L : ℝ) (u uo : ι → ℝ) (k : ℕ) : ℝ :=
  Install.riskHazard m g (s + (1 - s) * ρ ^ k) (fun _ => L) (ownHazard (1 - (1 - f) ^ k) (fun _ => L) u uo) uo
    (fun _ => 1) fun _ => 1

/-- (definition) The same total against the adversary that the rule assumes. -/
noncomputable def servedTotalAssumed (m : ℕ) (g s ρ f L : ℝ) (u uo : ι → ℝ) (k : ℕ) : ℝ :=
  assumedHazard m g (s + (1 - s) * ρ ^ k) (1 - (1 - f) ^ k) (fun _ => L) u uo (fun _ => 1) fun _ => 1

/-- (helper) Both totals in closed form: the adversary's term, the parties' own hazards inside, and what the refused
honest work adds. -/
theorem served_closed (m : ℕ) (hm : m ≤ Fintype.card ι) (g s ρ f L : ℝ) (u uo : ι → ℝ) (k : ℕ) :
    servedTotal m g s ρ f L u uo k = m * (g * (s + (1 - s) * ρ ^ k)) + ∑ p, u p +
        (1 - (1 - f) ^ k) * ∑ p, max (L * uo p - u p) 0 ∧
      servedTotalAssumed m g s ρ f L u uo k = m * (g * (L + (s + (1 - s) * ρ ^ k) * (1 - L))) + ∑ p, u p +
        (1 - (1 - f) ^ k) * ∑ p, max (L * uo p - u p) 0 := by
  have h1 : ∑ p, (ownHazard (1 - (1 - f) ^ k) (fun _ => L) u uo p * 1 + L * uo p * (1 - 1)) =
      ∑ p, u p + (1 - (1 - f) ^ k) * ∑ p, max (L * uo p - u p) 0 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold ownHazard; ring
  unfold servedTotal servedTotalAssumed Install.riskHazard assumedHazard
  rw [h1, blind_topSum_const m _ hm, blind_topSum_const m _ hm]
  constructor <;> ring

/-- **How many authorizers, where the plan decides the route.** Serve each of `n ≥ m` parties one unit and let every
party's refused work be at least as risky as served, `λ̄ u°_p ≥ u_p`. Then authorizer `k + 1` lowers the total exactly
when `m γ (1 − s) (1 − ρ_A) ρ_A^k > f (1 − f)^k (λ̄ U° − U)`. -/
theorem authorizer_lowers_iff (m : ℕ) (hm : m ≤ Fintype.card ι) (g s ρ f L : ℝ) (u uo : ι → ℝ)
    (hgain : ∀ p, u p ≤ L * uo p) (k : ℕ) :
    servedTotal m g s ρ f L u uo (k + 1) < servedTotal m g s ρ f L u uo k ↔
      f * (1 - f) ^ k * (L * ∑ p, uo p - ∑ p, u p) < m * g * (1 - s) * (1 - ρ) * ρ ^ k := by
  have h1 : ∑ p, max (L * uo p - u p) 0 = L * ∑ p, uo p - ∑ p, u p := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => max_eq_left (sub_nonneg.2 (hgain p))
  rw [(served_closed m hm g s ρ f L u uo (k + 1)).1, (served_closed m hm g s ρ f L u uo k).1, h1, pow_succ, pow_succ]
  constructor <;> intro h <;> linear_combination h

/-- **How many authorizers, against the adversary that the rule assumes:** the left side is multiplied by `1 − λ̄`. -/
theorem authorizer_lowers_iff_assumed (m : ℕ) (hm : m ≤ Fintype.card ι) (g s ρ f L : ℝ) (u uo : ι → ℝ)
    (hgain : ∀ p, u p ≤ L * uo p) (k : ℕ) :
    servedTotalAssumed m g s ρ f L u uo (k + 1) < servedTotalAssumed m g s ρ f L u uo k ↔
      f * (1 - f) ^ k * (L * ∑ p, uo p - ∑ p, u p) < m * g * (1 - s) * (1 - ρ) * ρ ^ k * (1 - L) := by
  have h1 : ∑ p, max (L * uo p - u p) 0 = L * ∑ p, uo p - ∑ p, u p := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => max_eq_left (sub_nonneg.2 (hgain p))
  rw [(served_closed m hm g s ρ f L u uo (k + 1)).2, (served_closed m hm g s ρ f L u uo k).2, h1, pow_succ, pow_succ]
  constructor <;> intro h <;> linear_combination h

/-- (helper) A sequence whose steps fall exactly where `c a^k > d b^k`, with `0 ≤ a < b`, `0 ≤ c`, and `0 < d`,
stops falling, and it is least at the first step that fails to fall. -/
theorem first_failure_least (T : ℕ → ℝ) (a b c d : ℝ) (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (hd : 0 < d)
    (hT : ∀ k, T (k + 1) < T k ↔ b ^ k * d < c * a ^ k) :
    ∃ K, (¬ T (K + 1) < T K) ∧ (∀ k < K, T (k + 1) < T k) ∧ (∀ k, T K ≤ T k) ∧ ∀ k < K, T K < T k := by
  classical
  have hb : 0 < b := ha.trans_lt hab
  have hex : ∃ K, ¬ T (K + 1) < T K := by
    have h1 : Filter.Tendsto (fun k : ℕ => c * (a / b) ^ k) Filter.atTop (nhds (c * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb.le) ((div_lt_one hb).2 hab)).const_mul c
    rw [mul_zero] at h1
    obtain ⟨K, hK⟩ := (h1.eventually (gt_mem_nhds hd)).exists
    refine ⟨K, ?_⟩
    rw [hT, not_lt]
    have h2 : c * a ^ K = c * (a / b) ^ K * b ^ K := by rw [div_pow]; field_simp
    rw [h2, mul_comm (b ^ K)]
    exact mul_le_mul_of_nonneg_right hK.le (pow_pos hb K).le
  have hstay : ∀ k, ¬ T (k + 1) < T k → ¬ T (k + 1 + 1) < T (k + 1) := by
    intro k hk
    rw [hT, not_lt] at hk ⊢
    rw [pow_succ, pow_succ]
    have h1 : 0 ≤ c * a ^ k := mul_nonneg hc (pow_nonneg ha k)
    have h2 : c * a ^ k * a ≤ c * a ^ k * b := mul_le_mul_of_nonneg_left hab.le h1
    have h3 := mul_le_mul_of_nonneg_right hk hb.le
    nlinarith
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.1 (Nat.find_min hex hk), ?_⟩
  have hup : ∀ j, ¬ T (Nat.find hex + j + 1) < T (Nat.find hex + j) := by
    intro j
    induction j with
    | zero => exact Nat.find_spec hex
    | succ j ih => exact hstay _ ih
  have hge : ∀ j, T (Nat.find hex) ≤ T (Nat.find hex + j) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (not_lt.1 (hup j))
  have hlt : ∀ j k, k + (j + 1) = Nat.find hex → T (Nat.find hex) < T k := by
    intro j
    induction j with
    | zero =>
      intro k hk
      rw [← hk]
      exact not_not.1 (Nat.find_min hex (by omega))
    | succ j ih =>
      intro k hk
      exact (ih (k + 1) (by omega)).trans (not_not.1 (Nat.find_min hex (by omega)))
  have hlt' : ∀ k < Nat.find hex, T (Nat.find hex) < T k := fun k hk => hlt (Nat.find hex - k - 1) k (by omega)
  refine ⟨fun k => ?_, hlt'⟩
  rcases lt_or_ge k (Nat.find hex) with h | h
  · exact (hlt' k h).le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hge j

/-- **The best number is the first `k` that fails the test ("How many authorizers").** Let `0 ≤ ρ_A`, `0 < f < 1 − ρ_A`,
`s ≤ 1`, a share `λ̄ ≤ 1`, `λ̄ u°_p ≥ u_p` for every party, and `λ̄ U° > U`. Against either adversary there is a first
`K` at which authorizer `K + 1` fails the test; the total falls at every authorizer up to `K`, is least at `K` over all
numbers of authorizers, and is larger at every smaller number. -/
theorem best_number (m : ℕ) (hm : m ≤ Fintype.card ι) (g s ρ f L : ℝ) (u uo : ι → ℝ) (hg : 0 ≤ g) (hs : s ≤ 1)
    (hρ : 0 ≤ ρ) (hf : 0 < f) (hfρ : f < 1 - ρ) (hL : L ≤ 1) (hgain : ∀ p, u p ≤ L * uo p)
    (hU : ∑ p, u p < L * ∑ p, uo p) :
    ∀ T ∈ ({servedTotal m g s ρ f L u uo, servedTotalAssumed m g s ρ f L u uo} : Set (ℕ → ℝ)),
      ∃ K, (¬ T (K + 1) < T K) ∧ (∀ k < K, T (k + 1) < T k) ∧ (∀ k, T K ≤ T k) ∧ ∀ k < K, T K < T k := by
  have h1 : 0 ≤ m * g * (1 - s) * (1 - ρ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hg) (by linarith)) (by linarith)
  have hd : 0 < f * (L * ∑ p, uo p - ∑ p, u p) := mul_pos hf (sub_pos.2 hU)
  rintro T (rfl | rfl)
  · refine first_failure_least _ ρ (1 - f) (m * g * (1 - s) * (1 - ρ)) _ hρ (by linarith) h1 hd fun k => ?_
    rw [authorizer_lowers_iff m hm g s ρ f L u uo hgain k]
    constructor <;> intro h <;> linear_combination h
  · refine first_failure_least _ ρ (1 - f) (m * g * (1 - s) * (1 - ρ) * (1 - L)) _ hρ (by linarith)
      (mul_nonneg h1 (by linarith)) hd fun k => ?_
    rw [authorizer_lowers_iff_assumed m hm g s ρ f L u uo hgain k]
    constructor <;> intro h <;> linear_combination h

/-- **The worked shares ("How many authorizers").** `m = 6`, `γ = 1/1000`, `s = 1/100`, `ρ_A = 77/500`, `f = 1/100`,
`U = 1.09 × 10⁻⁴`, and `u°_p = u_p + γ` for a hundred parties, so that `U° = U + 1/10`. Write `A k` for the test of
authorizer `k + 1` against the adversary assumed and `B k` for the milder one. Against the first the first, second, and
third authorizers lower the total up to shares between `0.834` and `0.835`, `0.439` and `0.440`, and `0.109` and
`0.110`; against the second the first does at every share up to `1`, the second up to one between `0.781` and `0.782`,
and the third up to one between `0.122` and `0.123`. The text rounds these to `0.83`, `0.44`, `0.11`, `0.78`, and
`0.12`. The test asks `λ̄ u°_p ≥ u_p`, here `λ̄ ≥ 0.0099`, the share from which the ten poorer records meet it. -/
theorem worked_authorizers :
    let U : ℝ := 109 / 10 ^ 6
    let r : ℕ → ℝ → ℝ := fun k L => 1 / 100 * (1 - 1 / 100) ^ k * (L * (U + 1 / 10) - U)
    let l : ℕ → ℝ := fun k => 6 * (1 / 1000) * (1 - 1 / 100) * (1 - 77 / 500) * (77 / 500) ^ k
    let A : ℕ → ℝ → Prop := fun k L => r k L < l k * (1 - L)
    let B : ℕ → ℝ → Prop := fun k L => r k L < l k
    ((∀ L ≤ 834 / 1000, A 0 L) ∧ ∀ L ≥ 835 / 1000, ¬ A 0 L) ∧ ((∀ L ≤ 439 / 1000, A 1 L) ∧ ∀ L ≥ 440 / 1000, ¬ A 1 L) ∧
      ((∀ L ≤ 109 / 1000, A 2 L) ∧ ∀ L ≥ 110 / 1000, ¬ A 2 L) ∧ (∀ L ≤ 1, B 0 L) ∧
      ((∀ L ≤ 781 / 1000, B 1 L) ∧ ∀ L ≥ 782 / 1000, ¬ B 1 L) ∧
      (∀ L ≤ 122 / 1000, B 2 L) ∧ ∀ L ≥ 123 / 1000, ¬ B 2 L := by
  intro U r l A B
  simp only [A, B, r, l, U]
  refine ⟨⟨fun L h => ?_, fun L h => ?_⟩, ⟨fun L h => ?_, fun L h => ?_⟩, ⟨fun L h => ?_, fun L h => ?_⟩, fun L h => ?_,
    ⟨fun L h => ?_, fun L h => ?_⟩, fun L h => ?_, fun L h => ?_⟩ <;> norm_num <;> linarith

end Veil.SharesApart
