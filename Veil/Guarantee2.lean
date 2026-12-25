/-
veil: the guarantee's routes, the least-hazard rule's numbers, and the statements added on 5 December (Sections 5, 7,
10 and 14; Section S7 and supplement Section S10, and the catalog's Section 3). PROOFS, 5 December 2026.
The definitions and statements are those of statements/Guarantee2_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a
replay.
Definitions are the package's: `Veil.Process`, `Reach`, `harmWithin`, `failWithin` (`Veil.Ledger`), `obsMass`,
`jointHarm`, `extMean` (`Veil.Measured`), `raceHarm`, `raceHarmNext`, `raceCatchNext` (`Veil.Removal`), `topSum`,
`hazard`, `riskHazard`, `Veil.Rule.LeastPlan`, `Veil.Tiers.IsMth`. `leastHazard` repeats the definition of the
work package WP5 (`Veil.RoundII.leastHazard`), copied here under this namespace.
-/
import Veil.Rule
import Veil.Measured
import Veil.Tiers
import Veil.Records
import Veil.Bottleneck
import Veil.Mixtures
import Veil.Evidence

open scoped BigOperators ENNReal

namespace Veil.Guarantee2

open Veil

noncomputable section

/-! ## A. The guarantee with an allowance fixed in advance (Section 10, "The guarantee") -/

section Ceiling

variable {α : Type} [Fintype α]

/-- (helper) One round of the mean: the next outcome averaged at each history. -/
def stepMean (P : Process α) (F : List α → ℝ) : List α → ℝ :=
  fun h' => ∑ x, P.law h' x * F (x :: h')

/-- (helper) The mean over the next `t` rounds is the `t`-fold one-round mean. -/
theorem extMean_eq_iterate (P : Process α) : ∀ (t : ℕ) (h : List α) (F : List α → ℝ),
    Measured.extMean P t h F = (stepMean P)^[t] F h := by
  intro t
  induction t with
  | zero => intro h F; rfl
  | succ t ih =>
    intro h F
    rw [show Measured.extMean P (t + 1) h F = Measured.extMean P t h (stepMean P F) from rfl, ih,
      Function.iterate_succ_apply]

/-- (helper) Averaging `k` rounds of a function of the history before them gives the function back. -/
theorem iterate_drop (P : Process α) : ∀ (k : ℕ) (F : List α → ℝ),
    (stepMean P)^[k] (fun h' => F (h'.drop k)) = F := by
  intro k
  induction k with
  | zero => intro F; rfl
  | succ k ih =>
    intro F
    rw [Function.iterate_succ_apply]
    have e : stepMean P (fun h' => F (h'.drop (k + 1))) = fun h' => F (h'.drop k) := by
      funext h'
      simp only [stepMean, List.drop_succ_cons]
      rw [← Finset.sum_mul, P.total, one_mul]
    rw [e, ih]

/-- (helper) The mean over `t + k` rounds of a function of the first `t` is its mean over `t` rounds. -/
theorem extMean_drop (P : Process α) (t k : ℕ) (F : List α → ℝ) :
    Measured.extMean P (t + k) [] (fun h' => F (h'.drop k)) = Measured.extMean P t [] F := by
  rw [extMean_eq_iterate, extMean_eq_iterate, Function.iterate_add_apply, iterate_drop]

/-- (helper) A history of positive chance is reachable. -/
theorem reach_of_mass_pos (P : Process α) : ∀ h, 0 < Measured.mass P h → Reach P h
  | [] => fun _ => trivial
  | x :: h => fun hpos => by
    simp only [Measured.mass] at hpos
    have h1 := Measured.mass_nonneg P h
    have h2 := P.nonneg h x
    have hm : 0 < Measured.mass P h := by
      rcases h1.lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
    have hl : 0 < P.law h x := by
      rcases h2.lt_or_eq with h2 | h2
      · exact h2
      · rw [← h2, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
    exact ⟨reach_of_mass_pos P h hm, hl⟩

/-- (helper) The mean of a constant is the constant. -/
theorem extMean_const (P : Process α) (t : ℕ) (c : ℝ) : Measured.extMean P t [] (fun _ => c) = c := by
  have := extMean_drop P 0 t (fun _ => c)
  simp only [zero_add] at this
  rw [this]
  rfl

/-- **The guarantee in expectation (Section 10, "The guarantee", the middle term).** As in Corollary 5.2's second form
(`Veil.Measured.ledger_joint_cover`): the bottleneck sees each world outcome through `obs`, the allotment `a` is a
function of what it has observed, and at every observed history the chance that the certificates hold and the next
round harms is at most the allotment times the chance of that history. Then, if the certificates hold at the start,
the chance of a harm within `T` rounds is at most the chance that they fail within `T` plus the expected sum of the
allotments of the rounds before `T` (the mean, over the first `T` rounds, of the allotments of the rounds `s < T`
along the history; the history before round `s` is the last `s` outcomes of the history, which lists the newest
first). No spend premise is asked. -/
theorem ledger_joint_cover_expect {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (a : List β → ℝ) (T : ℕ)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o)
    (hG : G [] = true) :
    harmWithin P harm T [] ≤ failWithin P G T [] +
      Measured.extMean P T [] (fun h => ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs)) := by
  have h1 := Measured.harm_le_fail_add P harm G T [] hG
  have h2 := Measured.joint_mean_le P obs harm G a hcover
  have hlin : Measured.extMean P T [] (fun h => ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs)) =
      ∑ s ∈ Finset.range T, Measured.extMean P s [] (fun h' => a (h'.map obs)) := by
    rw [Measured.extMean_root]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsT : s + (T - s) = T := Nat.add_sub_cancel' (Finset.mem_range.mp hs).le
    have := extMean_drop P s (T - s) (fun h' => a (h'.map obs))
    rw [hsT, Measured.extMean_root] at this
    exact this
  rw [hlin]
  calc harmWithin P harm T []
      ≤ failWithin P G T [] + ∑ t ∈ Finset.range T,
          Measured.extMean P t [] (fun h' => if G h' then harmNext P harm h' else 0) := h1
    _ ≤ failWithin P G T [] + ∑ s ∈ Finset.range T, Measured.extMean P s [] (fun h' => a (h'.map obs)) :=
        add_le_add_right (Finset.sum_le_sum fun t _ => h2 t) _

/-- **The guarantee with an allowance fixed in advance (Section 10, "The guarantee").** With the premises of
`ledger_joint_cover_expect`, let `A` be a number fixed in advance such that, along every reachable history of `T`
rounds, the allotments of the rounds before `T` sum to at most `A`. Then the chance of a harm within `T` rounds is at
most the chance that the certificates fail within `T` plus `A`. The ledger gives `A = L₀` for every `T`. -/
theorem ledger_joint_cover_ceiling {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (A : ℝ) (a : List β → ℝ) (T : ℕ)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o)
    (hceil : ∀ h, Reach P h → h.length = T → ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs) ≤ A)
    (hG : G [] = true) :
    harmWithin P harm T [] ≤ failWithin P G T [] + A := by
  have h1 := ledger_joint_cover_expect P obs harm G a T hcover hG
  have h2 : Measured.extMean P T [] (fun h => ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs)) ≤ A := by
    have hc := extMean_const P T A
    rw [Measured.extMean_root] at hc ⊢
    rw [← hc]
    refine Finset.sum_le_sum fun f _ => ?_
    rcases (Measured.mass_nonneg P (List.ofFn f)).lt_or_eq with hpos | hzero
    · exact mul_le_mul_of_nonneg_left (hceil _ (reach_of_mass_pos P _ hpos) (List.length_ofFn)) hpos.le
    · rw [← hzero, zero_mul, zero_mul]
  linarith

end Ceiling

/-! ## B. The race with a ratio that rises (Section 10, "The guarantee", the last paragraph) -/

section Race

variable {α : Type} [Fintype α]

/-- (definition) The expected ratio at the end of a chain of attempts: from the history `h`, over the next `n`
attempts, the value of `r` at the attempt that ends the chain in a harm or a catch, or at the history reached after
`n` attempts if neither comes. `r h` is the ratio known at the attempt after `h`. -/
def endRatio (law : List α → α → ℝ) (harm caught : List α → α → Bool) (r : List α → ℝ) : ℕ → List α → ℝ
  | 0, h => r h
  | n + 1, h => ∑ x, law h x * (if harm h x then r h else if caught h x then r h
      else endRatio law harm caught r n (x :: h))

/-- **The race with a ratio that rises (Section 10, "The guarantee").** Let the law be nonnegative and sum to one at
every history, let the ratio `r` known at each attempt be nonnegative, and suppose that at every reachable history the
next attempt's chance of a harm `H` and of a catch without a harm `C` satisfy `H ≤ r·(H + C)`. Then from every
reachable history the chance that the chain harms before its forfeit, within `n` attempts, is at most the expected
value of `r` when the chain ends (`endRatio`). With `r` the largest ratio certified so far, `r` does not fall along a
history, and a debit of each rise for the lives still able to harm makes the lives debited at least that end value on
every path. -/
theorem race_running_max (law : List α → α → ℝ) (harm caught : List α → α → Bool) (r : List α → ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hr0 : ∀ h, 0 ≤ r h)
    (hratio : ∀ h, raceReach law h →
      raceHarmNext law harm h ≤ r h * (raceHarmNext law harm h + raceCatchNext law harm caught h)) :
    ∀ n h, raceReach law h → raceHarm law harm caught n h ≤ endRatio law harm caught r n h := by
  intro n
  induction n with
  | zero => intro h _; simp only [raceHarm, endRatio]; exact hr0 h
  | succ n ih =>
    intro h hh
    have key : ∀ x, law h x * (if harm h x then 1 else if caught h x then 0
        else raceHarm law harm caught n (x :: h)) + r h * (law h x * (if harm h x then 1 else 0)) +
        r h * (law h x * (if harm h x then 0 else if caught h x then 1 else 0)) ≤
        law h x * (if harm h x then r h else if caught h x then r h
          else endRatio law harm caught r n (x :: h)) + law h x * (if harm h x then 1 else 0) := by
      intro x
      by_cases hx : harm h x = true
      · simp only [hx, ite_true]; ring_nf; exact le_rfl
      · by_cases hc : caught h x = true
        · simp only [hx, hc, Bool.false_eq_true, ite_false, ite_true]; ring_nf; exact le_rfl
        · simp only [hx, hc, Bool.false_eq_true, ite_false]
          rcases (hlaw0 h x).eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · have := mul_le_mul_of_nonneg_left (ih (x :: h) ⟨hh, hpos⟩) (hlaw0 h x)
            linarith
    have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => key x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hH := hratio h hh
    unfold raceHarmNext raceCatchNext at hH
    rw [raceHarm, endRatio]
    nlinarith

/-- **A ceiling recovers the constant race.** With the premises of `race_running_max` and `r ≤ ρ̄` everywhere, the
chance that the chain harms before its forfeit is at most `ρ̄`. -/
theorem race_running_max_le (law : List α → α → ℝ) (harm caught : List α → α → Bool) (r : List α → ℝ) (ρ : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hr0 : ∀ h, 0 ≤ r h) (hrρ : ∀ h, r h ≤ ρ)
    (hratio : ∀ h, raceReach law h →
      raceHarmNext law harm h ≤ r h * (raceHarmNext law harm h + raceCatchNext law harm caught h)) :
    ∀ n h, raceReach law h → raceHarm law harm caught n h ≤ ρ := by
  have hend : ∀ n h, endRatio law harm caught r n h ≤ ρ := by
    intro n
    induction n with
    | zero => intro h; exact hrρ h
    | succ n ih =>
      intro h
      rw [endRatio]
      calc ∑ x, law h x * (if harm h x then r h else if caught h x then r h
              else endRatio law harm caught r n (x :: h))
          ≤ ∑ x, law h x * ρ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (by split_ifs; exacts [hrρ h, hrρ h, ih _]) (hlaw0 h x)
        _ = ρ := by rw [← Finset.sum_mul, hlaw1, one_mul]
  intro n h hh
  exact (race_running_max law harm caught r hlaw0 hr0 hratio n h hh).trans (hend n h)

end Race

/-! ## C. Three numbers, the least plan, and moved projections (Section 10) -/

section Routes

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The least worst-case hazard of a round (Proposition 10.7's `H*`).** The least of `Veil.riskHazard` over the plans
`0 ≤ e ≤ D` (the definition of `Veil.RoundII.leastHazard`, work package WP5, repeated). -/
def leastHazard (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) : ℝ :=
  sInf ((fun e => riskHazard m g ib lam u uo D e) '' Set.Icc 0 D)

/-- (helper) The least hazard is the hazard of any least plan. -/
theorem leastHazard_eq (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (he : Rule.LeastPlan m g ib lam u uo D e) :
    leastHazard m g ib lam u uo D = riskHazard m g ib lam u uo D e := by
  unfold leastHazard
  apply IsLeast.csInf_eq
  refine ⟨⟨e, ?_, rfl⟩, ?_⟩
  · rw [← Rule.box_eq_Icc]; exact he.1
  · rintro _ ⟨e', he', rfl⟩
    rw [← Rule.box_eq_Icc] at he'
    exact he.2 e' he'

/-- **Three numbers for each round's plan (Section 10, "The confidence level").** For a plan `0 ≤ e ≤ D`, with
`γ, ῑ ≥ 0` and nonnegative outside shares and hazards, let the inside hazard (the ledger's charge) be
`C(e) = γ·ῑ·Top_m(e) + Σ_p u_p e_p` and the exposure outside be
`O(e) = Top_m(γ·λ∘(D − e)) + Σ_p λ_p u°_p (D_p − e_p)`. Then `max(C(e), O(e)) ≤ H_λ(e) ≤ C(e) + O(e)`: the worst case
picks its `m` parties once for both routes. -/
theorem allroute_sandwich (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hlam : ∀ p, 0 ≤ lam p) (hu : ∀ p, 0 ≤ u p) (huo : ∀ p, 0 ≤ uo p)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    max (g * ib * topSum m e + ∑ p, u p * e p)
        (topSum m (fun p => g * lam p * (D p - e p)) + ∑ p, lam p * uo p * (D p - e p)) ≤
      riskHazard m g ib lam u uo D e ∧
    riskHazard m g ib lam u uo D e ≤ (g * ib * topSum m e + ∑ p, u p * e p) +
      (topSum m (fun p => g * lam p * (D p - e p)) + ∑ p, lam p * uo p * (D p - e p)) := by
  have hin : topSum m (fun p => g * ib * e p) = g * ib * topSum m e := topSum_smul m e (g * ib) (mul_nonneg hg hib)
  have hsplit : (fun p => g * (ib * e p + lam p * (D p - e p))) =
      fun p => g * ib * e p + g * lam p * (D p - e p) := by funext p; ring
  have hown : ∑ p, (u p * e p + lam p * uo p * (D p - e p)) =
      ∑ p, u p * e p + ∑ p, lam p * uo p * (D p - e p) := Finset.sum_add_distrib
  have hout0 : ∀ p, 0 ≤ g * lam p * (D p - e p) := fun p =>
    mul_nonneg (mul_nonneg hg (hlam p)) (sub_nonneg.mpr (heD p))
  have hin0 : ∀ p, 0 ≤ g * ib * e p := fun p => mul_nonneg (mul_nonneg hg hib) (he0 p)
  have hO0 : 0 ≤ ∑ p, lam p * uo p * (D p - e p) := Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (hlam p) (huo p)) (sub_nonneg.mpr (heD p))
  have hU0 : 0 ≤ ∑ p, u p * e p := Finset.sum_nonneg fun p _ => mul_nonneg (hu p) (he0 p)
  have t1 : topSum m (fun p => g * ib * e p) ≤ topSum m (fun p => g * ib * e p + g * lam p * (D p - e p)) :=
    topSum_mono m _ _ fun p => by linarith [hout0 p]
  have t2 : topSum m (fun p => g * lam p * (D p - e p)) ≤
      topSum m (fun p => g * ib * e p + g * lam p * (D p - e p)) :=
    topSum_mono m _ _ fun p => by linarith [hin0 p]
  have t3 := topSum_add_le m (fun p => g * ib * e p) (fun p => g * lam p * (D p - e p))
  unfold riskHazard
  rw [hsplit, hown]
  rw [hin] at t1 t3
  refine ⟨max_le (by linarith) (by linarith), by linarith⟩

/-- **Projections the adversary moves (Section 10, "The least-hazard rule").** With `γ, ῑ ≥ 0`, nonnegative outside
shares and hazards and demands, let the projections of a set `S` of at most `m` parties rise by `Δ_p ≥ 0` (zero
outside `S`, with `m ≤ n`). Then the least hazard does not fall, and rises by at most `Σ_{p ∈ S} Δ_p λ_p (γ + u°_p)`.
The text's premise that `S` has at most `m` parties is not needed: `Top_m` of a nonnegative vector is at most its sum
over the parties where it is not zero. -/
theorem least_hazard_projection_rise (m : ℕ) (g ib : ℝ) (lam u uo D Δ : ι → ℝ) (S : Finset ι)
    (hm : m ≤ Fintype.card ι)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hlam : ∀ p, 0 ≤ lam p) (hu : ∀ p, 0 ≤ u p) (huo : ∀ p, 0 ≤ uo p)
    (hD : ∀ p, 0 ≤ D p) (hΔ : ∀ p, 0 ≤ Δ p) (hΔS : ∀ p, p ∉ S → Δ p = 0) :
    leastHazard m g ib lam u uo D ≤ leastHazard m g ib lam u uo (fun p => D p + Δ p) ∧
    leastHazard m g ib lam u uo (fun p => D p + Δ p) ≤
      leastHazard m g ib lam u uo D + ∑ p ∈ S, Δ p * lam p * (g + uo p) := by
  have hD' : ∀ p, 0 ≤ D p + Δ p := fun p => add_nonneg (hD p) (hΔ p)
  obtain ⟨e, he⟩ := Rule.least_exists m g ib lam u uo D hD
  obtain ⟨e', he'⟩ := Rule.least_exists m g ib lam u uo (fun p => D p + Δ p) hD'
  rw [leastHazard_eq m g ib lam u uo D e he, leastHazard_eq m g ib lam u uo _ e' he']
  constructor
  · -- the plan `min e' D` is feasible for `D` and no worse
    have hf : ∀ p, 0 ≤ min (e' p) (D p) ∧ min (e' p) (D p) ≤ D p :=
      fun p => ⟨le_min (he'.1 p).1 (hD p), min_le_right _ _⟩
    refine (he.2 _ hf).trans ?_
    have hadv : ∀ p, g * (ib * min (e' p) (D p) + lam p * (D p - min (e' p) (D p))) ≤
        g * (ib * e' p + lam p * (D p + Δ p - e' p)) := by
      intro p
      apply mul_le_mul_of_nonneg_left _ hg
      rcases le_total (e' p) (D p) with h | h
      · rw [min_eq_left h]; nlinarith [hlam p, hΔ p]
      · rw [min_eq_right h, sub_self, mul_zero, add_zero]
        nlinarith [hlam p, (he'.1 p).2, hib]
    have hown : ∀ p, u p * min (e' p) (D p) + lam p * uo p * (D p - min (e' p) (D p)) ≤
        u p * e' p + lam p * uo p * (D p + Δ p - e' p) := by
      intro p
      have hlu := mul_nonneg (hlam p) (huo p)
      rcases le_total (e' p) (D p) with h | h
      · rw [min_eq_left h]; nlinarith [hΔ p]
      · rw [min_eq_right h, sub_self, mul_zero, add_zero]
        nlinarith [hu p, (he'.1 p).2]
    unfold riskHazard
    exact add_le_add (topSum_mono m _ _ hadv) (Finset.sum_le_sum fun p _ => hown p)
  · -- the plan `e` is feasible for `D + Δ`
    have hf : ∀ p, 0 ≤ e p ∧ e p ≤ D p + Δ p := fun p => ⟨(he.1 p).1, by linarith [(he.1 p).2, hΔ p]⟩
    refine (he'.2 e hf).trans ?_
    have hvec : (fun p => g * (ib * e p + lam p * (D p + Δ p - e p))) =
        fun p => g * (ib * e p + lam p * (D p - e p)) + g * lam p * Δ p := by funext p; ring
    have htop := topSum_add_le m (fun p => g * (ib * e p + lam p * (D p - e p))) (fun p => g * lam p * Δ p)
    have hS0 : topSum m (fun p => g * lam p * Δ p) ≤ ∑ p ∈ S, g * lam p * Δ p := by
      obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (fun p => g * lam p * Δ p) hm
      rw [← hAe]
      calc ∑ p ∈ A, g * lam p * Δ p ≤ ∑ p ∈ A ∩ S, g * lam p * Δ p := by
            rw [← Finset.sum_inter_add_sum_sdiff A S]
            have : ∑ p ∈ A \ S, g * lam p * Δ p = 0 := Finset.sum_eq_zero fun p hp => by
              rw [hΔS p (Finset.mem_sdiff.mp hp).2, mul_zero]
            linarith
        _ ≤ ∑ p ∈ S, g * lam p * Δ p := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun p _ _ => mul_nonneg (mul_nonneg hg (hlam p)) (hΔ p)
    have hown : ∑ p, (u p * e p + lam p * uo p * (D p + Δ p - e p)) =
        ∑ p, (u p * e p + lam p * uo p * (D p - e p)) + ∑ p ∈ S, lam p * uo p * Δ p := by
      have e1 : ∑ p, (u p * e p + lam p * uo p * (D p + Δ p - e p)) =
          ∑ p, ((u p * e p + lam p * uo p * (D p - e p)) + lam p * uo p * Δ p) :=
        Finset.sum_congr rfl fun p _ => by ring
      have e2 : ∑ p ∈ S, lam p * uo p * Δ p = ∑ p, lam p * uo p * Δ p :=
        Finset.sum_subset (Finset.subset_univ S) fun p _ hp => by rw [hΔS p hp, mul_zero]
      rw [e1, Finset.sum_add_distrib, e2]
    have hsum : ∑ p ∈ S, g * lam p * Δ p + ∑ p ∈ S, lam p * uo p * Δ p = ∑ p ∈ S, Δ p * lam p * (g + uo p) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    unfold riskHazard
    rw [hvec, hown]
    linarith

/-- **A breached outside share (step 1 of the round).** With the outside shares `λ` as they stand after the breach
(the breached one taken at `1`, its value without a certificate; any values serve), among the plans `0 ≤ e ≤ D` whose
inside charge is within the allotment `a` already fixed, a least plan of `H_λ` exists and its hazard is at most that of
the closed plan, whenever the closed plan is one of them. -/
theorem revert_le_close (m : ℕ) (g ib a : ℝ) (lam u uo D eClosed : ι → ℝ)
    (hfeas : g * ib * topSum m eClosed + ∑ p, u p * eClosed p ≤ a)
    (hbox : ∀ p, 0 ≤ eClosed p ∧ eClosed p ≤ D p) :
    ∃ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧ g * ib * topSum m e + ∑ p, u p * e p ≤ a ∧
      riskHazard m g ib lam u uo D e ≤ riskHazard m g ib lam u uo D eClosed ∧
      ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p ∧ e' p ≤ D p) → g * ib * topSum m e' + ∑ p, u p * e' p ≤ a →
        riskHazard m g ib lam u uo D e ≤ riskHazard m g ib lam u uo D e' := by
  set K := Set.Icc (0 : ι → ℝ) D ∩ {e : ι → ℝ | g * ib * topSum m e + ∑ p, u p * e p ≤ a} with hK
  have hcharge : Continuous fun e : ι → ℝ => g * ib * topSum m e + ∑ p, u p * e p :=
    (continuous_const.mul (Rule.topSum_continuous_plan m (fun e => e) fun p => continuous_apply p)).add
      (continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_apply p))
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_le hcharge continuous_const)
  have hmem : eClosed ∈ K := by
    refine ⟨?_, hfeas⟩
    rw [← Rule.box_eq_Icc]; exact hbox
  obtain ⟨e, heK, hmin⟩ := hKc.exists_isMinOn ⟨eClosed, hmem⟩
    (Rule.riskHazard_continuous m g ib lam u uo D).continuousOn
  have hbox' : ∀ p, 0 ≤ e p ∧ e p ≤ D p := by
    have := heK.1; rw [← Rule.box_eq_Icc] at this; exact this
  refine ⟨e, hbox', heK.2, isMinOn_iff.mp hmin eClosed hmem, fun e' he' hc => isMinOn_iff.mp hmin e' ⟨?_, hc⟩⟩
  rw [← Rule.box_eq_Icc]; exact he'

end Routes

/-! ## D. Qualified strata with an estimated law (Section 5, "Debits from qualified strata") -/

/-- **Debits from qualified strata, with an estimated set of laws (Section 5).** The strata `z` of a round have law
`w*` given what the bottleneck has observed; `p z` is the chance, given that and `Z = z`, that the certificates hold and
the round harms (it matters only where `w* z > 0`). On the event `inG` that the estimated set holds (part of the
certificate event, a function of what is observed), `w* ∈ W` and every supported stratum has `p z ≤ u z`; where it
fails, the certificates do not hold and every `p z = 0`. Then a debit `a ≥ 0` with `Σ_z w_z u_z ≤ a` for every
`w ∈ W` covers the round: `Σ_z w*_z p_z ≤ a`. -/
theorem strata_cover_estimated {Z : Type} [Fintype Z] (wstar : Z → ℝ) (W : Set (Z → ℝ)) (ucert pz : Z → ℝ)
    (inG : Prop) (hpz : inG → ∀ z, 0 < wstar z → pz z ≤ ucert z) (hW : inG → wstar ∈ W)
    (hzero : ¬ inG → ∀ z, pz z = 0) (hw0 : ∀ z, 0 ≤ wstar z) (a : ℝ) (ha : ∀ w ∈ W, ∑ z, w z * ucert z ≤ a)
    (ha0 : 0 ≤ a) :
    ∑ z, wstar z * pz z ≤ a := by
  by_cases hG : inG
  · refine le_trans (Finset.sum_le_sum fun z _ => ?_) (ha _ (hW hG))
    rcases (hw0 z).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hpz hG z hpos) (hw0 z)
  · rw [Finset.sum_eq_zero fun z _ => by rw [hzero hG z, mul_zero]]
    exact ha0


/-! ## E. Proposition 7.16(b), the term charged once -/

section Term

variable {Ω : Type} [Fintype Ω]

/-- (helper) The chance that some round of a finite term brings a harm is at most the sum of the rounds' chances. -/
theorem union_le {T : ℕ} (P : Ω → ℝ) (hP0 : ∀ ω, 0 ≤ P ω) (H : Fin T → Ω → Prop) [∀ t, DecidablePred (H t)] :
    ∑ ω, (if ∃ t, H t ω then P ω else 0) ≤ ∑ t, ∑ ω, (if H t ω then P ω else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    have := Finset.single_le_sum (f := fun t => if H t ω then P ω else 0)
      (fun t _ => by split_ifs; exacts [hP0 ω, le_rfl]) (Finset.mem_univ t)
    simpa [ht] using this
  · exact Finset.sum_nonneg fun t _ => by split_ifs; exacts [hP0 ω, le_rfl]

/-- (helper) A harm splits on whether the configuration has leaked. -/
theorem split_leak (P : Ω → ℝ) (A H : Ω → Prop) [DecidablePred A] [DecidablePred H] :
    ∑ ω, (if H ω then P ω else 0) =
      ∑ ω, (if H ω ∧ A ω then P ω else 0) + ∑ ω, (if H ω ∧ ¬ A ω then P ω else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : H ω <;> by_cases a : A ω <;> simp [h, a]

/-- (helper) The exposure judged on an event splits the exposure judged in all. -/
theorem split_exp (P f : Ω → ℝ) (A : Ω → Prop) [DecidablePred A] :
    ∑ ω, (if A ω then P ω * f ω else 0) + ∑ ω, (if ¬ A ω then P ω * f ω else 0) = ∑ ω, P ω * f ω := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases a : A ω <;> simp [a]

/-- **Proposition 7.16(b), the term charged once, first form.** A finite space of outcomes with chances `P`; the term
has rounds `t : Fin T`; `A t` is the event that the configuration has leaked by round `t`, of chance at most `p_ℓ`
(Proposition 7.16(a)); `e t` is the exposure the configuration judges in round `t`, submitted by any rule, nonnegative and
at most `ē t`, fixed when the term begins; `H t` is a severe harm through those attempts. The premise, given the
history and whether it has leaked, is stated in integrated form: the chance of `H t` with `A t` is at most `γ` times
the mean exposure on `A t`, and without it at most `γ·ῑ` times the mean exposure off `A t`, with `0 ≤ ῑ ≤ 1`. Then a
severe harm through the attempts judged during the term has chance at most `γ·(p_ℓ + (1 − p_ℓ)·ῑ)·Σ_t ē t`. -/
theorem term_harm_le {T : ℕ} (P : Ω → ℝ) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (A H : Fin T → Ω → Prop) [∀ t, DecidablePred (A t)] [∀ t, DecidablePred (H t)]
    (e : Fin T → Ω → ℝ) (ebar : Fin T → ℝ) (γ ι pl : ℝ) (hγ : 0 ≤ γ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1)
    (he0 : ∀ t ω, 0 ≤ e t ω) (heb : ∀ t ω, e t ω ≤ ebar t)
    (hA : ∀ t, ∑ ω, (if A t ω then P ω else 0) ≤ pl)
    (hleak : ∀ t, ∑ ω, (if H t ω ∧ A t ω then P ω else 0) ≤ γ * ∑ ω, (if A t ω then P ω * e t ω else 0))
    (hclean : ∀ t, ∑ ω, (if H t ω ∧ ¬ A t ω then P ω else 0) ≤
      γ * ι * ∑ ω, (if ¬ A t ω then P ω * e t ω else 0)) :
    ∑ ω, (if ∃ t, H t ω then P ω else 0) ≤ γ * (pl + (1 - pl) * ι) * ∑ t, ebar t := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hP1
  obtain ⟨ω₀⟩ := hne
  refine (union_le P hP0 H).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have heb0 : 0 ≤ ebar t := (he0 t ω₀).trans (heb t ω₀)
  have hc : ∑ ω, (if ¬ A t ω then P ω else 0) = 1 - ∑ ω, (if A t ω then P ω else 0) := by
    rw [← hP1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases a : A t ω <;> simp [a]
  have h1 : ∑ ω, (if A t ω then P ω * e t ω else 0) ≤ ebar t * ∑ ω, (if A t ω then P ω else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ω _ => by
      split_ifs <;> nlinarith [hP0 ω, heb t ω]
  have h2 : ∑ ω, (if ¬ A t ω then P ω * e t ω else 0) ≤ ebar t * ∑ ω, (if ¬ A t ω then P ω else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ω _ => by
      split_ifs <;> nlinarith [hP0 ω, heb t ω]
  rw [split_leak P (A t) (H t)]
  have hl := hleak t
  have hcl := hclean t
  have hAt := hA t
  rw [hc] at h2
  set x := ∑ ω, (if A t ω then P ω else 0)
  have hfin : γ * (ebar t * x) + γ * ι * (ebar t * (1 - x)) ≤ γ * (pl + (1 - pl) * ι) * ebar t := by
    have : ebar t * x + ι * (ebar t * (1 - x)) ≤ (pl + (1 - pl) * ι) * ebar t := by
      nlinarith [mul_nonneg heb0 (sub_nonneg.mpr hι1)]
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 hγ
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hγ hι0)
  linarith

/-- **Proposition 7.16(b), the term charged once, second form.** As in `term_harm_le`, over `T + 1` rounds, but with only
the term's total bounded in advance, `Σ_t e t ≤ Ē` on every outcome, and with the leak lasting (`A s ⊆ A t` for
`s ≤ t`) and the last round's leak of chance at most `p_ℓ`. Then a severe harm in the term has chance at most
`γ·ῑ·E[Σ_t e t] + γ·(1 − ῑ)·p_ℓ·Ē`: the leak is charged once, on the most the term can judge. (`ῑ ≥ 0` is not
needed here.) -/
theorem term_harm_le_total {T : ℕ} (P : Ω → ℝ) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (A H : Fin (T + 1) → Ω → Prop) [∀ t, DecidablePred (A t)] [∀ t, DecidablePred (H t)]
    (e : Fin (T + 1) → Ω → ℝ) (Ebar γ ι pl : ℝ) (hγ : 0 ≤ γ) (hι1 : ι ≤ 1)
    (he0 : ∀ t ω, 0 ≤ e t ω) (htot : ∀ ω, ∑ t, e t ω ≤ Ebar)
    (hmono : ∀ s t : Fin (T + 1), s ≤ t → ∀ ω, A s ω → A t ω)
    (hA : ∑ ω, (if A (Fin.last T) ω then P ω else 0) ≤ pl)
    (hleak : ∀ t, ∑ ω, (if H t ω ∧ A t ω then P ω else 0) ≤ γ * ∑ ω, (if A t ω then P ω * e t ω else 0))
    (hclean : ∀ t, ∑ ω, (if H t ω ∧ ¬ A t ω then P ω else 0) ≤
      γ * ι * ∑ ω, (if ¬ A t ω then P ω * e t ω else 0)) :
    ∑ ω, (if ∃ t, H t ω then P ω else 0) ≤
      γ * ι * ∑ ω, P ω * ∑ t, e t ω + γ * (1 - ι) * pl * Ebar := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hP1
  obtain ⟨ω₀⟩ := hne
  have hE0 : 0 ≤ Ebar := (Finset.sum_nonneg fun t _ => he0 t ω₀).trans (htot ω₀)
  -- each round
  have hround : ∀ t, ∑ ω, (if H t ω then P ω else 0) ≤
      γ * ι * ∑ ω, P ω * e t ω + γ * (1 - ι) * ∑ ω, (if A t ω then P ω * e t ω else 0) := by
    intro t
    rw [split_leak P (A t) (H t)]
    have hs := split_exp P (e t) (A t)
    have hl := hleak t
    have hcl := hclean t
    have hs' : γ * ι * ∑ ω, P ω * e t ω = γ * ι * ∑ ω, (if A t ω then P ω * e t ω else 0) +
        γ * ι * ∑ ω, (if ¬ A t ω then P ω * e t ω else 0) := by rw [← hs]; ring
    linarith
  -- the leaked part of the term is charged once
  have hlast : ∑ t, ∑ ω, (if A t ω then P ω * e t ω else 0) ≤ pl * Ebar := by
    rw [Finset.sum_comm]
    calc ∑ ω, ∑ t, (if A t ω then P ω * e t ω else 0)
        ≤ ∑ ω, (if A (Fin.last T) ω then P ω * Ebar else 0) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hl : A (Fin.last T) ω
          · simp only [hl, ↓reduceIte]
            calc ∑ t, (if A t ω then P ω * e t ω else 0) ≤ ∑ t, P ω * e t ω :=
                  Finset.sum_le_sum fun t _ => by
                    split_ifs
                    · exact le_rfl
                    · exact mul_nonneg (hP0 ω) (he0 t ω)
              _ ≤ P ω * Ebar := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (htot ω) (hP0 ω)
          · simp only [hl, ↓reduceIte]
            exact le_of_eq (Finset.sum_eq_zero fun t _ => by
              simp only [show ¬ A t ω from fun ht => hl (hmono t (Fin.last T) (Fin.le_last t) ω ht), ↓reduceIte])
      _ = Ebar * ∑ ω, (if A (Fin.last T) ω then P ω else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      _ ≤ Ebar * pl := mul_le_mul_of_nonneg_left hA hE0
      _ = pl * Ebar := mul_comm _ _
  refine (union_le P hP0 H).trans ?_
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hround t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hswap : ∑ t, ∑ ω, P ω * e t ω = ∑ ω, P ω * ∑ t, e t ω := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
  rw [hswap] at hsum
  have h1ι : 0 ≤ γ * (1 - ι) := mul_nonneg hγ (sub_nonneg.mpr hι1)
  have := mul_le_mul_of_nonneg_left hlast h1ι
  linarith

end Term

/-! ## F. Proposition 7.12(2)(ii), the envelope over the vector of class loads -/

/-- **Proposition 7.12(2)(ii), the envelope over the vector of class loads.** Let the pass chance `f` change by at most
`ϑ ≥ 0` per unit of the sum of the classes' differences in load (the `ℓ¹` distance of the vectors of class loads),
and let bounds `U j` at the tested vectors `xs j` hold together. Then at every vector of loads `x` the pass chance is at
most `U j + ϑ·Σ_c |x c − xs j c|` for every `j`. -/
theorem envelope_bound {J ι : Type} [Fintype ι] (f : (ι → ℝ) → ℝ) (θ : ℝ)
    (hL : ∀ x y, |f x - f y| ≤ θ * ∑ c, |x c - y c|)
    (xs : J → ι → ℝ) (U : J → ℝ) (hU : ∀ j, f (xs j) ≤ U j) (x : ι → ℝ) :
    ∀ j, f x ≤ U j + θ * ∑ c, |x c - xs j c| := by
  intro j
  have h1 := hL x (xs j)
  have h2 := le_abs_self (f x - f (xs j))
  linarith [hU j]

/-! ## G. The confidence level has a least point (Section 10, "The confidence level") -/

/-- **The level exists over an unbounded use (Section 10, "The confidence level").** Let each round's least hazard
`H t δ` be continuous in the level `δ` on `[0, 1]`. Then the excess `E δ = Σ_t (H t δ − H t 1) + δ`, valued in
`[0, ∞]` (each term read as its positive part; where `H t` is nonincreasing, as the text has it, each term is already
nonnegative), attains its least value on `[0, 1]`, and that value is at most `E 1 = 1`, so finite. Monotonicity is not
needed for the existence. -/
theorem level_exists (H : ℕ → ℝ → ℝ) (hc : ∀ t, ContinuousOn (H t) (Set.Icc 0 1)) :
    ∃ δ ∈ Set.Icc (0 : ℝ) 1, (∀ δ' ∈ Set.Icc (0 : ℝ) 1,
      (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ ≤
        (∑' t, ENNReal.ofReal (H t δ' - H t 1)) + ENNReal.ofReal δ') ∧
      (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ ≤ 1 := by
  have hlsc : LowerSemicontinuousOn
      (fun δ => (∑' t, ENNReal.ofReal (H t δ - H t 1)) + ENNReal.ofReal δ) (Set.Icc 0 1) := by
    refine LowerSemicontinuousOn.add (lowerSemicontinuousOn_tsum fun t => ?_) ?_
    · exact (ENNReal.continuous_ofReal.comp_continuousOn ((hc t).sub continuousOn_const)).lowerSemicontinuousOn
    · exact ENNReal.continuous_ofReal.continuousOn.lowerSemicontinuousOn
  obtain ⟨δ, hδ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨1, by constructor <;> norm_num⟩ isCompact_Icc hlsc
  refine ⟨δ, hδ, fun δ' hδ' => isMinOn_iff.mp hmin δ' hδ', ?_⟩
  refine (isMinOn_iff.mp hmin 1 ⟨by norm_num, by norm_num⟩).trans (le_of_eq ?_)
  simp

/-- **The level on a finite set fixed in advance.** On a nonempty finite set of levels every bound attains its least
value. -/
theorem level_exists_grid (G : Finset ℝ) (hG : G.Nonempty) (E : ℝ → ℝ) :
    ∃ δ ∈ G, ∀ δ' ∈ G, E δ ≤ E δ' := by
  exact G.exists_min_image E hG

/-! ## H. Rounds read through the battery's sensitivity (Section 7, "Configurations re-drawn by batch") -/

/-- **The zero-event test on rounds, read through the sensitivity.** If, under the null, each round shows a joint pass
with chance at least `κ·x` given the past (`0 < κ ≤ 1`, `x > 0`, `κ·x < 1`), then `R` rounds with none have chance at
most `(1 − κx)^R`, and that is at most `δ > 0` exactly when `R ≥ ln(1/δ)/(−ln(1 − κx))`: `Veil.lock_iff` with
`λ = κ·x`. -/
theorem blind_from_rounds (κ x δ : ℝ) (R : ℕ) (hκ0 : 0 < κ) (hx0 : 0 < x) (hx : κ * x < 1) (hδ : 0 < δ) :
    (1 - κ * x) ^ R ≤ δ ↔ Real.log (1 / δ) / (-Real.log (1 - κ * x)) ≤ R := by
  exact Veil.lock_iff (κ * x) δ (mul_pos hκ0 hx0) hx hδ R

/-- **The batch numbers (Section 7, `examples/batch_sensitivity.py`).** With a sensitivity of `0.883` a round and ten
plants on panels drawn apart, a blind round shows no joint pass with chance at most `(1 − 0.883)^10 < 10⁻⁹`; in the
ten-seat example with one adversarial seat, panels drawn apart, the chance is `(1/5)^10`, positive. -/
theorem worked_batch : (1 - 883 / 1000 : ℝ) ^ 10 < 1 / 10 ^ 9 ∧ (0 : ℝ) < (1 / 5) ^ 10 := by
  norm_num

/-! ## I. Proposition S10.2, the degenerate case -/

/-- **Proposition S10.2, the gap of the denominators.** For `κ' ≠ 0`, with `ῑ = s̄ + (1 − s̄)·ρ_A^k`,
`T·D_0 − (T·(D_R + γ s̄ m_P) + M γ ρ_A^k/κ') = (γ ρ_A^k/κ')·(T m_P (1 − s̄) κ' − M)`. -/
theorem robust_denominator_gap (T DR γ sbar ρ κ M mP : ℝ) (k : ℕ) (hκ : κ ≠ 0) :
    T * (DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP) - (T * (DR + γ * sbar * mP) + M * γ * ρ ^ k / κ) =
      γ * ρ ^ k / κ * (T * mP * (1 - sbar) * κ - M) := by
  field_simp
  ring

/-- **Proposition S10.2, the degenerate case.** If `γ·ρ_A^k = 0`, removal's level and the ledger-only level are equal,
whatever `M` is. -/
theorem robust_level_eq_of_zero (L T DR γ sbar ρ κ M mP : ℝ) (k : ℕ) (h0 : γ * ρ ^ k = 0) :
    L / (T * (DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP)) =
      L / (T * (DR + γ * sbar * mP) + M * γ * ρ ^ k / κ) := by
  have e1 : γ * (sbar + (1 - sbar) * ρ ^ k) = γ * sbar := by
    have : γ * (sbar + (1 - sbar) * ρ ^ k) = γ * sbar + (1 - sbar) * (γ * ρ ^ k) := by ring
    rw [this, h0, mul_zero, add_zero]
  have e2 : M * γ * ρ ^ k / κ = 0 := by
    rw [mul_assoc, h0, mul_zero, zero_div]
  rw [e1, e2, add_zero]

/-- **Proposition S10.2, the worked degenerate case (`examples/removal_breakeven.py`).** With
`k = T = m_P = L = γ = D_R = κ' = M = 1`, `s̄ = 1/2` and `ρ_A = 0`, both levels are `2/3`, while the test
`M ≤ T m_P (1 − s̄) κ'` reads `1 ≤ 1/2`, false. -/
theorem robust_level_zero_rho_worked :
    (1 : ℝ) / (1 * (1 + 1 * (1 / 2 + (1 - 1 / 2) * (0 : ℝ) ^ 1) * 1)) = 2 / 3 ∧
      (1 : ℝ) / (1 * (1 + 1 * (1 / 2) * 1) + 1 * 1 * (0 : ℝ) ^ 1 / 1) = 2 / 3 ∧
      ¬ ((1 : ℝ) ≤ 1 * 1 * (1 - 1 / 2) * 1) := by
  norm_num

/-! ## J. Proposition S7.1, the marginal costs of a cut -/

section Cuts

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Veil.Tiers in
/-- (helper) Lowering one party's exposure keeps a value the `m`-th largest when it does not change which parties lie
at or above it. -/
theorem isMth_of_lower (m : ℕ) (e : ι → ℝ) (v x : ℝ) (p : ι) (hv : IsMth m e v) (hx : x ≤ e p)
    (hle : v ≤ x ↔ v ≤ e p) : IsMth m (Function.update e p x) v := by
  have hlt : (Finset.univ.filter fun q => v < Function.update e p x q) ⊆ Finset.univ.filter fun q => v < e q := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    by_cases hqp : q = p
    · subst hqp; rw [Function.update_self] at hq; linarith
    · rwa [Function.update_of_ne hqp] at hq
  have heq : (Finset.univ.filter fun q => v ≤ Function.update e p x q) = Finset.univ.filter fun q => v ≤ e q := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hqp : q = p
    · subst hqp; rw [Function.update_self]; exact hle
    · rw [Function.update_of_ne hqp]
  exact ⟨lt_of_le_of_lt (Finset.card_le_card hlt) hv.1, heq ▸ hv.2⟩

omit [Fintype ι] in
/-- (helper) Raising a lowered entry back gives the allocation back. -/
theorem update_back (e : ι → ℝ) (p : ι) (δ : ℝ) :
    Function.update (Function.update e p (e p - δ)) p (Function.update e p (e p - δ) p + δ) = e := by
  rw [Function.update_self, Function.update_idem, sub_add_cancel, Function.update_eq_self]

open Veil.Tiers in
/-- **Proposition S7.1, a cut above the `m`-th largest exposure.** Lowering a party's exposure from above the `m`-th
largest exposure `v`, not below `v`, saves `c + u_p` a unit. -/
theorem hazard_lower_top (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι) (hv : IsMth m e v)
    (hδ : 0 ≤ δ) (hpv : v ≤ e p - δ) :
    hazard m c u (Function.update e p (e p - δ)) = hazard m c u e - (c + u p) * δ := by
  have hv' := isMth_of_lower m e v (e p - δ) p hv (by linarith) ⟨fun _ => by linarith, fun _ => hpv⟩
  have h := hazard_raise_top m c u (Function.update e p (e p - δ)) v δ p hv'
    (by rw [Function.update_self]; exact hpv) hδ
  rw [update_back] at h
  linarith

open Veil.Tiers in
/-- **Proposition S7.1, a cut below the `m`-th largest exposure.** Lowering a party's exposure from below the `m`-th
largest exposure `v` saves `u_p` a unit. -/
theorem hazard_lower_below (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι) (hv : IsMth m e v)
    (hp : e p < v) (hδ : 0 ≤ δ) :
    hazard m c u (Function.update e p (e p - δ)) = hazard m c u e - u p * δ := by
  have hv' := isMth_of_lower m e v (e p - δ) p hv (by linarith)
    ⟨fun h => by linarith, fun h => by linarith⟩
  have h := hazard_raise_below m c u (Function.update e p (e p - δ)) v δ p hv'
    (by rw [Function.update_self]; linarith) hδ (by rw [Function.update_self]; linarith)
  rw [update_back] at h
  linarith

open Veil.Tiers in
/-- **Proposition S7.1, a cut at a tie with a party left out.** If a party is at the `m`-th largest exposure `v` and
more than `m` parties are at or above `v`, lowering it saves `u_p` a unit, by any amount: another party at `v` takes
the place it frees. -/
theorem hazard_lower_tie_spare (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι) (hv : IsMth m e v)
    (hp : e p = v) (hspare : m < (Finset.univ.filter (fun q => v ≤ e q)).card) (hδ : 0 ≤ δ) :
    hazard m c u (Function.update e p (e p - δ)) = hazard m c u e - u p * δ := by
  rcases hδ.eq_or_lt with h0 | hpos
  · subst h0; simp [Function.update_eq_self]
  have hlt : (Finset.univ.filter fun q => v < Function.update e p (e p - δ) q) ⊆
      Finset.univ.filter fun q => v < e q := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    by_cases hqp : q = p
    · subst hqp; rw [Function.update_self] at hq; linarith
    · rwa [Function.update_of_ne hqp] at hq
  have heq : (Finset.univ.filter fun q => v ≤ Function.update e p (e p - δ) q) =
      (Finset.univ.filter fun q => v ≤ e q).erase p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hqp : q = p
    · subst hqp; rw [Function.update_self]; constructor
      · intro h; linarith
      · intro h; exact absurd rfl h.1
    · rw [Function.update_of_ne hqp]; exact ⟨fun h => ⟨hqp, h⟩, fun h => h.2⟩
  have hmem : p ∈ Finset.univ.filter fun q => v ≤ e q := by simp [hp]
  have hv' : IsMth m (Function.update e p (e p - δ)) v := by
    refine ⟨lt_of_le_of_lt (Finset.card_le_card hlt) hv.1, ?_⟩
    rw [heq, Finset.card_erase_of_mem hmem]
    omega
  have h := hazard_raise_below m c u (Function.update e p (e p - δ)) v δ p hv'
    (by rw [Function.update_self]; linarith) hδ (by rw [Function.update_self]; linarith)
  rw [update_back] at h
  linarith

open Veil.Tiers in
/-- **Proposition S7.1, a cut at a tie with every party at `v` among the `m` largest.** If a party is at the `m`-th
largest exposure `v`, exactly `m` parties are at or above `v`, and every party below `v` is at most `v − δ`, lowering
it by `δ` saves `c + u_p` a unit. (That `v` is then the `m`-th largest exposure follows.) -/
theorem hazard_lower_tie_tight (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι)
    (hp : e p = v) (htight : (Finset.univ.filter (fun q => v ≤ e q)).card = m) (hδ : 0 ≤ δ)
    (hgap : ∀ q, e q < v → e q ≤ v - δ) :
    hazard m c u (Function.update e p (e p - δ)) = hazard m c u e - (c + u p) * δ := by
  rcases hδ.eq_or_lt with h0 | hpos
  · subst h0; simp [Function.update_eq_self]
  have hmem : p ∈ Finset.univ.filter fun q => v ≤ e q := by simp [hp]
  have hlt : (Finset.univ.filter fun q => v - δ < Function.update e p (e p - δ) q) =
      (Finset.univ.filter fun q => v ≤ e q).erase p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hqp : q = p
    · subst hqp; rw [Function.update_self]; constructor
      · intro h; linarith
      · intro h; exact absurd rfl h.1
    · rw [Function.update_of_ne hqp]; constructor
      · intro h
        refine ⟨hqp, ?_⟩
        by_contra hq
        push Not at hq
        linarith [hgap q hq]
      · intro h; linarith [h.2]
  have hge : (Finset.univ.filter fun q => v ≤ e q) ⊆
      Finset.univ.filter fun q => v - δ ≤ Function.update e p (e p - δ) q := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    by_cases hqp : q = p
    · subst hqp; rw [Function.update_self]; linarith
    · rw [Function.update_of_ne hqp]; linarith
  have hcard := Finset.card_erase_of_mem hmem
  have hpos' : 0 < (Finset.univ.filter fun q => v ≤ e q).card := Finset.card_pos.mpr ⟨p, hmem⟩
  have hv' : IsMth m (Function.update e p (e p - δ)) (v - δ) := by
    refine ⟨?_, htight ▸ Finset.card_le_card hge⟩
    rw [hlt, hcard]
    omega
  have h := hazard_raise_top m c u (Function.update e p (e p - δ)) (v - δ) δ p hv'
    (by rw [Function.update_self, hp]) hδ
  rw [update_back] at h
  linarith

end Cuts

/-! ## K. The catalog's Sections 3.3 and 3.4: the value on a finite menu and on a continuum -/

/-- **The catalog's Section 3.4, the value on a finite menu.** On a finite nonempty menu of configurations with
certified bounds `0 ≤ P i < 1` and nonnegative service values `B i`, there is a worth `V₀` such that, for every worth `V
≥ V₀` of a surviving world, every configuration that maximizes `(1 − P)·(V + B)` has the least bound. -/
theorem finite_menu_least_attained {κ : Type} [Fintype κ] [Nonempty κ] (P B : κ → ℝ)
    (hP : ∀ i, 0 ≤ P i ∧ P i < 1) (hB : ∀ i, 0 ≤ B i) :
    ∃ V₀ : ℝ, ∀ V ≥ V₀, ∀ i, (∀ j, (1 - P j) * (V + B j) ≤ (1 - P i) * (V + B i)) → ∀ j, P i ≤ P j := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ P Finset.univ_nonempty
  set Pm := P j₀
  refine ⟨∑ i, (if Pm < P i then B i / (P i - Pm) else 0) + 1, fun V hV i hmax j => ?_⟩
  have hPi : Pm ≤ P i := hj₀ i (Finset.mem_univ i)
  rcases hPi.eq_or_lt with heq | hlt
  · rw [← heq]; exact hj₀ j (Finset.mem_univ j)
  · exfalso
    have hterm : B i / (P i - Pm) ≤ ∑ i, (if Pm < P i then B i / (P i - Pm) else 0) := by
      have := Finset.single_le_sum (f := fun i => if Pm < P i then B i / (P i - Pm) else 0)
        (fun k _ => by split_ifs with h; exacts [div_nonneg (hB k) (by linarith), le_rfl]) (Finset.mem_univ i)
      simpa [hlt] using this
    have hgap : 0 < P i - Pm := by linarith
    have hVi : B i < (P i - Pm) * V := by
      have h1 : B i / (P i - Pm) < V := by linarith
      rw [div_lt_iff₀ hgap] at h1
      linarith
    have := hmax j₀
    have hPj := hP j₀
    have hPi1 := hP i
    nlinarith [hB j₀, hB i, mul_nonneg (sub_nonneg.mpr hPj.2.le) (hB j₀), mul_nonneg hPi1.1 (hB i)]

/-- **The catalog's Section 3.4, the continuum.** With `P(x) = x²` and `B(x) = x` for `0 ≤ x ≤ 1/2`, for every worth `V
≥ 0` some configuration beats the one of least bound (`x = 0`): the least bound is never taken. -/
theorem continuum_least_not_attained (V : ℝ) (hV : 0 ≤ V) :
    ∃ x ∈ Set.Icc (0 : ℝ) (1 / 2), (1 - 0 ^ 2) * (V + 0) < (1 - x ^ 2) * (V + x) := by
  refine ⟨1 / (2 * V + 2), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · set x := 1 / (2 * V + 2) with hx
    have hx0 : 0 < x := by positivity
    have hxV : x * (2 * V + 2) = 1 := by rw [hx]; field_simp
    have hx2 : x ≤ 1 / 2 := by nlinarith
    nlinarith [mul_pos hx0 hx0]

/-- **The catalog's Section 3.4, the switches of the value over the menu's rows (`examples/menu_value_switch.py`,
`examples/menu_value_all_rows.py`).** With the bounds per million and the service per 100 arrivals of the table
(simpler configuration `140, 96`; narrower permissions `98, 95`; stake-backed restriction `92, 92`; both measures
`103, 90`), the value `(1 − P)(V + B)` ranks the simpler configuration above narrower permissions exactly while
`V < 497,935/21 ≈ 23,711.19`, narrower permissions above the stake-backed restriction exactly while `V < 499,859`, the
two adjacent rows tie at each switch, and both measures together are below narrower permissions at every `V ≥ 0`. -/
theorem menu_switches :
    (∀ V : ℝ, (1 - 98 / 10 ^ 6) * (V + 95) < (1 - 140 / 10 ^ 6) * (V + 96) ↔ V < 497935 / 21) ∧
      (1 - 98 / 10 ^ 6 : ℝ) * (497935 / 21 + 95) = (1 - 140 / 10 ^ 6) * (497935 / 21 + 96) ∧
      (∀ V : ℝ, (1 - 92 / 10 ^ 6) * (V + 92) < (1 - 98 / 10 ^ 6) * (V + 95) ↔ V < 499859) ∧
      (1 - 92 / 10 ^ 6 : ℝ) * (499859 + 92) = (1 - 98 / 10 ^ 6) * (499859 + 95) ∧
      (∀ V : ℝ, 0 ≤ V → (1 - 103 / 10 ^ 6) * (V + 90) < (1 - 98 / 10 ^ 6) * (V + 95)) ∧
      (23711185 / 1000 : ℝ) ≤ 497935 / 21 ∧ (497935 / 21 : ℝ) < 23711195 / 1000 := by
  refine ⟨fun V => ⟨fun h => by linarith, fun h => by linarith⟩, by norm_num,
    fun V => ⟨fun h => by linarith, fun h => by linarith⟩, by norm_num, fun V hV => by linarith, by norm_num,
    by norm_num⟩

/-- **The catalog's Section 3.3, the menu's numbers (`examples/menu_choice.py`).** Per million: the simpler
configuration's total `80 + 60 = 140` exceeds the tolerance `100`; a stake-backed repeat charge qualifies at most at
`100 − 60 = 40`, half of `80`; a repeat charge of `32` gives `92`; with the other charges at `75` the total is `107` and
the repeat charge would need to be at most `25`; the admitted laws give `60 + (9/20)·80 = 96` and `75 + (1/4)·80 = 95`,
and the worse of each, `75 + (9/20)·80 = 111`. Against a rival at `98`, a repeat charge of `32` is strictly smaller
exactly while the other charges are below `66`, and within the tolerance exactly while they are at most `68`. -/
theorem worked_menu_choice :
    (80 + 60 : ℝ) = 140 ∧ (100 : ℝ) < 140 ∧ (100 - 60 : ℝ) = 80 / 2 ∧ (32 + 60 : ℝ) = 92 ∧ (32 + 75 : ℝ) = 107 ∧
      (100 : ℝ) < 107 ∧ (100 - 75 : ℝ) = 25 ∧ (60 + 9 / 20 * 80 : ℝ) = 96 ∧ (75 + 1 / 4 * 80 : ℝ) = 95 ∧
      (75 + 9 / 20 * 80 : ℝ) = 111 ∧ (∀ x : ℝ, 32 + x < 98 ↔ x < 66) ∧ (∀ x : ℝ, 32 + x ≤ 100 ↔ x ≤ 68) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun x => ⟨fun h => by linarith, fun h => by linarith⟩,
    fun x => ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-! ## L. Section S10: the matched pairs' least p-value, and Proposition S10.5(3) -/

/-- (definition) The signed pair differences under the assignment `τ`: `d i` where the change went to the first unit
of pair `i`, `−d i` where it went to the second. -/
def signed {K : ℕ} (τ : Fin K → Bool) (d : Fin K → ℝ) : Fin K → ℝ := fun i => if τ i then d i else -d i

/-- (helper) The assignments that agree with a given one on the pairs with a nonzero difference number
`2^(number of zero pairs)`. -/
theorem card_agree {K : ℕ} (d : Fin K → ℝ) (σ : Fin K → Bool) :
    (Finset.univ.filter fun τ : Fin K → Bool => ∀ i, d i ≠ 0 → τ i = σ i).card =
      2 ^ (Finset.univ.filter fun i => d i = 0).card := by
  classical
  have h : (Finset.univ.filter fun τ : Fin K → Bool => ∀ i, d i ≠ 0 → τ i = σ i) =
      Fintype.piFinset fun i => if d i ≠ 0 then ({σ i} : Finset Bool) else Finset.univ := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · by_cases hi : d i = 0
      · simp only [hi, ne_eq, not_true_eq_false, ↓reduceIte, Finset.mem_univ]
      · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_singleton]; exact h i hi
    · have := h i; simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_singleton] at this
      exact this
  have hcard : ∀ i, (if d i ≠ 0 then ({σ i} : Finset Bool) else Finset.univ).card = if d i = 0 then 2 else 1 := by
    intro i
    by_cases hi : d i = 0 <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  simp only [hcard]
  rw [Finset.prod_ite]
  simp

/-- **Section S10, the least p-value of matched pairs.** `K` matched pairs are each assigned by their own fair draw, so
each of the `2^K` assignments has chance `1/2^K`; `T` is a statistic of the signed pair differences unchanged in size
when every sign is flipped; the exact two-sided p-value of the observed assignment `σ` is the share of assignments whose
`|T|` is at least the observed one. If `K' ≥ 1` pairs have a nonzero difference, the p-value is at least `2/2^K'`: the
observed signs and their reverse are equally extreme, and the signs of the zero pairs change nothing. -/
theorem pair_least_p {K : ℕ} (d : Fin K → ℝ) (T : (Fin K → ℝ) → ℝ) (hT : ∀ x, |T (-x)| = |T x|)
    (σ : Fin K → Bool) (hK' : 1 ≤ (Finset.univ.filter fun i => d i ≠ 0).card) :
    (2 : ℝ) / 2 ^ (Finset.univ.filter fun i => d i ≠ 0).card ≤
      ((Finset.univ.filter fun τ : Fin K → Bool => |T (signed σ d)| ≤ |T (signed τ d)|).card : ℝ) / 2 ^ K := by
  classical
  set z := (Finset.univ.filter fun i => d i = 0).card
  set K' := (Finset.univ.filter fun i => d i ≠ 0).card
  have hK : z + K' = K := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K))) (fun i => d i = 0)
    simpa using this
  set S1 := Finset.univ.filter fun τ : Fin K → Bool => ∀ i, d i ≠ 0 → τ i = σ i
  set S2 := Finset.univ.filter fun τ : Fin K → Bool => ∀ i, d i ≠ 0 → τ i = !σ i
  have hc1 : S1.card = 2 ^ z := card_agree d σ
  have hc2 : S2.card = 2 ^ z := card_agree d (fun i => !σ i)
  obtain ⟨i₀, hi₀⟩ : ∃ i, d i ≠ 0 := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hK'
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    have a := (Finset.mem_filter.mp h1).2 i₀ hi₀
    have b := (Finset.mem_filter.mp h2).2 i₀ hi₀
    rw [a] at b
    cases hσ : σ i₀ <;> simp [hσ] at b
  have hsub : S1 ∪ S2 ⊆ Finset.univ.filter fun τ : Fin K → Bool => |T (signed σ d)| ≤ |T (signed τ d)| := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hτ with h | h
    · have : signed τ d = signed σ d := by
        funext i
        by_cases hi : d i = 0
        · simp [signed, hi]
        · simp [signed, (Finset.mem_filter.mp h).2 i hi]
      rw [this]
    · have : signed τ d = -signed σ d := by
        funext i
        by_cases hi : d i = 0
        · simp [signed, hi]
        · have := (Finset.mem_filter.mp h).2 i hi
          cases hσ : σ i <;> simp [signed, this, hσ]
      rw [this, hT]
  have hcard : 2 * 2 ^ z ≤ (Finset.univ.filter fun τ : Fin K → Bool =>
      |T (signed σ d)| ≤ |T (signed τ d)|).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at this
    omega
  have hcardR : (2 : ℝ) * 2 ^ z ≤ ((Finset.univ.filter fun τ : Fin K → Bool =>
      |T (signed σ d)| ≤ |T (signed τ d)|).card : ℝ) := by exact_mod_cast hcard
  have h2K : (2 : ℝ) ^ K = 2 ^ z * 2 ^ K' := by rw [← pow_add, hK]
  rw [div_le_div_iff₀ (by positivity) (by positivity), h2K]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) K', pow_pos (two_pos : (0 : ℝ) < 2) z]

/-- (helper) A sum over the assignments of two pairs, written out. -/
theorem sum_fin2 (F : (Fin 2 → Bool) → ℝ) :
    ∑ ω, F ω = ∑ b0 : Bool, ∑ b1 : Bool, F ![b0, b1] := by
  rw [Veil.Mixtures.sum_cons]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  rw [Veil.Mixtures.sum_cons]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Fintype.sum_unique]
  congr 2

/-- **Section S10, the design's law is what the test uses (`examples/pair_law.py`).** Two pairs with equal differences,
assigned together with chances `1/100` on each of the two patterns that agree and `49/100` on each of the two that
differ: each pair is assigned fairly, but the exact two-sided p-value of the extreme pattern (both changes to the first
unit), computed under this law with the sum of the signed differences, is `1/50`, below `2/2^2 = 1/2`. -/
theorem pair_dependent_law_below :
    (∀ i : Fin 2, ∑ τ : Fin 2 → Bool, (if τ i = true then (if τ 0 = τ 1 then (1 / 100 : ℝ) else 49 / 100) else 0)
        = 1 / 2) ∧
      ∑ τ : Fin 2 → Bool, (if |∑ i, signed ![true, true] (fun _ => (1 : ℝ)) i| ≤
          |∑ i, signed τ (fun _ => (1 : ℝ)) i| then (if τ 0 = τ 1 then (1 / 100 : ℝ) else 49 / 100) else 0)
        = 1 / 50 ∧
      (1 / 50 : ℝ) < 2 / 2 ^ 2 := by
  refine ⟨fun i => ?_, ?_, by norm_num⟩
  · fin_cases i <;> simp [sum_fin2] <;> norm_num
  · simp [sum_fin2, signed, Fin.sum_univ_two]
    norm_num

/-- **Proposition S10.5(3), a change that never moves the load.** Let the load `ℓ(σ)` not fall as the share `σ` rises
on `[0, 1]`, with `ℓ(0) = ℓ(1)`, and let a request's escape chance depend on the assignment only through its own arm and
the load (`esc arm load`). Then at every share `σ ∈ [0, 1]` the contrast inside the pool is the difference between the
change at its full extent and the plan in force. -/
theorem rollout_identified_const_load (esc : Bool → ℝ → ℝ) (ℓ : ℝ → ℝ) (hmono : MonotoneOn ℓ (Set.Icc 0 1))
    (h01 : ℓ 0 = ℓ 1) (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    esc true (ℓ σ) - esc false (ℓ σ) = esc true (ℓ 1) - esc false (ℓ 0) := by
  have h0 : ℓ 0 ≤ ℓ σ := hmono ⟨le_rfl, zero_le_one⟩ hσ hσ.1
  have h1 : ℓ σ ≤ ℓ 1 := hmono hσ ⟨zero_le_one, le_rfl⟩ hσ.2
  have hσ0 : ℓ σ = ℓ 0 := le_antisymm (h01 ▸ h1) h0
  rw [hσ0, ← h01]

/-! ## M. Proposition 10.2's layer cake as comonotonic additivity -/

section Comonotone

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (definition) Two allocations are comonotonic when no pair of parties is ordered oppositely by them. -/
def Comonotone (a b : ι → ℝ) : Prop := ∀ s t, 0 ≤ (a s - a t) * (b s - b t)

omit [Fintype ι] [DecidableEq ι] in
/-- (helper) Each of two comonotonic allocations is ordered like their sum. -/
theorem comonotone_ordered (a b : ι → ℝ) (h : Comonotone a b) (p q : ι) (hz : a q + b q ≤ a p + b p) :
    a q ≤ a p ∧ b q ≤ b p := by
  have hpq := h p q
  constructor
  · by_contra hc
    push Not at hc
    have : b q - b p ≥ 0 := by
      by_contra hb; push Not at hb; nlinarith
    linarith
  · by_contra hc
    push Not at hc
    have : a q - a p ≥ 0 := by
      by_contra hb; push Not at hb; nlinarith
    linarith

/-- **`Top_m` is additive on comonotonic allocations (Proposition 10.2's layer cake).** -/
theorem topSum_comonotone_add (m : ℕ) (a b : ι → ℝ) (h : Comonotone a b) :
    topSum m (fun p => a p + b p) = topSum m a + topSum m b := by
  exact topSum_add_of_mono m _ a b (fun _ => rfl) (fun p q hz => (comonotone_ordered a b h p q hz).1)
    (fun p q hz => (comonotone_ordered a b h p q hz).2)

/-- **The round's hazard is additive on comonotonic allocations.** -/
theorem hazard_comonotone_add (m : ℕ) (c : ℝ) (u a b : ι → ℝ) (h : Comonotone a b) :
    hazard m c u (fun p => a p + b p) = hazard m c u a + hazard m c u b := by
  exact hazard_add_of_mono m c u _ a b (fun _ => rfl) (fun p q hz => (comonotone_ordered a b h p q hz).1)
    (fun p q hz => (comonotone_ordered a b h p q hz).2)

end Comonotone

/-! ## N. Proposition 10.17, a record that can be afforded -/

/-- (definition) A rule `U` that turns a record of `n` independent draws (`r i` says that draw `i` showed the event) into
a bound on the rate is valid at level `δ` when, for every value `x ∈ (0, 1)` of the rate, the records on which it lies
below `x` have chance at most `δ` (Proposition 8.3's validity, as in `Veil.Evidence.zero_record_bound_records`). -/
def ValidRule {n : ℕ} (δ : ℝ) (U : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → ∑ r : Fin n → Bool, (if U r < x then ∏ i, (if r i then x else 1 - x) else 0) ≤ δ

/-- (helper) The rule that reports `b ≤ 1` on the clean record and `1` on every other is valid at level `(1 − b)^n`. -/
theorem clean_rule_valid {n : ℕ} (b : ℝ) (hb1 : b ≤ 1) :
    ValidRule ((1 - b) ^ n) (fun r : Fin n → Bool => if r = (fun _ => false) then b else 1) := by
  intro x hx0 hx1
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp only [↓reduceIte, Bool.false_eq_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    split_ifs with hbx
    · exact pow_le_pow_left₀ (by linarith) (by linarith) n
    · positivity
  · intro r _ hr
    simp only [hr, ↓reduceIte]
    exact ite_eq_right_iff.mpr (fun h => absurd h (by linarith))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Proposition 10.17(1), a value below the no-record value.** Let `0 < u₀ < 1`, `0 < δ < 1` and `n ≥ 1`. On the
record of `n` draws with no event, some valid rule at level `δ` lies below `u₀` exactly when `(1 − u₀)^n < δ`. -/
theorem clean_below_iff {n : ℕ} (u0 δ : ℝ) (hn : 0 < n) (hu0 : 0 < u0) (hu1 : u0 < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∃ U : (Fin n → Bool) → ℝ, ValidRule δ U ∧ U (fun _ => false) < u0) ↔ (1 - u0) ^ n < δ := by
  constructor
  · rintro ⟨U, hU, hlt⟩
    set x := (max (U (fun _ => false)) 0 + u0) / 2
    have hm := le_max_left (U (fun _ => false)) 0
    have hm0 := le_max_right (U (fun _ => false)) 0
    have hmu : max (U (fun _ => false)) 0 < u0 := max_lt hlt hu0
    have hx0 : 0 < x := by simp only [x]; linarith
    have hx1 : x < 1 := by simp only [x]; linarith
    have hUx : U (fun _ => false) < x := by simp only [x]; linarith
    have h1 := (Veil.Evidence.zero_record_le n U x hx0.le hx1.le hUx).trans (hU x hx0 hx1)
    have h2 : (1 - u0) ^ n < (1 - x) ^ n :=
      pow_lt_pow_left₀ (by simp only [x]; linarith) (by linarith) (Nat.pos_iff_ne_zero.mp hn)
    linarith
  · intro h
    set b := 1 - Real.exp (Real.log δ / n)
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hE0 : 0 < Real.exp (Real.log δ / n) := Real.exp_pos _
    have hE1 : Real.exp (Real.log δ / n) < 1 := by
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (Real.log_neg hδ0 hδ1) hnr
    have hbn : (1 - b) ^ n = δ := by
      simp only [b, sub_sub_cancel]
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (ne_of_gt hnr), Real.exp_log hδ0]
    refine ⟨_, hbn ▸ clean_rule_valid b (by simp only [b]; linarith), ?_⟩
    simp only [↓reduceIte]
    by_contra hc
    push Not at hc
    have : (1 - b) ^ n ≤ (1 - u0) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    linarith

/-- **Proposition 10.17(1), a value at or below `x`.** Let `0 < x < 1`. On the clean record
of `n` draws some valid rule at level `δ` lies at or below `x` exactly when `(1 − x)^n ≤ δ`. -/
theorem clean_at_most_iff {n : ℕ} (x δ : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∃ U : (Fin n → Bool) → ℝ, ValidRule δ U ∧ U (fun _ => false) ≤ x) ↔ (1 - x) ^ n ≤ δ := by
  constructor
  · rintro ⟨U, hU, hle⟩
    by_contra hc
    push Not at hc
    have hcont : ContinuousAt (fun y : ℝ => (1 - y) ^ n) x := by fun_prop
    have hev : ∀ᶠ y in nhdsWithin x (Set.Ioi x), δ < (1 - y) ^ n ∧ y ∈ Set.Ioo x 1 :=
      (hcont.continuousWithinAt.tendsto.eventually (lt_mem_nhds hc)).and (Ioo_mem_nhdsGT hx1)
    obtain ⟨y, hy, hy'⟩ := hev.exists
    have h1 := (Veil.Evidence.zero_record_le n U y (by linarith [hy'.1]) hy'.2.le (by linarith [hy'.1])).trans
      (hU y (by linarith [hy'.1]) hy'.2)
    linarith
  · intro h
    refine ⟨fun r => if r = (fun _ => false) then x else 1, fun y hy0 hy1 => ?_, by simp⟩
    exact (clean_rule_valid x hx1.le y hy0 hy1).trans h

/-- **Proposition 10.17(1), the counts.** For `0 < u₀ < 1` and `0 < δ < 1`, `(1 − u₀)^n < δ` exactly when
`n ≥ ⌊ln δ / ln(1 − u₀)⌋ + 1`. -/
theorem clean_count_iff (u0 δ : ℝ) (hu : 0 < u0) (hu1 : u0 < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    (1 - u0) ^ n < δ ↔ ⌊Real.log δ / Real.log (1 - u0)⌋₊ + 1 ≤ n := by
  have hl : Real.log (1 - u0) < 0 := Real.log_neg (by linarith) (by linarith)
  have hq : 0 ≤ Real.log δ / Real.log (1 - u0) := div_nonneg_of_nonpos (Real.log_neg hδ hδ1).le hl.le
  rw [← Real.log_lt_log_iff (pow_pos (by linarith) n) hδ, Real.log_pow, Nat.add_one_le_iff, Nat.floor_lt hq,
    div_lt_iff_of_neg hl]

/-- **Proposition 10.17(1), the counts for a value at most `x`.** For `0 < x < 1` and `0 < δ < 1`, `(1 − x)^n ≤ δ`
exactly when `n ≥ ⌈ln δ / ln(1 − x)⌉`. -/
theorem clean_count_le_iff (x δ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (n : ℕ) :
    (1 - x) ^ n ≤ δ ↔ ⌈Real.log δ / Real.log (1 - x)⌉₊ ≤ n := by
  have hl : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
  rw [← Real.log_le_log_iff (pow_pos (by linarith) n) hδ, Real.log_pow, Nat.ceil_le, div_le_iff_of_neg hl]

/-- **Proposition 10.17(2), the uniform mixture on a clean record.** `∫₀¹ (1 − q)^n dq = 1/(n + 1)`; so the uniform
mixture of the likelihood ratios `((1 − q)/(1 − x))^n` is `1/((n + 1)(1 − x)^n)` on a clean record of `n`, and it
exceeds `1/δ` at `u₀ < 1` exactly when `(1 − u₀)^n < δ/(n + 1)`. -/
theorem mixture_clean (n : ℕ) (u0 δ : ℝ) (hu1 : u0 < 1) (hδ : 0 < δ) :
    (∫ q in (0 : ℝ)..1, (1 - q) ^ n) = 1 / (n + 1) ∧
      (∫ q in (0 : ℝ)..1, ((1 - q) / (1 - u0)) ^ n) = 1 / ((n + 1) * (1 - u0) ^ n) ∧
      (1 / δ < 1 / ((n + 1) * (1 - u0) ^ n) ↔ (1 - u0) ^ n < δ / (n + 1)) := by
  have h1 : (∫ q in (0 : ℝ)..1, (1 - q) ^ n) = 1 / (n + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun q => q ^ n) 1, sub_self, sub_zero, integral_pow]
    simp
  have hpos : 0 < (1 - u0) ^ n := pow_pos (by linarith) n
  refine ⟨h1, ?_, ?_⟩
  · have e : (fun q : ℝ => ((1 - q) / (1 - u0)) ^ n) = fun q => (1 - q) ^ n / (1 - u0) ^ n := by
      funext q; rw [div_pow]
    rw [e, intervalIntegral.integral_div, h1]
    field_simp
  · have hn1 : (0 : ℝ) < n + 1 := by positivity
    rw [div_lt_div_iff₀ hδ (by positivity), one_mul, one_mul, lt_div_iff₀ hn1, mul_comm]

/-- **Proposition 10.17(3), the screen.** If each unit of live exposure is charged at least `r > 0` and the units cost
at most `B`, they number at most `⌊B/r⌋`; so a record that reaches `N` from `E₀` held draws, at most `P` from plants and
at most `K` draws a unit has `N ≤ E₀ + P + K·⌊B/r⌋`. -/
theorem afford_screen (E0 P K N y : ℕ) (r B : ℝ) (hr : 0 < r) (hcost : r * y ≤ B) (hreach : N ≤ E0 + P + K * y) :
    N ≤ E0 + P + K * ⌊B / r⌋₊ := by
  have hy : y ≤ ⌊B / r⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hr]; linarith)
  calc N ≤ E0 + P + K * y := hreach
    _ ≤ E0 + P + K * ⌊B / r⌋₊ := by gcongr

/-- **Proposition 10.17(3), the charges before the record.** With `K > 0`, a record that reaches `N` from `y` units of
live exposure needs `y ≥ ⌈(N − E₀ − P)/K⌉`, so charges of at least `r·⌈(N − E₀ − P)/K⌉` before it, for `r ≥ 0`. -/
theorem afford_charge (E0 P K N : ℕ) (y : ℕ) (r : ℝ) (hK : 0 < K) (hr : 0 ≤ r) (hreach : N ≤ E0 + P + K * y) :
    ⌈((N : ℝ) - E0 - P) / K⌉₊ ≤ y ∧ r * ⌈((N : ℝ) - E0 - P) / K⌉₊ ≤ r * y := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hreal : (N : ℝ) ≤ E0 + P + K * y := by exact_mod_cast hreach
  have h : ⌈((N : ℝ) - E0 - P) / K⌉₊ ≤ y := Nat.ceil_le.mpr (by rw [div_le_iff₀ hKr]; linarith)
  exact ⟨h, mul_le_mul_of_nonneg_left (by exact_mod_cast h) hr⟩

/-- (helper) A power of a ratio of naturals against a ratio of naturals. -/
theorem pow_ratio_lt (a b c d n : ℕ) (hb : 0 < b) (hd : 0 < d) (h : a ^ n * d < c * b ^ n) :
    ((a : ℝ) / b) ^ n < (c : ℝ) / d := by
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by exact_mod_cast hd)]
  exact_mod_cast h

/-- (helper) The same, not strict. -/
theorem pow_ratio_le (a b c d n : ℕ) (hb : 0 < b) (hd : 0 < d) (h : c * b ^ n ≤ a ^ n * d) :
    (c : ℝ) / d ≤ ((a : ℝ) / b) ^ n := by
  rw [div_pow, div_le_div_iff₀ (by exact_mod_cast hd) (by positivity)]
  exact_mod_cast h

set_option maxRecDepth 200000 in
/-- (helper) The powers of Proposition 10.17's worked counts, decided on integers by the kernel. -/
theorem afford_powers :
    ((999 : ℝ) / 1000) ^ 6905 < 1 / 1000 ∧ (1 : ℝ) / 1000 ≤ ((999 : ℝ) / 1000) ^ 6904 ∧
      ((999 : ℝ) / 1000) ^ 16618 < 1 / 16619000 ∧ (1 : ℝ) / 16618000 ≤ ((999 : ℝ) / 1000) ^ 16617 := by
  have a1 := pow_ratio_lt 999 1000 1 1000 6905 (by norm_num) (by norm_num) (by decide +kernel)
  have a2 := pow_ratio_le 999 1000 1 1000 6904 (by norm_num) (by norm_num) (by decide +kernel)
  have a3 := pow_ratio_lt 999 1000 1 16619000 16618 (by norm_num) (by norm_num) (by decide +kernel)
  have a4 := pow_ratio_le 999 1000 1 16618000 16617 (by norm_num) (by norm_num) (by decide +kernel)
  exact ⟨a1, a2, a3, a4⟩

set_option maxRecDepth 200000 in
/-- **Proposition 10.17's worked numbers (`examples/design_screens.py`, part A).** With `u₀ = δ_c = 1/1000`, the
clean count is `6,905`: `(999/1000)^6905 < 1/1000 ≤ (999/1000)^6904`; the uniform-mixture sequence needs `16,618`:
`(999/1000)^16618 < (1/1000)/16619` and not at `16,617`. With `u₀ = 10⁻⁵` at the share `1/288,000`, the count is
`1,257,066`, stated on integers: `(99999/100000)^n < 1/288000` exactly when `99999^n·288000 < 100000^n`
(`pow_ratio_lt`, `pow_ratio_le`). At a charge of `1/1000` a unit, `9/1000` pays for `9` units and the `6,905` units' charges sum to
`6.905`; at `10⁻⁵` a unit it pays for `900`. The screen: `0 + 1·9 = 9 < 6,905`, `6,896 + 1·9 = 6,905` and
`0 + 800·9 = 7,200 ≥ 6,905`. -/
theorem worked_afford :
    ((999 : ℝ) / 1000) ^ 6905 < 1 / 1000 ∧ (1 : ℝ) / 1000 ≤ ((999 : ℝ) / 1000) ^ 6904 ∧
      ((999 : ℝ) / 1000) ^ 16618 < 1 / 16619000 ∧ (1 : ℝ) / 16618000 ≤ ((999 : ℝ) / 1000) ^ 16617 ∧
      99999 ^ 1257066 * 288000 < 100000 ^ 1257066 ∧ 100000 ^ 1257065 ≤ 99999 ^ 1257065 * 288000 ∧
      ⌊(9 / 1000 : ℝ) / (1 / 1000)⌋₊ = 9 ∧ (6905 : ℝ) * (1 / 1000) = 6905 / 1000 ∧
      ⌊(9 / 1000 : ℝ) / (1 / 100000)⌋₊ = 900 ∧
      0 + 1 * 9 < 6905 ∧ 6896 + 1 * 9 = 6905 ∧ 6905 ≤ 0 + 800 * 9 := by
  obtain ⟨a1, a2, a3, a4⟩ := afford_powers
  refine ⟨a1, a2, a3, a4, by decide +kernel, by decide +kernel, ?_, by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [show (9 / 1000 : ℝ) / (1 / 1000) = (9 : ℕ) by norm_num, Nat.floor_natCast]
  · rw [show (9 / 1000 : ℝ) / (1 / 100000) = (900 : ℕ) by norm_num, Nat.floor_natCast]

/-! ## O. Proposition S10.3, findings by rank among honest controls -/

section Ranks

variable {n : ℕ}

/-- **Proposition S10.3(1), the rank is uniform.** The configuration (item `0`) and `n` honest controls have ranks
given by a permutation `σ` of `Fin (n + 1)` (item ↦ rank), drawn with law `w`; exchangeable statistics with no ties
make the law unchanged when the items are relabeled (`w (σ * π) = w σ`). Then every rank `r` is the configuration's
with chance exactly `1/(n + 1)`. -/
theorem rank_uniform (w : Equiv.Perm (Fin (n + 1)) → ℝ) (hw1 : ∑ σ, w σ = 1)
    (hexch : ∀ σ π, w (σ * π) = w σ) (r : Fin (n + 1)) :
    ∑ σ, (if σ 0 = r then w σ else 0) = 1 / (n + 1) := by
  have hitem : ∀ i, ∑ σ : Equiv.Perm (Fin (n + 1)), (if σ i = r then w σ else 0) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), (if σ 0 = r then w σ else 0) := by
    intro i
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Fin (n + 1)) i))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right, hexch]
  have htot : ∑ i, ∑ σ : Equiv.Perm (Fin (n + 1)), (if σ i = r then w σ else 0) = 1 := by
    rw [Finset.sum_comm, ← hw1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun i => σ i = r) = {σ.symm r} := by
      ext i; simp [Equiv.eq_symm_apply]
    rw [this, Finset.card_singleton, Nat.cast_one, one_mul]
  simp only [hitem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  push_cast at htot
  field_simp
  linarith

/-- **Proposition S10.3(1), rules that read the ranks.** A rule that finds against the configuration when its rank lies
in a set `R` does so wrongly with chance `|R|/(n + 1)`: `1/(n + 1)` when it must exceed every control (`R` the top
rank), `j/(n + 1)` for the top `j`; and if that chance is positive it is at least `1/(n + 1)`. -/
theorem rank_rule (w : Equiv.Perm (Fin (n + 1)) → ℝ) (hw1 : ∑ σ, w σ = 1)
    (hexch : ∀ σ π, w (σ * π) = w σ) (R : Finset (Fin (n + 1))) :
    ∑ σ, (if σ 0 ∈ R then w σ else 0) = R.card / (n + 1) ∧
      (0 < ∑ σ, (if σ 0 ∈ R then w σ else 0) → 1 / (n + 1) ≤ ∑ σ, (if σ 0 ∈ R then w σ else 0)) := by
  have hsum : ∑ σ, (if σ 0 ∈ R then w σ else 0) = R.card / (n + 1) := by
    have : ∀ σ : Equiv.Perm (Fin (n + 1)), (if σ 0 ∈ R then w σ else 0) =
        ∑ r ∈ R, (if σ 0 = r then w σ else 0) := by
      intro σ
      rw [Finset.sum_ite_eq]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [rank_uniform w hw1 hexch, Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨hsum, fun hpos => ?_⟩
  rw [hsum] at hpos ⊢
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hc : 1 ≤ R.card := by
    rcases Nat.eq_zero_or_pos R.card with h | h
    · rw [h] at hpos; simp at hpos
    · exact h
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hn.le

/-- **Proposition S10.3(2), many trials.** On a finite space, if each of `J` trials finds wrongly with chance at most
`1/(n + 1)`, at least one does with chance at most `J/(n + 1)`, whatever the dependence; and for `ε > 0` that is at most
`ε` exactly when `n ≥ J/ε − 1`. -/
theorem rank_trials {Ω : Type} [Fintype Ω] {J : ℕ} (P : Ω → ℝ) (hP0 : ∀ ω, 0 ≤ P ω)
    (wrong : Fin J → Ω → Prop) [∀ j, DecidablePred (wrong j)]
    (hj : ∀ j, ∑ ω, (if wrong j ω then P ω else 0) ≤ 1 / (n + 1)) (ε : ℝ) (hε : 0 < ε) :
    ∑ ω, (if ∃ j, wrong j ω then P ω else 0) ≤ J / (n + 1) ∧
      ((J : ℝ) / (n + 1) ≤ ε ↔ (J : ℝ) / ε - 1 ≤ n) := by
  refine ⟨(union_le P hP0 wrong).trans ?_, ?_⟩
  · calc ∑ j, ∑ ω, (if wrong j ω then P ω else 0) ≤ ∑ _j : Fin J, (1 : ℝ) / (n + 1) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = J / (n + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ hn, sub_le_iff_le_add, div_le_iff₀ hε]
    constructor <;> intro h <;> linarith

/-- **Proposition S10.3(3), the law of the largest of `n` uniforms.** Under the law of `n` independent uniforms on
`[0, 1]` (the volume of the unit cube, which is `1`), all of them lie below `1 − t` with chance `(1 − t)^n` (for
`0 ≤ t ≤ 1`; `ofReal` reads a negative length as `0`): the chance that a fresh honest configuration is found against, `1 − F(M)`, exceeds `t` with chance
`(1 − t)^n`. -/
theorem uniform_max_law (t : ℝ) :
    MeasureTheory.volume (Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) 1) = 1 ∧
      MeasureTheory.volume (Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) (1 - t)) =
        ENNReal.ofReal (1 - t) ^ n := by
  constructor
  · rw [Real.volume_pi_Ico]; simp
  · rw [Real.volume_pi_Ico]; simp

end Ranks

/-! ## P. The worked rounds of the least-hazard rule (Section 10 and Table 14.1) -/

section WorkedRoutes

/-- (helper) With `m = n`, `Top_m` is the sum. -/
theorem topSum_all {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) :
    topSum (Fintype.card ι) e = ∑ p, e p := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq (Fintype.card ι) e le_rfl
  rw [← hAe, Finset.eq_univ_of_card A hA]

/-- **Three numbers, the worked rounds (Section 10, `examples/guarantee_routes.py`, part 3).** One party, unit demand,
`m = γ = 1`, `ῑ = 0.4`, `λ = 0.1`, no own hazard: `H_λ(e) = 0.4e + 0.1(1 − e)`, the least plan refuses (`e = 0`), with
`H* = 0.1`, `a* = 0` and `O* = 0.1`. Two parties, `m = 1`, `γ = 1`, `ῑ = 1/2`, shares `1` and `1/5`, own hazards `0`
and `1/2` inside and none outside: the plan `(1, 0)` is least, with `H* = a* = 1/2` and `O* = 1/5`, so
`H* − a* ≠ O*`. -/
theorem worked_three_numbers :
    Rule.LeastPlan 1 1 (4 / 10) (fun _ : Fin 1 => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) ∧
      riskHazard 1 1 (4 / 10) (fun _ : Fin 1 => 1 / 10) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) =
        1 / 10 ∧
      1 * (4 / 10) * topSum 1 (fun _ : Fin 1 => (0 : ℝ)) + ∑ _p : Fin 1, (0 : ℝ) * 0 = 0 ∧
      Rule.LeastPlan 1 1 (1 / 2) ![1, 1 / 5] ![0, 1 / 2] (fun _ => 0) (fun _ => 1) ![1, 0] ∧
      riskHazard 1 1 (1 / 2) ![1, 1 / 5] ![0, 1 / 2] (fun _ => 0) (fun _ => 1) ![1, 0] = 1 / 2 ∧
      1 * (1 / 2) * topSum 1 (![1, 0] : Fin 2 → ℝ) + ∑ p, ![0, 1 / 2] p * ![1, 0] p = 1 / 2 ∧
      topSum 1 (fun p => 1 * ![1, 1 / 5] p * (1 - ![1, 0] p)) +
        ∑ p, ![1, 1 / 5] p * (0 : ℝ) * (1 - ![1, 0] p) = 1 / 5 := by
  have h1 : ∀ e : Fin 1 → ℝ, riskHazard 1 1 (4 / 10) (fun _ : Fin 1 => 1 / 10) (fun _ => 0) (fun _ => 0)
      (fun _ => 1) e = 4 / 10 * e 0 + 1 / 10 * (1 - e 0) := by
    intro e
    simp only [riskHazard, Rule.topSum_one_fin1]
    simp
  have h2 : ∀ e : Fin 2 → ℝ, riskHazard 1 1 (1 / 2) ![1, 1 / 5] ![0, 1 / 2] (fun _ => 0) (fun _ => 1) e =
      max (1 / 2 * e 0 + (1 - e 0)) (1 / 2 * e 1 + 1 / 5 * (1 - e 1)) + 1 / 2 * e 1 := by
    intro e
    simp only [riskHazard, Rule.topSum_one_fin2, Fin.sum_univ_two]
    simp
  have hL : riskHazard 1 1 (1 / 2) ![1, 1 / 5] ![0, 1 / 2] (fun _ => 0) (fun _ => 1) ![1, 0] = 1 / 2 := by
    rw [h2]; norm_num
  refine ⟨⟨fun p => ⟨le_rfl, by norm_num⟩, fun e' he' => ?_⟩, ?_, ?_, ⟨fun p => ?_, fun e' he' => ?_⟩, hL, ?_, ?_⟩
  · rw [h1, h1]; have := (he' 0).1; norm_num; linarith
  · rw [h1]; norm_num
  · simp [topSum_zero]
  · fin_cases p <;> norm_num
  · rw [hL, h2]
    have a : e' 0 ≤ 1 := (he' 0).2
    have b : 0 ≤ e' 1 := (he' 1).1
    have := le_max_left (1 / 2 * e' 0 + (1 - e' 0)) (1 / 2 * e' 1 + 1 / 5 * (1 - e' 1))
    linarith
  · rw [Rule.topSum_one_fin2, Fin.sum_univ_two]; norm_num
  · rw [Rule.topSum_one_fin2, Fin.sum_univ_two]; norm_num

/-- **Table 14.1, term 1: a least plan can refuse a party with no own hazard inside (`examples/guarantee_routes.py`,
part 4).** Demands `(1, 1)`, `m = n = 2`, `γ = 1/10`, `ῑ = 1/5`, outside shares `1` and `1/10`, outside hazards `0` and
`1/100`, no own hazard inside: `H_λ(e) = 111/1000 − (2/25)·e₁ + (9/1000)·e₂` on the box, so `(1, 0)` is the only least
plan; its charge is `1/50`, and the common cap at that allotment, `(1/50)/(2·(1/10)(1/5)) = 1/2`, would serve the
second party `1/2`. -/
theorem least_refuses_zero_own :
    (∀ e : Fin 2 → ℝ, riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] (fun _ => 0) ![0, 1 / 100] (fun _ => 1) e =
        111 / 1000 - 2 / 25 * e 0 + 9 / 1000 * e 1) ∧
      (∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) → e ≠ ![1, 0] →
        riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] (fun _ => 0) ![0, 1 / 100] (fun _ => 1) ![1, 0] <
          riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] (fun _ => 0) ![0, 1 / 100] (fun _ => 1) e) ∧
      (1 / 10 : ℝ) * (1 / 5) * topSum 2 (![1, 0] : Fin 2 → ℝ) + ∑ p : Fin 2, (0 : ℝ) * ![1, 0] p = 1 / 50 ∧
      (1 / 50 : ℝ) / ((1 / 10) * (1 / 5) * 2 + 0) = 1 / 2 := by
  have hT : ∀ v : Fin 2 → ℝ, topSum 2 v = v 0 + v 1 := by
    intro v; have := topSum_all v; simpa [Fintype.card_fin, Fin.sum_univ_two] using this
  have hH : ∀ e : Fin 2 → ℝ, riskHazard 2 (1 / 10) (1 / 5) ![1, 1 / 10] (fun _ => 0) ![0, 1 / 100] (fun _ => 1) e =
      111 / 1000 - 2 / 25 * e 0 + 9 / 1000 * e 1 := by
    intro e
    simp only [riskHazard, hT, Fin.sum_univ_two]
    simp
    ring
  refine ⟨hH, fun e he hne => ?_, ?_, by norm_num⟩
  · rw [hH, hH]
    have a := he 0; have b := he 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_contra hc
    push Not at hc
    have h0 : e 0 = 1 := by linarith [a.2, b.1]
    have h1 : e 1 = 0 := by linarith [a.2, b.1]
    exact hne (funext fun p => by fin_cases p <;> simp [h0, h1])
  · rw [hT, Fin.sum_univ_two]; norm_num

/-- **A breached outside share, the worked round (step 1 of the round; `examples/guarantee_routes.py`, part 6).**
`m = 1`, `γ = ῑ = 1/10`, records `0` and `1/1000`, outside hazards `0` and `1/100`, demands `(1, 1)`, the second share
taken at `1` after its bound fails (the first stays `1/2`): closing (the plan `(1, 0)`) leaves `H_λ = 11/100`, while the
plan `(10/11, 10/11)` has inside charge `1/100`, the allotment fixed, and `H_λ = 1/50`. -/
theorem worked_revert :
    riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1) ![1, 0] = 11 / 100 ∧
      riskHazard 1 (1 / 10) (1 / 10) ![1 / 2, 1] ![0, 1 / 1000] ![0, 1 / 100] (fun _ => 1)
        (fun _ => 10 / 11) = 1 / 50 ∧
      (1 / 10 : ℝ) * (1 / 10) * topSum 1 (fun _ : Fin 2 => (10 / 11 : ℝ)) +
        ∑ p, ![0, 1 / 1000] p * (10 / 11 : ℝ) = 1 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [riskHazard, Rule.topSum_one_fin2, Fin.sum_univ_two]; norm_num
  · simp only [riskHazard, Rule.topSum_one_fin2, Fin.sum_univ_two]; norm_num
  · rw [Rule.topSum_one_fin2, Fin.sum_univ_two]; norm_num

end WorkedRoutes

end

end Veil.Guarantee2
