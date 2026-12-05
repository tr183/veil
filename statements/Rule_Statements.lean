/-
veil: the least-hazard rule at ties, the confidence level, the box of inputs, and round by round against ever (Section 10). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Rule.lean` repeats every definition and statement word for word.
The definitions used are those of the package: `Veil.riskHazard` (Proposition 10.7's worst-case total hazard),
`Veil.hazard` (the round's certified inside hazard `c·Top_m(e) + Σ u_p e_p`), `Veil.Process`, `Reach`, `harmWithin`,
`failWithin`, `harmNext`, `remaining` (Theorem 5.1's model), `Veil.IsAllowance` (Section 5's expected allowances), and
`Veil.Viability.LedgerGame` with `need` (Proposition 5.3).
Four groups. A. Proposition 10.7(c) with strict premises: every least plan refuses the party (or serves it in full).
With weak premises refusal is one least plan among several, and the order among least plans (floor, then total work) may
pick another: two exact cases, an equality and a saturation. A least plan that is best in that order exists. B. The
bound in expectation: the chance of a harm is at most the chance that the certificate fails plus the expected spending,
which is never above Theorem 1's ceiling; the spending realized on one history is not a bound. A level chosen after the
evidence loses coverage, in an exact example; over nested bounds it is covered at the largest level it could have
chosen. The ledger's total and the bound over every route rank two levels in opposite orders, in an exact example. The
least hazard over every route rises with the inputs. C. Two worlds that trade off: the plan that is least at the box's
corner is not the plan least harmful in the worst case over the two worlds; the closed form for two worlds and one
party. D. Where the rounds' hazards do not depend on earlier plans, each round's least is least for the sum and for the
chance over all rounds; where they do, it need not be: a two-round example in Proposition 10.7's form and as a ledger
game of Proposition 5.3; the arithmetic of the repair illustration.
-/
import Veil.Risk
import Veil.Program
import Veil.Continuation
import Veil.Viability

open scoped BigOperators ENNReal NNReal

namespace Veil.Rule

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## A. The rule at ties (Proposition 10.7(c), steps 3 and 4, the least-hazard rule) -/

/-- A plan `e` is served to the level `φ` of the demands `D`: every party gets its demand or `φ`, whichever is smaller.
The floor `F(e)` of the round's program is the largest such `φ`; one plan's floor is at least another's exactly when it
is served to every level the other is. -/
def ServedTo (D e : ι → ℝ) (φ : ℝ) : Prop := ∀ p, min (D p) φ ≤ e p

/-- A least plan of Proposition 10.7's hazard on the demands `D`: a plan `0 ≤ e ≤ D` whose worst-case total hazard
is at most that of every plan `0 ≤ e' ≤ D`. -/
def LeastPlan (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : Prop :=
  (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧
    ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p ∧ e' p ≤ D p) →
      riskHazard m g ib lam u uo D e ≤ riskHazard m g ib lam u uo D e'

/-- **Proposition 10.7(c), strict form: withdrawing.** With `0 ≤ g`, if party `q`'s refused work runs elsewhere with
chance at most the escape chance (`lam q ≤ ib`) and its hazard there is strictly below its own inside
(`lam q·uo q < u q`), then withdrawing a positive service `e q > 0` strictly lowers the worst-case total hazard. -/
theorem exclude_strict (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hlam : lam q ≤ ib) (hown : lam q * uo q < u q) (he : 0 < e q) :
    riskHazard m g ib lam u uo D (Function.update e q 0) < riskHazard m g ib lam u uo D e := by
  sorry

/-- **Proposition 10.7(c), strict form: serving in full.** With `0 ≤ g`, if party `q`'s refused work runs elsewhere
with chance at least the escape chance (`ib ≤ lam q`) and its hazard there is strictly above its own inside
(`u q < lam q·uo q`), then raising a service `e q < D q` to `D q` strictly lowers the worst-case total hazard. -/
theorem include_strict (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hlam : ib ≤ lam q) (hown : u q < lam q * uo q) (he : e q < D q) :
    riskHazard m g ib lam u uo D (Function.update e q (D q)) < riskHazard m g ib lam u uo D e := by
  sorry

/-- **Every least plan refuses the party (Proposition 10.7(c), strict form).** Under the premises of
`exclude_strict`, a least plan serves party `q` nothing. -/
theorem least_refuses (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hlam : lam q ≤ ib) (hown : lam q * uo q < u q) (hleast : LeastPlan m g ib lam u uo D e) : e q = 0 := by
  sorry

/-- **Every least plan serves the party in full (Proposition 10.7(c), strict form).** Under the premises of
`include_strict`, a least plan serves party `q` its whole demand. -/
theorem least_serves_full (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hlam : ib ≤ lam q) (hown : u q < lam q * uo q) (hleast : LeastPlan m g ib lam u uo D e) : e q = D q := by
  sorry

/-- **A least plan exists.** For demands `D ≥ 0` the worst-case total hazard attains its least over the plans
`0 ≤ e ≤ D`. -/
theorem least_exists (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hD : ∀ p, 0 ≤ D p) :
    ∃ e : ι → ℝ, LeastPlan m g ib lam u uo D e := by
  sorry

/-- The equality case's hazard: one party with unit demand, the adversary holding one party (`m = 1`), potency `1/10`,
escape chance `1/5`, chance `1/5` that refused work runs elsewhere, own hazard `1/100` inside and `1/20` elsewhere. Both
weak premises of the exclusion hold with equality: `lam = ib` and `lam·uo = u`. -/
def tieHazard (e : Fin 1 → ℝ) : ℝ :=
  riskHazard 1 (1 / 10) (1 / 5) (fun _ : Fin 1 => (1 / 5 : ℝ)) (fun _ => 1 / 100) (fun _ => 1 / 20) (fun _ => 1) e

/-- **A tie at equality.** In the equality case every plan has worst-case total hazard `3/100`, so refusing and serving
in full are both least. The weak premises of the exclusion hold (`1/5 ≤ 1/5`, `1/5·1/20 ≤ 1/100`). Serving in full is
served to every level; refusing is not served to level `1`. The inside hazard is `3/100` when serving and `0` when
refusing: the tie moves the same hazard between the ledger and the routes outside it. -/
theorem tie_at_equality :
    (∀ e : Fin 1 → ℝ, tieHazard e = 3 / 100) ∧
      ((1 / 5 : ℝ) ≤ 1 / 5 ∧ (1 / 5 : ℝ) * (1 / 20) ≤ 1 / 100) ∧
      (∀ φ : ℝ, ServedTo (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) φ) ∧
      ¬ ServedTo (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) 1 ∧
      hazard 1 (1 / 10 * (1 / 5)) (fun _ : Fin 1 => (1 / 100 : ℝ)) (fun _ => 1) = 3 / 100 ∧
      hazard 1 (1 / 10 * (1 / 5)) (fun _ : Fin 1 => (1 / 100 : ℝ)) (fun _ => 0) = 0 := by
  sorry

/-- The saturation case's hazard: two parties with demands `4` and `1`, the adversary holding one (`m = 1`), potency
`1/10`, escape chance `1/5`; refused work runs elsewhere with chances `1` and `1/10`; own hazards `1/100` and `1/200`
inside, `1/100` and `1/20` elsewhere. For the second party `lam < ib` strictly and `lam·uo = u`. -/
def satHazard (e : Fin 2 → ℝ) : ℝ :=
  riskHazard 1 (1 / 10) (1 / 5) (![1, 1 / 10] : Fin 2 → ℝ) ![1 / 100, 1 / 200] ![1 / 100, 1 / 20] ![4, 1] e

/-- **A tie at saturation (finding 7).** In the saturation case the least worst-case total hazard is `1/8`, attained
both by serving all, `(4, 1)`, and by refusing the second party, `(4, 0)`: the worst case counts the first party, so
the second party's adversarial term does not enter, although `1/10 < 1/5` strictly; its own terms are equal
(`1/10·1/20 ≤ 1/200` holds with equality). Serving all is served to level `1`; refusing the second party is not. -/
theorem tie_at_saturation :
    (∀ e : Fin 2 → ℝ, 0 ≤ e 0 → e 0 ≤ 4 → 0 ≤ e 1 → e 1 ≤ 1 → 1 / 8 ≤ satHazard e) ∧
      satHazard ![4, 1] = 1 / 8 ∧ satHazard ![4, 0] = 1 / 8 ∧
      ((1 / 10 : ℝ) < 1 / 5 ∧ (1 / 10 : ℝ) * (1 / 20) ≤ 1 / 200) ∧
      ServedTo (![4, 1] : Fin 2 → ℝ) ![4, 1] 1 ∧ ¬ ServedTo (![4, 1] : Fin 2 → ℝ) ![4, 0] 1 := by
  sorry

/-- **The plan the round serves exists (the least-hazard rule, the round).** For demands `D ≥ 0` there is a least plan `x`
that is served to every level any least plan is served to (its floor is the largest among least plans), and that has
at least the total work of every least plan served to every level `x` is (the most work at that floor). -/
theorem selection_exists (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hD : ∀ p, 0 ≤ D p) :
    ∃ x : ι → ℝ, LeastPlan m g ib lam u uo D x ∧
      (∀ y : ι → ℝ, LeastPlan m g ib lam u uo D y → ∀ φ : ℝ, ServedTo D y φ → ServedTo D x φ) ∧
      (∀ y : ι → ℝ, LeastPlan m g ib lam u uo D y → (∀ φ : ℝ, ServedTo D x φ → ServedTo D y φ) →
        ∑ p, y p ≤ ∑ p, x p) := by
  sorry

/-! ## B. The bound in expectation, and the confidence level -/

section Spend

variable {α : Type} [Fintype α]

/-- The expected spending over the next `n` rounds from history `h`: the allotment `a h` of the round entered, plus
the expected spending of the `n − 1` rounds after it, counted over the outcomes that bring no harm and keep the
certificate event `G` (an outcome that brings a harm or ends `G` ends the count, as in `Veil.harmBeforeFail`). -/
def spendWhile (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (a : List α → ℝ) : ℕ → List α → ℝ
  | 0, _ => 0
  | n + 1, h => a h + ∑ x, P.law h x *
      (if harm h x then 0 else if G (x :: h) then spendWhile P harm G a n (x :: h) else 0)

/-- **Expected spending is an allowance (Section 5, "Expected allowances").** If the allotment covers the chance of
a harm in the next round at every reachable history where `G` holds, the expected spending is a continuation
allowance in the sense of `Veil.IsAllowance`. -/
theorem spend_is_allowance (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h) :
    IsAllowance P harm G (spendWhile P harm G a) := by
  sorry

/-- **The bound in expectation (the confidence level; the least-hazard rule, the allotment).** Under cover alone, from every
reachable history where `G` holds, the chance of a harm within `n` rounds is at most the chance that `G` fails
within them plus the expected spending over them. -/
theorem expected_spend_bound (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h) :
    ∀ n h, Reach P h → G h = true →
      harmWithin P harm n h ≤ failWithin P G n h + spendWhile P harm G a n h := by
  sorry

/-- **The expected spending is within Theorem 1's ceiling.** Under the premises of `Veil.ledger` (cover and spend),
the expected spending over any number of rounds is at most what remains of the allowance, so the bound in
expectation is never weaker than Theorem 1's. -/
theorem expected_spend_le_remaining (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
    (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h) :
    ∀ n h, Reach P h → G h = true → spendWhile P harm G a n h ≤ remaining L₀ a h := by
  sorry

end Spend

/-- The control's law on three outcomes: `0` and `1` are quiet, `2` is a harm. In the first round the outcome is a
harm with chance 1/100 and each quiet outcome has chance 99/200. After the history `[1]` alone, the next round is a
harm with chance 1/50 and otherwise quiet (`0`). After any other history the round is quiet (`0`) for certain. -/
def twoLaw (h : List (Fin 3)) (x : Fin 3) : ℝ :=
  if h = [] then (if x = 2 then 1 / 100 else 99 / 200)
  else if h = [1] then (if x = 2 then 1 / 50 else if x = 0 then 49 / 50 else 0)
  else (if x = 0 then 1 else 0)

/-- In the control, a round is a harm when its outcome is `2`. -/
def twoHarm (_ : List (Fin 3)) (x : Fin 3) : Bool := decide (x = 2)

/-- The control's allotments: each round's chance of a harm, 1/100 at the start, 1/50 after `[1]`, else 0. -/
def twoAllot (h : List (Fin 3)) : ℝ := if h = [] then 1 / 100 else if h = [1] then 1 / 50 else 0

/-- The control's law is the law of a process. -/
theorem two_process_exists : ∃ P : Process (Fin 3), P.law = twoLaw := by
  sorry

/-- **The spending realized on one history is not a bound (control for finding 4's second remark).** In the control
the allotments cover every round. The chance of a harm within two rounds is 199/10000. On the reachable history
`[0]` the allotments made sum to 1/100, which is less; on the reachable history `[1]` they sum to 3/100. The
expected spending is 199/10000, the chance itself. So the bound holds for the largest sum (Theorem 5.1 with
`L₀ = 3/100`) and for the expected sum (`expected_spend_bound`), and fails for the sum on the history `[0]`. -/
theorem realized_sum_no_bound (P : Process (Fin 3)) (hP : P.law = twoLaw) :
    (∀ h, harmNext P twoHarm h ≤ twoAllot h) ∧
      harmWithin P twoHarm 2 [] = 199 / 10000 ∧
      (Reach P [0] ∧ twoAllot [] + twoAllot [0] = 1 / 100) ∧
      (Reach P [1] ∧ twoAllot [] + twoAllot [1] = 3 / 100) ∧
      spendWhile P twoHarm (fun _ => true) twoAllot 2 [] = 199 / 10000 := by
  sorry

/-- The level example's bound. A draw uniform on `(0, 1]` falls in the hundredth `(x/100, (x+1)/100]`, `x` in
`Fin 100`. The quantity bounded is `1`. The upper bound reported at level `α` is `1` when the draw is above `α`
(`100α ≤ x`) and `0` otherwise, so for `100α` a whole number it is below the truth on the share `α` of the draws. -/
def lvlBound (α : ℚ) (x : Fin 100) : ℚ := if 100 * α ≤ (x.val : ℚ) then 1 else 0

/-- The level chosen after the draw: of `1/100` and `1/20`, the one with the smaller level plus bound (the smaller
level at a tie). -/
def lvlChosen (x : Fin 100) : ℚ :=
  if 1 / 100 + lvlBound (1 / 100) x ≤ 1 / 20 + lvlBound (1 / 20) x then 1 / 100 else 1 / 20

/-- **A level chosen after the evidence loses coverage (finding 4).** The bound at the fixed level `1/100` fails on
1 draw of 100 and at the fixed level `1/20` on 5 of 100. The bound at the level chosen after the draw fails on 5 of
100, while the mean of the level it reports is `29/2500` and the mean of the reported level plus bound is `601/625`,
below the true value `1`. -/
theorem level_after_evidence :
    (Finset.univ.filter fun x : Fin 100 => lvlBound (1 / 100) x < 1).card = 1 ∧
      (Finset.univ.filter fun x : Fin 100 => lvlBound (1 / 20) x < 1).card = 5 ∧
      (Finset.univ.filter fun x : Fin 100 => lvlBound (lvlChosen x) x < 1).card = 5 ∧
      (∑ x : Fin 100, lvlChosen x) / 100 = 29 / 2500 ∧
      (∑ x : Fin 100, (lvlChosen x + lvlBound (lvlChosen x) x)) / 100 = 601 / 625 := by
  sorry

/-- **A chosen level is covered at the largest level it could have chosen.** If the failure events `E a` of the
bounds are nested (a bound that fails at level `a` fails at every larger level) and the level is chosen, by any rule
and after any evidence, from a finite set fixed in advance with largest member `top`, then the chosen bound fails
only where the bound at `top` fails. -/
theorem chosen_level_within_largest {Ω : Type} (E : ℚ → Set Ω) (hnest : ∀ a b : ℚ, a ≤ b → E a ⊆ E b)
    (grid : Finset ℚ) (top : ℚ) (htop : ∀ a ∈ grid, a ≤ top) (choice : Ω → ℚ) (hch : ∀ ω, choice ω ∈ grid) :
    {ω | ω ∈ E (choice ω)} ⊆ E top := by
  sorry

/-- The confidence level's example round: one party with unit demand, `m = 1`, potency `1`, escape chance `3/10`, no own
hazards, and the upper end `l` of the chance that refused work runs elsewhere. Its worst-case total hazard over every
route. -/
def rankHazard (l : ℝ) (e : Fin 1 → ℝ) : ℝ :=
  riskHazard 1 1 (3 / 10) (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) (fun _ => 1) e

/-- The confidence level's example round: the inside hazard of a plan, which is what the ledger is charged. -/
def rankInside (e : Fin 1 → ℝ) : ℝ := hazard 1 (1 * (3 / 10)) (fun _ : Fin 1 => (0 : ℝ)) e

/-- **The ledger's total and the bound over every route rank two levels in opposite orders (finding 20).** At level
`1/100` the upper end is `31/100` and the only least plan serves; at level `1/50` the upper end is `299/1000` and
the only least plan refuses. The ledger's total (inside hazard plus level) is smaller at level `1/50`; the bound
over every route (least hazard plus level) is smaller at level `1/100`. -/
theorem level_ranks_differ :
    (∀ e : Fin 1 → ℝ, 0 ≤ e 0 → e 0 ≤ 1 →
        rankHazard (31 / 100) (fun _ => 1) ≤ rankHazard (31 / 100) e ∧
          (rankHazard (31 / 100) e ≤ rankHazard (31 / 100) (fun _ => 1) → e 0 = 1)) ∧
      (∀ e : Fin 1 → ℝ, 0 ≤ e 0 → e 0 ≤ 1 →
        rankHazard (299 / 1000) (fun _ => 0) ≤ rankHazard (299 / 1000) e ∧
          (rankHazard (299 / 1000) e ≤ rankHazard (299 / 1000) (fun _ => 0) → e 0 = 0)) ∧
      rankInside (fun _ => 0) + 1 / 50 < rankInside (fun _ => 1) + 1 / 100 ∧
      rankHazard (31 / 100) (fun _ => 1) + 1 / 100 < rankHazard (299 / 1000) (fun _ => 0) + 1 / 50 := by
  sorry

/-- **The least hazard over every route rises with the inputs (Proposition 10.7(a), for the level).** If every input
of a second round is at least that of a first (as `Veil.riskHazard_mono` asks), the least worst-case total hazard of
the second is at least that of the first. So the bound over every route, least hazard plus level, falls in its first
term and rises in its second as the level rises. -/
theorem least_hazard_mono (m : ℕ) (g g' ib ib' : ℝ) (lam lam' u u' uo uo' D e e' : ι → ℝ)
    (hg : 0 ≤ g) (hgg : g ≤ g') (hib : 0 ≤ ib) (hibb : ib ≤ ib')
    (hlam : ∀ p, 0 ≤ lam p) (hlaml : ∀ p, lam p ≤ lam' p) (huu : ∀ p, u p ≤ u' p)
    (huo : ∀ p, 0 ≤ uo p) (huouo : ∀ p, uo p ≤ uo' p)
    (he : LeastPlan m g ib lam u uo D e) (he' : LeastPlan m g' ib' lam' u' uo' D e') :
    riskHazard m g ib lam u uo D e ≤ riskHazard m g' ib' lam' u' uo' D e' := by
  sorry

/-- **What a level fixed in advance costs (the confidence level).** With the bound read as `d·ln(6/δ) + δ`, where
`d = G/n > 0` is the exposure one plant's worth of evidence certifies, a level fixed at `x` times the least point `d`
costs `d·(x − 1 − ln x)` more than the least. -/
theorem level_commit_cost (d x : ℝ) (hd : 0 < d) (hx : 0 < x) :
    (d * Real.log (6 / (x * d)) + x * d) - (d * Real.log (6 / d) + d) = d * (x - 1 - Real.log x) := by
  sorry

/-! ## C. The box of inputs is a choice of ambiguity set -/

/-- The coupled example's round: one party with unit demand, `m = 1`, potency `1`, no own hazards, escape chance
`ib` and chance `l` that refused work runs elsewhere. -/
def cplHazard (ib l : ℝ) (e : Fin 1 → ℝ) : ℝ :=
  riskHazard 1 1 ib (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) (fun _ => 1) e

/-- **Two worlds that trade off (finding 16; a control for `Veil.maxmin_corner` without its premise `θ̄ ∈ S`).** The
worlds are `(ib, l) = (4/5, 1/10)` and `(1/10, 9/10)`; the box's upper corner `(4/5, 9/10)` is neither. At the corner
serving all is least, with hazard `4/5`. Over the two worlds serving all has worst case `4/5`; serving `8/15` has
worst case `71/150`, and no plan has less. -/
theorem coupled_worlds :
    (∀ e : Fin 1 → ℝ, 0 ≤ e 0 → e 0 ≤ 1 →
        cplHazard (4 / 5) (9 / 10) (fun _ => 1) ≤ cplHazard (4 / 5) (9 / 10) e) ∧
      cplHazard (4 / 5) (9 / 10) (fun _ => 1) = 4 / 5 ∧
      max (cplHazard (4 / 5) (1 / 10) (fun _ => 1)) (cplHazard (1 / 10) (9 / 10) (fun _ => 1)) = 4 / 5 ∧
      max (cplHazard (4 / 5) (1 / 10) (fun _ => 8 / 15)) (cplHazard (1 / 10) (9 / 10) (fun _ => 8 / 15))
        = 71 / 150 ∧
      (∀ e : Fin 1 → ℝ, 71 / 150 ≤ max (cplHazard (4 / 5) (1 / 10) e) (cplHazard (1 / 10) (9 / 10) e)) := by
  sorry

/-- **Two worlds, one party: the closed form (finding 16).** Let world 1 have escape chance `i1` and outside chance
`l1 ≤ i1` (refusing is safer there), world 2 have `i2 ≤ l2` (serving is safer there), with `i2 ≤ i1`, `l1 ≤ l2` and
`Δ = (i1 − i2) + (l2 − l1) > 0`. Per unit of potency, the hazard of serving the share `e` is `i·e + l·(1 − e)`. The
least worst case over the two worlds is `(i1·l2 − i2·l1)/Δ`, attained at the share `(l2 − l1)/Δ`, which lies in
`[0, 1]` and gives both worlds that hazard. It is at most `min(i1, l2)`, the least hazard at the box's corner
`(i1, l2)`: the box never certifies less than the coupled set does. -/
theorem coupled_minimax (i1 l1 i2 l2 : ℝ) (h1 : l1 ≤ i1) (h2 : i2 ≤ l2) (hi : i2 ≤ i1) (hl : l1 ≤ l2)
    (hΔ : 0 < (i1 - i2) + (l2 - l1)) :
    (∀ e : ℝ, (i1 * l2 - i2 * l1) / ((i1 - i2) + (l2 - l1)) ≤
        max (i1 * e + l1 * (1 - e)) (i2 * e + l2 * (1 - e))) ∧
      (0 ≤ (l2 - l1) / ((i1 - i2) + (l2 - l1)) ∧ (l2 - l1) / ((i1 - i2) + (l2 - l1)) ≤ 1) ∧
      i1 * ((l2 - l1) / ((i1 - i2) + (l2 - l1))) + l1 * (1 - (l2 - l1) / ((i1 - i2) + (l2 - l1)))
        = (i1 * l2 - i2 * l1) / ((i1 - i2) + (l2 - l1)) ∧
      i2 * ((l2 - l1) / ((i1 - i2) + (l2 - l1))) + l2 * (1 - (l2 - l1) / ((i1 - i2) + (l2 - l1)))
        = (i1 * l2 - i2 * l1) / ((i1 - i2) + (l2 - l1)) ∧
      (i1 * l2 - i2 * l1) / ((i1 - i2) + (l2 - l1)) ≤ min i1 l2 := by
  sorry

/-! ## D. Round by round, and ever -/

/-- **Each round's least is least for the sum, where plans do not move later hazards.** Let `h t a` be the hazard of
plan `a` in round `t`, given whatever else happens but not depending on the plans of other rounds. If `gr t` is a
least plan of round `t`, the sum of the rounds' hazards under `gr` is at most that under any sequence of plans. -/
theorem roundwise_least_sum {A : Type} (T : ℕ) (h : Fin T → A → ℝ) (gr f : Fin T → A)
    (hgr : ∀ t a, h t (gr t) ≤ h t a) :
    ∑ t, h t (gr t) ≤ ∑ t, h t (f t) := by
  sorry

/-- **And for the chance over all rounds.** With every hazard in `[0, 1]`, the chance `1 − ∏ (1 − h_t)` of a harm
in some round is, under each round's least plan, at most that under any sequence of plans. -/
theorem roundwise_least_chance {A : Type} (T : ℕ) (h : Fin T → A → ℝ) (gr f : Fin T → A)
    (h0 : ∀ t a, 0 ≤ h t a) (h1 : ∀ t a, h t a ≤ 1) (hgr : ∀ t a, h t (gr t) ≤ h t a) :
    1 - ∏ t, (1 - h t (gr t)) ≤ 1 - ∏ t, (1 - h t (f t)) := by
  sorry

/-- The two-round example's hazard: one party with unit demand, `m = 1`, potency `1/10`, no own hazards, escape
chance `ib` and chance `l` that refused work runs elsewhere. -/
def rndHazard (ib l : ℝ) (e : Fin 1 → ℝ) : ℝ :=
  riskHazard 1 (1 / 10) ib (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) (fun _ => 1) e

/-- **A round's least plan can raise the chance over all rounds (finding 8).** Round one (`ib = 1/10`, `l = 0`): the
least plan refuses, at hazard `0`; serving has hazard `1/100`. The work is a repair of the checks. Round two
(`l = 1/5`): without the repair `ib = 1/5` and every plan has hazard `1/50`; with it `ib = 1/100` and the least plan
serves, at hazard `1/1000`. The chance of a harm in the two rounds is `1099/100000` when the repair is served and
`1/50` when each round takes its own least plan. -/
theorem greedy_not_least :
    (∀ e : Fin 1 → ℝ, 0 ≤ e 0 → e 0 ≤ 1 → rndHazard (1 / 10) 0 (fun _ => 0) ≤ rndHazard (1 / 10) 0 e) ∧
      rndHazard (1 / 10) 0 (fun _ => 0) = 0 ∧ rndHazard (1 / 10) 0 (fun _ => 1) = 1 / 100 ∧
      (∀ e : Fin 1 → ℝ, rndHazard (1 / 5) (1 / 5) e = 1 / 50) ∧
      (∀ e : Fin 1 → ℝ, 0 ≤ e 0 → e 0 ≤ 1 →
        rndHazard (1 / 100) (1 / 5) (fun _ => 1) ≤ rndHazard (1 / 100) (1 / 5) e) ∧
      rndHazard (1 / 100) (1 / 5) (fun _ => 1) = 1 / 1000 ∧
      rndHazard (1 / 10) 0 (fun _ => 1) +
          (1 - rndHazard (1 / 10) 0 (fun _ => 1)) * rndHazard (1 / 100) (1 / 5) (fun _ => 1) = 1099 / 100000 ∧
      rndHazard (1 / 10) 0 (fun _ => 0) +
          (1 - rndHazard (1 / 10) 0 (fun _ => 0)) * rndHazard (1 / 5) (1 / 5) (fun _ => 0) = 1 / 50 := by
  sorry

/-- The two-round example as a ledger game of Proposition 5.3. World states: `0` the start, `1` the checks unrepaired,
`2` the checks repaired, `3` the end. Actions: `false` refuses, `true` serves. From the start, refusing leads to `1`
at hazard `0` and serving leads to `2` at hazard `1/100`; at `1` every action has hazard `1/50`; at `2` serving has
hazard `1/1000` and refusing `1/50`; the end is free. -/
def repairGame : Viability.LedgerGame (Fin 4) Bool where
  acts := fun _ => {false, true}
  next := fun w a => if w = 0 then (if a then {2} else {1}) else {3}
  hazard := fun w a =>
    if w = 0 then (if a then 1 / 100 else 0)
    else if w = 1 then 1 / 50
    else if w = 2 then (if a then 1 / 1000 else 1 / 50)
    else 0

/-- **The least worst-case allowance takes the repair (Propositions 5.2 and 5.3 on finding 8's example).** For two
rounds from the start the least allowance that suffices is `11/1000`. Refusing first, as the round's own least plan
does, needs `1/50`. Serving the repair and then following the round-by-round plan needs no more than that plan does
from the start, which is Proposition 5.4's test for the step. -/
theorem repair_need :
    Viability.need repairGame 2 0 = ((11 / 1000 : ℝ≥0) : ℝ≥0∞) ∧
      (repairGame.hazard 0 false : ℝ≥0∞) + Viability.need repairGame 1 1 = ((1 / 50 : ℝ≥0) : ℝ≥0∞) ∧
      (repairGame.hazard 0 true : ℝ≥0∞) + Viability.need repairGame 1 2 ≤
        (repairGame.hazard 0 false : ℝ≥0∞) + Viability.need repairGame 1 1 := by
  sorry

/-- **When one repair passes Proposition 5.4's test.** The plan in force has hazard `q > 0` in each of `T` rounds. A
repair in the first round adds the share `c` of that round's hazard and multiplies the hazard of each of the `T − 1`
later rounds by `ρ`. The repair followed by the plan in force needs no more than the plan in force exactly when
`c ≤ (T − 1)(1 − ρ)`. -/
theorem repair_pass_iff (q c ρ : ℝ) (T : ℕ) (hq : 0 < q) :
    (1 + c) * q + ((T : ℝ) - 1) * (q * ρ) ≤ (T : ℝ) * q ↔ c ≤ ((T : ℝ) - 1) * (1 - ρ) := by
  sorry

/-- **Repairing every round has a finite sum.** With `0 ≤ ρ < 1`, `q ≥ 0` and `c ≥ 0`, the hazards `(1 + c)·q·ρ^t`
of a regime that repairs in every round sum, over any number of rounds, to at most `(1 + c)·q/(1 − ρ)`. -/
theorem repair_total_le (q c ρ : ℝ) (T : ℕ) (hq : 0 ≤ q) (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ t ∈ Finset.range T, (1 + c) * q * ρ ^ t ≤ (1 + c) * q / (1 - ρ) := by
  sorry

/-- **The illustration's numbers.** With the worked floor `q = 6/100000`, `c = 1/10` and `ρ = 99/100`, repairing
every round sums to at most `33/5000`; one repair passes the test of `repair_pass_iff` for a report of 11 rounds and
fails it for one of 10. -/
theorem repair_numbers :
    (1 + 1 / 10 : ℝ) * (6 / 100000) / (1 - 99 / 100) = 33 / 5000 ∧
      (1 / 10 : ℝ) ≤ ((11 : ℕ) - 1 : ℝ) * (1 - 99 / 100) ∧
      ¬ (1 / 10 : ℝ) ≤ ((10 : ℕ) - 1 : ℝ) * (1 - 99 / 100) := by
  sorry

end

end Veil.Rule
