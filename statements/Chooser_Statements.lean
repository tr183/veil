/-
veil: release 55, Proposition 10.7 for an adversary that chooses its route (Propositions 10.7 and 10.10(a)). STATEMENTS, 22
December 2026.
Every proof here is `sorry`. The proof file `Veil/Chooser.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.TopSum
import Veil.Risk

/-!
# Veil.Chooser: an adversary that chooses its route

In version 4's `H_λ` the plan decides where a unit runs: a unit the adversary is served escapes the checks with chance
`ib`, and a unit it is refused runs outside with chance `lam p`. An adversary that chooses may also decline the service
and take the unit outside. One unit is one try. The parties' own terms are the printed ones.

1. `one_unit_chooses`, `chosen_isGreatest`: a served unit then runs unchecked with chance `max ib (lam p)`, and the
   deliberate term is the most over every part of the service that it declines.
2. `service_never_lowers`: more service never lowers the deliberate term, for any `ib` and `lam`. `planned_can_fall`:
   under the plan's reading it can.
3. `prop_10_7b`, `prop_10_7c`, `prop_10_7c_strict`, `least_plan_refuses`, `least_plan_serves`: 10.7(b) and (c) hold as
   printed. For refusing, the premise `lam p ≤ ib` is not needed: `refuse_all_least`, `withdraw_never_raises`.
4. `refusing_never_riskier`: with outside work exactly as risky as inside and `lam p ≤ 1`, refusing all is a least
   plan. `serving_riskier`: strictly better below share 1. `tie_at_one`: a tie at share 1. `riskier_needs_honest`: if
   refusing all is worse than some plan, some party's refused work is riskier outside than inside.
5. `chooser_common_share`: with one share for all parties the chooser's hazard is the printed one at the escape chance
   `max ib L`. `switch_chooser`, `switch_value`: 10.7(d) under this reading.
6. `least_equal_records`: the least hazard with equal records. `coverage_short_of_switch`, `comparison_depends`: the
   displayed part of 10.10(a) fails. `coverage_lowers_iff`, `coverage_or_checks_low_share`,
   `coverage_or_checks_general`: what holds instead.
7. `worked_table`, `worked_least`: the worked round, for both readings.
8. `topSum_eq`, `plannedHazard_eq`: `topSum` is `Veil.topSum`, and `plannedHazard` is `Veil.riskHazard`, the `H_λ` of
   version 4's own theorems.
-/

open Finset
open scoped BigOperators

namespace Veil.Chooser

variable {ι : Type} [Fintype ι]

/-! ### The sum of the `m` largest entries (from `Veil.TopSum`) -/

/-- The sum of the `m` largest entries (as `Veil.topSum`); `0` when there are fewer than `m` parties. -/
noncomputable def topSum (m : ℕ) (e : ι → ℝ) : ℝ :=
  if h : ((Finset.univ : Finset ι).powersetCard m).Nonempty then
    ((Finset.univ : Finset ι).powersetCard m).sup' h (fun A => ∑ p ∈ A, e p)
  else 0

/-- (helper) From `Veil.TopSum`: for `m > n`, `topSum` is `0`. -/
theorem topSum_of_lt {m : ℕ} (e : ι → ℝ) (hm : Fintype.card ι < m) : topSum m e = 0 := by
  sorry

/-- (helper) From `Veil.TopSum`: every set of `m` parties is within the top sum. -/
theorem le_topSum (m : ℕ) (e : ι → ℝ) (A : Finset ι) (hA : A.card = m) : ∑ p ∈ A, e p ≤ topSum m e := by
  sorry

/-- (helper) From `Veil.TopSum`: for `m ≤ n`, some set of exactly `m` parties holds the top sum. -/
theorem exists_topSum_eq (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    ∃ A : Finset ι, A.card = m ∧ ∑ p ∈ A, e p = topSum m e := by
  sorry

/-- (helper) From `Veil.TopSum`: the top sum rises with every entry. -/
theorem topSum_mono (m : ℕ) (e e' : ι → ℝ) (h : ∀ p, e p ≤ e' p) : topSum m e ≤ topSum m e' := by
  sorry

/-- (helper) From `Veil.TopSum`: with equal entries `θ` and `m ≤ n`, the top sum is `m θ`. -/
theorem topSum_const (m : ℕ) (θ : ℝ) (hm : m ≤ Fintype.card ι) : topSum m (fun _ : ι => θ) = m * θ := by
  sorry

omit [Fintype ι] in
/-- (helper) From `Veil.TopSum`: if `m ≤ S.card`, some `A ⊆ S` with `m` elements has at least the average of `S`. -/
theorem exists_subset_avg [DecidableEq ι] (e : ι → ℝ) (m : ℕ) : ∀ (k : ℕ) (S : Finset ι), S.card = k → m ≤ k →
    ∃ A ⊆ S, A.card = m ∧ (m : ℝ) * ∑ p ∈ S, e p ≤ (S.card : ℝ) * ∑ p ∈ A, e p := by
  sorry

/-- (helper) From `Veil.TopSum`: the top sum is at least `m` times the average. -/
theorem topSum_ge_avg (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * topSum m e := by
  sorry

/-! ### 1. The two readings -/

/-- The deliberate term when the plan decides: a served unit escapes the checks with chance `ib`, a refused one runs
outside with chance `lam p`, and the adversary holds the `m` parties where this is largest. -/
noncomputable def planned (m : ℕ) (g ib : ℝ) (lam D e : ι → ℝ) : ℝ :=
  topSum m fun p => g * (ib * e p + lam p * (D p - e p))

/-- The deliberate term when the adversary chooses: a served unit runs unchecked with chance `max ib (lam p)`. -/
noncomputable def chosen (m : ℕ) (g ib : ℝ) (lam D e : ι → ℝ) : ℝ :=
  topSum m fun p => g * (max ib (lam p) * e p + lam p * (D p - e p))

/-- The parties' own terms, as printed: `u p` per unit served and `uo p` per unit run outside. -/
def own (lam u uo D e : ι → ℝ) : ℝ := ∑ p, (u p * e p + lam p * uo p * (D p - e p))

/-- `H_λ` of Proposition 10.7 (as `Veil.riskHazard`): the plan decides. -/
noncomputable def plannedHazard (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : ℝ :=
  planned m g ib lam D e + own lam u uo D e

/-- The same hazard when the adversary chooses its route. -/
noncomputable def chooserHazard (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : ℝ :=
  chosen m g ib lam D e + own lam u uo D e

/-- **`topSum` is `Veil.topSum`.** -/
theorem topSum_eq (m : ℕ) (e : ι → ℝ) : topSum m e = Veil.topSum m e := by
  sorry

/-- **`plannedHazard` is `Veil.riskHazard`,** the `H_λ` of version 4's own theorems. -/
theorem plannedHazard_eq (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) :
    plannedHazard m g ib lam u uo D e = Veil.riskHazard m g ib lam u uo D e := by
  sorry

/-- **One served unit.** If the adversary takes it outside with chance `a`, it runs unchecked with chance
`(1 − a) ib + a lam`, and the most this can be is `max ib lam`. -/
theorem one_unit_chooses (ib lam : ℝ) :
    IsGreatest {v | ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ v = (1 - a) * ib + a * lam} (max ib lam) := by
  sorry

/-- (helper) One party's entry when the adversary chooses, as a line in its service. -/
theorem entry_eq (g ib l d e : ℝ) :
    g * (max ib l * e + l * (d - e)) = g * (l * d + (max ib l - l) * e) := by
  sorry

/-- (helper) One party's entry never falls with its service. -/
theorem entry_mono (g ib l d e e' : ℝ) (hg : 0 ≤ g) (h : e ≤ e') :
    g * (max ib l * e + l * (d - e)) ≤ g * (max ib l * e' + l * (d - e')) := by
  sorry

/-- **Being served only adds to what an adversary can do.** The deliberate term of a plan `e`, when the adversary
chooses, is the most that the printed term can be over every plan `x ≤ e`: it may decline any part of the service. -/
theorem chosen_isGreatest (m : ℕ) (g ib : ℝ) (lam D e : ι → ℝ) (hg : 0 ≤ g) (he : ∀ p, 0 ≤ e p) :
    IsGreatest {v | ∃ x : ι → ℝ, (∀ p, 0 ≤ x p ∧ x p ≤ e p) ∧ v = planned m g ib lam D x}
      (chosen m g ib lam D e) := by
  sorry

/-! ### 2. Service never lowers the deliberate term -/

/-- **Service never lowers the deliberate term.** If every party is served at least as much under `e'` as under `e`,
the chooser's deliberate term is at least as large. No condition on `ib`, on `lam`, or on the demands. -/
theorem service_never_lowers (m : ℕ) (g ib : ℝ) (lam D e e' : ι → ℝ) (hg : 0 ≤ g) (h : ∀ p, e p ≤ e' p) :
    chosen m g ib lam D e ≤ chosen m g ib lam D e' := by
  sorry

/-- **Under the plan's reading it can.** One party, perfect checks, and an outside that runs every refused unit:
serving lowers the printed deliberate term from `1` to `0`. -/
theorem planned_can_fall : planned 1 1 0 (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 1) = 0 ∧
    planned 1 1 0 (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 0) = 1 := by
  sorry

/-- **The chooser is never the smaller hazard,** at any plan with `0 ≤ e`. -/
theorem planned_le_chooser (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (he : ∀ p, 0 ≤ e p) :
    plannedHazard m g ib lam u uo D e ≤ chooserHazard m g ib lam u uo D e := by
  sorry

/-- **The two readings agree** where every share is at most the escape chance. -/
theorem chooser_eq_planned (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (h : ∀ p, lam p ≤ ib) :
    chooserHazard m g ib lam u uo D e = plannedHazard m g ib lam u uo D e := by
  sorry

/-! ### 3. Proposition 10.7(b) and (c) -/

/-- (helper) The own terms compare party by party. -/
theorem own_le (lam u uo D e e' : ι → ℝ)
    (h : ∀ p, (u p - lam p * uo p) * e p ≤ (u p - lam p * uo p) * e' p) : own lam u uo D e ≤ own lam u uo D e' := by
  sorry

/-- **Refusing all.** If refused work is no riskier outside, `lam p · uo p ≤ u p` for every party, refusing all is
least, whatever the escape chance. The printed premise `lam p ≤ ib` is not needed. -/
theorem refuse_all_least (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hown : ∀ p, lam p * uo p ≤ u p)
    (he : ∀ p, 0 ≤ e p) : chooserHazard m g ib lam u uo D (fun _ => 0) ≤ chooserHazard m g ib lam u uo D e := by
  sorry

/-- **Serving all.** If every share is at least the escape chance and refused work is no less risky outside, serving
all is least. The adversary's entry does not depend on the plan. -/
theorem serve_all_least (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hlam : ∀ p, ib ≤ lam p)
    (hown : ∀ p, u p ≤ lam p * uo p) (heD : ∀ p, e p ≤ D p) :
    chooserHazard m g ib lam u uo D D ≤ chooserHazard m g ib lam u uo D e := by
  sorry

/-- **Proposition 10.7(b), as printed, for a chooser.** -/
theorem prop_10_7b (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g) :
    ((∀ p, ib ≤ lam p) → (∀ p, u p ≤ lam p * uo p) → ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) →
      chooserHazard m g ib lam u uo D D ≤ chooserHazard m g ib lam u uo D e) ∧
    ((∀ p, lam p ≤ ib) → (∀ p, lam p * uo p ≤ u p) → ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) →
      chooserHazard m g ib lam u uo D (fun _ => 0) ≤ chooserHazard m g ib lam u uo D e) := by
  sorry

/-- (helper) Changing one party's service changes the own terms by its own slope. -/
theorem own_update [DecidableEq ι] (lam u uo D e : ι → ℝ) (q : ι) (z : ℝ) :
    own lam u uo D (Function.update e q z) = own lam u uo D e + (u q - lam q * uo q) * (z - e q) := by
  sorry

/-- (helper) At a share at least the escape chance, a party's service does not enter the deliberate term. -/
theorem chosen_update [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam D e : ι → ℝ) (q : ι) (z : ℝ) (h : ib ≤ lam q) :
    chosen m g ib lam D (Function.update e q z) = chosen m g ib lam D e := by
  sorry

/-- (helper) Withdrawing one party's service never raises the deliberate term. -/
theorem chosen_withdraw [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam D e : ι → ℝ) (q : ι) (hg : 0 ≤ g) (he : 0 ≤ e q) :
    chosen m g ib lam D (Function.update e q 0) ≤ chosen m g ib lam D e := by
  sorry

/-- **Withdrawing one party's service** never raises the hazard if its refused work is no riskier outside, whatever its
share, and strictly lowers it if that work is strictly less risky outside and some service is withdrawn. -/
theorem withdraw_never_raises [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι)
    (hg : 0 ≤ g) (he : 0 ≤ e q) (hown : lam q * uo q ≤ u q) :
    chooserHazard m g ib lam u uo D (Function.update e q 0) ≤ chooserHazard m g ib lam u uo D e ∧
      (lam q * uo q < u q → 0 < e q →
        chooserHazard m g ib lam u uo D (Function.update e q 0) < chooserHazard m g ib lam u uo D e) := by
  sorry

/-- **Serving one party in full** changes the hazard by its own slope alone if its share is at least the escape chance.
-/
theorem serve_in_full [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hlam : ib ≤ lam q) (z : ℝ) :
    chooserHazard m g ib lam u uo D (Function.update e q z) =
      chooserHazard m g ib lam u uo D e - (lam q * uo q - u q) * (z - e q) := by
  sorry

/-- **Proposition 10.7(c), as printed, for a chooser:** withdrawing service from `q`, and serving `q` in full. -/
theorem prop_10_7c [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (he : 0 ≤ e q ∧ e q ≤ D q) :
    (lam q ≤ ib → lam q * uo q ≤ u q →
      chooserHazard m g ib lam u uo D (Function.update e q 0) ≤ chooserHazard m g ib lam u uo D e) ∧
    (ib ≤ lam q → u q ≤ lam q * uo q →
      chooserHazard m g ib lam u uo D (Function.update e q (D q)) ≤ chooserHazard m g ib lam u uo D e) := by
  sorry

/-- **Proposition 10.7(c), strict form, for a chooser:** where the second inequality of a pair is strict, a change of
the plan strictly lowers the hazard. -/
theorem prop_10_7c_strict [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (he : 0 ≤ e q ∧ e q ≤ D q) :
    (lam q ≤ ib → lam q * uo q < u q → e q ≠ 0 →
      chooserHazard m g ib lam u uo D (Function.update e q 0) < chooserHazard m g ib lam u uo D e) ∧
    (ib ≤ lam q → u q < lam q * uo q → e q ≠ D q →
      chooserHazard m g ib lam u uo D (Function.update e q (D q)) < chooserHazard m g ib lam u uo D e) := by
  sorry

/-- A least plan for a chooser: `0 ≤ e ≤ D`, with a hazard at most that of every such plan. -/
def LeastPlan (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : Prop :=
  (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧ ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p ∧ e' p ≤ D p) →
    chooserHazard m g ib lam u uo D e ≤ chooserHazard m g ib lam u uo D e'

omit [Fintype ι] in
/-- (helper) A plan with one party's service changed within its demand is a plan. -/
theorem update_mem [DecidableEq ι] (D e : ι → ℝ) (q : ι) (z : ℝ) (he : ∀ p, 0 ≤ e p ∧ e p ≤ D p)
    (hz : 0 ≤ z ∧ z ≤ D q) : ∀ p, 0 ≤ Function.update e q z p ∧ Function.update e q z p ≤ D p := by
  sorry

/-- **Every least plan refuses `q`** if its refused work is strictly less risky outside, whatever its share. -/
theorem least_plan_refuses (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hown : lam q * uo q < u q) (h : LeastPlan m g ib lam u uo D e) : e q = 0 := by
  sorry

/-- **Every least plan serves `q` in full** if its share is at least the escape chance and its refused work is strictly
riskier outside. -/
theorem least_plan_serves (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g) (hlam : ib ≤ lam q)
    (hown : u q < lam q * uo q) (h : LeastPlan m g ib lam u uo D e) : e q = D q := by
  sorry

/-- **Ties.** Where the share is at least the escape chance and the own terms are equal, every service of `q` has the
same hazard, not only some. -/
theorem tie_at_equality [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hlam : ib ≤ lam q)
    (hown : u q = lam q * uo q) (z : ℝ) :
    chooserHazard m g ib lam u uo D (Function.update e q z) = chooserHazard m g ib lam u uo D e := by
  sorry

/-! ### 4. Outside work as risky as inside -/

/-- **Refusing all is never the riskier plan** when a unit's own hazard is the same outside as inside and every share
is at most `1`: it is then a least plan, for any escape chance and any shares. -/
theorem refusing_never_riskier (m : ℕ) (g ib : ℝ) (lam u D e : ι → ℝ) (hg : 0 ≤ g) (hu : ∀ p, 0 ≤ u p)
    (hlam : ∀ p, lam p ≤ 1) (he : ∀ p, 0 ≤ e p) :
    chooserHazard m g ib lam u u D (fun _ => 0) ≤ chooserHazard m g ib lam u u D e := by
  sorry

/-- **It is strictly the safer plan** if some party served has an own hazard and a share below `1`. -/
theorem serving_riskier (m : ℕ) (g ib : ℝ) (lam u D e : ι → ℝ) (hg : 0 ≤ g) (hu : ∀ p, 0 ≤ u p)
    (hlam : ∀ p, lam p ≤ 1) (he : ∀ p, 0 ≤ e p) (q : ι) (hq : 0 < u q) (hq1 : lam q < 1) (heq : 0 < e q) :
    chooserHazard m g ib lam u u D (fun _ => 0) < chooserHazard m g ib lam u u D e := by
  sorry

/-- **A tie at share 1.** With every share `1`, an escape chance at most `1`, and outside work as risky as inside,
every plan has the same hazard. -/
theorem tie_at_one (m : ℕ) (g ib : ℝ) (u D e e' : ι → ℝ) (hib : ib ≤ 1) :
    chooserHazard m g ib (fun _ => 1) u u D e = chooserHazard m g ib (fun _ => 1) u u D e' := by
  sorry

/-- **Only the refused honest work can make refusal the riskier plan.** If refusing all has a larger hazard than some
plan, the refused work of some party is riskier outside than inside. -/
theorem riskier_needs_honest (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (he : ∀ p, 0 ≤ e p)
    (h : chooserHazard m g ib lam u uo D e < chooserHazard m g ib lam u uo D (fun _ => 0)) :
    ∃ p, u p < lam p * uo p := by
  sorry

/-! ### 5. A common share: the switch of 10.7(d) -/

/-- **One rule.** With one share `L` for all parties, the chooser's hazard is the printed one with the escape chance
`max ib L` in place of `ib`. So every printed result for a common share carries over with that change. -/
theorem chooser_common_share (m : ℕ) (g ib L : ℝ) (u uo D e : ι → ℝ) :
    chooserHazard m g ib (fun _ => L) u uo D e = plannedHazard m g (max ib L) (fun _ => L) u uo D e := by
  sorry

/-- (helper) Serving all and refusing all, unit demands and a common share. -/
theorem planned_ends (m : ℕ) (g ib L : ℝ) (u uo : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    plannedHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 1) = m * g * ib + ∑ p, u p ∧
      plannedHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 0) = L * (m * g + ∑ p, uo p) := by
  sorry

/-- **Proposition 10.7(d) for a chooser.** With unit demands and a common share `L`, serving all has the smaller hazard
exactly when `m g · max ib L + U < L (m g + U°)`. -/
theorem switch_chooser (m : ℕ) (g ib L : ℝ) (u uo : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    chooserHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 1) <
        chooserHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 0) ↔
      m * g * max ib L + ∑ p, u p < L * (m * g + ∑ p, uo p) := by
  sorry

/-- **Where the switch is.** With `c = m g` and `U° > 0`, let `s = (c ib + U) / (c + U°)` be the printed switch. If
`s ≤ ib`, the chooser's switch is `s` too. If `s > ib`, it is `U / U°`. -/
theorem switch_value (c ib L U Uo : ℝ) (hc : 0 ≤ c) (hUo : 0 < Uo) :
    ((c * ib + U) / (c + Uo) ≤ ib → (c * max ib L + U < L * (c + Uo) ↔ (c * ib + U) / (c + Uo) < L)) ∧
      (ib < (c * ib + U) / (c + Uo) → (c * max ib L + U < L * (c + Uo) ↔ U / Uo < L)) := by
  sorry

/-! ### 6. Proposition 10.10(a): coverage or checks -/

/-- With equal records `a` inside and `b` outside, `n` parties, unit demands, and a common share `L`: the smaller of
the hazard of serving all and that of refusing all, for a chooser. -/
noncomputable def leastValue (m n : ℕ) (g a b ib L : ℝ) : ℝ :=
  min (m * g * max ib L + n * a) (L * (m * g + n * b))

/-- (helper) Proposition 10.9(c): with equal records the printed hazard is at least the smaller of its two ends. -/
theorem planned_equal_records (m : ℕ) (g ib L a b : ℝ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (he : ∀ p, 0 ≤ e p ∧ e p ≤ 1) :
    min (m * g * ib + Fintype.card ι * a) (L * (m * g + Fintype.card ι * b)) ≤
      plannedHazard m g ib (fun _ => L) (fun _ => a) (fun _ => b) (fun _ => 1) e := by
  sorry

/-- **The least hazard with equal records, for a chooser:** the smaller of serving all and refusing all, over every
plan. -/
theorem least_equal_records (m : ℕ) (g ib L a b : ℝ) (hm : m ≤ Fintype.card ι) :
    IsLeast {v | ∃ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) ∧
      v = chooserHazard m g ib (fun _ => L) (fun _ => a) (fun _ => b) (fun _ => 1) e}
      (leastValue m (Fintype.card ι) g a b ib L) := by
  sorry

/-- **Counterexample to 10.10(a): coverage short of the switch lowers the least hazard.** One party, `γ = 1`, escape
chance `1/2`, no own hazard inside and `4` outside. The printed switch is `1/10`. As coverage takes the share from `1`
to `3/4` and to `1/2`, all above the switch, the chooser's least hazard falls from `1` to `3/4` and to `1/2`. The
printed least hazard stays at `1/2`. -/
theorem coverage_short_of_switch :
    ((1 * 1 * (1 / 2) + 1 * 0 : ℝ) / (1 * 1 + 1 * 4) = 1 / 10) ∧
    (∀ L v : ℝ, (L = 1 ∧ v = 1) ∨ (L = 3 / 4 ∧ v = 3 / 4) ∨ (L = 1 / 2 ∧ v = 1 / 2) →
      IsLeast {v | ∃ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) ∧
        v = chooserHazard 1 1 (1 / 2) (fun _ => L) (fun _ => 0) (fun _ => 4) (fun _ => 1) e} v) ∧
    ∀ L : ℝ, L = 1 ∨ L = 3 / 4 ∨ L = 1 / 2 →
      IsLeast {v | ∃ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) ∧
        v = plannedHazard 1 1 (1 / 2) (fun _ => L) (fun _ => 0) (fun _ => 4) (fun _ => 1) e} (1 / 2) := by
  sorry

/-- **Counterexample to 10.10(a): the comparison depends on both designs.** The same party. V has the share `3/4`,
above the printed switch `1/10`. Against checks `1/2` and a share `4/5` the least hazard of V is the smaller at V's
escape chance `1/2` and the larger at `9/10`; at `9/10` it is the larger against the share `4/5` and the smaller
against the share `1`. So the order moves with V's escape chance and with C's share. -/
theorem comparison_depends :
    leastValue 1 1 1 0 4 (1 / 2) (3 / 4) < leastValue 1 1 1 0 4 (1 / 2) (4 / 5) ∧
    leastValue 1 1 1 0 4 (1 / 2) (4 / 5) < leastValue 1 1 1 0 4 (9 / 10) (3 / 4) ∧
    leastValue 1 1 1 0 4 (9 / 10) (3 / 4) < leastValue 1 1 1 0 4 (1 / 2) 1 := by
  sorry

/-- **10.10(a) corrected, in general.** Let V have the smaller share, `Lv < Lc`. For a chooser V has the smaller least
hazard exactly when V's refusal is below C's service, or V's service is below both of C's plans. -/
theorem coverage_or_checks_general (m n : ℕ) (g a b iv ic Lv Lc : ℝ) (hK : 0 < m * g + n * b) (hL : Lv < Lc) :
    leastValue m n g a b iv Lv < leastValue m n g a b ic Lc ↔
      Lv * (m * g + n * b) < m * g * max ic Lc + n * a ∨
        (m * g * max iv Lv + n * a < m * g * max ic Lc + n * a ∧
          m * g * max iv Lv + n * a < Lc * (m * g + n * b)) := by
  sorry

/-- **10.10(a) corrected: the printed test.** It holds for a chooser when C's share is at most C's escape chance: V,
with `Lv < Lc` and `ic ≤ iv`, is safer exactly when `Lv` is below the switch at `ic`. -/
theorem coverage_or_checks_low_share (m n : ℕ) (g a b iv ic Lv Lc : ℝ) (hg : 0 ≤ g) (hK : 0 < m * g + n * b)
    (hL : Lv < Lc) (hi : ic ≤ iv) (hlow : Lc ≤ ic) :
    leastValue m n g a b iv Lv < leastValue m n g a b ic Lc ↔ Lv < (m * g * ic + n * a) / (m * g + n * b) := by
  sorry

/-- **10.10(a) corrected: when coverage lowers anything.** At a fixed escape chance `ib`, with `m g > 0`, coverage from
the share `Lc` to `Lv < Lc` lowers a chooser's least hazard exactly when `Lv` is below the printed switch, or `Lc` is
above the escape chance. -/
theorem coverage_lowers_iff (m n : ℕ) (g a b ib Lv Lc : ℝ) (hc : 0 < m * g) (hK : 0 < m * g + n * b) (hL : Lv < Lc) :
    leastValue m n g a b ib Lv < leastValue m n g a b ib Lc ↔
      Lv < (m * g * ib + n * a) / (m * g + n * b) ∨ ib < Lc := by
  sorry

/-! ### 7. The worked round -/

/-- **The worked round, two authorizers.** A hundred parties with unit demands and own hazards of `109 / 10^6` in all,
`m = 6`, `γ = 1/1000`, and the escape chance `ib = 1/100 + (99/100)(77/500)²`. (1) Outside work as risky as inside:
serving all beats refusing all above the share `0.0507` when the plan decides, and at no share up to `1` when the
adversary chooses. (2) Every outside model may be misaligned, `u° = u + γ`: above `0.0029` in both readings. (3) At the
share `1/10`, outside as risky as inside, refusing all over serving all is `1.97` when the plan decides and `0.86` when
the adversary chooses. (4) At the share `1`, with `u° = u + γ`, the total of serving all is `3.10 × 10⁻⁴` when the plan
decides and `6109 / 10^6` when the adversary chooses. Serving all is then least: by `worked_least` for a chooser, and
by version 4's `Veil.serve_all_le` for the plan. -/
theorem worked_table (u : ι → ℝ) (ib : ℝ) (hn : Fintype.card ι = 100) (hU : ∑ p, u p = 109 / 10 ^ 6)
    (hib : ib = 1 / 100 + 99 / 100 * (77 / 500) ^ 2) :
    let one : ι → ℝ := fun _ => 1
    let zero : ι → ℝ := fun _ => 0
    let P := fun (L : ℝ) (uo e : ι → ℝ) => plannedHazard 6 (1 / 1000) ib (fun _ => L) u uo one e
    let C := fun (L : ℝ) (uo e : ι → ℝ) => chooserHazard 6 (1 / 1000) ib (fun _ => L) u uo one e
    let uout : ι → ℝ := fun p => u p + 1 / 1000
    (∃ s : ℝ, |s - 507 / 10000| ≤ 1 / 20000 ∧ ∀ L, P L u one < P L u zero ↔ s < L) ∧
    (∀ L ≤ 1, ¬ C L u one < C L u zero) ∧
    (∃ s : ℝ, |s - 29 / 10000| ≤ 1 / 20000 ∧ ∀ L, (P L uout one < P L uout zero ↔ s < L) ∧
      (C L uout one < C L uout zero ↔ s < L)) ∧
    |P (1 / 10) u zero / P (1 / 10) u one - 197 / 100| ≤ 1 / 200 ∧
    |C (1 / 10) u zero / C (1 / 10) u one - 86 / 100| ≤ 1 / 200 ∧
    |P 1 uout one - 310 / 10 ^ 6| ≤ 1 / 200000 ∧ C 1 uout one = 6109 / 10 ^ 6 := by
  sorry

/-- **Row 4 is a least total.** At the share `1`, with an escape chance at most `1` and `u° = u + γ`, no plan has a
smaller hazard than serving all, in the chooser's reading. -/
theorem worked_least (m : ℕ) (g ib : ℝ) (u D e : ι → ℝ) (hg : 0 ≤ g) (hib : ib ≤ 1) (heD : ∀ p, e p ≤ D p) :
    chooserHazard m g ib (fun _ => 1) u (fun p => u p + g) D D ≤
      chooserHazard m g ib (fun _ => 1) u (fun p => u p + g) D e := by
  sorry

end Veil.Chooser
