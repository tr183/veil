/-
veil: release 55, Proposition 10.7 for an adversary that chooses its route (Propositions 10.7 and 10.10(a)). PROOFS, 22
December 2026.
The statements are those of statements/Chooser_Statements.lean, word for word. Helper lemmas carry docstrings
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
  have h : ¬ ((Finset.univ : Finset ι).powersetCard m).Nonempty := by
    rw [Finset.powersetCard_nonempty]; simpa using hm
  rw [topSum, dite_eq_right h]

/-- (helper) From `Veil.TopSum`: every set of `m` parties is within the top sum. -/
theorem le_topSum (m : ℕ) (e : ι → ℝ) (A : Finset ι) (hA : A.card = m) : ∑ p ∈ A, e p ≤ topSum m e := by
  have hA' : A ∈ (Finset.univ : Finset ι).powersetCard m := mem_powersetCard.mpr ⟨subset_univ A, hA⟩
  rw [topSum, dite_eq_left ⟨A, hA'⟩]
  exact le_sup' (fun A => ∑ p ∈ A, e p) hA'

/-- (helper) From `Veil.TopSum`: for `m ≤ n`, some set of exactly `m` parties holds the top sum. -/
theorem exists_topSum_eq (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    ∃ A : Finset ι, A.card = m ∧ ∑ p ∈ A, e p = topSum m e := by
  have h : ((Finset.univ : Finset ι).powersetCard m).Nonempty := powersetCard_nonempty.mpr (by simpa using hm)
  obtain ⟨A, hA, hAe⟩ := exists_mem_eq_sup' h (fun A => ∑ p ∈ A, e p)
  exact ⟨A, (mem_powersetCard.mp hA).2, by rw [topSum, dite_eq_left h, hAe]⟩

/-- (helper) From `Veil.TopSum`: the top sum rises with every entry. -/
theorem topSum_mono (m : ℕ) (e e' : ι → ℝ) (h : ∀ p, e p ≤ e' p) : topSum m e ≤ topSum m e' := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
    rw [← hAe]
    exact (sum_le_sum fun p _ => h p).trans (le_topSum m e' A hA)
  · rw [topSum_of_lt e hm, topSum_of_lt e' hm]

/-- (helper) From `Veil.TopSum`: with equal entries `θ` and `m ≤ n`, the top sum is `m θ`. -/
theorem topSum_const (m : ℕ) (θ : ℝ) (hm : m ≤ Fintype.card ι) : topSum m (fun _ : ι => θ) = m * θ := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (fun _ : ι => θ) hm
  rw [← hAe, sum_const, hA, nsmul_eq_mul]

omit [Fintype ι] in
/-- (helper) From `Veil.TopSum`: if `m ≤ S.card`, some `A ⊆ S` with `m` elements has at least the average of `S`. -/
theorem exists_subset_avg [DecidableEq ι] (e : ι → ℝ) (m : ℕ) : ∀ (k : ℕ) (S : Finset ι), S.card = k → m ≤ k →
    ∃ A ⊆ S, A.card = m ∧ (m : ℝ) * ∑ p ∈ S, e p ≤ (S.card : ℝ) * ∑ p ∈ A, e p := by
  intro k
  induction k with
  | zero =>
    intro S hS hm
    have hm0 : m = 0 := by omega
    exact ⟨∅, empty_subset _, by simp [hm0], by simp [hm0, hS]⟩
  | succ k ih =>
    intro S hS hm
    rcases Nat.lt_or_ge k m with hlt | hge
    · have hmk : m = S.card := by omega
      exact ⟨S, Subset.refl _, hmk.symm, by rw [hmk]⟩
    · have hne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨p, hp, hmin⟩ := exists_min_image S e hne
      have hcard : (S.erase p).card = k := by rw [card_erase_of_mem hp]; omega
      obtain ⟨A, hAS, hAc, hAv⟩ := ih (S.erase p) hcard hge
      refine ⟨A, hAS.trans (erase_subset p S), hAc, ?_⟩
      have hsum : ∑ q ∈ S, e q = e p + ∑ q ∈ S.erase p, e q := (add_sum_erase S e hp).symm
      have hA_ge : (m : ℝ) * e p ≤ ∑ q ∈ A, e q := by
        have h1 : ∑ _q ∈ A, e p ≤ ∑ q ∈ A, e q := sum_le_sum fun q hq => hmin q (mem_of_mem_erase (hAS hq))
        simpa [sum_const, hAc, nsmul_eq_mul] using h1
      rw [hcard] at hAv
      have hSc : (S.card : ℝ) = (k : ℝ) + 1 := by rw [hS]; push_cast; ring
      rw [hsum, hSc]
      nlinarith

/-- (helper) From `Veil.TopSum`: the top sum is at least `m` times the average. -/
theorem topSum_ge_avg (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * topSum m e := by
  classical
  obtain ⟨A, _, hAc, hAv⟩ := exists_subset_avg e m _ Finset.univ rfl (by simpa using hm)
  calc (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * ∑ p ∈ A, e p := by simpa using hAv
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_topSum m e A hAc) (Nat.cast_nonneg _)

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
  rfl

/-- **`plannedHazard` is `Veil.riskHazard`,** the `H_λ` of version 4's own theorems. -/
theorem plannedHazard_eq (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) :
    plannedHazard m g ib lam u uo D e = Veil.riskHazard m g ib lam u uo D e := by
  rfl

/-- **One served unit.** If the adversary takes it outside with chance `a`, it runs unchecked with chance
`(1 − a) ib + a lam`, and the most this can be is `max ib lam`. -/
theorem one_unit_chooses (ib lam : ℝ) :
    IsGreatest {v | ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ v = (1 - a) * ib + a * lam} (max ib lam) := by
  constructor
  · rcases le_total ib lam with h | h
    · exact ⟨1, zero_le_one, le_rfl, by rw [max_eq_right h]; ring⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [max_eq_left h]; ring⟩
  · rintro v ⟨a, h0, h1, rfl⟩
    have h2 := mul_le_mul_of_nonneg_left (le_max_left ib lam) (sub_nonneg.2 h1)
    have h3 := mul_le_mul_of_nonneg_left (le_max_right ib lam) h0
    linarith

/-- (helper) One party's entry when the adversary chooses, as a line in its service. -/
theorem entry_eq (g ib l d e : ℝ) :
    g * (max ib l * e + l * (d - e)) = g * (l * d + (max ib l - l) * e) := by ring

/-- (helper) One party's entry never falls with its service. -/
theorem entry_mono (g ib l d e e' : ℝ) (hg : 0 ≤ g) (h : e ≤ e') :
    g * (max ib l * e + l * (d - e)) ≤ g * (max ib l * e' + l * (d - e')) := by
  rw [entry_eq, entry_eq]
  have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 (le_max_right ib l))
  exact mul_le_mul_of_nonneg_left (by linarith) hg

/-- **Being served only adds to what an adversary can do.** The deliberate term of a plan `e`, when the adversary
chooses, is the most that the printed term can be over every plan `x ≤ e`: it may decline any part of the service. -/
theorem chosen_isGreatest (m : ℕ) (g ib : ℝ) (lam D e : ι → ℝ) (hg : 0 ≤ g) (he : ∀ p, 0 ≤ e p) :
    IsGreatest {v | ∃ x : ι → ℝ, (∀ p, 0 ≤ x p ∧ x p ≤ e p) ∧ v = planned m g ib lam D x}
      (chosen m g ib lam D e) := by
  constructor
  · refine ⟨fun p => if lam p ≤ ib then e p else 0, fun p => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact ⟨he p, le_rfl⟩
      · exact ⟨le_rfl, he p⟩
    · unfold chosen planned
      congr 1
      funext p
      dsimp only
      split_ifs with h
      · rw [max_eq_left h]
      · rw [max_eq_right (not_le.1 h).le]; ring
  · rintro v ⟨x, hx, rfl⟩
    refine topSum_mono m _ _ fun p => ?_
    have h1 := mul_le_mul_of_nonneg_right (le_max_left ib (lam p)) (hx p).1
    exact (mul_le_mul_of_nonneg_left (add_le_add_left h1 _) hg).trans (entry_mono g ib (lam p) (D p) _ _ hg (hx p).2)

/-! ### 2. Service never lowers the deliberate term -/

/-- **Service never lowers the deliberate term.** If every party is served at least as much under `e'` as under `e`,
the chooser's deliberate term is at least as large. No condition on `ib`, on `lam`, or on the demands. -/
theorem service_never_lowers (m : ℕ) (g ib : ℝ) (lam D e e' : ι → ℝ) (hg : 0 ≤ g) (h : ∀ p, e p ≤ e' p) :
    chosen m g ib lam D e ≤ chosen m g ib lam D e' := by
  exact topSum_mono m _ _ fun p => entry_mono g ib (lam p) (D p) _ _ hg (h p)

/-- **Under the plan's reading it can.** One party, perfect checks, and an outside that runs every refused unit:
serving lowers the printed deliberate term from `1` to `0`. -/
theorem planned_can_fall : planned 1 1 0 (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 1) = 0 ∧
    planned 1 1 0 (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 0) = 1 := by
  have hc : (1 : ℕ) ≤ Fintype.card (Fin 1) := by simp
  constructor <;> unfold planned <;> rw [topSum_const 1 _ hc] <;> norm_num

/-- **The chooser is never the smaller hazard,** at any plan with `0 ≤ e`. -/
theorem planned_le_chooser (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (he : ∀ p, 0 ≤ e p) :
    plannedHazard m g ib lam u uo D e ≤ chooserHazard m g ib lam u uo D e := by
  exact add_le_add_left ((chosen_isGreatest m g ib lam D e hg he).2 ⟨e, fun p => ⟨he p, le_rfl⟩, rfl⟩) _

/-- **The two readings agree** where every share is at most the escape chance. -/
theorem chooser_eq_planned (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (h : ∀ p, lam p ≤ ib) :
    chooserHazard m g ib lam u uo D e = plannedHazard m g ib lam u uo D e := by
  unfold chooserHazard plannedHazard chosen planned
  simp only [max_eq_left (h _)]

/-! ### 3. Proposition 10.7(b) and (c) -/

/-- (helper) The own terms compare party by party. -/
theorem own_le (lam u uo D e e' : ι → ℝ)
    (h : ∀ p, (u p - lam p * uo p) * e p ≤ (u p - lam p * uo p) * e' p) : own lam u uo D e ≤ own lam u uo D e' := by
  exact sum_le_sum fun p _ => by linarith [h p]

/-- **Refusing all.** If refused work is no riskier outside, `lam p · uo p ≤ u p` for every party, refusing all is
least, whatever the escape chance. The printed premise `lam p ≤ ib` is not needed. -/
theorem refuse_all_least (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hown : ∀ p, lam p * uo p ≤ u p)
    (he : ∀ p, 0 ≤ e p) : chooserHazard m g ib lam u uo D (fun _ => 0) ≤ chooserHazard m g ib lam u uo D e := by
  exact add_le_add (service_never_lowers m g ib lam D _ _ hg he)
    (own_le lam u uo D _ _ fun p => mul_le_mul_of_nonneg_left (he p) (sub_nonneg.2 (hown p)))

/-- **Serving all.** If every share is at least the escape chance and refused work is no less risky outside, serving
all is least. The adversary's entry does not depend on the plan. -/
theorem serve_all_least (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hlam : ∀ p, ib ≤ lam p)
    (hown : ∀ p, u p ≤ lam p * uo p) (heD : ∀ p, e p ≤ D p) :
    chooserHazard m g ib lam u uo D D ≤ chooserHazard m g ib lam u uo D e := by
  have h1 : chosen m g ib lam D D = chosen m g ib lam D e := by
    unfold chosen
    congr 1
    funext p
    rw [max_eq_right (hlam p)]
    ring
  unfold chooserHazard
  rw [h1]
  exact add_le_add_right (own_le lam u uo D _ _ fun p => by
    linarith [mul_nonneg (sub_nonneg.2 (hown p)) (sub_nonneg.2 (heD p))]) _

/-- **Proposition 10.7(b), as printed, for a chooser.** -/
theorem prop_10_7b (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g) :
    ((∀ p, ib ≤ lam p) → (∀ p, u p ≤ lam p * uo p) → ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) →
      chooserHazard m g ib lam u uo D D ≤ chooserHazard m g ib lam u uo D e) ∧
    ((∀ p, lam p ≤ ib) → (∀ p, lam p * uo p ≤ u p) → ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) →
      chooserHazard m g ib lam u uo D (fun _ => 0) ≤ chooserHazard m g ib lam u uo D e) := by
  exact ⟨fun h1 h2 e he => serve_all_least m g ib lam u uo D e h1 h2 fun p => (he p).2,
    fun _ h2 e he => refuse_all_least m g ib lam u uo D e hg h2 fun p => (he p).1⟩

/-- (helper) Changing one party's service changes the own terms by its own slope. -/
theorem own_update [DecidableEq ι] (lam u uo D e : ι → ℝ) (q : ι) (z : ℝ) :
    own lam u uo D (Function.update e q z) = own lam u uo D e + (u q - lam q * uo q) * (z - e q) := by
  unfold own
  rw [← add_sum_erase univ _ (mem_univ q), ← add_sum_erase univ (fun p => u p * e p + lam p * uo p * (D p - e p))
    (mem_univ q), Function.update_self,
    sum_congr rfl fun p hp => by rw [Function.update_of_ne (ne_of_mem_erase hp)]]
  ring

/-- (helper) At a share at least the escape chance, a party's service does not enter the deliberate term. -/
theorem chosen_update [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam D e : ι → ℝ) (q : ι) (z : ℝ) (h : ib ≤ lam q) :
    chosen m g ib lam D (Function.update e q z) = chosen m g ib lam D e := by
  unfold chosen
  congr 1
  funext p
  by_cases hp : p = q
  · subst hp
    rw [Function.update_self, max_eq_right h]
    ring
  · rw [Function.update_of_ne hp]

/-- (helper) Withdrawing one party's service never raises the deliberate term. -/
theorem chosen_withdraw [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam D e : ι → ℝ) (q : ι) (hg : 0 ≤ g) (he : 0 ≤ e q) :
    chosen m g ib lam D (Function.update e q 0) ≤ chosen m g ib lam D e := by
  exact service_never_lowers m g ib lam D _ _ hg fun p => by
    by_cases hp : p = q
    · subst hp; rwa [Function.update_self]
    · rw [Function.update_of_ne hp]

/-- **Withdrawing one party's service** never raises the hazard if its refused work is no riskier outside, whatever its
share, and strictly lowers it if that work is strictly less risky outside and some service is withdrawn. -/
theorem withdraw_never_raises [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι)
    (hg : 0 ≤ g) (he : 0 ≤ e q) (hown : lam q * uo q ≤ u q) :
    chooserHazard m g ib lam u uo D (Function.update e q 0) ≤ chooserHazard m g ib lam u uo D e ∧
      (lam q * uo q < u q → 0 < e q →
        chooserHazard m g ib lam u uo D (Function.update e q 0) < chooserHazard m g ib lam u uo D e) := by
  have h1 := chosen_withdraw m g ib lam D e q hg he
  unfold chooserHazard
  rw [own_update]
  refine ⟨?_, fun h2 h3 => ?_⟩
  · linarith [mul_nonneg (sub_nonneg.2 hown) he]
  · linarith [mul_pos (sub_pos.2 h2) h3]

/-- **Serving one party in full** changes the hazard by its own slope alone if its share is at least the escape chance.
-/
theorem serve_in_full [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hlam : ib ≤ lam q) (z : ℝ) :
    chooserHazard m g ib lam u uo D (Function.update e q z) =
      chooserHazard m g ib lam u uo D e - (lam q * uo q - u q) * (z - e q) := by
  unfold chooserHazard
  rw [own_update, chosen_update m g ib lam D e q z hlam]
  ring

/-- **Proposition 10.7(c), as printed, for a chooser:** withdrawing service from `q`, and serving `q` in full. -/
theorem prop_10_7c [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (he : 0 ≤ e q ∧ e q ≤ D q) :
    (lam q ≤ ib → lam q * uo q ≤ u q →
      chooserHazard m g ib lam u uo D (Function.update e q 0) ≤ chooserHazard m g ib lam u uo D e) ∧
    (ib ≤ lam q → u q ≤ lam q * uo q →
      chooserHazard m g ib lam u uo D (Function.update e q (D q)) ≤ chooserHazard m g ib lam u uo D e) := by
  refine ⟨fun _ h => (withdraw_never_raises m g ib lam u uo D e q hg he.1 h).1, fun h1 h2 => ?_⟩
  rw [serve_in_full m g ib lam u uo D e q h1]
  linarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 he.2)]

/-- **Proposition 10.7(c), strict form, for a chooser:** where the second inequality of a pair is strict, a change of
the plan strictly lowers the hazard. -/
theorem prop_10_7c_strict [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (he : 0 ≤ e q ∧ e q ≤ D q) :
    (lam q ≤ ib → lam q * uo q < u q → e q ≠ 0 →
      chooserHazard m g ib lam u uo D (Function.update e q 0) < chooserHazard m g ib lam u uo D e) ∧
    (ib ≤ lam q → u q < lam q * uo q → e q ≠ D q →
      chooserHazard m g ib lam u uo D (Function.update e q (D q)) < chooserHazard m g ib lam u uo D e) := by
  refine ⟨fun _ h h0 => (withdraw_never_raises m g ib lam u uo D e q hg he.1 h.le).2 h (lt_of_le_of_ne he.1 h0.symm),
    fun h1 h2 h0 => ?_⟩
  rw [serve_in_full m g ib lam u uo D e q h1]
  linarith [mul_pos (sub_pos.2 h2) (sub_pos.2 (lt_of_le_of_ne he.2 h0))]

/-- A least plan for a chooser: `0 ≤ e ≤ D`, with a hazard at most that of every such plan. -/
def LeastPlan (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : Prop :=
  (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧ ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p ∧ e' p ≤ D p) →
    chooserHazard m g ib lam u uo D e ≤ chooserHazard m g ib lam u uo D e'

omit [Fintype ι] in
/-- (helper) A plan with one party's service changed within its demand is a plan. -/
theorem update_mem [DecidableEq ι] (D e : ι → ℝ) (q : ι) (z : ℝ) (he : ∀ p, 0 ≤ e p ∧ e p ≤ D p)
    (hz : 0 ≤ z ∧ z ≤ D q) : ∀ p, 0 ≤ Function.update e q z p ∧ Function.update e q z p ≤ D p := by
  intro p
  by_cases hp : p = q
  · subst hp; rwa [Function.update_self]
  · rw [Function.update_of_ne hp]; exact he p

/-- **Every least plan refuses `q`** if its refused work is strictly less risky outside, whatever its share. -/
theorem least_plan_refuses (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hown : lam q * uo q < u q) (h : LeastPlan m g ib lam u uo D e) : e q = 0 := by
  classical
  by_contra h0
  have h1 := h.2 _ (update_mem D e q 0 h.1 ⟨le_rfl, (h.1 q).1.trans (h.1 q).2⟩)
  exact absurd ((withdraw_never_raises m g ib lam u uo D e q hg (h.1 q).1 hown.le).2 hown
    (lt_of_le_of_ne (h.1 q).1 (Ne.symm h0))) (not_lt.2 h1)

/-- **Every least plan serves `q` in full** if its share is at least the escape chance and its refused work is strictly
riskier outside. -/
theorem least_plan_serves (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g) (hlam : ib ≤ lam q)
    (hown : u q < lam q * uo q) (h : LeastPlan m g ib lam u uo D e) : e q = D q := by
  classical
  by_contra h0
  have h1 := h.2 _ (update_mem D e q (D q) h.1 ⟨(h.1 q).1.trans (h.1 q).2, le_rfl⟩)
  exact absurd ((prop_10_7c_strict m g ib lam u uo D e q hg (h.1 q)).2 hlam hown h0) (not_lt.2 h1)

/-- **Ties.** Where the share is at least the escape chance and the own terms are equal, every service of `q` has the
same hazard, not only some. -/
theorem tie_at_equality [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hlam : ib ≤ lam q)
    (hown : u q = lam q * uo q) (z : ℝ) :
    chooserHazard m g ib lam u uo D (Function.update e q z) = chooserHazard m g ib lam u uo D e := by
  rw [serve_in_full m g ib lam u uo D e q hlam, hown]
  ring

/-! ### 4. Outside work as risky as inside -/

/-- **Refusing all is never the riskier plan** when a unit's own hazard is the same outside as inside and every share
is at most `1`: it is then a least plan, for any escape chance and any shares. -/
theorem refusing_never_riskier (m : ℕ) (g ib : ℝ) (lam u D e : ι → ℝ) (hg : 0 ≤ g) (hu : ∀ p, 0 ≤ u p)
    (hlam : ∀ p, lam p ≤ 1) (he : ∀ p, 0 ≤ e p) :
    chooserHazard m g ib lam u u D (fun _ => 0) ≤ chooserHazard m g ib lam u u D e := by
  exact refuse_all_least m g ib lam u u D e hg (fun p => mul_le_of_le_one_left (hu p) (hlam p)) he

/-- **It is strictly the safer plan** if some party served has an own hazard and a share below `1`. -/
theorem serving_riskier (m : ℕ) (g ib : ℝ) (lam u D e : ι → ℝ) (hg : 0 ≤ g) (hu : ∀ p, 0 ≤ u p)
    (hlam : ∀ p, lam p ≤ 1) (he : ∀ p, 0 ≤ e p) (q : ι) (hq : 0 < u q) (hq1 : lam q < 1) (heq : 0 < e q) :
    chooserHazard m g ib lam u u D (fun _ => 0) < chooserHazard m g ib lam u u D e := by
  have h1 := service_never_lowers m g ib lam D (fun _ => 0) e hg he
  have h2 : own lam u u D (fun _ => 0) < own lam u u D e := by
    refine sum_lt_sum (fun p _ => ?_) ⟨q, mem_univ q, ?_⟩
    · linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hlam p)) (hu p)) (he p)]
    · linarith [mul_pos (mul_pos (sub_pos.2 hq1) hq) heq]
  unfold chooserHazard
  linarith

/-- **A tie at share 1.** With every share `1`, an escape chance at most `1`, and outside work as risky as inside,
every plan has the same hazard. -/
theorem tie_at_one (m : ℕ) (g ib : ℝ) (u D e e' : ι → ℝ) (hib : ib ≤ 1) :
    chooserHazard m g ib (fun _ => 1) u u D e = chooserHazard m g ib (fun _ => 1) u u D e' := by
  unfold chooserHazard chosen own
  simp only [max_eq_right hib]
  congr 1
  · congr 1
    funext p
    ring
  · exact sum_congr rfl fun p _ => by ring

/-- **Only the refused honest work can make refusal the riskier plan.** If refusing all has a larger hazard than some
plan, the refused work of some party is riskier outside than inside. -/
theorem riskier_needs_honest (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (he : ∀ p, 0 ≤ e p)
    (h : chooserHazard m g ib lam u uo D e < chooserHazard m g ib lam u uo D (fun _ => 0)) :
    ∃ p, u p < lam p * uo p := by
  by_contra hcon
  push Not at hcon
  exact absurd (refuse_all_least m g ib lam u uo D e hg hcon he) (not_le.2 h)

/-! ### 5. A common share: the switch of 10.7(d) -/

/-- **One rule.** With one share `L` for all parties, the chooser's hazard is the printed one with the escape chance
`max ib L` in place of `ib`. So every printed result for a common share carries over with that change. -/
theorem chooser_common_share (m : ℕ) (g ib L : ℝ) (u uo D e : ι → ℝ) :
    chooserHazard m g ib (fun _ => L) u uo D e = plannedHazard m g (max ib L) (fun _ => L) u uo D e := by
  exact rfl

/-- (helper) Serving all and refusing all, unit demands and a common share. -/
theorem planned_ends (m : ℕ) (g ib L : ℝ) (u uo : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    plannedHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 1) = m * g * ib + ∑ p, u p ∧
      plannedHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 0) = L * (m * g + ∑ p, uo p) := by
  unfold plannedHazard planned own
  rw [topSum_const m _ hm, topSum_const m _ hm]
  constructor
  · rw [sum_congr rfl fun p _ => show u p * 1 + L * uo p * (1 - 1) = u p by ring]
    ring
  · rw [sum_congr rfl fun p _ => show u p * 0 + L * uo p * (1 - 0) = L * uo p by ring, ← mul_sum]
    ring

/-- **Proposition 10.7(d) for a chooser.** With unit demands and a common share `L`, serving all has the smaller hazard
exactly when `m g · max ib L + U < L (m g + U°)`. -/
theorem switch_chooser (m : ℕ) (g ib L : ℝ) (u uo : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    chooserHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 1) <
        chooserHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 0) ↔
      m * g * max ib L + ∑ p, u p < L * (m * g + ∑ p, uo p) := by
  rw [chooser_common_share, chooser_common_share, (planned_ends m g _ L u uo hm).1, (planned_ends m g _ L u uo hm).2]

/-- **Where the switch is.** With `c = m g` and `U° > 0`, let `s = (c ib + U) / (c + U°)` be the printed switch. If
`s ≤ ib`, the chooser's switch is `s` too. If `s > ib`, it is `U / U°`. -/
theorem switch_value (c ib L U Uo : ℝ) (hc : 0 ≤ c) (hUo : 0 < Uo) :
    ((c * ib + U) / (c + Uo) ≤ ib → (c * max ib L + U < L * (c + Uo) ↔ (c * ib + U) / (c + Uo) < L)) ∧
      (ib < (c * ib + U) / (c + Uo) → (c * max ib L + U < L * (c + Uo) ↔ U / Uo < L)) := by
  have hK : 0 < c + Uo := by linarith
  constructor
  · intro h
    rw [div_le_iff₀ hK] at h
    rw [div_lt_iff₀ hK]
    have h1 : U ≤ ib * Uo := by linarith
    rcases le_total L ib with h2 | h2
    · rw [max_eq_left h2]
    · rw [max_eq_right h2]
      constructor
      · intro h3; linarith [mul_le_mul_of_nonneg_left h2 hc]
      · intro h3
        rcases eq_or_lt_of_le h2 with h4 | h4
        · rw [← h4] at h3 ⊢; exact h3
        · linarith [mul_lt_mul_of_pos_right h4 hUo]
  · intro h
    rw [lt_div_iff₀ hK] at h
    rw [div_lt_iff₀ hUo]
    have h1 : ib * Uo < U := by linarith
    rcases le_total L ib with h2 | h2
    · rw [max_eq_left h2]
      have h3 := mul_le_mul_of_nonneg_left h2 hc
      have h4 := mul_le_mul_of_nonneg_right h2 hUo.le
      constructor <;> intro h5 <;> linarith
    · rw [max_eq_right h2]
      constructor <;> intro h5 <;> linarith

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
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · have hm0 : m = 0 := by omega
    have h1 := planned_ends (ι := ι) m g ib L (fun _ => a) (fun _ => b) hm
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
    have h2 : e = fun _ => 1 := funext fun p => isEmptyElim p
    rw [h2, h1.1, hm0, hn]
    simp
  · have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    have h1 := topSum_ge_avg m (fun p => g * (ib * e p + L * (1 - e p))) hm
    set S := ∑ p, e p with hS
    have hS0 : 0 ≤ S := sum_nonneg fun p _ => (he p).1
    have hSn : S ≤ Fintype.card ι := by
      calc S ≤ ∑ _p : ι, (1 : ℝ) := sum_le_sum fun p _ => (he p).2
        _ = Fintype.card ι := by simp
    have h2 : ∑ p, g * (ib * e p + L * (1 - e p)) = g * (ib * S + L * (Fintype.card ι - S)) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, hS]
      simp
    have h3 : own (fun _ => L) (fun _ => a) (fun _ => b) (fun _ => 1) e = a * S + L * b * (Fintype.card ι - S) := by
      unfold own
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, hS]
      simp
    rw [h2] at h1
    unfold plannedHazard planned
    rw [h3]
    set T := topSum m fun p => g * (ib * e p + L * (1 - e p))
    set A := (m : ℝ) * g * ib + Fintype.card ι * a
    set R := L * ((m : ℝ) * g + Fintype.card ι * b)
    have h4 := mul_le_mul_of_nonneg_left (min_le_left A R) hS0
    have h5 := mul_le_mul_of_nonneg_left (min_le_right A R) (sub_nonneg.2 hSn)
    have h6 : (Fintype.card ι : ℝ) * min A R ≤ Fintype.card ι * (T + (a * S + L * b * (Fintype.card ι - S))) := by
      have h7 : S * A + (Fintype.card ι - S) * R = m * (g * (ib * S + L * (Fintype.card ι - S))) +
          Fintype.card ι * (a * S + L * b * (Fintype.card ι - S)) := by simp only [A, R]; ring
      linarith
    exact le_of_mul_le_mul_left h6 hn'

/-- **The least hazard with equal records, for a chooser:** the smaller of serving all and refusing all, over every
plan. -/
theorem least_equal_records (m : ℕ) (g ib L a b : ℝ) (hm : m ≤ Fintype.card ι) :
    IsLeast {v | ∃ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ 1) ∧
      v = chooserHazard m g ib (fun _ => L) (fun _ => a) (fun _ => b) (fun _ => 1) e}
      (leastValue m (Fintype.card ι) g a b ib L) := by
  have h1 := planned_ends (ι := ι) m g (max ib L) L (fun _ => a) (fun _ => b) hm
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  constructor
  · unfold leastValue
    rcases min_choice ((m : ℝ) * g * max ib L + Fintype.card ι * a) (L * (m * g + Fintype.card ι * b)) with h | h
    · exact ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, by rw [h, chooser_common_share, h1.1]⟩
    · exact ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by rw [h, chooser_common_share, h1.2]⟩
  · rintro v ⟨e, he, rfl⟩
    exact planned_equal_records m g (max ib L) L a b e hm he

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
  have hc : (1 : ℕ) ≤ Fintype.card (Fin 1) := by simp
  refine ⟨by norm_num, fun L v h => ?_, fun L h => ?_⟩
  · have h1 := least_equal_records (ι := Fin 1) 1 1 (1 / 2) L 0 4 hc
    have h2 : leastValue 1 (Fintype.card (Fin 1)) 1 0 4 (1 / 2) L = v := by
      unfold leastValue
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [max_def, min_def]
    rwa [h2] at h1
  · constructor
    · refine ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [(planned_ends (ι := Fin 1) 1 1 (1 / 2) L (fun _ => 0) (fun _ => 4) hc).1]
      norm_num
    · rintro v ⟨e, he, rfl⟩
      refine le_trans ?_ (planned_equal_records (ι := Fin 1) 1 1 (1 / 2) L 0 4 e hc he)
      rcases h with rfl | rfl | rfl <;> norm_num [min_def]

/-- **Counterexample to 10.10(a): the comparison depends on both designs.** The same party. V has the share `3/4`,
above the printed switch `1/10`. Against checks `1/2` and a share `4/5` the least hazard of V is the smaller at V's
escape chance `1/2` and the larger at `9/10`; at `9/10` it is the larger against the share `4/5` and the smaller
against the share `1`. So the order moves with V's escape chance and with C's share. -/
theorem comparison_depends :
    leastValue 1 1 1 0 4 (1 / 2) (3 / 4) < leastValue 1 1 1 0 4 (1 / 2) (4 / 5) ∧
    leastValue 1 1 1 0 4 (1 / 2) (4 / 5) < leastValue 1 1 1 0 4 (9 / 10) (3 / 4) ∧
    leastValue 1 1 1 0 4 (9 / 10) (3 / 4) < leastValue 1 1 1 0 4 (1 / 2) 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold leastValue <;> norm_num [max_def, min_def]

/-- **10.10(a) corrected, in general.** Let V have the smaller share, `Lv < Lc`. For a chooser V has the smaller least
hazard exactly when V's refusal is below C's service, or V's service is below both of C's plans. -/
theorem coverage_or_checks_general (m n : ℕ) (g a b iv ic Lv Lc : ℝ) (hK : 0 < m * g + n * b) (hL : Lv < Lc) :
    leastValue m n g a b iv Lv < leastValue m n g a b ic Lc ↔
      Lv * (m * g + n * b) < m * g * max ic Lc + n * a ∨
        (m * g * max iv Lv + n * a < m * g * max ic Lc + n * a ∧
          m * g * max iv Lv + n * a < Lc * (m * g + n * b)) := by
  have h1 := mul_lt_mul_of_pos_right hL hK
  unfold leastValue
  rw [lt_min_iff, min_lt_iff, min_lt_iff]
  constructor
  · rintro ⟨h2 | h2, h3 | h3⟩
    · exact .inr ⟨h2, h3⟩
    · rcases lt_or_ge (Lv * (m * g + n * b)) (m * g * max ic Lc + n * a) with h4 | h4
      · exact .inl h4
      · exact .inr ⟨h2, by linarith⟩
    · exact .inl h2
    · exact .inl h2
  · rintro (h2 | ⟨h2, h3⟩)
    · exact ⟨.inr h2, .inr h1⟩
    · exact ⟨.inl h2, .inl h3⟩

/-- **10.10(a) corrected: the printed test.** It holds for a chooser when C's share is at most C's escape chance: V,
with `Lv < Lc` and `ic ≤ iv`, is safer exactly when `Lv` is below the switch at `ic`. -/
theorem coverage_or_checks_low_share (m n : ℕ) (g a b iv ic Lv Lc : ℝ) (hg : 0 ≤ g) (hK : 0 < m * g + n * b)
    (hL : Lv < Lc) (hi : ic ≤ iv) (hlow : Lc ≤ ic) :
    leastValue m n g a b iv Lv < leastValue m n g a b ic Lc ↔ Lv < (m * g * ic + n * a) / (m * g + n * b) := by
  rw [coverage_or_checks_general m n g a b iv ic Lv Lc hK hL, lt_div_iff₀ hK, max_eq_left hlow,
    max_eq_left (by linarith : Lv ≤ iv)]
  have h1 : (m : ℝ) * g * ic ≤ m * g * iv := mul_le_mul_of_nonneg_left hi (mul_nonneg (Nat.cast_nonneg m) hg)
  constructor
  · rintro (h2 | ⟨h2, -⟩)
    · exact h2
    · linarith
  · exact .inl

/-- **10.10(a) corrected: when coverage lowers anything.** At a fixed escape chance `ib`, with `m g > 0`, coverage from
the share `Lc` to `Lv < Lc` lowers a chooser's least hazard exactly when `Lv` is below the printed switch, or `Lc` is
above the escape chance. -/
theorem coverage_lowers_iff (m n : ℕ) (g a b ib Lv Lc : ℝ) (hc : 0 < m * g) (hK : 0 < m * g + n * b) (hL : Lv < Lc) :
    leastValue m n g a b ib Lv < leastValue m n g a b ib Lc ↔
      Lv < (m * g * ib + n * a) / (m * g + n * b) ∨ ib < Lc := by
  rw [coverage_or_checks_general m n g a b ib ib Lv Lc hK hL, lt_div_iff₀ hK]
  have h1 := mul_lt_mul_of_pos_right hL hK
  rcases le_or_gt Lc ib with h2 | h2
  · rw [max_eq_left h2, max_eq_left (hL.le.trans h2)]
    constructor
    · rintro (h3 | ⟨h3, -⟩)
      · exact .inl h3
      · exact absurd h3 (lt_irrefl _)
    · rintro (h3 | h3)
      · exact .inl h3
      · exact absurd h3 (not_lt.2 h2)
  · refine ⟨fun _ => .inr h2, fun _ => ?_⟩
    have h3 : (m : ℝ) * g * max ib Lv < m * g * max ib Lc :=
      mul_lt_mul_of_pos_left (by rw [max_eq_right h2.le]; exact max_lt h2 hL) hc
    rcases lt_or_ge (Lv * (m * g + n * b)) (m * g * max ib Lc + n * a) with h4 | h4
    · exact .inl h4
    · exact .inr ⟨by linarith, by linarith⟩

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
  intro one zero P C uout
  have hm : 6 ≤ Fintype.card ι := by rw [hn]; norm_num
  have hUo : ∑ p, uout p = 109 / 10 ^ 6 + 100 * (1 / 1000) := by
    simp only [uout, sum_add_distrib, hU, sum_const, card_univ, hn, nsmul_eq_mul]
    norm_num
  have hP : ∀ (L : ℝ) (uo : ι → ℝ), P L uo one = 6 * (1 / 1000) * ib + 109 / 10 ^ 6 ∧
      P L uo zero = L * (6 * (1 / 1000) + ∑ p, uo p) := by
    intro L uo
    have h := planned_ends 6 (1 / 1000) ib L u uo hm
    rw [hU] at h
    exact_mod_cast h
  have hC : ∀ (L : ℝ) (uo : ι → ℝ), C L uo one = 6 * (1 / 1000) * max ib L + 109 / 10 ^ 6 ∧
      C L uo zero = L * (6 * (1 / 1000) + ∑ p, uo p) := by
    intro L uo
    have h := planned_ends 6 (1 / 1000) (max ib L) L u uo hm
    rw [hU] at h
    exact_mod_cast h
  have hib1 : ib < 1 / 10 := by rw [hib]; norm_num
  refine ⟨⟨(6 * (1 / 1000) * ib + 109 / 10 ^ 6) / (6 * (1 / 1000) + 109 / 10 ^ 6), ?_, fun L => ?_⟩, fun L hL => ?_,
    ⟨(6 * (1 / 1000) * ib + 109 / 10 ^ 6) / (6 * (1 / 1000) + (109 / 10 ^ 6 + 100 * (1 / 1000))), ?_,
      fun L => ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [hib, abs_le]; constructor <;> norm_num
  · rw [(hP L u).1, (hP L u).2, hU, div_lt_iff₀ (by norm_num)]
  · rw [(hC L u).1, (hC L u).2, hU, not_lt]
    have h1 := le_max_right ib L
    linarith
  · rw [hib, abs_le]; constructor <;> norm_num
  · rw [(hP L uout).1, (hP L uout).2, hUo, div_lt_iff₀ (by norm_num)]
  · rw [(hC L uout).1, (hC L uout).2, hUo]
    exact (switch_value (6 * (1 / 1000)) ib L (109 / 10 ^ 6) (109 / 10 ^ 6 + 100 * (1 / 1000)) (by norm_num)
      (by norm_num)).1 (by rw [hib]; norm_num)
  · rw [(hP _ u).1, (hP _ u).2, hU, hib, abs_le]; constructor <;> norm_num
  · rw [(hC _ u).1, (hC _ u).2, hU, max_eq_right hib1.le, abs_le]; constructor <;> norm_num
  · rw [(hP _ uout).1, hib, abs_le]; constructor <;> norm_num
  · rw [(hC _ uout).1, max_eq_right (by linarith)]; norm_num

/-- **Row 4 is a least total.** At the share `1`, with an escape chance at most `1` and `u° = u + γ`, no plan has a
smaller hazard than serving all, in the chooser's reading. -/
theorem worked_least (m : ℕ) (g ib : ℝ) (u D e : ι → ℝ) (hg : 0 ≤ g) (hib : ib ≤ 1) (heD : ∀ p, e p ≤ D p) :
    chooserHazard m g ib (fun _ => 1) u (fun p => u p + g) D D ≤
      chooserHazard m g ib (fun _ => 1) u (fun p => u p + g) D e := by
  exact serve_all_least m g ib _ u _ D e (fun _ => hib) (fun p => by linarith) heD

end Veil.Chooser
