/-
veil: release 40, an outside referee's report of 6 December: what its findings 1, 2, 4 to 7, 11
and 12 ask to be checked. PROOFS, 6 December 2026.
The statements are those of statements/Review12_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Part A (finding 1, Section 8, "A certificate on a lineage"): parties `p` route work `x p l ≥ 0` to lineages `l`, as in
`Veil.Draws.lineage_fixed_le`; an adversary holds at most `m` parties and at most `m_L` of the lineages not yet cleared
(the set `U`). Its worst case does not rise when `U` shrinks, is `Top_m(E)` when `U` is empty (Appendix D's one
lineage, cleared), and in the report's example (two parties, one unit each, half on each of two lineages, `m = m_L = 1`)
clearing one lineage leaves it at `3/2`, while lowering the count to `m_L = 0` gives `1`. Part B (finding 2, Section 8,
a tolerance raised later): Theorem 5.1 (`Veil.ledger_root`) read with a ceiling `L̄` on the debits of every permitted
history, fixed before deployment, gives `L̄` plus the chance the certificates fail; the report's two rounds: harm chance
`19/100` at inception, and harm with chance `1` on the histories whose recorded tolerance is `1/10`. Part C (finding 4):
at `δ_s = 1/6000`, `26,095` clean planted lineages are the fewest that certify a miss chance of `1/3000`, and `17,395`
those for `1/2000`; `1/2000 + 1/6000 = 1/1500` and `1/3000 + 1/6000 = 1/2000`. Part D (finding 5): in the mixture
`p = s + (1 − s) b` the blind-round chance `s` is at most `p`, and `p` may fall while `s` rises. Part E (finding 6): a
charge `γ_t · ῑ · (m/n)` with `γ_t = 2^(−t)` and a constant escape chance `1/2` has a finite sum; the escape chance
must have one only when its multiplier stays above a positive number. Part F (finding 7): one person with two failed
needs among two: the per-need rate is `1`, the count of people over the needs `1/2`. Part G (finding 11, Section 12):
`100` seats each compromised with chance `10⁻³` a round over `1,000` rounds: `34` or more compromised with chance
`1 − 8.49 × 10⁻¹⁰` to three figures, at least `1 − 10⁻⁹`. Part H (finding 12, Section 12): four versions ranked in
rotation by four delegations of `25`; a setter who chooses the proposals and when to stop reaches every version, and
with every other version put once and none again the vote never ends at the first.
-/
import Veil.Ledger
import Veil.TopSum
import Veil.Measured
import Veil.Effects

open scoped BigOperators
open Filter Topology

namespace Veil.Review12

open Veil

noncomputable section

/-! ## A. Finding 1: a certificate clears a lineage, it does not lower the count -/

section Lineages

variable {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ]

/-- The work an adversary controls when it holds the parties `A` and the lineages `B`: all the work of its parties and
the work of the other parties that runs on its lineages (as in `Veil.Draws.lineage_fixed_le`). -/
def lineageWork (x : ι → Λ → ℝ) (A : Finset ι) (B : Finset Λ) : ℝ :=
  ∑ p ∈ A, ∑ l, x p l + ∑ l ∈ B, ∑ p ∈ Finset.univ \ A, x p l

/-- The adversary's choices: a set of at most `m` parties and a set of at most `m_L` lineages among those not cleared,
`U`. -/
def choices (m mL : ℕ) (U : Finset Λ) : Finset (Finset ι × Finset Λ) :=
  ((Finset.univ : Finset (Finset ι)).filter (fun A => A.card ≤ m)) ×ˢ (U.powerset.filter (fun B => B.card ≤ mL))

omit [DecidableEq ι] [Fintype Λ] in
/-- (helper) The empty choice is a choice, so there is always one. -/
theorem choices_nonempty (m mL : ℕ) (U : Finset Λ) : (choices (ι := ι) m mL U).Nonempty := by
  exact ⟨(∅, ∅), by simp [choices]⟩

/-- The worst case after clearing: the most work an adversary holding at most `m` parties and at most `m_L` of the
uncleared lineages `U` controls. -/
def clearedWorst (x : ι → Λ → ℝ) (m mL : ℕ) (U : Finset Λ) : ℝ :=
  (choices m mL U).sup' (choices_nonempty m mL U) (fun AB => lineageWork x AB.1 AB.2)

omit [DecidableEq ι] [Fintype Λ] in
/-- (helper) Membership in the adversary's choices. -/
theorem mem_choices (m mL : ℕ) (U : Finset Λ) (A : Finset ι) (B : Finset Λ) :
    (A, B) ∈ choices m mL U ↔ A.card ≤ m ∧ B ⊆ U ∧ B.card ≤ mL := by
  simp [choices, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]

/-- (helper) Every choice controls at most the worst case. -/
theorem le_clearedWorst (x : ι → Λ → ℝ) (m mL : ℕ) (U : Finset Λ) (A : Finset ι) (B : Finset Λ)
    (hA : A.card ≤ m) (hBU : B ⊆ U) (hB : B.card ≤ mL) : lineageWork x A B ≤ clearedWorst x m mL U := by
  exact Finset.le_sup' (fun AB : Finset ι × Finset Λ => lineageWork x AB.1 AB.2)
    ((mem_choices m mL U A B).mpr ⟨hA, hBU, hB⟩)

/-- (helper) A bound on every choice bounds the worst case. -/
theorem clearedWorst_le (x : ι → Λ → ℝ) (m mL : ℕ) (U : Finset Λ) (X : ℝ)
    (h : ∀ (A : Finset ι) (B : Finset Λ), A.card ≤ m → B ⊆ U → B.card ≤ mL → lineageWork x A B ≤ X) :
    clearedWorst x m mL U ≤ X := by
  unfold clearedWorst
  refine Finset.sup'_le _ _ fun AB hAB => ?_
  obtain ⟨hA, hBU, hB⟩ := (mem_choices m mL U AB.1 AB.2).mp hAB
  exact h AB.1 AB.2 hA hBU hB

/-- **Finding 1(b): clearing never raises the worst case.** If the uncleared set shrinks (`U ⊆ U'`) and the counts do
not rise (`m ≤ m'`, `m_L ≤ m_L'`), the worst case at `U` is at most that at `U'`. A certificate that clears a lineage
removes it from `U`, so the worst case can only fall. -/
theorem clearedWorst_mono (x : ι → Λ → ℝ) (m m' mL mL' : ℕ) (U U' : Finset Λ) (hm : m ≤ m') (hmL : mL ≤ mL')
    (hU : U ⊆ U') : clearedWorst x m mL U ≤ clearedWorst x m' mL' U' := by
  exact clearedWorst_le x m mL U _ fun A B hA hBU hB =>
    le_clearedWorst x m' mL' U' A B (hA.trans hm) (hBU.trans hU) (hB.trans hmL)

/-- (helper) With no lineage held, the adversary controls its parties' work. -/
theorem lineageWork_empty (x : ι → Λ → ℝ) (A : Finset ι) :
    lineageWork x A ∅ = ∑ p ∈ A, ∑ l, x p l := by
  simp [lineageWork]

/-- (helper) With no lineage the adversary may hold (`U` empty or `m_L = 0`), the worst case is `Top_m(E)`, for
nonnegative work and `m` at most the number of parties. -/
theorem clearedWorst_no_lineage (x : ι → Λ → ℝ) (m mL : ℕ) (U : Finset Λ) (hx : ∀ p l, 0 ≤ x p l)
    (hm : m ≤ Fintype.card ι) (hU : U = ∅ ∨ mL = 0) :
    clearedWorst x m mL U = topSum m (fun p => ∑ l, x p l) := by
  have hE : ∀ p, 0 ≤ ∑ l, x p l := fun p => Finset.sum_nonneg fun l _ => hx p l
  apply le_antisymm
  · refine clearedWorst_le x m mL U _ fun A B hA hBU hB => ?_
    have hB0 : B = ∅ := by
      rcases hU with hU | hU
      · subst hU; exact Finset.subset_empty.mp hBU
      · subst hU; exact Finset.card_eq_zero.mp (Nat.le_zero.mp hB)
    subst hB0
    rw [lineageWork_empty]
    exact Measured.sum_le_topSum_of_card_le m _ hE hm A hA
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (fun p => ∑ l, x p l) hm
    rw [← hAe, ← lineageWork_empty x A]
    exact le_clearedWorst x m mL U A ∅ hA.le (Finset.empty_subset U) (Nat.zero_le _)

/-- **Finding 1(c): every lineage cleared.** With `U` empty (Appendix D's one lineage, cleared), the worst case is
`Top_m(E)` of the parties' totals `E p = Σ_l x p l`, for nonnegative work and `m` at most the number of parties. -/
theorem clearedWorst_empty (x : ι → Λ → ℝ) (m mL : ℕ) (hx : ∀ p l, 0 ≤ x p l) (hm : m ≤ Fintype.card ι) :
    clearedWorst x m mL ∅ = topSum m (fun p => ∑ l, x p l) := by
  exact clearedWorst_no_lineage x m mL ∅ hx hm (Or.inl rfl)

/-- (helper) The adversary never controls more than all the work. -/
theorem lineageWork_le_total (x : ι → Λ → ℝ) (hx : ∀ p l, 0 ≤ x p l) (A : Finset ι) (B : Finset Λ) :
    lineageWork x A B ≤ ∑ p, ∑ l, x p l := by
  unfold lineageWork
  have h1 : ∑ l ∈ B, ∑ p ∈ Finset.univ \ A, x p l ≤ ∑ p ∈ Finset.univ \ A, ∑ l, x p l := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun p _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun l _ _ => hx p l
  have h2 : ∑ p ∈ A, ∑ l, x p l + ∑ p ∈ Finset.univ \ A, ∑ l, x p l = ∑ p, ∑ l, x p l := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]
  linarith

/-- **Finding 1(c), one lineage (Appendix D).** When one lineage runs all the work (`Λ = Unit`), an adversary that may
hold it controls all the work, `Σ_p E_p`; once it is cleared, `Top_m(E)` (nonnegative work, `m` at most the number of
parties). -/
theorem single_lineage_cleared (x : ι → Unit → ℝ) (m : ℕ) (hx : ∀ p l, 0 ≤ x p l) (hm : m ≤ Fintype.card ι) :
    clearedWorst x m 1 Finset.univ = ∑ p, ∑ l, x p l ∧
      clearedWorst x m 1 ∅ = topSum m (fun p => ∑ l, x p l) := by
  refine ⟨le_antisymm (clearedWorst_le x m 1 _ _ fun A B _ _ _ => lineageWork_le_total x hx A B) ?_,
    clearedWorst_empty x m 1 hx hm⟩
  refine le_trans (le_of_eq ?_) (le_clearedWorst x m 1 Finset.univ ∅ Finset.univ (by simp) le_rfl (by simp))
  simp [lineageWork]

/-- The report's routing: two parties, each with one unit of work, half on each of two lineages (`0` is `A`, `1` is
`B`). -/
def halfRouting : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2

/-- (helper) Under `halfRouting`, holding `A` and `B` controls `|A| + |B|·|A^c|/2`. -/
theorem halfRouting_work (A : Finset (Fin 2)) (B : Finset (Fin 2)) :
    lineageWork halfRouting A B = A.card + B.card * (((Finset.univ \ A).card : ℝ) / 2) := by
  simp only [lineageWork, halfRouting, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Finding 1(a): the report's example.** Two parties, one unit each, half on each of lineages `A` (`0`) and `B`
(`1`); the adversary holds at most one party and one lineage. With `A` cleared (`U = {B}`) the worst case is still
`3/2`, as before clearing; lowering the count to `m_L = 0` instead gives `1 = Top_1(E)`, and leaves half a unit out. -/
theorem cleared_example :
    clearedWorst halfRouting 1 1 {1} = 3 / 2 ∧ clearedWorst halfRouting 1 1 Finset.univ = 3 / 2 ∧
      clearedWorst halfRouting 1 0 Finset.univ = 1 ∧ topSum 1 (fun p => ∑ l, halfRouting p l) = 1 := by
  have hup : ∀ (U : Finset (Fin 2)), clearedWorst halfRouting 1 1 U ≤ 3 / 2 := by
    intro U
    refine clearedWorst_le _ 1 1 U _ fun A B hA _ hB => ?_
    rw [halfRouting_work]
    have hc : (Finset.univ \ A).card + A.card = 2 := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)]; simp
    have hc' : ((Finset.univ \ A).card : ℝ) = 2 - A.card := by
      have : (((Finset.univ \ A).card + A.card : ℕ) : ℝ) = 2 := by rw [hc]; norm_num
      push_cast at this; linarith
    rw [hc']
    have ha : (A.card : ℝ) ≤ 1 := by exact_mod_cast hA
    have hb : (B.card : ℝ) ≤ 1 := by exact_mod_cast hB
    have ha0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hlow : ∀ (U : Finset (Fin 2)), 1 ∈ U → 3 / 2 ≤ clearedWorst halfRouting 1 1 U := by
    intro U hU
    refine le_trans (le_of_eq ?_) (le_clearedWorst halfRouting 1 1 U {0} {1} (by simp)
      (Finset.singleton_subset_iff.mpr hU) (by simp))
    rw [halfRouting_work]
    have : (Finset.univ \ ({0} : Finset (Fin 2))).card = 1 := by decide
    rw [this]
    norm_num
  have hE : (fun p => ∑ l, halfRouting p l) = fun _ => (1 : ℝ) := by
    funext p
    simp only [halfRouting, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have htop : topSum 1 (fun p => ∑ l, halfRouting p l) = 1 := by
    rw [hE, topSum_const 1 1 (by simp)]
    norm_num
  refine ⟨le_antisymm (hup _) (hlow _ (by simp)), le_antisymm (hup _) (hlow _ (by simp)), ?_, htop⟩
  rw [clearedWorst_no_lineage halfRouting 1 0 Finset.univ (fun _ _ => by norm_num [halfRouting]) (by simp)
    (Or.inr rfl), htop]

end Lineages

/-! ## B. Finding 2: a tolerance raised after the fact; the ledger read with a ceiling fixed at inception -/

section Ceiling

variable {α : Type} [Fintype α]

/-- What the allotments `a` have debited along history `h` (newest outcome first): the allotment of every round
entered before `h`. -/
def spent (a : List α → ℝ) : List α → ℝ
  | [] => 0
  | _ :: h => spent a h + a h

omit [Fintype α] in
/-- (helper) What remains of the allowance `L₀` is `L₀` less what has been debited. -/
theorem remaining_eq_sub_spent (L₀ : ℝ) (a : List α → ℝ) : ∀ h, remaining L₀ a h = L₀ - spent a h := by
  intro h
  induction h with
  | nil => simp [remaining, spent]
  | cons x h ih => rw [remaining, spent, ih]; ring

/-- **Finding 2(b): Theorem 5.1 with a ceiling fixed at inception.** Let a ceiling `L̄` bind every permitted history:
at every reachable history where the certificate event `G` holds, what has been debited plus the allotment of the next
round is at most `L̄`, however the tolerance on record was amended along the way; and let the allotments cover the
chance of a harm in the next round. Then the chance of a harm within `T` rounds is at most the chance that `G` fails
within them plus `L̄` (`Veil.ledger_root` with allowance `L̄`). -/
theorem ledger_ceiling (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (Lbar : ℝ)
    (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hceil : ∀ h, Reach P h → G h = true → spent a h + a h ≤ Lbar)
    (hG : G [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ failWithin P G T [] + Lbar := by
  exact ledger_root P harm G Lbar a hcover
    (fun h hr hg => by rw [remaining_eq_sub_spent]; linarith [hceil h hr hg]) hG T

/-- **Finding 2(b), the inception bound `L̄ + δ`.** Under the premises of `ledger_ceiling`, if the certificates fail
within `T` rounds with chance at most `δ`, a harm comes within them with chance at most `L̄ + δ`. -/
theorem ledger_ceiling_delta (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (Lbar δ : ℝ)
    (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hceil : ∀ h, Reach P h → G h = true → spent a h + a h ≤ Lbar)
    (hG : G [] = true) (T : ℕ) (hδ : failWithin P G T [] ≤ δ) :
    harmWithin P harm T [] ≤ Lbar + δ := by
  have := ledger_ceiling P harm G Lbar a hcover hceil hG T
  linarith

/-- **Finding 2(b), from a history.** Under the premises of `ledger_ceiling`, from every reachable history `h` where
`G` holds, the chance of a harm within `n` rounds is at most the chance that `G` fails within them plus the further
spending the ceiling still allows, `L̄` less what has been debited along `h` (`Veil.ledger`). -/
theorem ledger_ceiling_from (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (Lbar : ℝ)
    (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hceil : ∀ h, Reach P h → G h = true → spent a h + a h ≤ Lbar) :
    ∀ n h, Reach P h → G h = true → harmWithin P harm n h ≤ failWithin P G n h + (Lbar - spent a h) := by
  intro n h hr hg
  have := ledger P harm G Lbar a hcover
    (fun h hr hg => by rw [remaining_eq_sub_spent]; linarith [hceil h hr hg]) n h hr hg
  rwa [remaining_eq_sub_spent] at this

/-- The chance of history `h` (newest outcome first): the product of the chances of its outcomes. -/
def pathChance (P : Process α) : List α → ℝ
  | [] => 1
  | x :: h => pathChance P h * P.law h x

end Ceiling

/-- The report's two rounds. The first round is harmful (`true`) with chance `1/10`. Only after a harmless first round
is a second round run, harmful with chance `1/10`; after a harm, or after two rounds, nothing more is run. -/
def amendLaw (h : List Bool) (x : Bool) : ℝ :=
  if h = [] ∨ h = [false] then (if x then 1 / 10 else 9 / 10) else (if x then 0 else 1)

/-- The two rounds as a process of `Veil.Ledger`. -/
def amend : Process Bool where
  law := amendLaw
  nonneg := by intro h x; unfold amendLaw; split_ifs <;> norm_num
  total := by intro h; unfold amendLaw; split_ifs <;> norm_num [Fintype.sum_bool]

/-- A round is harmful when its outcome is `true`. -/
def harmR : List Bool → Bool → Bool := fun _ x => x

/-- The allotments: `1/10` for each round that is run, `0` once nothing more is run. -/
def amendAllot (h : List Bool) : ℝ := if h = [] ∨ h = [false] then 1 / 10 else 0

/-- The tolerance on record: `1/10` at inception, raised to `1/5` after a harmless first round (the first outcome is
the last of the list). -/
def amendTol (h : List Bool) : ℝ := if h.getLast? = some false then 1 / 5 else 1 / 10

/-- (helper) What the allotments of the two rounds have debited along a history. -/
theorem amend_spent (h : List Bool) : spent amendAllot h =
    (if h = [] then 0 else 1 / 10) + (if 2 ≤ h.length ∧ h.getLast? = some false then 1 / 10 else 0) := by
  induction h with
  | nil => simp [spent]
  | cons z h ih =>
    cases h with
    | nil => simp [spent, amendAllot]
    | cons y t =>
      cases t with
      | nil => cases y <;> cases z <;> norm_num [spent, amendAllot]
      | cons x t =>
        rw [spent, ih]
        have h1 : amendAllot (y :: x :: t) = 0 := by simp [amendAllot]
        have h2 : (z :: y :: x :: t).getLast? = (y :: x :: t).getLast? := by
          simp [List.getLast?_cons_cons]
        rw [h1, h2]
        simp

/-- (helper) Every debit follows the amendment rule: what has been debited, with the next allotment, is at most the
tolerance on record, at every history; and so at most `1/5`, the highest tolerance ever on record. -/
theorem amend_follows_rule (h : List Bool) :
    spent amendAllot h + amendAllot h ≤ amendTol h ∧ spent amendAllot h + amendAllot h ≤ 1 / 5 := by
  rcases h with _ | ⟨x, _ | ⟨y, t⟩⟩
  · norm_num [spent, amendAllot, amendTol]
  · cases x <;> norm_num [spent, amendAllot, amendTol]
  · rw [amend_spent]
    have h1 : amendAllot (x :: y :: t) = 0 := by simp [amendAllot]
    rw [h1]
    unfold amendTol
    by_cases hl : (x :: y :: t).getLast? = some false
    · simp only [hl, ite_true]
      norm_num
    · simp only [hl, and_false, ite_false]
      norm_num

/-- (helper) The allotments cover every round. -/
theorem amend_cover (h : List Bool) : harmNext amend harmR h ≤ amendAllot h := by
  by_cases hc : h = [] ∨ h = [false]
  · simp only [harmNext, amend, amendLaw, amendAllot, harmR, Fintype.sum_bool, hc, ite_true]
    norm_num
  · simp only [harmNext, amend, amendLaw, amendAllot, harmR, Fintype.sum_bool, hc, ite_false]
    norm_num

/-- (helper) With the certificates sure (`G` always holds), they never fail. -/
theorem failWithin_true {α : Type} [Fintype α] (P : Process α) : ∀ n h, failWithin P (fun _ => true) n h = 0 := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih => intro h; simp [failWithin, ih]

/-- **Finding 2(a): a tolerance raised after the fact (the report's counterexample).** With the certificates sure,
the first round has harm chance `1/10`; only after a harmless first round is the tolerance raised to `1/5` and a
second round run, with harm chance `1/10`. Every debit follows the amendment rule. Then:
* the chance of a harm at inception is `19/100`, within the ceiling `1/5` that binds every permitted history
  (`ledger_ceiling`, for every horizon `T`);
* on the histories whose recorded tolerance stays `1/10` (a harm in the first round), which have chance `1/10`, a harm
  has come with chance `1`, above that tolerance: the tolerance on record bounds the chance of harm only as a ceiling
  fixed at inception, not given the history. -/
theorem raised_tolerance :
    harmWithin amend harmR 2 [] = 19 / 100 ∧
      (∀ h, spent amendAllot h + amendAllot h ≤ amendTol h) ∧
      (∀ T, harmWithin amend harmR T [] ≤ 1 / 5) ∧
      (∑ x1 : Bool, ∑ x2 : Bool, if amendTol [x2, x1] = 1 / 10 then pathChance amend [x2, x1] else 0) = 1 / 10 ∧
      (∑ x1 : Bool, ∑ x2 : Bool,
          if amendTol [x2, x1] = 1 / 10 ∧ (x1 || x2) = true then pathChance amend [x2, x1] else 0) /
        (∑ x1 : Bool, ∑ x2 : Bool, if amendTol [x2, x1] = 1 / 10 then pathChance amend [x2, x1] else 0) = 1 ∧
      (1 / 10 : ℝ) < 1 := by
  refine ⟨?_, fun h => (amend_follows_rule h).1, fun T => ?_, ?_, ?_, by norm_num⟩
  · norm_num [harmWithin, Fintype.sum_bool, amend, amendLaw, harmR]
  · have := ledger_ceiling amend harmR (fun _ => true) (1 / 5) amendAllot (fun h _ _ => amend_cover h)
      (fun h _ _ => (amend_follows_rule h).2) rfl T
    rwa [failWithin_true, zero_add] at this
  · norm_num [Fintype.sum_bool, amendTol, pathChance, amend, amendLaw]
  · norm_num [Fintype.sum_bool, amendTol, pathChance, amend, amendLaw]

/-! ## C. Finding 4: the certification budget at `δ_s = 1/6000` -/

/-- (helper) A power split into blocks of `10,000`, `1,000` and `100`, each bounded above. -/
theorem pow_split_le (b U1 U2 U3 : ℝ) (a k c r N : ℕ) (hb : 0 ≤ b) (hN : N = 10000 * a + 1000 * k + 100 * c + r)
    (h1 : b ^ 100 ≤ U1) (h2 : U1 ^ 10 ≤ U2) (h3 : U2 ^ 10 ≤ U3) :
    b ^ N ≤ U3 ^ a * U2 ^ k * U1 ^ c * b ^ r := by
  have e2 : (b ^ 100) ^ 10 = b ^ 1000 := (pow_mul b 100 10).symm
  have e3 : (b ^ 1000) ^ 10 = b ^ 10000 := (pow_mul b 1000 10).symm
  have p1 : 0 ≤ b ^ 100 := pow_nonneg hb _
  have p2 : 0 ≤ b ^ 1000 := pow_nonneg hb _
  have p3 : 0 ≤ b ^ 10000 := pow_nonneg hb _
  have g2 : b ^ 1000 ≤ U2 := e2 ▸ (pow_le_pow_left₀ p1 h1 10).trans h2
  have g3 : b ^ 10000 ≤ U3 := e3 ▸ (pow_le_pow_left₀ p2 g2 10).trans h3
  have eN : b ^ N = (b ^ 10000) ^ a * (b ^ 1000) ^ k * (b ^ 100) ^ c * b ^ r := by
    subst hN
    rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  rw [eN]
  have q3 := pow_le_pow_left₀ p3 g3 a
  have q2 := pow_le_pow_left₀ p2 g2 k
  have q1 := pow_le_pow_left₀ p1 h1 c
  have hU2 : 0 ≤ U2 ^ k := pow_nonneg (p2.trans g2) k
  have hU3 : 0 ≤ U3 ^ a := pow_nonneg (p3.trans g3) a
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb r)
  exact mul_le_mul (mul_le_mul q3 q2 (pow_nonneg p2 k) hU3) q1 (pow_nonneg p1 c) (mul_nonneg hU3 hU2)

/-- (helper) A power split into blocks of `10,000`, `1,000` and `100`, each bounded below. -/
theorem pow_split_ge (b L1 L2 L3 : ℝ) (a k c r N : ℕ) (hb : 0 ≤ b) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hL3 : 0 ≤ L3)
    (hN : N = 10000 * a + 1000 * k + 100 * c + r)
    (h1 : L1 ≤ b ^ 100) (h2 : L2 ≤ L1 ^ 10) (h3 : L3 ≤ L2 ^ 10) :
    L3 ^ a * L2 ^ k * L1 ^ c * b ^ r ≤ b ^ N := by
  have e2 : (b ^ 100) ^ 10 = b ^ 1000 := (pow_mul b 100 10).symm
  have e3 : (b ^ 1000) ^ 10 = b ^ 10000 := (pow_mul b 1000 10).symm
  have g2 : L2 ≤ b ^ 1000 := e2 ▸ h2.trans (pow_le_pow_left₀ hL1 h1 10)
  have g3 : L3 ≤ b ^ 10000 := e3 ▸ h3.trans (pow_le_pow_left₀ hL2 g2 10)
  have eN : b ^ N = (b ^ 10000) ^ a * (b ^ 1000) ^ k * (b ^ 100) ^ c * b ^ r := by
    subst hN
    rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  rw [eN]
  have q3 := pow_le_pow_left₀ hL3 g3 a
  have q2 := pow_le_pow_left₀ hL2 g2 k
  have q1 := pow_le_pow_left₀ hL1 h1 c
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb r)
  exact mul_le_mul (mul_le_mul q3 q2 (pow_nonneg hL2 k) (pow_nonneg (hL3.trans g3) a)) q1 (pow_nonneg hL1 c)
    (mul_nonneg (pow_nonneg (hL3.trans g3) a) (pow_nonneg (hL2.trans g2) k))

/-- (helper) `pow_split_le` with a bound on the blocks' product. -/
theorem pow_split_le' (b U1 U2 U3 x : ℝ) (a k c r N : ℕ) (hb : 0 ≤ b) (hN : N = 10000 * a + 1000 * k + 100 * c + r)
    (h1 : b ^ 100 ≤ U1) (h2 : U1 ^ 10 ≤ U2) (h3 : U2 ^ 10 ≤ U3) (hx : U3 ^ a * U2 ^ k * U1 ^ c * b ^ r ≤ x) :
    b ^ N ≤ x := by
  exact (pow_split_le b U1 U2 U3 a k c r N hb hN h1 h2 h3).trans hx

/-- (helper) `pow_split_ge` with a strict bound below the blocks' product: the power is not at most that bound. -/
theorem pow_split_not_le (b L1 L2 L3 x : ℝ) (a k c r N : ℕ) (hb : 0 ≤ b) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hL3 : 0 ≤ L3) (hN : N = 10000 * a + 1000 * k + 100 * c + r)
    (h1 : L1 ≤ b ^ 100) (h2 : L2 ≤ L1 ^ 10) (h3 : L3 ≤ L2 ^ 10) (hx : x < L3 ^ a * L2 ^ k * L1 ^ c * b ^ r) :
    ¬ (b ^ N ≤ x) := by
  intro h
  exact absurd (lt_of_lt_of_le hx (pow_split_ge b L1 L2 L3 a k c r N hb hL1 hL2 hL3 hN h1 h2 h3)) (not_lt.mpr h)

/-- (helper) For `0 ≤ b ≤ 1` with `b^(N + 1) ≤ x` and not `b^N ≤ x`, `b^n ≤ x` exactly when `n ≥ N + 1`
(`Veil.Effects.pow_threshold` with its strict premise written as a negation). -/
theorem pow_threshold_not_le (b x : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (N : ℕ) (h1 : b ^ (N + 1) ≤ x)
    (h2 : ¬ (b ^ N ≤ x)) (n : ℕ) : b ^ n ≤ x ↔ N + 1 ≤ n := by
  exact Effects.pow_threshold b x hb0 hb1 N h1 (not_le.mp h2) n

/-- (helper) `(1 − 1/3000)^26095 ≤ 1/6000`, and not `(1 − 1/3000)^26094 ≤ 1/6000`, through bounds on
`(1 − 1/3000)^100`, `^1000` and `^10000` to thirty decimal places (Lean does not evaluate a power with an exponent
above 256 in one step, and a strict inequality with such a power written out is not elaborated, so the second is
stated as a negation). -/
theorem pow_3000_bounds :
    (1 - 1 / 3000 : ℝ) ^ 26095 ≤ 1 / 6000 ∧ ¬ ((1 - 1 / 3000 : ℝ) ^ 26094 ≤ 1 / 6000) := by
  exact ⟨pow_split_le' _ (967210725879765675106437306149 / 10 ^ 30)
      (716491495536709034880860442414 / 10 ^ 30) (35654175563434945670785301100 / 10 ^ 30) _ 2 6 0 95 _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    pow_split_not_le _ (967210725879765675106437306148 / 10 ^ 30)
      (716491495536709034880860442405 / 10 ^ 30) (35654175563434945670785301094 / 10 ^ 30) _ 2 6 0 94 _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- (helper) `(1 − 1/2000)^17395 ≤ 1/6000`, and not `(1 − 1/2000)^17394 ≤ 1/6000`, as `pow_3000_bounds`. -/
theorem pow_2000_bounds :
    (1 - 1 / 2000 : ℝ) ^ 17395 ≤ 1 / 6000 ∧ ¬ ((1 - 1 / 2000 : ℝ) ^ 17394 ≤ 1 / 6000) := by
  exact ⟨pow_split_le' _ (951217530242328982888626308080 / 10 ^ 30)
      (606454822840061564204518438361 / 10 ^ 30) (6729527022142959897952908148 / 10 ^ 30) _ 1 7 3 95 _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    pow_split_not_le _ (951217530242328982888626308079 / 10 ^ 30)
      (606454822840061564204518438354 / 10 ^ 30) (6729527022142959897952908147 / 10 ^ 30) _ 1 7 3 94 _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- **Finding 4: the certification budget.** At `δ_s = 1/6000`, with none of `n` independent planted lineages passed,
the bound on the miss chance, `1 − δ_s^(1/n)` (Proposition 8.3(a)), is at most `1/3000` exactly when
`(1 − 1/3000)^n ≤ 1/6000`, that is exactly when `n ≥ 26,095` (`(1 − 1/3000)^26095 ≤ 1/6000`, and not at `26,094`), and
at most `1/2000` exactly when `n ≥ 17,395`. A miss bound of `1/2000` charged with its level `1/6000` debits `1/1500`; a
miss bound of `1/3000` with it debits `1/2000`, the whole of Appendix D's `δ_str`. -/
theorem certification_budget :
    (∀ n : ℕ, (1 - 1 / 3000 : ℝ) ^ n ≤ 1 / 6000 ↔ 26095 ≤ n) ∧
      (1 - 1 / 3000 : ℝ) ^ 26095 ≤ 1 / 6000 ∧ ¬ ((1 - 1 / 3000 : ℝ) ^ 26094 ≤ 1 / 6000) ∧
      (∀ n : ℕ, 0 < n → (1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 3000 ↔ 26095 ≤ n)) ∧
      (∀ n : ℕ, (1 - 1 / 2000 : ℝ) ^ n ≤ 1 / 6000 ↔ 17395 ≤ n) ∧
      (1 - 1 / 2000 : ℝ) ^ 17395 ≤ 1 / 6000 ∧ ¬ ((1 - 1 / 2000 : ℝ) ^ 17394 ≤ 1 / 6000) ∧
      (∀ n : ℕ, 0 < n → (1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 2000 ↔ 17395 ≤ n)) ∧
      (1 / 2000 + 1 / 6000 : ℝ) = 1 / 1500 ∧ (1 / 3000 + 1 / 6000 : ℝ) = 1 / 2000 := by
  obtain ⟨h1, h2⟩ := pow_3000_bounds
  obtain ⟨h3, h4⟩ := pow_2000_bounds
  have i3 : ∀ n : ℕ, (1 - 1 / 3000 : ℝ) ^ n ≤ 1 / 6000 ↔ 26095 ≤ n := fun n =>
    pow_threshold_not_le _ _ (by norm_num) (by norm_num) 26094 h1 h2 n
  have i2 : ∀ n : ℕ, (1 - 1 / 2000 : ℝ) ^ n ≤ 1 / 6000 ↔ 17395 ≤ n := fun n =>
    pow_threshold_not_le _ _ (by norm_num) (by norm_num) 17394 h3 h4 n
  refine ⟨i3, h1, h2, fun n hn => ?_, i2, h3, h4, fun n hn => ?_, by norm_num, by norm_num⟩
  · rw [Effects.root_threshold (1 / 6000) (1 / 3000) (by norm_num) (by norm_num) n hn]
    exact i3 n
  · rw [Effects.root_threshold (1 / 6000) (1 / 2000) (by norm_num) (by norm_num) n hn]
    exact i2 n

/-! ## D. Finding 5: the benchmark bounds the blind-round chance pointwise, not its trend -/

/-- **Finding 5, pointwise.** In the mixture `p = s + (1 − s) b` with `s, b ∈ [0, 1]`, the blind-round chance `s` is
at most `p`. -/
theorem blind_le_mixture (s b : ℝ) (hs1 : s ≤ 1) (hb0 : 0 ≤ b) : s ≤ s + (1 - s) * b := by
  have : 0 ≤ (1 - s) * b := mul_nonneg (by linarith) hb0
  linarith

/-- **Finding 5, the trend.** The mixture `p = s + (1 − s) b` can fall from `1/5` to `1/10` while `s` rises from `0`
to `1/10` (`b` falls from `1/5` to `0`): a falling `p` bounds neither the level nor the slope of `s` from the trend
alone. -/
theorem mixture_falls_blind_rises :
    (0 : ℝ) + (1 - 0) * (1 / 5) = 1 / 5 ∧ (1 / 10 : ℝ) + (1 - 1 / 10) * 0 = 1 / 10 ∧
      (1 / 10 : ℝ) < 1 / 5 ∧ (0 : ℝ) < 1 / 10 := by
  norm_num

/-! ## E. Finding 6: a summable charge does not need a summable escape chance -/

/-- **Finding 6, the factor.** With potency `γ_t = 2^(−t)`, a constant escape chance `1/2` and a constant captured
share `m/n`, the deliberate charge per unit `γ_t · (1/2) · (m/n)` has a finite sum, `m/n`, while the escape chance
`1/2` does not. -/
theorem charge_summable_escape_not (m n : ℝ) :
    HasSum (fun t : ℕ => (1 / 2 : ℝ) ^ t * (1 / 2) * (m / n)) (m / n) ∧
      ¬ Summable (fun _ : ℕ => (1 / 2 : ℝ)) := by
  constructor
  · have h := (hasSum_geometric_two.mul_right (1 / 2 : ℝ)).mul_right (m / n)
    convert h using 1
    ring
  · intro h
    have ht := h.tendsto_atTop_zero
    have : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at this

/-- **Finding 6, when the escape chance must be summable.** If the multiplier stays at least `g > 0`
(`g ≤ γ_t · k_t` for every `t`) and the escape chances are nonnegative, a finite sum of the charges
`γ_t · k_t · ῑ_t` gives a finite sum of the escape chances `ῑ_t`. -/
theorem escape_summable_of_multiplier (γk io : ℕ → ℝ) (g : ℝ) (hg : 0 < g) (hγk : ∀ t, g ≤ γk t)
    (hio : ∀ t, 0 ≤ io t) (hs : Summable (fun t => γk t * io t)) : Summable io := by
  refine Summable.of_nonneg_of_le hio (fun t => ?_) (hs.div_const g)
  rw [le_div_iff₀ hg]
  have := mul_le_mul_of_nonneg_left (hγk t) (hio t)
  linarith

/-! ## F. Finding 7: failed needs and people affected are counted apart -/

/-- **Finding 7.** In a block of `N` eligible needs, the failed needs `F` belong to people (`person`); the people
affected number at most the failed needs. In the report's block, `N = 2` and one person has both needs fail: the
per-need rate `|F|/N` is `1`, while the people affected over the needs, `Pr(K > 0)·E[K | K > 0]/N` for this one block
(`K > 0` surely), is `1/2`. -/
theorem needs_and_people {ν π : Type} [DecidableEq π] (F : Finset ν) (person : ν → π) :
    (F.image person).card ≤ F.card ∧
      (((Finset.univ : Finset (Fin 2)).card : ℝ) / 2 = 1 ∧
        (((Finset.univ : Finset (Fin 2)).image (fun _ => (0 : Fin 1))).card : ℝ) / 2 = 1 / 2) := by
  refine ⟨Finset.card_image_le, ?_, ?_⟩
  · simp
  · have : ((Finset.univ : Finset (Fin 2)).image (fun _ => (0 : Fin 1))).card = 1 := by decide
    rw [this]
    norm_num

/-! ## G. Finding 11: seats compromised by a finite horizon -/

/-- (helper) `(999/1000)^1000` to twenty decimal places, through `(999/1000)^100` to thirty. -/
theorem r1000_bounds :
    (36769542477096404462 / 10 ^ 20 : ℝ) ≤ (999 / 1000 : ℝ) ^ 1000 ∧
      (999 / 1000 : ℝ) ^ 1000 ≤ 36769542477096404463 / 10 ^ 20 := by
  have e : (999 / 1000 : ℝ) ^ 1000 = ((999 / 1000 : ℝ) ^ 100) ^ 10 := pow_mul _ 100 10
  have h0 : (0 : ℝ) ≤ 904792147113709042032214606239 / 10 ^ 30 := by norm_num
  have hl : (904792147113709042032214606239 / 10 ^ 30 : ℝ) ≤ (999 / 1000 : ℝ) ^ 100 := by norm_num
  have hu : (999 / 1000 : ℝ) ^ 100 ≤ 904792147113709042032214606240 / 10 ^ 30 := by norm_num
  rw [e]
  constructor
  · refine le_trans ?_ (pow_le_pow_left₀ h0 hl 10)
    norm_num
  · refine (pow_le_pow_left₀ (by positivity) hu 10).trans ?_
    norm_num

/-- (helper) Each term of the lower tail lies between its values at the ends of the bounds on `q` and `1 − q`. -/
theorem binom_term_bounds (j : ℕ) (q ql qh r rl rh : ℝ) (hql : 0 ≤ ql) (hq1 : ql ≤ q) (hq2 : q ≤ qh)
    (hrl : 0 ≤ rl) (hr1 : rl ≤ r) (hr2 : r ≤ rh) :
    (Nat.choose 100 j : ℝ) * ql ^ j * rl ^ (100 - j) ≤ (Nat.choose 100 j : ℝ) * q ^ j * r ^ (100 - j) ∧
      (Nat.choose 100 j : ℝ) * q ^ j * r ^ (100 - j) ≤ (Nat.choose 100 j : ℝ) * qh ^ j * rh ^ (100 - j) := by
  have hc : (0 : ℝ) ≤ Nat.choose 100 j := Nat.cast_nonneg _
  have hq0 : 0 ≤ q := hql.trans hq1
  have hr0 : 0 ≤ r := hrl.trans hr1
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hql hq1 j) hc) (pow_le_pow_left₀ hrl hr1 _)
      (pow_nonneg hrl _) (mul_nonneg hc (pow_nonneg hq0 _))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq2 j) hc) (pow_le_pow_left₀ hr0 hr2 _)
      (pow_nonneg hr0 _) (mul_nonneg hc (pow_nonneg (hq0.trans hq2) _))

/-- **Finding 11: seats compromised by the end of a finite horizon (Section 12).** Each of `100` seats is
compromised in a round with chance `10⁻³`, independently, and stays so: after `1,000` rounds a seat is compromised
with chance `q = 1 − (999/1000)^1000`, and the number compromised is `Binomial(100, q)`. Fewer than `34` (the harmful
level of a quorum of `67`) are compromised with chance between `8.485 × 10⁻¹⁰` and `8.495 × 10⁻¹⁰`, so `34` or more
with chance at least `1 − 10⁻⁹` and at most `1 − 8.485 × 10⁻¹⁰`: `1 − 8.49 × 10⁻¹⁰` to three figures, not `1`. -/
theorem seats_compromised :
    (8485 / 10 ^ 13 : ℝ) ≤ ∑ j ∈ Finset.range 34,
        (Nat.choose 100 j : ℝ) * (1 - (999 / 1000 : ℝ) ^ 1000) ^ j * ((999 / 1000 : ℝ) ^ 1000) ^ (100 - j) ∧
      ∑ j ∈ Finset.range 34,
        (Nat.choose 100 j : ℝ) * (1 - (999 / 1000 : ℝ) ^ 1000) ^ j * ((999 / 1000 : ℝ) ^ 1000) ^ (100 - j)
        ≤ 8495 / 10 ^ 13 ∧
      1 - 1 / 10 ^ 9 ≤ ∑ j ∈ Finset.Ico 34 101,
        (Nat.choose 100 j : ℝ) * (1 - (999 / 1000 : ℝ) ^ 1000) ^ j * ((999 / 1000 : ℝ) ^ 1000) ^ (100 - j) ∧
      ∑ j ∈ Finset.Ico 34 101,
        (Nat.choose 100 j : ℝ) * (1 - (999 / 1000 : ℝ) ^ 1000) ^ j * ((999 / 1000 : ℝ) ^ 1000) ^ (100 - j)
        ≤ 1 - 8485 / 10 ^ 13 := by
  obtain ⟨hrl, hru⟩ := r1000_bounds
  set r : ℝ := (999 / 1000 : ℝ) ^ 1000 with hr
  clear_value r
  set f : ℕ → ℝ := fun j => (Nat.choose 100 j : ℝ) * (1 - r) ^ j * r ^ (100 - j) with hf
  have htot : ∑ j ∈ Finset.range 34, f j + ∑ j ∈ Finset.Ico 34 101, f j = 1 := by
    rw [Finset.sum_range_add_sum_Ico f (by norm_num : 34 ≤ 101)]
    have := add_pow (1 - r) r 100
    rw [sub_add_cancel, one_pow] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hf]
    ring
  have hb : ∀ j, (Nat.choose 100 j : ℝ) * (63230457522903595537 / 10 ^ 20) ^ j *
        (36769542477096404462 / 10 ^ 20) ^ (100 - j) ≤ f j ∧
      f j ≤ (Nat.choose 100 j : ℝ) * (63230457522903595538 / 10 ^ 20) ^ j *
        (36769542477096404463 / 10 ^ 20) ^ (100 - j) := fun j =>
    binom_term_bounds j (1 - r) _ _ r _ _ (by norm_num) (by linarith) (by linarith) (by norm_num) hrl hru
  have hlo : (8485 / 10 ^ 13 : ℝ) ≤ ∑ j ∈ Finset.range 34, f j := by
    refine le_trans ?_ (Finset.sum_le_sum fun j _ => (hb j).1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
    norm_num
  have hhi : ∑ j ∈ Finset.range 34, f j ≤ 8495 / 10 ^ 13 := by
    refine (Finset.sum_le_sum fun j _ => (hb j).2).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
    norm_num
  refine ⟨hlo, hhi, ?_, ?_⟩
  · have : (8495 / 10 ^ 13 : ℝ) ≤ 1 / 10 ^ 9 := by norm_num
    linarith
  · linarith

/-! ## H. Finding 12: a setter who chooses the order of votes -/

/-- The votes for `x` over `y` when four delegations of `25` seats rank the versions `0, 1, 2, 3` (`A, B, C, D`) in
rotation, delegation `s` ranking `s, s + 1, s + 2, s + 3` (mod `4`) best first: `25` for each delegation that ranks `x`
above `y`. -/
def votesOver (x y : Fin 4) : ℕ := 25 * ((List.finRange 4).filter (fun s => decide ((x - s).val < (y - s).val))).length

/-- A vote between the version in place `w` and a proposal `p`: `p` replaces `w` when at least `67` of the `100` seats
prefer it. -/
def voteStep (w p : Fin 4) : Fin 4 := if 67 ≤ votesOver p w then p else w

/-- The version in place after the proposals of `agenda` are put in turn, starting from `x`. -/
def runAgenda (x : Fin 4) (agenda : List (Fin 4)) : Fin 4 := agenda.foldl voteStep x

/-- The setter's agenda from `x`: `k` proposals, each the version before the one in place round the cycle
(`w + 3 = w − 1` mod `4`), which beats it. -/
def cycleAgenda (x : Fin 4) (k : ℕ) : List (Fin 4) := (List.range k).map (fun i => (fun w => w + 3)^[i + 1] x)

/-- **Finding 12: the order of votes (Section 12).** With the four delegations in rotation, `A` beats `B`, `B` beats
`C`, `C` beats `D` and `D` beats `A`, each with `75` votes, and `A` and `C`, `B` and `D` tie at `50`. A setter who
chooses which versions to put and when to stop ends at any version from any start, in at most three votes; if every
other version must be put once and none again (an order `a, b, c` of the other three), the vote never ends at the
version first in place, and from each start every one of the other three is reached by some order. -/
theorem agenda_setter :
    votesOver 0 1 = 75 ∧ votesOver 1 2 = 75 ∧ votesOver 2 3 = 75 ∧ votesOver 3 0 = 75 ∧
      votesOver 0 2 = 50 ∧ votesOver 2 0 = 50 ∧ votesOver 1 3 = 50 ∧ votesOver 3 1 = 50 ∧
      (∀ x y : Fin 4, runAgenda x (cycleAgenda x (x - y).val) = y ∧ (x - y).val ≤ 3) ∧
      (∀ x a b c : Fin 4, a ≠ x → b ≠ x → c ≠ x → a ≠ b → a ≠ c → b ≠ c → runAgenda x [a, b, c] ≠ x) ∧
      (∀ x y : Fin 4, y ≠ x → ∃ a b c : Fin 4, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        runAgenda x [a, b, c] = y) := by
  have h1 : ∀ x y : Fin 4, runAgenda x (cycleAgenda x (x - y).val) = y := by decide
  have h2 : ∀ x y : Fin 4, (x - y).val ≤ 3 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun x y => ⟨h1 x y, h2 x y⟩, by decide, by decide⟩

end

end Veil.Review12
