/-
veil: release 40, an outside referee's report of 6 December: what its findings 1, 2, 4 to 7, 11
and 12 ask to be checked. STATEMENTS, 6 December 2026.
Every proof here is `sorry`. The proof file `Veil/Review12.lean` repeats every statement word for word. This file was
made from the proof file by replacing each proof with `sorry`.
Part A (finding 1, Section 8, "A certificate on a lineage"): parties `p` route work `x p l ≥ 0` to lineages `l`, as in
`Veil.Draws.lineage_fixed_le`; an adversary holds at most `m` parties and at most `m_L` of the lineages not yet cleared
(the set `U`). Its worst case does not rise when `U` shrinks, is `Top_m(E)` when `U` is empty (Appendix B's one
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
  sorry

/-- The worst case after clearing: the most work an adversary holding at most `m` parties and at most `m_L` of the
uncleared lineages `U` controls. -/
def clearedWorst (x : ι → Λ → ℝ) (m mL : ℕ) (U : Finset Λ) : ℝ :=
  (choices m mL U).sup' (choices_nonempty m mL U) (fun AB => lineageWork x AB.1 AB.2)

omit [DecidableEq ι] [Fintype Λ] in
/-- (helper) Membership in the adversary's choices. -/
theorem mem_choices (m mL : ℕ) (U : Finset Λ) (A : Finset ι) (B : Finset Λ) :
    (A, B) ∈ choices m mL U ↔ A.card ≤ m ∧ B ⊆ U ∧ B.card ≤ mL := by
  sorry

/-- (helper) Every choice controls at most the worst case. -/
theorem le_clearedWorst (x : ι → Λ → ℝ) (m mL : ℕ) (U : Finset Λ) (A : Finset ι) (B : Finset Λ)
    (hA : A.card ≤ m) (hBU : B ⊆ U) (hB : B.card ≤ mL) : lineageWork x A B ≤ clearedWorst x m mL U := by
  sorry

/-- (helper) A bound on every choice bounds the worst case. -/
theorem clearedWorst_le (x : ι → Λ → ℝ) (m mL : ℕ) (U : Finset Λ) (X : ℝ)
    (h : ∀ (A : Finset ι) (B : Finset Λ), A.card ≤ m → B ⊆ U → B.card ≤ mL → lineageWork x A B ≤ X) :
    clearedWorst x m mL U ≤ X := by
  sorry

/-- **Finding 1(b): clearing never raises the worst case.** If the uncleared set shrinks (`U ⊆ U'`) and the counts do
not rise (`m ≤ m'`, `m_L ≤ m_L'`), the worst case at `U` is at most that at `U'`. A certificate that clears a lineage
removes it from `U`, so the worst case can only fall. -/
theorem clearedWorst_mono (x : ι → Λ → ℝ) (m m' mL mL' : ℕ) (U U' : Finset Λ) (hm : m ≤ m') (hmL : mL ≤ mL')
    (hU : U ⊆ U') : clearedWorst x m mL U ≤ clearedWorst x m' mL' U' := by
  sorry

/-- (helper) With no lineage held, the adversary controls its parties' work. -/
theorem lineageWork_empty (x : ι → Λ → ℝ) (A : Finset ι) :
    lineageWork x A ∅ = ∑ p ∈ A, ∑ l, x p l := by
  sorry

/-- (helper) With no lineage the adversary may hold (`U` empty or `m_L = 0`), the worst case is `Top_m(E)`, for
nonnegative work and `m` at most the number of parties. -/
theorem clearedWorst_no_lineage (x : ι → Λ → ℝ) (m mL : ℕ) (U : Finset Λ) (hx : ∀ p l, 0 ≤ x p l)
    (hm : m ≤ Fintype.card ι) (hU : U = ∅ ∨ mL = 0) :
    clearedWorst x m mL U = topSum m (fun p => ∑ l, x p l) := by
  sorry

/-- **Finding 1(c): every lineage cleared.** With `U` empty (Appendix B's one lineage, cleared), the worst case is
`Top_m(E)` of the parties' totals `E p = Σ_l x p l`, for nonnegative work and `m` at most the number of parties. -/
theorem clearedWorst_empty (x : ι → Λ → ℝ) (m mL : ℕ) (hx : ∀ p l, 0 ≤ x p l) (hm : m ≤ Fintype.card ι) :
    clearedWorst x m mL ∅ = topSum m (fun p => ∑ l, x p l) := by
  sorry

/-- (helper) The adversary never controls more than all the work. -/
theorem lineageWork_le_total (x : ι → Λ → ℝ) (hx : ∀ p l, 0 ≤ x p l) (A : Finset ι) (B : Finset Λ) :
    lineageWork x A B ≤ ∑ p, ∑ l, x p l := by
  sorry

/-- **Finding 1(c), one lineage (Appendix B).** When one lineage runs all the work (`Λ = Unit`), an adversary that may
hold it controls all the work, `Σ_p E_p`; once it is cleared, `Top_m(E)` (nonnegative work, `m` at most the number of
parties). -/
theorem single_lineage_cleared (x : ι → Unit → ℝ) (m : ℕ) (hx : ∀ p l, 0 ≤ x p l) (hm : m ≤ Fintype.card ι) :
    clearedWorst x m 1 Finset.univ = ∑ p, ∑ l, x p l ∧
      clearedWorst x m 1 ∅ = topSum m (fun p => ∑ l, x p l) := by
  sorry

/-- The report's routing: two parties, each with one unit of work, half on each of two lineages (`0` is `A`, `1` is
`B`). -/
def halfRouting : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2

/-- (helper) Under `halfRouting`, holding `A` and `B` controls `|A| + |B|·|A^c|/2`. -/
theorem halfRouting_work (A : Finset (Fin 2)) (B : Finset (Fin 2)) :
    lineageWork halfRouting A B = A.card + B.card * (((Finset.univ \ A).card : ℝ) / 2) := by
  sorry

/-- **Finding 1(a): the report's example.** Two parties, one unit each, half on each of lineages `A` (`0`) and `B`
(`1`); the adversary holds at most one party and one lineage. With `A` cleared (`U = {B}`) the worst case is still
`3/2`, as before clearing; lowering the count to `m_L = 0` instead gives `1 = Top_1(E)`, and leaves half a unit out. -/
theorem cleared_example :
    clearedWorst halfRouting 1 1 {1} = 3 / 2 ∧ clearedWorst halfRouting 1 1 Finset.univ = 3 / 2 ∧
      clearedWorst halfRouting 1 0 Finset.univ = 1 ∧ topSum 1 (fun p => ∑ l, halfRouting p l) = 1 := by
  sorry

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
  sorry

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
  sorry

/-- **Finding 2(b), the inception bound `L̄ + δ`.** Under the premises of `ledger_ceiling`, if the certificates fail
within `T` rounds with chance at most `δ`, a harm comes within them with chance at most `L̄ + δ`. -/
theorem ledger_ceiling_delta (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (Lbar δ : ℝ)
    (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hceil : ∀ h, Reach P h → G h = true → spent a h + a h ≤ Lbar)
    (hG : G [] = true) (T : ℕ) (hδ : failWithin P G T [] ≤ δ) :
    harmWithin P harm T [] ≤ Lbar + δ := by
  sorry

/-- **Finding 2(b), from a history.** Under the premises of `ledger_ceiling`, from every reachable history `h` where
`G` holds, the chance of a harm within `n` rounds is at most the chance that `G` fails within them plus the further
spending the ceiling still allows, `L̄` less what has been debited along `h` (`Veil.ledger`). -/
theorem ledger_ceiling_from (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (Lbar : ℝ)
    (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hceil : ∀ h, Reach P h → G h = true → spent a h + a h ≤ Lbar) :
    ∀ n h, Reach P h → G h = true → harmWithin P harm n h ≤ failWithin P G n h + (Lbar - spent a h) := by
  sorry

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
  sorry

/-- (helper) Every debit follows the amendment rule: what has been debited, with the next allotment, is at most the
tolerance on record, at every history; and so at most `1/5`, the highest tolerance ever on record. -/
theorem amend_follows_rule (h : List Bool) :
    spent amendAllot h + amendAllot h ≤ amendTol h ∧ spent amendAllot h + amendAllot h ≤ 1 / 5 := by
  sorry

/-- (helper) The allotments cover every round. -/
theorem amend_cover (h : List Bool) : harmNext amend harmR h ≤ amendAllot h := by
  sorry

/-- (helper) With the certificates sure (`G` always holds), they never fail. -/
theorem failWithin_true {α : Type} [Fintype α] (P : Process α) : ∀ n h, failWithin P (fun _ => true) n h = 0 := by
  sorry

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
  sorry

/-! ## C. Finding 4: the certification budget at `δ_s = 1/6000` -/

/-- (helper) A power split into blocks of `10,000`, `1,000` and `100`, each bounded above. -/
theorem pow_split_le (b U1 U2 U3 : ℝ) (a k c r N : ℕ) (hb : 0 ≤ b) (hN : N = 10000 * a + 1000 * k + 100 * c + r)
    (h1 : b ^ 100 ≤ U1) (h2 : U1 ^ 10 ≤ U2) (h3 : U2 ^ 10 ≤ U3) :
    b ^ N ≤ U3 ^ a * U2 ^ k * U1 ^ c * b ^ r := by
  sorry

/-- (helper) A power split into blocks of `10,000`, `1,000` and `100`, each bounded below. -/
theorem pow_split_ge (b L1 L2 L3 : ℝ) (a k c r N : ℕ) (hb : 0 ≤ b) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hL3 : 0 ≤ L3)
    (hN : N = 10000 * a + 1000 * k + 100 * c + r)
    (h1 : L1 ≤ b ^ 100) (h2 : L2 ≤ L1 ^ 10) (h3 : L3 ≤ L2 ^ 10) :
    L3 ^ a * L2 ^ k * L1 ^ c * b ^ r ≤ b ^ N := by
  sorry

/-- (helper) `pow_split_le` with a bound on the blocks' product. -/
theorem pow_split_le' (b U1 U2 U3 x : ℝ) (a k c r N : ℕ) (hb : 0 ≤ b) (hN : N = 10000 * a + 1000 * k + 100 * c + r)
    (h1 : b ^ 100 ≤ U1) (h2 : U1 ^ 10 ≤ U2) (h3 : U2 ^ 10 ≤ U3) (hx : U3 ^ a * U2 ^ k * U1 ^ c * b ^ r ≤ x) :
    b ^ N ≤ x := by
  sorry

/-- (helper) `pow_split_ge` with a strict bound below the blocks' product: the power is not at most that bound. -/
theorem pow_split_not_le (b L1 L2 L3 x : ℝ) (a k c r N : ℕ) (hb : 0 ≤ b) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hL3 : 0 ≤ L3) (hN : N = 10000 * a + 1000 * k + 100 * c + r)
    (h1 : L1 ≤ b ^ 100) (h2 : L2 ≤ L1 ^ 10) (h3 : L3 ≤ L2 ^ 10) (hx : x < L3 ^ a * L2 ^ k * L1 ^ c * b ^ r) :
    ¬ (b ^ N ≤ x) := by
  sorry

/-- (helper) For `0 ≤ b ≤ 1` with `b^(N + 1) ≤ x` and not `b^N ≤ x`, `b^n ≤ x` exactly when `n ≥ N + 1`
(`Veil.Effects.pow_threshold` with its strict premise written as a negation). -/
theorem pow_threshold_not_le (b x : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (N : ℕ) (h1 : b ^ (N + 1) ≤ x)
    (h2 : ¬ (b ^ N ≤ x)) (n : ℕ) : b ^ n ≤ x ↔ N + 1 ≤ n := by
  sorry

/-- (helper) `(1 − 1/3000)^26095 ≤ 1/6000`, and not `(1 − 1/3000)^26094 ≤ 1/6000`, through bounds on
`(1 − 1/3000)^100`, `^1000` and `^10000` to thirty decimal places (Lean does not evaluate a power with an exponent
above 256 in one step, and a strict inequality with such a power written out is not elaborated, so the second is
stated as a negation). -/
theorem pow_3000_bounds :
    (1 - 1 / 3000 : ℝ) ^ 26095 ≤ 1 / 6000 ∧ ¬ ((1 - 1 / 3000 : ℝ) ^ 26094 ≤ 1 / 6000) := by
  sorry

/-- (helper) `(1 − 1/2000)^17395 ≤ 1/6000`, and not `(1 − 1/2000)^17394 ≤ 1/6000`, as `pow_3000_bounds`. -/
theorem pow_2000_bounds :
    (1 - 1 / 2000 : ℝ) ^ 17395 ≤ 1 / 6000 ∧ ¬ ((1 - 1 / 2000 : ℝ) ^ 17394 ≤ 1 / 6000) := by
  sorry

/-- **Finding 4: the certification budget.** At `δ_s = 1/6000`, with none of `n` independent planted lineages passed,
the bound on the miss chance, `1 − δ_s^(1/n)` (Proposition 8.3(a)), is at most `1/3000` exactly when
`(1 − 1/3000)^n ≤ 1/6000`, that is exactly when `n ≥ 26,095` (`(1 − 1/3000)^26095 ≤ 1/6000`, and not at `26,094`), and
at most `1/2000` exactly when `n ≥ 17,395`. A miss bound of `1/2000` charged with its level `1/6000` debits `1/1500`; a
miss bound of `1/3000` with it debits `1/2000`, the whole of Appendix B's `δ_str`. -/
theorem certification_budget :
    (∀ n : ℕ, (1 - 1 / 3000 : ℝ) ^ n ≤ 1 / 6000 ↔ 26095 ≤ n) ∧
      (1 - 1 / 3000 : ℝ) ^ 26095 ≤ 1 / 6000 ∧ ¬ ((1 - 1 / 3000 : ℝ) ^ 26094 ≤ 1 / 6000) ∧
      (∀ n : ℕ, 0 < n → (1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 3000 ↔ 26095 ≤ n)) ∧
      (∀ n : ℕ, (1 - 1 / 2000 : ℝ) ^ n ≤ 1 / 6000 ↔ 17395 ≤ n) ∧
      (1 - 1 / 2000 : ℝ) ^ 17395 ≤ 1 / 6000 ∧ ¬ ((1 - 1 / 2000 : ℝ) ^ 17394 ≤ 1 / 6000) ∧
      (∀ n : ℕ, 0 < n → (1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 2000 ↔ 17395 ≤ n)) ∧
      (1 / 2000 + 1 / 6000 : ℝ) = 1 / 1500 ∧ (1 / 3000 + 1 / 6000 : ℝ) = 1 / 2000 := by
  sorry

/-! ## D. Finding 5: the benchmark bounds the blind-round chance pointwise, not its trend -/

/-- **Finding 5, pointwise.** In the mixture `p = s + (1 − s) b` with `s, b ∈ [0, 1]`, the blind-round chance `s` is
at most `p`. -/
theorem blind_le_mixture (s b : ℝ) (hs1 : s ≤ 1) (hb0 : 0 ≤ b) : s ≤ s + (1 - s) * b := by
  sorry

/-- **Finding 5, the trend.** The mixture `p = s + (1 − s) b` can fall from `1/5` to `1/10` while `s` rises from `0`
to `1/10` (`b` falls from `1/5` to `0`): a falling `p` bounds neither the level nor the slope of `s` from the trend
alone. -/
theorem mixture_falls_blind_rises :
    (0 : ℝ) + (1 - 0) * (1 / 5) = 1 / 5 ∧ (1 / 10 : ℝ) + (1 - 1 / 10) * 0 = 1 / 10 ∧
      (1 / 10 : ℝ) < 1 / 5 ∧ (0 : ℝ) < 1 / 10 := by
  sorry

/-! ## E. Finding 6: a summable charge does not need a summable escape chance -/

/-- **Finding 6, the factor.** With potency `γ_t = 2^(−t)`, a constant escape chance `1/2` and a constant captured
share `m/n`, the deliberate charge per unit `γ_t · (1/2) · (m/n)` has a finite sum, `m/n`, while the escape chance
`1/2` does not. -/
theorem charge_summable_escape_not (m n : ℝ) :
    HasSum (fun t : ℕ => (1 / 2 : ℝ) ^ t * (1 / 2) * (m / n)) (m / n) ∧
      ¬ Summable (fun _ : ℕ => (1 / 2 : ℝ)) := by
  sorry

/-- **Finding 6, when the escape chance must be summable.** If the multiplier stays at least `g > 0`
(`g ≤ γ_t · k_t` for every `t`) and the escape chances are nonnegative, a finite sum of the charges
`γ_t · k_t · ῑ_t` gives a finite sum of the escape chances `ῑ_t`. -/
theorem escape_summable_of_multiplier (γk io : ℕ → ℝ) (g : ℝ) (hg : 0 < g) (hγk : ∀ t, g ≤ γk t)
    (hio : ∀ t, 0 ≤ io t) (hs : Summable (fun t => γk t * io t)) : Summable io := by
  sorry

/-! ## F. Finding 7: failed needs and people affected are counted apart -/

/-- **Finding 7.** In a block of `N` eligible needs, the failed needs `F` belong to people (`person`); the people
affected number at most the failed needs. In the report's block, `N = 2` and one person has both needs fail: the
per-need rate `|F|/N` is `1`, while the people affected over the needs, `Pr(K > 0)·E[K | K > 0]/N` for this one block
(`K > 0` surely), is `1/2`. -/
theorem needs_and_people {ν π : Type} [DecidableEq π] (F : Finset ν) (person : ν → π) :
    (F.image person).card ≤ F.card ∧
      (((Finset.univ : Finset (Fin 2)).card : ℝ) / 2 = 1 ∧
        (((Finset.univ : Finset (Fin 2)).image (fun _ => (0 : Fin 1))).card : ℝ) / 2 = 1 / 2) := by
  sorry

/-! ## G. Finding 11: seats compromised by a finite horizon -/

/-- (helper) `(999/1000)^1000` to twenty decimal places, through `(999/1000)^100` to thirty. -/
theorem r1000_bounds :
    (36769542477096404462 / 10 ^ 20 : ℝ) ≤ (999 / 1000 : ℝ) ^ 1000 ∧
      (999 / 1000 : ℝ) ^ 1000 ≤ 36769542477096404463 / 10 ^ 20 := by
  sorry

/-- (helper) Each term of the lower tail lies between its values at the ends of the bounds on `q` and `1 − q`. -/
theorem binom_term_bounds (j : ℕ) (q ql qh r rl rh : ℝ) (hql : 0 ≤ ql) (hq1 : ql ≤ q) (hq2 : q ≤ qh)
    (hrl : 0 ≤ rl) (hr1 : rl ≤ r) (hr2 : r ≤ rh) :
    (Nat.choose 100 j : ℝ) * ql ^ j * rl ^ (100 - j) ≤ (Nat.choose 100 j : ℝ) * q ^ j * r ^ (100 - j) ∧
      (Nat.choose 100 j : ℝ) * q ^ j * r ^ (100 - j) ≤ (Nat.choose 100 j : ℝ) * qh ^ j * rh ^ (100 - j) := by
  sorry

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
  sorry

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
  sorry

end

end Veil.Review12
